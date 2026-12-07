module

import Zygmund.Proofs.GridConversions
public import Zygmund.Statements.Counting
import Zygmund.Counting.SignedCounts.FullGrid
import Zygmund.DependentSides.SuccessiveMonotonicity.DyadicCount
import Mathlib.Tactic

/-! # Uniform label counts from projection exclusions -/

namespace Zygmund.Proofs

open Zygmund.Specification Zygmund.Specification.LabelCounts
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
  (exists_card_eq_pairwiseDistinctCount exists_ambientWidth_eq_pairwiseWidthCount
    exists_incomparable_card_eq_ambientWidth factorSSubset_of_pairwiseLabel_lt
    card_labelImage_le_pairwiseDistinctCount ambientWidth_labelImage_le_pairwiseWidthCount
    card_le_ambientWidth)
open Zygmund.DyadicFamilies.HalfOpen.Counts.FullGrid (exists_nested_cube_chain pairwiseDistinctCount_le_pow)

/-- Label vectors inherit the family's exclusions, including after restriction
to an antichain. -/
private theorem labelImage_excludes {m T : ℕ} {d : Fin m → ℕ}
    {D : ∀ i, HalfOpenGrid (d i)} {E : Set (Rectangle d)} (hE : E ⊆ halfOpenGridRectangles D)
    {H : Finset (Rectangle d)} {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}
    (hadm : AdmissiblePairwiseLabels E T H r) {P N : Set (Fin m)}
    (hex : ExcludesContainmentPattern E P N) :
    TuplesExclude (labelImage r H : Set (Fin m → Fin (T + 1))) P N := by
  have hgrid : E ⊆ Zygmund.RectangleGeometry.gridRectangles (fun i => (D i).toProofGrid.toCubeGrid) := hE
  have hadm' : Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection.AdmissiblePairwiseLabels E T H r := hadm
  rintro ⟨u, hu, v, hv, hpos, hneg⟩
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  exact hex ⟨I, hadm.1 hI, J, hadm.1 hJ, hadm.2.1 I hI J hJ,
    fun i hi => factorSSubset_of_pairwiseLabel_lt hgrid hadm' hI hJ (hpos i hi),
    fun i hi => factorSSubset_of_pairwiseLabel_lt hgrid hadm' hJ hI (hneg i hi)⟩

/-- Products of nested cubes realize a finite vector set and preserve its
strict comparison patterns in each coordinate. -/
private theorem realizeExcludedLabelSet {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, HalfOpenGrid (d i)) (T : ℕ) (patterns : List (Set (Fin m) × Set (Fin m)))
    (V : Finset (Fin m → Fin (T + 1)))
    (hV : ∀ P ∈ patterns, TuplesExclude (V : Set (Fin m → Fin (T + 1))) P.1 P.2) :
    ∃ H : Finset (Rectangle d), ∃ r, (H : Set (Rectangle d)) ⊆ halfOpenGridRectangles D ∧
      (∀ P ∈ patterns, ExcludesContainmentPattern (d := d) (↑H) P.1 P.2) ∧
      AdmissiblePairwiseLabels (H : Set (Rectangle d)) T H r ∧ labelImage r H = V ∧
      ∀ I ∈ H, ∀ J ∈ H, ∀ i, FactorSSubset I J i ↔ r i (I i) < r i (J i) := by
  classical
  choose Q hQ using fun i : Fin m => exists_nested_cube_chain (hd i) (D i).toProofGrid.toCubeGrid T
  let rect : (Fin m → Fin (T + 1)) → Rectangle d := fun v i => Q i (v i)
  let H : Finset (Rectangle d) := V.image rect
  let r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1) :=
    fun i B => if h : ∃ a : Fin (T + 1), Q i a = B then h.choose else 0
  have hQinj : ∀ i, Function.Injective (Q i) := by
    intro i a b hab
    exact le_antisymm
      (((hQ i).2.1 a b).2 (subset_of_eq (congrArg Zygmund.RectangleGeometry.cubeIco hab)))
      (((hQ i).2.1 b a).2 (subset_of_eq (congrArg Zygmund.RectangleGeometry.cubeIco hab.symm)))
  have hrQ : ∀ i (a : Fin (T + 1)), r i (Q i a) = a := by
    intro i a
    have hex : ∃ b : Fin (T + 1), Q i b = Q i a := ⟨a, rfl⟩
    simp only [r, dite_eq_left hex]
    exact hQinj i hex.choose_spec
  have hstrict {u v : Fin m → Fin (T + 1)} {i : Fin m}
      (h : FactorSSubset (rect u) (rect v) i) : u i < v i := by
    exact lt_of_le_not_ge (((hQ i).2.1 _ _).2 h.1)
      (fun hvu => h.2 (((hQ i).2.1 _ _).1 hvu))
  refine ⟨H, r, ?_, ?_, ⟨Set.Subset.rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro I hI i
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hI)
    exact ⟨((v i).val : ℤ), (hQ i).1 (v i)⟩
  · rintro P hP ⟨I, hI, J, hJ, -, hpos, hneg⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hI)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hJ)
    exact hV P hP ⟨u, hu, v, hv, fun i hi => hstrict (hpos i hi),
      fun i hi => hstrict (hneg i hi)⟩
  · intro I hI J hJ
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hJ
    exact Zygmund.DyadicFamilies.rectanglesIntersect_iff.2 fun i => (hQ i).2.2 (u i) (v i)
  · intro i B hB B' hB' hsub
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hB'
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hJ
    dsimp only [rect] at hsub ⊢
    rw [hrQ i (u i), hrQ i (v i)]
    exact ((hQ i).2.1 (u i) (v i)).2 hsub
  · have hre (v : Fin m → Fin (T + 1)) : labelVector r (rect v) = v := funext fun i => hrQ i (v i)
    ext v
    constructor
    · intro hv
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hI
      rw [hre]
      exact hu
    · intro hv
      exact Finset.mem_image.2 ⟨rect v, Finset.mem_image_of_mem rect hv, hre v⟩
  · intro I hI J hJ i
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hJ
    change FactorSSubset (rect u) (rect v) i ↔ r i (Q i (u i)) < r i (Q i (v i))
    rw [hrQ, hrQ]
    refine ⟨hstrict, fun hlt => ⟨((hQ i).2.1 _ _).1 hlt.le, ?_⟩⟩
    exact fun hsub => hlt.not_ge (((hQ i).2.1 _ _).2 hsub)

/-- Maximum geometric counts over the prescribed exclusions equal the
corresponding extrema of finite label sets. -/
public theorem uniformExclusionCounts : _root_.Zygmund.Statements.UniformExclusionCounts := by
  intro m d hd D T patterns _
  dsimp only
  let fibers := fun E : Set (Rectangle d) =>
    E ⊆ halfOpenGridRectangles D ∧ ∀ P ∈ patterns, ExcludesContainmentPattern E P.1 P.2
  let vectors := fun V : Finset (Fin m → Fin (T + 1)) =>
    ∀ P ∈ patterns, TuplesExclude (V : Set (Fin m → Fin (T + 1))) P.1 P.2
  change sSup {n | ∃ E, fibers E ∧ pairwiseDistinctCount E T = n} =
      sSup {n | ∃ V, vectors V ∧ V.card = n} ∧
    sSup {n | ∃ E, fibers E ∧ pairwiseWidthCount E T = n} =
      sSup {n | ∃ V, vectors V ∧ IsAntichain (· ≤ ·) (V : Set (Fin m → Fin (T + 1))) ∧ V.card = n}
  have hvec_bdd : BddAbove {n | ∃ V, vectors V ∧ V.card = n} :=
    ⟨_, by rintro n ⟨V, _, rfl⟩; exact Finset.card_le_univ V⟩
  have hanti_bdd : BddAbove
      {n | ∃ V, vectors V ∧ IsAntichain (· ≤ ·) (V : Set (Fin m → Fin (T + 1))) ∧ V.card = n} :=
    ⟨_, by rintro n ⟨V, _, _, rfl⟩; exact Finset.card_le_univ V⟩
  have hc_bdd : BddAbove {n | ∃ E, fibers E ∧ pairwiseDistinctCount E T = n} :=
    ⟨(T + 1) ^ m, by rintro n ⟨E, _, rfl⟩; exact pairwiseDistinctCount_le_pow E T⟩
  have hw_bdd : BddAbove {n | ∃ E, fibers E ∧ pairwiseWidthCount E T = n} :=
    ⟨(T + 1) ^ m, by
      rintro n ⟨E, _, rfl⟩
      have hle := Zygmund.DyadicFamilies.HalfOpen.Counts.FullGrid.pairwiseWidthCount_le_pairwiseDistinctCount E T
      exact hle.trans (pairwiseDistinctCount_le_pow E T)⟩
  constructor
  · apply le_antisymm
    · apply csSup_le'
      rintro n ⟨E, ⟨hE, hp⟩, rfl⟩
      obtain ⟨H, r, hadm, hn⟩ := exists_card_eq_pairwiseDistinctCount E T
      exact le_csSup hvec_bdd ⟨labelImage r H, fun P hP => labelImage_excludes hE hadm (hp P hP), hn⟩
    · apply csSup_le'
      rintro n ⟨V, hV, rfl⟩
      obtain ⟨H, r, hH, hex, hadm, himg, _⟩ := realizeExcludedLabelSet hd D T patterns V hV
      have h := card_labelImage_le_pairwiseDistinctCount hadm
      change (labelImage r H).card ≤ pairwiseDistinctCount (H : Set (Rectangle d)) T at h
      rw [himg] at h
      exact h.trans (le_csSup hc_bdd ⟨H, ⟨hH, hex⟩, rfl⟩)
  · apply le_antisymm
    · apply csSup_le'
      rintro n ⟨E, ⟨hE, hp⟩, rfl⟩
      obtain ⟨H, r, hadm, hn⟩ := exists_ambientWidth_eq_pairwiseWidthCount E T
      obtain ⟨V, hsub, hanti, hcard⟩ := exists_incomparable_card_eq_ambientWidth (labelImage r H)
      refine le_csSup hanti_bdd ⟨V, ?_, hanti, hcard.trans hn⟩
      intro P hP hex
      obtain ⟨u, hu, v, hv, hpos, hneg⟩ := hex
      exact labelImage_excludes hE hadm (hp P hP)
        ⟨u, hsub hu, v, hsub hv, hpos, hneg⟩
    · apply csSup_le'
      rintro n ⟨V, hV, hanti, rfl⟩
      obtain ⟨H, r, hH, hex, hadm, himg, _⟩ := realizeExcludedLabelSet hd D T patterns V hV
      have h₁ : V.card ≤ ambientWidth V := card_le_ambientWidth Finset.Subset.rfl hanti
      have h₂ := ambientWidth_labelImage_le_pairwiseWidthCount hadm
      change ambientWidth (labelImage r H) ≤ pairwiseWidthCount (H : Set (Rectangle d)) T at h₂
      rw [himg] at h₂
      exact (h₁.trans h₂).trans (le_csSup hw_bdd ⟨H, ⟨hH, hex⟩, rfl⟩)

end Zygmund.Proofs
