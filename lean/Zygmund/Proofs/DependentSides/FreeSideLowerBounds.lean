module

public import Zygmund.Specification.DependentSideExamples
public import Zygmund.Specification.SignedDyadic
import Zygmund.Proofs.DependentSides.FreeSideNormLowerBounds
import Zygmund.Proofs.MainBounds
import Zygmund.Proofs.DependentSides.ProjectionExclusions
import Zygmund.Continuous.DependentSides.FreeSideSharpness
import Zygmund.Continuous.Comparison
import Zygmund.Continuous.WeightedTransfer
import Mathlib.Tactic

/-! # Lower bounds from the free sides -/

namespace Zygmund.Proofs
open Zygmund.Specification MeasureTheory
open scoped Classical ENNReal BigOperators

open Zygmund.Proofs.FamilyEstimates (freeSideLower)
open Zygmund.WeightedFamilies.Applications (freeSide_endpointPower)

public theorem monomialLengths_positive {k r : ℕ} (a : Fin r → Fin k → ℝ) :
    ∀ u ∈ monomialSideLengths a, ∀ i, 0 < u i := by
  rintro _ ⟨s, rfl⟩ i
  dsimp only
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left]
    exact (s i).2
  | right j =>
    rw [Fin.append_right]
    exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (s i).2 _

public theorem monomialSideSharpness : MonomialSideSharpness := by
  refine ⟨?_, ?_⟩
  · intro k r N hk hr
    obtain ⟨c, hc, hS⟩ := monomialLowerBoundsFromFreeSides k r N hk hr
    refine ⟨c, hc, fun d hd hN a => ⟨hS d hd hN a, ?_⟩⟩
    intro α B hα _ hE
    refine freeSide_endpointPower d hd hk (by omega) (monomialLengths_positive a) ?_ hα hE
    intro t
    let s : Fin k → PositiveSide :=
      fun i => ⟨(2 : ℝ) ^ t (Fin.castAdd r i), zpow_pos two_pos _⟩
    refine ⟨Fin.append (fun i => (s i : ℝ)) (fun j => ∏ i, (s i : ℝ) ^ a j i),
      ⟨s, rfl⟩, fun i hi => ?_⟩
    rw [show i = Fin.castAdd r ⟨i.val, hi⟩ from Fin.ext rfl, Fin.append_left]
  · intro k r N hk hr
    obtain ⟨c, hc, hL⟩ := freeSideLower.dyadic k r N hk hr
    exact ⟨c, hc, fun d hd hN D a => hL d hd hN D (fun s j => ∑ i, a j i * s i)⟩

private theorem someFixedCoord {k r : ℕ} (A : Finset (Fin (k + r))) (hA : A.card = k + 1) :
    ∃ i ∈ A, k ≤ i.val := by
  by_contra! h
  let e : Fin k ↪ Fin (k + r) := ⟨Fin.castAdd r, Fin.castAdd_injective k r⟩
  have hsub : A ⊆ Finset.univ.map e := fun i hi =>
    Finset.mem_map.2 ⟨⟨i.val, h i hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hA] at hcard
  omega

public theorem fixedSideProjectionSharpness : FixedSideProjectionSharpness := by
  intro k r N hk hr
  obtain ⟨c, hc, hlower⟩ := freeSideLower.dyadic k r N hk hr
  refine ⟨c, hc, fun d hd hN D => ?_⟩
  let E := dyadicScaleRectangles D (linearSideLengths (fun _ _ => 0))
  have heq : linearSideLengths (k := k) (r := r) (fun _ _ => (0 : ℤ)) =
      Set.range (fun a : Fin k → ℤ => Fin.append a (fun _ : Fin r => 0)) := by
    unfold linearSideLengths
    simp
  obtain ⟨hs, he⟩ := hlower d hd hN D (fun _ _ => 0)
  have hfixed : ∀ R ∈ E, ∀ i : Fin (k + r), k ≤ i.val → R i ∈ (D i).cubes 0 := by
    rintro R ⟨_, ⟨a, rfl⟩, hR⟩ i hi
    obtain ⟨j, rfl⟩ : ∃ j : Fin r, Fin.natAdd k j = i := by
      induction i using Fin.addCases with
      | left i => exact False.elim ((Nat.not_le_of_lt i.isLt) hi)
      | right j => exact ⟨j, rfl⟩
    simpa only [Fin.append_right, zero_mul, Finset.sum_const_zero] using hR (Fin.natAdd k j)
  have hnonstrict {I J : Rectangle d} (hI : I ∈ E) (hJ : J ∈ E) {i : Fin (k + r)}
      (hi : k ≤ i.val) (_ : RectanglesIntersect I J) : ¬ FactorSSubset I J i := by
    intro hsub
    have h := Zygmund.DyadicFamilies.Continuous.side_lt_of_ssubset
      ((D i).side_length _ _ (hfixed I hI i hi)) ((D i).side_length _ _ (hfixed J hJ i hi))
      (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 hsub)
    exact (lt_irrefl _ h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨i, hi, hik⟩ := someFixedCoord A hA
    refine ⟨A, ∅, ⟨disjoint_bot_right, by simp⟩, ?_⟩
    rintro ⟨I, hI, J, hJ, hIJ, hp, -⟩
    exact hnonstrict hI hJ hik hIJ (hp i hi)
  · rw [heq]
    exact hs
  · intro P
    rintro ⟨I, hI, J, hJ, hIJ, hp, hn⟩
    let i := Fin.natAdd k (⟨0, by omega⟩ : Fin r)
    have hi : k ≤ i.val := by simp [i]
    by_cases hP : i ∈ P
    · exact hnonstrict hI hJ hi hIJ (hp i hP)
    · have hJI : RectanglesIntersect J I := by simpa only [RectanglesIntersect, Set.inter_comm] using hIJ
      exact hnonstrict hJ hI hi hJI (hn i hP)
  · rw [heq]
    exact he

public theorem continuousFixedSideProjectionSharpness : ContinuousFixedSideProjectionSharpness := by
  intro k r N hk hr
  obtain ⟨c, hc, h⟩ := freeSideLower.continuous k r N hk hr
  refine ⟨c, hc, fun d hd hN => ⟨?_, (h d hd hN (fun _ _ => ⟨1, zero_lt_one⟩)).1⟩⟩
  intro A hA
  obtain ⟨i, hi, hik⟩ := someFixedCoord A hA
  refine ⟨A, ∅, ⟨disjoint_bot_right, by simp⟩, ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin r, Fin.natAdd k j = i := by
    induction i using Fin.addCases with
    | left i => exact False.elim ((Nat.not_le_of_lt i.isLt) hik)
    | right j => exact ⟨j, rfl⟩
  rintro ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, hp, -⟩
  have hh := hp (Fin.natAdd k j) hi
  simp only [Fin.append_right, lt_self_iff_false] at hh

public theorem signedClassSharpPowers : SignedClassSharpPowers := by
  intro m hm d hd P
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨c, hc, h⟩ := fixedSideProjectionSharpness k 1 (∑ i, d i) (by omega) (by decide)
  let D : ∀ i, HalfOpenGrid (d i) := fun i =>
    let H := Zygmund.WeightedFamilies.Continuous.roundedHalfOpenGrid (fun _ : Fin (d i) => 0)
    ⟨H.cubes, H.side_length, H.pairwise_disjoint, H.covers, H.nested⟩
  let E := dyadicScaleRectangles D (linearSideLengths (k := k) (r := 1) (fun _ _ => 0))
  have hE : E ⊆ halfOpenGridRectangles D := by
    rintro R ⟨a, _, ha⟩ i
    exact ⟨a i, ha i⟩
  obtain ⟨_, hs, hP, he⟩ := h d hd rfl D
  have hk : (((k + 1 : ℕ) : ℝ) - 1) = k := by push_cast; ring
  rw [hk, show (((k + 1 : ℕ) : ℝ) - 2) = (k : ℝ) - 1 by push_cast; ring]
  constructor
  · intro β B _ _ hU
    exact Zygmund.DyadicFamilies.Continuous.le_of_strongBound_of_normLowerBound hc
      (fun p hp _ => hU D E hE (hP P) p hp) (fun p hp _ => hs p hp)
  · intro _ α B hα hB hU
    exact he α B hα hB (hU D E hE (hP P))

end Zygmund.Proofs
