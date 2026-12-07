module

import Zygmund.Proofs.GridConversions
public import Zygmund.Statements.IntegerPowers
import Zygmund.Counting.SignedCounts.FullGrid
import Zygmund.DyadicFamilies.EstimateImplications
import Mathlib.Tactic

/-! # Label counts on integer scales

Labels on a pairwise intersecting rectangle family depend only on the coordinate
scales. Conversely, the cubes at chosen scales through one point realize each
finite set of scale labels.
-/

open BoxIntegral
open scoped Classical

namespace Zygmund.Statements.IntegerPowers
open _root_.Zygmund.Specification
open _root_.Zygmund.Specification.LabelCounts
open Zygmund.DyadicFamilies (cubeIco_subset_iff exponent_le_of_le exponent_lt_of_lt
  cubeIco_inter_nonempty_iff_coe le_or_le_of_inter rectanglesIntersect_iff)
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
  (exists_card_eq_pairwiseDistinctCount card_labelImage_le_pairwiseDistinctCount)

/-- The finite image of the family of scales under fixed coordinate labels. -/
@[expose] public noncomputable def scaleLabelImage {m : ℕ} {n : ℕ} (Γ : Set (Fin m → ℤ))
    (labels : Fin m → (ℤ →o Fin n)) : Finset (Fin m → Fin n) :=
  Set.toFinset ((fun g i => labels i (g i)) '' Γ)

private theorem exponent_le_of_subset {d : ℕ} (hd : 0 < d) (D : HalfOpenGrid d)
    {k l : ℤ} {Q R : Box (Fin d)} (hQ : Q ∈ D.cubes k) (hR : R ∈ D.cubes l)
    (h : cubeIco Q ⊆ cubeIco R) : k ≤ l :=
  exponent_le_of_le (D := D.toProofGrid.toCubeGrid) hd hQ hR (cubeIco_subset_iff.1 h)

private theorem subset_of_exponent_le_of_inter {d : ℕ} (hd : 0 < d) (D : HalfOpenGrid d)
    {k l : ℤ} {Q R : Box (Fin d)} (hQ : Q ∈ D.cubes k) (hR : R ∈ D.cubes l)
    (h : (cubeIco Q ∩ cubeIco R).Nonempty) (hkl : k ≤ l) : cubeIco Q ⊆ cubeIco R := by
  rcases le_or_le_of_inter (D := D.toProofGrid.toCubeGrid) hQ hR h with hsub | hsub
  · exact cubeIco_subset_iff.2 hsub
  · by_cases heq : R = Q
    · subst R
      exact Set.Subset.rfl
    · have hlt : R < Q := lt_of_le_of_ne hsub heq
      exact ((exponent_lt_of_lt (D := D.toProofGrid.toCubeGrid) hd hR hQ hlt).not_ge hkl).elim

/-- Extend the admissible labels to nondecreasing maps on all integer scales. -/
private theorem dyadic_labelImage_subset_scaleLabelImage {m T : ℕ} {d : Fin m → ℕ}
    (hd : ∀ i, 0 < d i) (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ))
    (H : Finset (Rectangle d)) (r : ∀ i, Box (Fin (d i)) → Fin (T + 1))
    (hadm : AdmissiblePairwiseLabels (dyadicScaleRectangles D Γ) T H r) :
    ∃ labels : Fin m → (ℤ →o Fin (T + 1)), labelImage r H ⊆ scaleLabelImage Γ labels := by
  classical
  choose κ hκ hscale using fun I : H => hadm.1 I.2
  let labels (i : Fin m) : ℤ →o Fin (T + 1) :=
    ⟨fun k => (H.attach.filter fun I => κ I i ≤ k).sup (fun I => r i (I.val i)),
      fun _ _ h => Finset.sup_mono fun I hI =>
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hI).1, (Finset.mem_filter.1 hI).2.trans h⟩⟩
  have hlabel (I : H) (i : Fin m) : labels i (κ I i) = r i (I.val i) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro J hJ
      have hJI : κ J i ≤ κ I i := (Finset.mem_filter.1 hJ).2
      have hi := (rectanglesIntersect_iff.1 (hadm.2.1 J.val J.2 I.val I.2)) i
      exact hadm.2.2 i (J.val i) (Finset.mem_image_of_mem _ J.2)
        (I.val i) (Finset.mem_image_of_mem _ I.2)
        (subset_of_exponent_le_of_inter (hd i) (D i) (hscale J i) (hscale I i) hi hJI)
    · exact Finset.le_sup (f := fun J : H => r i (J.val i)) (b := I)
        (Finset.mem_filter.2 ⟨Finset.mem_attach _ _, le_rfl⟩)
  refine ⟨labels, fun v hv => ?_⟩
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hv
  apply Set.mem_toFinset.2
  refine ⟨κ ⟨I, hI⟩, hκ ⟨I, hI⟩, funext fun i => ?_⟩
  exact hlabel ⟨I, hI⟩ i

/-- Choose one scale tuple per label and take the rectangles at those scales
through the origin. The dyadic label image is precisely the scale label image. -/
private theorem realize_scaleLabelImage {m T : ℕ} {d : Fin m → ℕ}
    (hd : ∀ i, 0 < d i) (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ))
    (labels : Fin m → (ℤ →o Fin (T + 1))) :
    ∃ H : Finset (Rectangle d), ∃ r : ∀ i, Box (Fin (d i)) → Fin (T + 1),
      AdmissiblePairwiseLabels (dyadicScaleRectangles D Γ) T H r ∧
        labelImage r H = scaleLabelImage Γ labels := by
  classical
  let U := scaleLabelImage Γ labels
  have hU (v : U) : ∃ g ∈ Γ, (fun i => labels i (g i)) = v.val :=
    Set.mem_toFinset.1 v.2
  choose g hg hlabel using hU
  choose Q hQ hQ0 using fun i k => (D i).covers k 0
  let R (v : U) : Rectangle d := fun i => Q i (g v i)
  let H := U.attach.image R
  let r (i : Fin m) (Q' : Box (Fin (d i))) : Fin (T + 1) :=
    if h : ∃ k, Q' ∈ (D i).cubes k then labels i h.choose else 0
  have hr (i : Fin m) (v : U) : r i (R v i) = labels i (g v i) := by
    have he : ∃ k, R v i ∈ (D i).cubes k := ⟨g v i, hQ i (g v i)⟩
    rw [show r i (R v i) = labels i he.choose by simp only [r, dite_eq_left he]]
    congr 1
    exact le_antisymm
      (exponent_le_of_subset (hd i) (D i) he.choose_spec (hQ i (g v i)) Set.Subset.rfl)
      (exponent_le_of_subset (hd i) (D i) (hQ i (g v i)) he.choose_spec Set.Subset.rfl)
  have hRpoint (v : U) : (0 : Point d) ∈ rectangleIco (R v) :=
    fun i j => hQ0 i (g v i) j
  refine ⟨H, r, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro I hI
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hI)
    exact ⟨g v, hg v, fun i => hQ i (g v i)⟩
  · intro I hI J hJ
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hJ
    exact ⟨0, hRpoint u, hRpoint v⟩
  · intro i K hK K' hK' hsub
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hK
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hK'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hJ
    rw [hr, hr]
    exact (labels i).monotone
      (exponent_le_of_subset (hd i) (D i) (hQ i (g u i)) (hQ i (g v i)) hsub)
  · have hrR (v : U) : labelVector r (R v) = v.val := by
      funext i
      exact (hr i v).trans (congrFun (hlabel v) i)
    ext v
    constructor
    · intro hv
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hI
      rw [hrR u]
      exact u.2
    · intro hv
      let u : U := ⟨v, hv⟩
      exact Finset.mem_image.2 ⟨R u, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hrR u⟩

/-- The largest distinct-label count equals the largest image of the scale
family under nondecreasing coordinate labels. -/
public theorem dyadicDistinctCount_eq_scaleLabelCount {m T : ℕ} {d : Fin m → ℕ}
    (hd : ∀ i, 0 < d i) (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ)) :
    pairwiseDistinctCount (dyadicScaleRectangles D Γ) T =
      sSup {N | ∃ labels : Fin m → (ℤ →o Fin (T + 1)), (scaleLabelImage Γ labels).card = N} := by
  have hbdd : BddAbove {N | ∃ labels : Fin m → (ℤ →o Fin (T + 1)), (scaleLabelImage Γ labels).card = N} :=
    ⟨_, by rintro n ⟨labels, rfl⟩; exact Finset.card_le_univ (scaleLabelImage Γ labels)⟩
  apply le_antisymm
  · obtain ⟨H, r, hadm, hcount⟩ := exists_card_eq_pairwiseDistinctCount (dyadicScaleRectangles D Γ) T
    obtain ⟨labels, hlabels⟩ := dyadic_labelImage_subset_scaleLabelImage hd D Γ H r hadm
    change (labelImage r H).card = pairwiseDistinctCount (dyadicScaleRectangles D Γ) T at hcount
    rw [← hcount]
    exact (Finset.card_le_card hlabels).trans (le_csSup hbdd ⟨labels, rfl⟩)
  · apply csSup_le'
    rintro n ⟨labels, rfl⟩
    obtain ⟨H, r, hr, himg⟩ := realize_scaleLabelImage hd D Γ labels
    rw [← himg]
    exact card_labelImage_le_pairwiseDistinctCount hr

/-- With one possible label, the distinct count is one for a nonempty
family of scales. -/
public theorem dyadicDistinctCount_zero {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ i, 0 < d i) (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ)) (hΓ : Γ.Nonempty) :
    pairwiseDistinctCount (dyadicScaleRectangles D Γ) 0 = 1 := by
  rw [dyadicDistinctCount_eq_scaleLabelCount hd D Γ]
  have hbound (labels : Fin m → (ℤ →o Fin (0 + 1))) : (scaleLabelImage Γ labels).card ≤ 1 := by
    calc
      _ ≤ Fintype.card (Fin m → Fin (0 + 1)) := Finset.card_le_univ _
      _ = 1 := by simp
  apply le_antisymm
  · apply csSup_le'
    rintro n ⟨labels, rfl⟩
    exact hbound labels
  · obtain ⟨g, hg⟩ := hΓ
    let labels : Fin m → (ℤ →o Fin (0 + 1)) := fun _ => ⟨fun _ => 0, monotone_const⟩
    have hne : (scaleLabelImage Γ labels).Nonempty :=
      ⟨_, Set.mem_toFinset.2 ⟨g, hg, rfl⟩⟩
    have hbdd : BddAbove {N | ∃ l : Fin m → (ℤ →o Fin (0 + 1)), (scaleLabelImage Γ l).card = N} :=
      ⟨1, by rintro n ⟨l, rfl⟩; exact hbound l⟩
    have hcard : 1 ≤ (scaleLabelImage Γ labels).card := hne.card_pos
    exact hcard.trans (le_csSup hbdd ⟨labels, rfl⟩)

end Zygmund.Statements.IntegerPowers
