module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Order.Preorder.Finite

/-!
# The dyadic signed endpoint and its consequences

## Nested families

When `m = 2`, intersecting rectangles satisfying a signed exclusion are nested. For a finite family in which any two intersecting members
are nested, the maximal members are pairwise disjoint and have the same union.
Summing over them gives the weak `(1, 1)` estimate with constant one for every
measure: if `c μ(I) ≤ ∫_I g dμ` for each member `I`, then the same inequality
holds for the union.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Signed

/-- In a finite family of measurable sets in which any two intersecting members
are nested, an inequality `c μ(I) ≤ ∫_I g dμ` for every member passes to the
union of the family. The maximal members are disjoint and cover the union. -/
theorem mul_measure_biUnion_le_of_nested {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : Finset (Set α)) (hmeas : ∀ I ∈ F, MeasurableSet I)
    (hnest : ∀ I ∈ F, ∀ J ∈ F, (I ∩ J).Nonempty → I ⊆ J ∨ J ⊆ I)
    (g : α → ℝ≥0∞) (c : ℝ≥0∞) (hlarge : ∀ I ∈ F, c * μ I ≤ ∫⁻ x in I, g x ∂μ) :
    c * μ (⋃ I ∈ F, I) ≤ ∫⁻ x in ⋃ I ∈ F, I, g x ∂μ := by
  classical
  -- The maximal members of the family under inclusion.
  set M := F.filter (fun I => Maximal (· ∈ (F : Set (Set α))) I) with hM
  have hMF : M ⊆ F := Finset.filter_subset _ _
  have hunion : (⋃ I ∈ F, I) = ⋃ I ∈ M, I := by
    apply subset_antisymm
    · intro x hx
      simp only [Set.mem_iUnion] at hx ⊢
      obtain ⟨I, hI, hxI⟩ := hx
      obtain ⟨J, hIJ, hJ⟩ :=
        F.finite_toSet.exists_le_maximal (show I ∈ (F : Set (Set α)) from hI)
      exact ⟨J, Finset.mem_filter.mpr ⟨hJ.prop, hJ⟩, hIJ hxI⟩
    · intro x hx
      simp only [Set.mem_iUnion] at hx ⊢
      obtain ⟨I, hI, hxI⟩ := hx
      exact ⟨I, hMF hI, hxI⟩
  -- Distinct maximal members are disjoint, since intersecting members are nested.
  have hdisj : Set.PairwiseDisjoint (M : Set (Set α)) (fun I => I) := by
    intro I hI J hJ hIJ
    rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
    change Disjoint I J
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    rcases hnest I hI.1 J hJ.1 (Set.nonempty_iff_ne_empty.mpr hne) with h | h
    · exact hIJ (le_antisymm h (hI.2.2 hJ.2.1 h))
    · exact hIJ (le_antisymm (hJ.2.2 hI.2.1 h) h)
  have hMmeas : ∀ I ∈ M, MeasurableSet I := fun I hI => hmeas I (hMF hI)
  rw [hunion, measure_biUnion_finset (f := fun I => I) hdisj hMmeas,
    lintegral_biUnion_finset (t := fun I => I) hdisj hMmeas, Finset.mul_sum]
  exact Finset.sum_le_sum fun I hI => hlarge I (hMF hI)

end Zygmund.DyadicFamilies.Signed
