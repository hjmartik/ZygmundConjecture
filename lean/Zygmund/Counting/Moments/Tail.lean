module

public import Zygmund.Counting.Moments.Statement
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Continuity

open MeasureTheory Filter
open scoped ENNReal Classical Topology

public section

namespace Zygmund.HalfOpen

noncomputable section

variable {ι X : Type*} [Countable ι] [MeasurableSpace X]
  {μ : Measure X} {I : ι → Set X} {η : ℝ} {A : ℝ → ℝ}

/-- Sparse pieces give a bound for the sum of the measures of all the member sets. -/
theorem sparse_total_mass (hη : 0 < η) (hSparse : SparsePieces μ I η) :
    (∑' i, μ (I i)) ≤ (ENNReal.ofReal η)⁻¹ * μ (familyShadow I) := by
  obtain ⟨S, hS, hDisjoint⟩ := hSparse
  have hSum : ENNReal.ofReal η * (∑' i, μ (I i)) ≤ μ (familyShadow I) := by
    calc
      _ = ∑' i, ENNReal.ofReal η * μ (I i) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' i, μ (S i) := tsum_le_tsum (fun i => (hS i).2.2)
      _ = μ (⋃ i, S i) := (measure_iUnion₀
        (hDisjoint.mono fun _ _ h => h.aedisjoint) (fun i => (hS i).1)).symm
      _ ≤ _ := measure_mono (Set.iUnion_mono fun i => (hS i).2.1)
  calc
    (∑' i, μ (I i)) = (ENNReal.ofReal η)⁻¹ * (ENNReal.ofReal η * (∑' i, μ (I i))) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl hSum

/-- The indicator sum of a countable measurable family is measurable. -/
theorem measurable_familyOverlap (hI : ∀ i, MeasurableSet (I i)) :
    Measurable (familyOverlap I) := by
  exact Measurable.tsum fun i => measurable_const.indicator (hI i)

omit [Countable ι] [MeasurableSpace X] in
/-- Outside the shadow every indicator in the overlap vanishes. -/
theorem familyOverlap_eq_zero_of_notMem_shadow {x : X} (hx : x ∉ familyShadow I) :
    familyOverlap I x = 0 := by
  have hi (i : ι) : x ∉ I i := fun h => hx (Set.mem_iUnion.2 ⟨i, h⟩)
  simp [familyOverlap, Set.indicator_of_notMem (hi _)]

/-- Integrating the overlap over `E` sums the measures `μ(E ∩ I)`. -/
theorem setLIntegral_familyOverlap (hI : ∀ i, MeasurableSet (I i))
    (E : Set X) :
    ∫⁻ x in E, familyOverlap I x ∂μ = ∑' i, μ (E ∩ I i) := by
  unfold familyOverlap
  rw [lintegral_tsum (fun i => (measurable_const.indicator (hI i)).aemeasurable)]
  refine tsum_congr (fun i => ?_)
  change (∫⁻ x in E, (I i).indicator (1 : X → ℝ≥0∞) x ∂μ) = _
  rw [lintegral_indicator_one (hI i), Measure.restrict_apply (hI i), Set.inter_comm]

open Set in
/-- Splitting the indicator integral at density `2⁻ᴷ` bounds the low-density terms by the
sum of the measures of the family. -/
theorem split_local_overlap (hI : ∀ i, MeasurableSet (I i)) (hLocal : LocalOverlapBound μ I A)
    {E : Set X} (hE : MeasurableSet E) (hFinite : μ E < ⊤) {K : ℝ} (hK : 0 ≤ K) :
    (∫⁻ x in E, familyOverlap I x ∂μ) ≤ ENNReal.ofReal (A K) * μ E +
      ENNReal.ofReal ((2 : ℝ) ^ (-K)) * (∑' i, μ (I i)) := by
  let D := densityIndices μ I E K
  rw [setLIntegral_familyOverlap hI E]
  have hSplit : (∑' i : D, μ (E ∩ I i)) + (∑' i : (Dᶜ : Set ι), μ (E ∩ I i)) =
      ∑' i, μ (E ∩ I i) := by
    exact Summable.tsum_add_tsum_compl (s := D) (f := fun i => μ (E ∩ I i))
      CompleteLattice.summable CompleteLattice.summable
  rw [← hSplit]
  refine add_le_add (hLocal E hE.nullMeasurableSet hFinite K hK) ?_
  calc
    (∑' i : (Dᶜ : Set ι), μ (E ∩ I i)) ≤
        ∑' i : (Dᶜ : Set ι), ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (I i) :=
      tsum_le_tsum fun i => (lt_of_not_ge i.2).le
    _ ≤ ∑' i, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (I i) :=
      tsum_comp_le_tsum_of_injective (f := (Subtype.val : (Dᶜ : Set ι) → ι))
        Subtype.val_injective (fun i => ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (I i))
    _ = _ := ENNReal.tsum_mul_left

/-- The level at twice the local overlap bound satisfies the corresponding tail estimate. -/
theorem measure_level_local_overlap (hI : ∀ i, MeasurableSet (I i)) (hη : 0 < η)
    (hSparse : SparsePieces μ I η) (hLocal : LocalOverlapBound μ I A)
    (hFinite : μ (familyShadow I) < ⊤) {K : ℝ} (hK : 0 ≤ K) (hA : 1 ≤ A K) :
    μ {x | ENNReal.ofReal (2 * A K) < familyOverlap I x} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-K)) * ((ENNReal.ofReal η)⁻¹ * μ (familyShadow I)) := by
  let E := {x | ENNReal.ofReal (2 * A K) < familyOverlap I x}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_familyOverlap hI)
  have hSub : E ⊆ familyShadow I := by
    intro x hx
    by_contra hNot
    change ENNReal.ofReal (2 * A K) < familyOverlap I x at hx
    rw [familyOverlap_eq_zero_of_notMem_shadow hNot] at hx
    exact (not_lt_of_ge zero_le) hx
  have hEfin : μ E < ⊤ := (measure_mono hSub).trans_lt hFinite
  have hCheb : ENNReal.ofReal (2 * A K) * μ E ≤ ∫⁻ x in E, familyOverlap I x ∂μ := by
    calc
      _ = ∫⁻ _ in E, ENNReal.ofReal (2 * A K) ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ _ := setLIntegral_mono (measurable_familyOverlap hI) (fun _ hx => le_of_lt hx)
  have hSplit := hCheb.trans (split_local_overlap hI hLocal hE hEfin hK)
  have hDouble : ENNReal.ofReal (2 * A K) = ENNReal.ofReal (A K) + ENNReal.ofReal (A K) := by
    rw [two_mul, ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [hDouble, add_mul] at hSplit
  have hCancel := (ENNReal.add_le_add_iff_left
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEfin.ne)).1 hSplit
  change μ E ≤ _
  calc
    μ E ≤ ENNReal.ofReal (A K) * μ E :=
      le_mul_of_one_le_left zero_le (by simpa using ENNReal.ofReal_le_ofReal hA)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-K)) * (∑' i, μ (I i)) := hCancel
    _ ≤ _ := mul_le_mul' le_rfl (sparse_total_mass hη hSparse)

end

end Zygmund.HalfOpen
