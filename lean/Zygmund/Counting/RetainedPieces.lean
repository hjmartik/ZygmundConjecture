module

public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Counting and integration for the pieces retained after discarding the points
with large labels and the points with too many comparable labels. -/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.HalfOpen

/-- If fewer than `n` later members have comparable labels, the first member
with a given label has at most `n - 1` later members with that same label. -/
theorem card_le_mul_distinct_label_count {ι V : Type*} [LinearOrder ι] [PartialOrder V]
    [DecidableEq V] [DecidableLE V] (H : Finset ι) (label : ι → V) (n : ℕ)
    (hlater : ∀ i ∈ H, ((H.filter fun j => i < j ∧ label i ≤ label j).card) < n) :
    H.card ≤ n * (H.image label).card := by
  classical
  refine Finset.card_le_mul_card_image H n ?_
  intro v _
  let F := H.filter fun i => label i = v
  change F.card ≤ n
  by_cases hF : F.Nonempty
  · let a := F.min' hF
    have ha : a ∈ F := F.min'_mem hF
    have haH := (Finset.mem_filter.mp ha).1
    have hav := (Finset.mem_filter.mp ha).2
    have herase : F.erase a ⊆ H.filter (fun j => a < j ∧ label a ≤ label j) := by
      intro j hj
      have hjF := Finset.mem_of_mem_erase hj
      obtain ⟨hjH, hjv⟩ := Finset.mem_filter.mp hjF
      have halt := lt_of_le_of_ne (F.min'_le j hjF) (Finset.ne_of_mem_erase hj).symm
      exact Finset.mem_filter.mpr ⟨hjH, halt, by rw [hav, hjv]⟩
    have hcard := Finset.card_le_card herase
    have hsucc := Finset.card_erase_add_one ha
    have hlt := hlater a haH
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hF]

/-- Integrate the overlap of quarter-mass pieces measurable in the completion over the common test
set to control the sum of the masses of the test set in the original family. -/
theorem sum_inter_measure_le_of_nullMeasurable_retained {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : Finset ι) (I Y : ι → Set X) (E : Set X)
    (hY : ∀ i ∈ G, NullMeasurableSet (Y i) μ) (hsub : ∀ i ∈ G, Y i ⊆ E)
    (hmass : ∀ i ∈ G, μ (E ∩ I i) ≤ 4 * μ (Y i)) (N : ℝ≥0∞)
    (hcount : ∀ᵐ x ∂μ.restrict E,
      ∑ i ∈ G, (Y i).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ N) :
    ∑ i ∈ G, μ (E ∩ I i) ≤ 4 * N * μ E := by
  have hrest (i) (hi : i ∈ G) := (hY i hi).mono_ac (Measure.absolutelyContinuous_of_le
    (Measure.restrict_le_self (μ := μ) (s := E)))
  calc
    ∑ i ∈ G, μ (E ∩ I i) ≤ ∑ i ∈ G, 4 * μ (Y i) := Finset.sum_le_sum hmass
    _ = 4 * ∫⁻ x in E, ∑ i ∈ G, (Y i).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
      rw [← Finset.mul_sum, lintegral_finsetSum' _ fun i hi =>
        aemeasurable_const.indicator₀ (hrest i hi)]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      change μ (Y i) = ∫⁻ x in E, (Y i).indicator (1 : X → ℝ≥0∞) x ∂μ
      rw [lintegral_indicator_one₀ (hrest i hi), Measure.restrict_apply₀ (hrest i hi),
        Set.inter_eq_left.mpr (hsub i hi)]
    _ ≤ 4 * ∫⁻ _ in E, N ∂μ :=
      mul_le_mul' le_rfl (lintegral_mono_ae hcount)
    _ = 4 * N * μ E := by rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, mul_assoc]

/-- Integrate the overlap of measurable quarter-mass pieces over the common test
set to control the sum of the masses of the test set in the original family. -/
theorem sum_inter_measure_le_of_retained {ι X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : Finset ι) (I Y : ι → Set X) (E : Set X)
    (hY : ∀ i ∈ G, MeasurableSet (Y i)) (hsub : ∀ i ∈ G, Y i ⊆ E)
    (hmass : ∀ i ∈ G, μ (E ∩ I i) ≤ 4 * μ (Y i)) (N : ℝ≥0∞)
    (hcount : ∀ᵐ x ∂μ.restrict E,
      ∑ i ∈ G, (Y i).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ N) :
    ∑ i ∈ G, μ (E ∩ I i) ≤ 4 * N * μ E :=
  sum_inter_measure_le_of_nullMeasurable_retained μ G I Y E
    (fun i hi => (hY i hi).nullMeasurableSet) hsub hmass N hcount

end Zygmund.HalfOpen
