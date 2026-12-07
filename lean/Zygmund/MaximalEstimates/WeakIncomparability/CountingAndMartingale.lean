module

public import Zygmund.Counting.MixedSignsAndOverlap
import Zygmund.MaximalEstimates.Dyadic.Overlap
import Zygmund.Continuous.GridTransport
import Zygmund.Slicing.Endpoint
import Zygmund.Weights.Specification.AverageAndSparsityIdentities
import Zygmund.FixedFamily.Exhaustion.StrongRange

/-! The two proofs of the Lebesgue strong estimate in Rey’s conjecture use the
same half-open maximal operator and the same class of dyadic families. -/

open MeasureTheory
open scoped ENNReal

namespace Zygmund.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.FixedFamily

private def strongEstimate {m : ℕ} (d : Fin (m + 1) → ℕ) (C : ℝ) : Prop :=
  ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)),
    𝓔 ⊆ halfOpenGridRectangles D → WeaklyIncomparable 𝓔 →
  ∀ p : ℝ, 1 < p → StrongBound volume rectangleIco 𝓔 p (C * (p / (p - 1)) ^ m)

/-- The Lebesgue strong estimate of Rey’s conjecture, with a constant uniform
over positive block dimensions of the given total. -/
@[expose] public def WeaklyIncomparableLebesgueStrong (m totalDim : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : Fin (m + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)),
      𝓔 ⊆ halfOpenGridRectangles D → WeaklyIncomparable 𝓔 →
    ∀ p : ℝ, 1 < p → StrongBound volume rectangleIco 𝓔 p (C * (p / (p - 1)) ^ m)

/-- The count proof specializes the weighted distinct-label estimate. -/
private theorem strongEstimate_counting {m : ℕ} (d : Fin (m + 1) → ℕ)
    (hm : 2 ≤ m + 1) (hd : ∀ i, 0 < d i) : ∃ C : ℝ, strongEstimate d C := by
  obtain ⟨C, _, h⟩ := weaklyIncomparableStrongByCounts d hm hd (s := 2) (A := 1) one_lt_two
  have hchar : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    simpa only [ENNReal.ofReal_one] using (rectangularCharacteristic_one_le (d := d) 2)
  refine ⟨C, ?_⟩
  unfold strongEstimate
  simpa only [weightedMeasure_one] using h (fun _ => 1) isWeight_one hchar

/-- The counting proof of the Lebesgue strong estimate of Rey’s conjecture. -/
public theorem weaklyIncomparableLebesgueStrong_counting {m : ℕ} (hm : 2 ≤ m + 1)
    (totalDim : ℕ) : WeaklyIncomparableLebesgueStrong m totalDim := by
  have hmono : ∀ d C C', C ≤ C' → strongEstimate (m := m) d C → strongEstimate d C' := by
    intro d C C' hCC' h D 𝓔 h𝓔 hweak p hp
    apply _root_.Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono _ (h D 𝓔 h𝓔 hweak p hp)
    exact mul_le_mul_of_nonneg_right hCC' (pow_nonneg (by positivity) _)
  obtain ⟨C, hC⟩ := _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims totalDim strongEstimate hmono
    (fun d hd => strongEstimate_counting d hm hd)
  exact ⟨max C 1, lt_max_of_lt_right zero_lt_one,
    fun d hd hsum => hmono d C (max C 1) (le_max_left _ _) (hC d hd hsum)⟩

/-- The martingale proof transfers the existing estimate by the null-boundary
identity. Finite input norm is the domain of the original maximal theorem. -/
public theorem weaklyIncomparableLebesgueStrong_martingale {m : ℕ} (hm : 2 ≤ m + 1)
    (totalDim : ℕ) : WeaklyIncomparableLebesgueStrong m totalDim := by
  obtain ⟨C, hC, h⟩ := _root_.Zygmund.DyadicFamilies.Maximal.maximalEstimate (m + 1) totalDim hm
  refine ⟨C, hC, fun d hd hsum D 𝓔 h𝓔 hweak p hp f _ => ?_⟩
  let D' := fun i => (D i).toCubeGrid
  have h𝓔' : 𝓔 ⊆ gridRectangles D' := h𝓔
  have h𝓔c := (Weighted.gridRectangles_countable D').mono h𝓔'
  have hmax := _root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq_measureMaximal
    (Measure.AbsolutelyContinuous.rfl : (volume : Measure (Point d)) ≪ volume) h𝓔c f
  rw [eLpNorm_congr_ae hmax]
  by_cases hfin : eLpNorm f (ENNReal.ofReal p) volume = ⊤
  · have hcoef : 0 < C * (p / (p - 1)) ^ m :=
      mul_pos hC (pow_pos (div_pos (by linarith) (by linarith)) _)
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoef).ne']
    exact le_top
  · have hmem : MemLp f (ENNReal.ofReal p) volume := memLp_iff.mpr (lt_top_iff_ne_top.mpr hfin)
    simpa only [measureMaximal_volume, Nat.add_sub_cancel] using h d hd hsum D' 𝓔 h𝓔' hweak p hp f hmem

end Zygmund.HalfOpen
