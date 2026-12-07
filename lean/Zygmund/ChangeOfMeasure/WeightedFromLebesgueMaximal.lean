module

public import Zygmund.Rey.Maximal
public import Zygmund.Weights.Specification.AverageAndSparsityIdentities
public import Zygmund.Weights.RectangularWeights

/-!
# Lebesgue maximal estimates for the change of measure

The Lebesgue theorem gives the bound on `L^p` inputs. For measurable inputs
of infinite norm, positivity of the coefficient gives the same inequality
in the extended nonnegative reals.

-/

open MeasureTheory
open scoped BigOperators ENNReal

public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

/-- The Lebesgue maximal estimate for weakly incomparable families on measurable inputs.
-/
theorem lebesgueWeaklyIncomparableMaximalBound_of_measurableLp {m : ℕ} (d : Fin m → ℕ) :
    LebesgueWeaklyIncomparableMaximalBound d := by
  intro hm hd
  obtain ⟨C, hC, hbound⟩ :=
    _root_.Zygmund.Dyadic.Specification.weakly_incomparable_maximal_estimate m (∑ i, d i) hm
  refine ⟨C, ?_⟩
  intro D G hG hweak p hp _hp2
  rw [maximalBound_volume_iff]
  intro f _hf
  have hpdiv : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  by_cases hnorm : eLpNorm f (ENNReal.ofReal p) volume = ⊤
  · have hcoef : 0 < C * (p / (p - 1)) ^ ((m : ℝ) - 1) :=
      mul_pos hC (Real.rpow_pos_of_pos hpdiv _)
    rw [hnorm, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoef).ne']
    exact le_top
  · have hmem : MemLp f (ENNReal.ofReal p) volume := lt_top_iff_ne_top.mpr hnorm
    have hexp : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      norm_num
    have hpow : (p / (p - 1)) ^ ((m : ℝ) - 1) =
        (p / (p - 1)) ^ (m - 1) := by
      rw [hexp, Real.rpow_natCast]
    simpa only [hpow] using hbound d hd rfl D G hG hweak p hp f hmem

/-- The weighted weakly incomparable maximal estimate, using the core theorem. -/
theorem weightedWeaklyIncomparableMaximal {m : ℕ} (d : Fin m → ℕ) :
    WeightedWeaklyIncomparableMaximal d :=
  weightedWeaklyIncomparableMaximal_of_unweighted d (lebesgueWeaklyIncomparableMaximalBound_of_measurableLp d)

/-- The sparse-overlap moment and exponential estimates, using the core theorem. -/
theorem weightedSparseOverlap {m : ℕ} (d : Fin m → ℕ) : WeightedSparseOverlap d :=
  weightedSparseOverlap_of_unweighted d (lebesgueWeaklyIncomparableMaximalBound_of_measurableLp d)

/-- Uniform weighted overlap constants in the dimensions used for endpoint slices. -/
theorem exists_weightedOverlapBound {m : ℕ} (d : Fin m → ℕ) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C c : ℝ, 0 < c ∧ WeightedOverlapBound d s A C c :=
  exists_weightedOverlapBound_of_unweighted d (lebesgueWeaklyIncomparableMaximalBound_of_measurableLp d) hm hd s hs A

end Zygmund.Weighted
