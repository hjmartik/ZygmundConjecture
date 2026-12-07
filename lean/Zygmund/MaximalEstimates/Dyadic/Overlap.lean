module

public import Zygmund.MaximalEstimates.Dyadic.WeightedTransfer
public import Zygmund.MaximalEstimates.Dyadic.Unweighted

/-!
# Maximal estimates and sparse overlap: the weighted maximal estimate and sparse overlap

* `weightedMaximal_of_maximalEstimate`: change of measure for the Lebesgue maximal estimate, applied
  with `k = m - 1` to a weakly incomparable family.
* `sparseOverlap_of_weightedMaximal`: the sparse overlap from the uniform weighted bounds from the Lebesgue maximal estimate by duality,
  through `Zygmund.Weighted.SparseMoments.overlap_bounds_of_maximalBound`, which treats the countable
  family directly. For every `q > 1`, testing `h_G` against `g ∈ L^{q'}(μ)` on the sparse
  pieces gives `∫ h_G g dμ ≤ η⁻¹ ∫_{sh G} M_{G,μ} g dμ`, and the weighted maximal estimate at
  the exponent `p = q'` gives `‖h_G‖_{L^q(μ)} ≲ η⁻¹ q^{m-1} μ(sh G)^{1/q}`. The case `q = 1`
  follows by summing the measures of the sparse pieces. The exponential bound follows from
  the Chebyshev tail with optimized `q` and the layer-cake formula. This route uses the
  weighted maximal bound also for `p > 2` (`p = q'` with `1 < q < 2`) and obtains the
  moments for every `q ≥ 1` by duality or summation.
* `sparseOverlap_of_maximalEstimate`: the composition.
* `weightedMaximal`, `sparseOverlap`: the two results, using the unweighted maximal
  estimate `maximalEstimate` of `Zygmund.MaximalEstimates.Dyadic.Unweighted`.

In the conditional forms the unweighted maximal estimate is a hypothesis. The statement
the maximal estimate for weakly incomparable families asks for `f ∈ L^p`; the change of measure asks for the same bound for every
measurable `f`, and the bound is trivial when `‖f‖_p = ∞` since its coefficient is positive
(`lebesgueWeaklyIncomparableMaximalBound_of_maximalEstimate`).
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Maximal

open Zygmund.RectangleGeometry Zygmund.Weighted

noncomputable section

/-- The Lebesgue maximal estimate for weakly incomparable families, restricted to `1 < p ≤ 2` and extended
to all measurable inputs, is the hypothesis `LebesgueWeaklyIncomparableMaximalBound d` of the change of
measure with `k = m - 1`. -/
theorem lebesgueWeaklyIncomparableMaximalBound_of_maximalEstimate (h : MaximalEstimate) {m : ℕ}
    (d : Fin m → ℕ) : LebesgueWeaklyIncomparableMaximalBound d := by
  intro hm hd
  obtain ⟨C, hC, hbound⟩ := h m (∑ i, d i) hm
  refine ⟨C, ?_⟩
  intro D G hG hweak p hp _hp2
  rw [maximalBound_volume_iff]
  intro f _hf
  have hpdiv : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  by_cases hnorm : eLpNorm f (ENNReal.ofReal p) volume = ⊤
  · -- An input of infinite norm: the right side is `∞`.
    have hcoef : 0 < C * (p / (p - 1)) ^ ((m : ℝ) - 1) :=
      mul_pos hC (Real.rpow_pos_of_pos hpdiv _)
    rw [hnorm, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoef).ne']
    exact le_top
  · have hmem : MemLp f (ENNReal.ofReal p) volume := lt_top_iff_ne_top.mpr hnorm
    have hexp : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      norm_num
    have hpow : (p / (p - 1)) ^ ((m : ℝ) - 1) = (p / (p - 1)) ^ (m - 1) := by
      rw [hexp, Real.rpow_natCast]
    simpa only [hpow] using hbound d hd rfl D G hG hweak p hp f hmem

/-- **Weighted maximal estimate**, conditional on the unweighted
maximal estimate the maximal estimate for weakly incomparable families: the change of measure
with `C₀ = C_{m,d}` and `k = m - 1`. -/
theorem weightedMaximal_of_maximalEstimate (h : MaximalEstimate) : WeightedMaximal :=
  fun m d hm => weightedWeaklyIncomparableMaximal_of_transfer d (weightedTransfer m hm d)
    (lebesgueWeaklyIncomparableMaximalBound_of_maximalEstimate h d) hm

/-- The weighted strong estimate gives sparse overlap by duality on the countable family. -/
theorem sparseOverlap_of_weightedMaximal (h : WeightedMaximal) : SparseOverlap :=
  fun m d => weightedSparseOverlap_of_maximal d (h m d)

/-- Change of measure followed by sparse duality gives the overlap bounds from the Lebesgue maximal estimate. -/
theorem sparseOverlap_of_maximalEstimate (h : MaximalEstimate) : SparseOverlap :=
  sparseOverlap_of_weightedMaximal (weightedMaximal_of_maximalEstimate h)

/-- **Weighted maximal estimate**: the maximal estimate for weakly incomparable families and
the change of measure. -/
theorem weightedMaximal : WeightedMaximal :=
  weightedMaximal_of_maximalEstimate maximalEstimate

/-- The sparse overlap bounds follow from the Lebesgue maximal estimate,
change of measure and duality on the countable family. For `1 < q < 2`,
the dual argument uses the maximal estimate at `p = q′ > 2`.
-/
theorem sparseOverlap : SparseOverlap :=
  sparseOverlap_of_maximalEstimate maximalEstimate

end

end Zygmund.DyadicFamilies.Maximal
