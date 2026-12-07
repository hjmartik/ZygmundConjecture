module

public import Zygmund.FixedFamily.Forward
public import Zygmund.Weights.Definitions

/-! # The strong estimate for `p ≥ 2`

Hölder's inequality on each rectangle bounds the `L^p` norm of the maximal operator by
the `2/p` power of its `L²` norm. Applying this to an `L²` bound proportional to `A^(1/2)`
gives the factor `A^(1/p)` in the strong estimate.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange

open Zygmund.RectangleGeometry
open Zygmund.Endpoint.Specification
open Zygmund.Weighted
open Zygmund.DyadicFamilies.FixedFamily

/-- The strong `L^p(μ)` estimate (the strong bound with power growth in p′) over the full range `1 < p < ∞`:
`‖M_{E,μ} f‖_{L^p(μ)} ≤ C (p')^β ‖f‖_{L^p(μ)}` for every `p > 1`. -/
@[expose] public def FullStrongEstimate {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (β C : ℝ) : Prop :=
  ∀ p : ℝ, 1 < p → StrongBound μ S E p (C * (p / (p - 1)) ^ β)

/-- Increasing the constant preserves a strong `L^p(μ)` bound. -/
public theorem strongBound_const_mono {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    {p B B' : ℝ} (hB : B ≤ B') (h : StrongBound μ S E p B) :
    StrongBound μ S E p B' := by
  intro f hf
  exact (h f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl)

/-- Operator-norm Hölder transfer (the strong estimate with power growth in p′): for `p ≥ 2` and `A ≥ 0`, an `L²(μ)`
bound `A` for `M_{E,μ}` yields the `L^p(μ)` bound `A^{2/p}`. -/
public theorem strongBound_rpow_of_two_le {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    {p A : ℝ} (hp : 2 ≤ p) (hA : 0 ≤ A) (h2 : StrongBound μ S E 2 A) :
    StrongBound μ S E p (A ^ (2 / p)) := by
  rcases hp.eq_or_lt with rfl | hp2
  · rw [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
    exact h2
  · exact FixedFamily.strongBound_rpow hp2 hA h2

/-- Extending a `1 < p ≤ 2` estimate of the form `C A^{1/p} (p')^β` (as in
the passage from the endpoint to strong L^p) to all `1 < p < ∞`, retaining the exact power `A^{1/p}` via
`(A^{1/2})^{2/p} = A^{1/p}`. -/
public theorem strongBound_all_p_of_rpow_const {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    {β C A : ℝ} (hβ : 0 ≤ β) (hC : 1 ≤ C) (hA : 0 ≤ A)
    (h : ∀ p : ℝ, 1 < p → p ≤ 2 →
      StrongBound μ S E p (C * A ^ (1 / p) * (p / (p - 1)) ^ β)) :
    ∀ p : ℝ, 1 < p →
      StrongBound μ S E p (C * 2 ^ β * A ^ (1 / p) * (p / (p - 1)) ^ β) := by
  intro p hp
  have h2β : (1 : ℝ) ≤ 2 ^ β := Real.one_le_rpow (by norm_num) hβ
  have hpp : 1 ≤ (p / (p - 1)) ^ β :=
    Real.one_le_rpow ((one_le_div (by linarith)).2 (by linarith)) hβ
  have hC0 : 0 ≤ C := by linarith
  have hAp0 : 0 ≤ A ^ (1 / p) := Real.rpow_nonneg hA _
  rcases le_or_gt p 2 with hp2 | hp2
  · refine strongBound_const_mono ?_ (h p hp hp2)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC0 h2β) hAp0)
      (le_trans zero_le_one hpp)
  · have h2 := h 2 (by norm_num) le_rfl
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num] at h2
    have hbase : 0 ≤ C * A ^ (1 / (2 : ℝ)) * 2 ^ β := by positivity
    have hpow := strongBound_rpow_of_two_le hp2.le hbase h2
    refine strongBound_const_mono ?_ hpow
    have hC2 : 1 ≤ C * 2 ^ β := by nlinarith
    have h2p1 : 2 / p ≤ 1 := by rw [div_le_one (by linarith)]; exact hp2.le
    calc (C * A ^ (1 / (2 : ℝ)) * 2 ^ β) ^ (2 / p)
        = (C * 2 ^ β * A ^ (1 / (2 : ℝ))) ^ (2 / p) := by congr 1; ring
      _ = (C * 2 ^ β) ^ (2 / p) * (A ^ (1 / (2 : ℝ))) ^ (2 / p) :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hA _)
      _ = (C * 2 ^ β) ^ (2 / p) * A ^ (1 / p) := by
          rw [← Real.rpow_mul hA]
          congr 2
          rw [div_eq_mul_inv (2 : ℝ) p, ← mul_assoc,
            one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul, one_div]
      _ ≤ (C * 2 ^ β) ^ (1 : ℝ) * A ^ (1 / p) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hC2 h2p1) hAp0
      _ = C * 2 ^ β * A ^ (1 / p) := by rw [Real.rpow_one]
      _ ≤ C * 2 ^ β * A ^ (1 / p) * (p / (p - 1)) ^ β :=
          le_mul_of_one_le_right (mul_nonneg (by positivity) hAp0) hpp

/-- `StrongBound` with `S = rectangle` is `Weighted.MaximalBound`. -/
public theorem strongBound_rectangle_iff_maximalBound {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {E : Set (Rectangle d)} {p B : ℝ} :
    StrongBound μ rectangle E p B ↔ MaximalBound μ E p B := by
  exact Iff.rfl

/-- Exact power transfer (the strong estimate with power growth in p′) for `MaximalBound`: for `p ≥ 2` and
`L ≥ 0`, `MaximalBound μ E 2 L` yields `MaximalBound μ E p (L^{2/p})`. -/
public theorem maximalBound_rpow_of_two_le {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {E : Set (Rectangle d)} {p L : ℝ}
    (hp : 2 ≤ p) (hL : 0 ≤ L) (h2 : MaximalBound μ E 2 L) :
    MaximalBound μ E p (L ^ (2 / p)) := by
  exact strongBound_rectangle_iff_maximalBound.1
    (strongBound_rpow_of_two_le hp hL (strongBound_rectangle_iff_maximalBound.2 h2))

/-- Extending a `1 < p ≤ 2` maximal estimate for rectangles of the form `C A^{1/p} (p')^β` to
all `1 < p < ∞`, retaining the exact power `A^{1/p}`. -/
public theorem maximalBound_all_p_of_rpow_const {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {E : Set (Rectangle d)}
    {β C A : ℝ} (hβ : 0 ≤ β) (hC : 1 ≤ C) (hA : 0 ≤ A)
    (h : ∀ p : ℝ, 1 < p → p ≤ 2 →
      MaximalBound μ E p (C * A ^ (1 / p) * (p / (p - 1)) ^ β)) :
    ∀ p : ℝ, 1 < p →
      MaximalBound μ E p (C * 2 ^ β * A ^ (1 / p) * (p / (p - 1)) ^ β) := by
  intro p hp
  exact strongBound_rectangle_iff_maximalBound.1
    (strongBound_all_p_of_rpow_const hβ hC hA
      (fun q hq hq2 => strongBound_rectangle_iff_maximalBound.2 (h q hq hq2)) p hp)

end Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange
