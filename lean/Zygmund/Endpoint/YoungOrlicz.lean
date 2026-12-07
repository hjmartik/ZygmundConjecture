module

public import Zygmund.Endpoint.Specification.Statements
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The logarithmic Orlicz function and the Young inequality of dyadic slicing

Elementary calculus for the Orlicz function `u [log(e + u)]^k`
(`Zygmund.Endpoint.Specification.logOrlicz`):

* nonnegativity and monotonicity on `[0, ∞)`;
* Young's inequality for logarithmic growth from the proof of the weighted dyadic Zygmund endpoint,
  `C₁ a b ≤ C₃ a [log(e + a)]^k + (2 C₂)⁻¹ exp(c b^{1/k})`, with `k = m - 2`;
* the dilation bound `log(e + K u) ≤ (1 + log K) log(e + u)` used in the last step of the
  proof of the maximal estimates for separately monotone maps, and its consequence for the Orlicz function.
-/

open Filter Topology

public section

namespace Zygmund.Endpoint

open Zygmund.Endpoint.Specification

/-- For `u ≥ 0`, `log(e + u) ≥ 1`. -/
theorem one_le_log_exp_one_add {u : ℝ} (hu : 0 ≤ u) : 1 ≤ Real.log (Real.exp 1 + u) := by
  have h := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ Real.exp 1 + u)
  rwa [Real.log_exp] at h

/-- The Orlicz function `u [log(e + u)]^k` is nonnegative on `[0, ∞)`. -/
theorem logOrlicz_nonneg {k : ℕ} {u : ℝ} (hu : 0 ≤ u) : 0 ≤ logOrlicz k u := by
  unfold logOrlicz
  have h1 : 0 ≤ Real.log (Real.exp 1 + u) := zero_le_one.trans (one_le_log_exp_one_add hu)
  exact mul_nonneg hu (pow_nonneg h1 k)

/-- The Orlicz function `u [log(e + u)]^k` is nondecreasing on `[0, ∞)`. -/
theorem logOrlicz_le_logOrlicz {k : ℕ} {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    logOrlicz k u ≤ logOrlicz k v := by
  unfold logOrlicz
  have h1 : 0 ≤ Real.log (Real.exp 1 + u) := zero_le_one.trans (one_le_log_exp_one_add hu)
  have h2 : Real.log (Real.exp 1 + u) ≤ Real.log (Real.exp 1 + v) :=
    Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos 1) hu) (by linarith)
  exact mul_le_mul huv (pow_le_pow_left₀ h1 h2 k) (pow_nonneg h1 k) (hu.trans huv)

/-- A polynomial is eventually dominated by a growing exponential:
for `b > 0` there is `Y` with `A y^k ≤ exp(b y)` for `y ≥ Y`. -/
theorem exists_mul_pow_le_exp_mul (k : ℕ) (A : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ Y : ℝ, ∀ y ≥ Y, A * y ^ k ≤ Real.exp (b * y) := by
  have hε : (0 : ℝ) < (|A| + 1)⁻¹ := by positivity
  obtain ⟨Y, hY⟩ :=
    Filter.eventually_atTop.mp ((isLittleO_pow_exp_pos_mul_atTop k hb).bound hε)
  refine ⟨Y, fun y hy => ?_⟩
  have h := hY y hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
  calc A * y ^ k ≤ |A * y ^ k| := le_abs_self _
    _ = |A| * |y ^ k| := abs_mul _ _
    _ ≤ (|A| + 1) * |y ^ k| := by gcongr; linarith
    _ ≤ (|A| + 1) * ((|A| + 1)⁻¹ * Real.exp (b * y)) := by gcongr
    _ = Real.exp (b * y) := by field_simp

/-- Young's inequality for logarithmic growth (with `k = m - 2`): for fixed `C₁ ≥ 0`, `C₂, c > 0`
there is `C₃` with
`C₁ a b ≤ C₃ a [log(e + a)]^k + (2 C₂)⁻¹ exp(c b^{1/k})` for all `a, b ≥ 0`.

Choose `B = y₀^k` so large that `B^{-1/k} ≤ c/2` and
`2 C₁ C₂ b ≤ exp((c/2) b^{1/k})` for `b > B`. If `b ≤ B [log(e + a)]^k`, the first term
dominates with `C₃ = C₁ B`; otherwise `a ≤ exp((b/B)^{1/k}) ≤ exp((c/2) b^{1/k})` and `b > B`,
and the exponential term dominates. -/
theorem young_orlicz (k : ℕ) (hk : 1 ≤ k) {C₁ C₂ c : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (hc : 0 < c) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      C₁ * a * b ≤ C₃ * logOrlicz k a + (2 * C₂)⁻¹ * Real.exp (c * b ^ ((k : ℝ)⁻¹)) := by
  -- `Y` is the threshold for `2 C₁ C₂ y^k ≤ exp((c/2) y)`, in the variable `y = b^{1/k}`.
  obtain ⟨Y, hY⟩ := exists_mul_pow_le_exp_mul k (2 * C₁ * C₂) (half_pos hc)
  set y₀ : ℝ := max (max Y (2 / c)) 1 with hy₀_def
  have hy₀_one : 1 ≤ y₀ := le_max_right _ _
  have hy₀_pos : 0 < y₀ := lt_of_lt_of_le one_pos hy₀_one
  have hy₀_Y : Y ≤ y₀ := (le_max_left Y (2 / c)).trans (le_max_left _ _)
  have hy₀_c : 2 / c ≤ y₀ := (le_max_right Y (2 / c)).trans (le_max_left _ _)
  -- `B = y₀^k` and `C₃ = C₁ B`.
  refine ⟨C₁ * y₀ ^ k, by positivity, ?_⟩
  intro a b ha hb
  set L : ℝ := Real.log (Real.exp 1 + a) with hL_def
  have hL : 1 ≤ L := one_le_log_exp_one_add ha
  set y : ℝ := b ^ ((k : ℝ)⁻¹) with hy_def
  have hy0 : 0 ≤ y := Real.rpow_nonneg hb _
  have hby : y ^ k = b := Real.rpow_inv_natCast_pow hb (by omega)
  have hexp_nonneg : 0 ≤ (2 * C₂)⁻¹ * Real.exp (c * y) := by positivity
  have hfirst_nonneg : 0 ≤ C₁ * y₀ ^ k * logOrlicz k a :=
    mul_nonneg (by positivity) (logOrlicz_nonneg ha)
  by_cases hcase : b ≤ y₀ ^ k * L ^ k
  · -- `b ≤ B [log(e + a)]^k`: then `C₁ a b ≤ C₁ B a [log(e + a)]^k`.
    have h : C₁ * a * b ≤ C₁ * y₀ ^ k * logOrlicz k a := by
      unfold logOrlicz
      calc C₁ * a * b ≤ C₁ * a * (y₀ ^ k * L ^ k) :=
            mul_le_mul_of_nonneg_left hcase (mul_nonneg hC₁ ha)
        _ = C₁ * y₀ ^ k * (a * L ^ k) := by ring
    linarith
  · -- Otherwise `y₀ log(e + a) < b^{1/k}`, i.e. `(b/B)^{1/k} > log(e + a)`, and `b > B`.
    push Not at hcase
    have hyL : y₀ * L < y := by
      have h : (y₀ * L) ^ k < y ^ k := by rw [mul_pow, hby]; exact hcase
      exact lt_of_pow_lt_pow_left₀ k hy0 h
    have hyY : Y ≤ y := by
      have : y₀ ≤ y₀ * L := le_mul_of_one_le_right hy₀_pos.le hL
      linarith
    -- `log(e + a) < y / y₀ ≤ (c/2) y`, because `B^{-1/k} = 1 / y₀ ≤ c / 2`.
    have hLy : L ≤ c / 2 * y := by
      have h1 : L < y / y₀ := by rw [lt_div_iff₀ hy₀_pos]; linarith
      have h2 : y / y₀ ≤ c / 2 * y := by
        rw [div_le_iff₀ hy₀_pos]
        calc y = c / 2 * y * (2 / c) := by field_simp
          _ ≤ c / 2 * y * y₀ := by gcongr
      linarith
    have ha_le : a ≤ Real.exp (c / 2 * y) := by
      calc a ≤ Real.exp 1 + a := by linarith [Real.exp_pos 1]
        _ = Real.exp L := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (c / 2 * y) := Real.exp_le_exp.mpr hLy
    have hb_le : 2 * C₁ * C₂ * b ≤ Real.exp (c / 2 * y) := by rw [← hby]; exact hY y hyY
    have hC₁b : C₁ * b ≤ (2 * C₂)⁻¹ * Real.exp (c / 2 * y) := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hexp : Real.exp (c * y) = Real.exp (c / 2 * y) * Real.exp (c / 2 * y) := by
      rw [← Real.exp_add]; ring_nf
    have h : C₁ * a * b ≤ (2 * C₂)⁻¹ * Real.exp (c * y) := by
      calc C₁ * a * b = (C₁ * b) * a := by ring
        _ ≤ ((2 * C₂)⁻¹ * Real.exp (c / 2 * y)) * Real.exp (c / 2 * y) :=
            mul_le_mul hC₁b ha_le ha (by positivity)
        _ = (2 * C₂)⁻¹ * Real.exp (c * y) := by rw [hexp]; ring
    linarith

/-- The dilation bound from the proof of the maximal estimates for separately monotone maps:
`log(e + K u) ≤ (1 + log K) log(e + u)` for `K ≥ 1` and `u ≥ 0`.
Indeed `e + K u ≤ K (e + u)` and `log(e + u) ≥ 1`. -/
theorem log_exp_one_add_mul_le {K u : ℝ} (hK : 1 ≤ K) (hu : 0 ≤ u) :
    Real.log (Real.exp 1 + K * u) ≤ (1 + Real.log K) * Real.log (Real.exp 1 + u) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hK0 : 0 < K := by linarith
  have hpos : 0 < Real.exp 1 + u := by linarith
  have hL : 1 ≤ Real.log (Real.exp 1 + u) := one_le_log_exp_one_add hu
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have h1 : Real.exp 1 + K * u ≤ K * (Real.exp 1 + u) := by nlinarith
  calc Real.log (Real.exp 1 + K * u) ≤ Real.log (K * (Real.exp 1 + u)) :=
        Real.log_le_log (add_pos_of_pos_of_nonneg he (mul_nonneg hK0.le hu)) h1
    _ = Real.log K + Real.log (Real.exp 1 + u) := Real.log_mul hK0.ne' hpos.ne'
    _ ≤ Real.log K * Real.log (Real.exp 1 + u) + Real.log (Real.exp 1 + u) := by nlinarith
    _ = (1 + Real.log K) * Real.log (Real.exp 1 + u) := by ring

/-- The Orlicz function under dilation by `K ≥ 1`:
`Ku [log(e + Ku)]^k ≤ K (1 + log K)^k u [log(e + u)]^k`. -/
theorem logOrlicz_mul_le (k : ℕ) {K u : ℝ} (hK : 1 ≤ K) (hu : 0 ≤ u) :
    logOrlicz k (K * u) ≤ K * (1 + Real.log K) ^ k * logOrlicz k u := by
  unfold logOrlicz
  have hKu : 0 ≤ K * u := mul_nonneg (by linarith) hu
  have h0 : 0 ≤ Real.log (Real.exp 1 + K * u) :=
    zero_le_one.trans (one_le_log_exp_one_add hKu)
  calc K * u * Real.log (Real.exp 1 + K * u) ^ k
      ≤ K * u * ((1 + Real.log K) * Real.log (Real.exp 1 + u)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (log_exp_one_add_mul_le hK hu) k) hKu
    _ = K * (1 + Real.log K) ^ k * (u * Real.log (Real.exp 1 + u) ^ k) := by
        rw [mul_pow]; ring

end Zygmund.Endpoint
