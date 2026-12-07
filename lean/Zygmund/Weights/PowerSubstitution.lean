module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Averages of powers

For `a ≥ 1`, Hölder's inequality gives `⟨f⟩_S ≤ ⟨f^a⟩_S^{1/a}` for averages
`⟨f⟩_S = ν(S)⁻¹ ∫_S f dν`. Applied on every rectangle with `a = p / q`, this is the
pointwise inequality `M_{G,μ} f ≤ [M_{G,μ}(f^{p/q})]^{q/p}` in the range `p ≥ q` of
the proof of the change of measure.

Division by `ν S` is division in `[0, ∞]`, so both averages vanish when `ν S = 0` or
`ν S = ∞`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

variable {X : Type*} [MeasurableSpace X]

/-- Hölder's inequality with the exponents `1 / a` and `1 - 1 / a`:
`∫_S f dν ≤ (∫_S f^a dν)^{1/a} ν(S)^{1 - 1/a}` for `a ≥ 1`. -/
theorem setLIntegral_le_rpow_mul_measure {ν : Measure X} {S : Set X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f ν) {a : ℝ} (ha : 1 ≤ a) :
    ∫⁻ x in S, f x ∂ν ≤ (∫⁻ x in S, f x ^ a ∂ν) ^ (1 / a) * ν S ^ (1 - 1 / a) := by
  have ha0 : 0 < a := by linarith
  have hinv0 : 0 ≤ 1 / a := (one_div_pos.2 ha0).le
  have hinv1 : 1 / a ≤ 1 := (div_le_one ha0).2 ha
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := ν.restrict S) (f := fun x => f x ^ a)
    (g := fun _ => 1) (hf.pow_const a).restrict aemeasurable_const (p := 1 / a)
    (q := 1 - 1 / a) hinv0 (by linarith) (by ring)
  simp only [ENNReal.one_rpow, mul_one, lintegral_one, Measure.restrict_apply_univ] at h
  calc ∫⁻ x in S, f x ∂ν = ∫⁻ x in S, (f x ^ a) ^ (1 / a) ∂ν := by
        refine lintegral_congr fun x => ?_
        rw [one_div, ENNReal.rpow_rpow_inv ha0.ne']
    _ ≤ _ := h

/-- **Average of a power.** For `a ≥ 1`, `⟨f⟩_S ≤ ⟨f^a⟩_S^{1/a}`. -/
theorem setAverage_le_setAverage_rpow {ν : Measure X} {S : Set X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f ν) {a : ℝ} (ha : 1 ≤ a) :
    (∫⁻ x in S, f x ∂ν) / ν S ≤ ((∫⁻ x in S, f x ^ a ∂ν) / ν S) ^ (1 / a) := by
  have ha0 : 0 < a := by linarith
  have hinv0 : 0 ≤ 1 / a := (one_div_pos.2 ha0).le
  rcases eq_or_ne (ν S) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (ν S) ⊤ with ht | ht
  · simp [ht]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hinv0]
  have hpow : (ν S)⁻¹ * ν S ^ (1 - 1 / a) = (ν S)⁻¹ ^ (1 / a) := by
    rw [← ENNReal.rpow_neg_one (ν S), ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ h0 ht]
    congr 1
    ring
  calc (ν S)⁻¹ * ∫⁻ x in S, f x ∂ν
      ≤ (ν S)⁻¹ * ((∫⁻ x in S, f x ^ a ∂ν) ^ (1 / a) * ν S ^ (1 - 1 / a)) :=
        by gcongr; exact setLIntegral_le_rpow_mul_measure hf ha
    _ = (ν S)⁻¹ ^ (1 / a) * (∫⁻ x in S, f x ^ a ∂ν) ^ (1 / a) := by
        rw [← hpow]
        ring

end Zygmund.Weighted
