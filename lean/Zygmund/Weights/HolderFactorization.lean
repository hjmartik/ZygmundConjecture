module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Hölder's inequality for products of powers

Two forms of Hölder's inequality used in the proof of
the change of measure:

* on a set `S`, `∫_S g₀^{1-θ} g₁^θ ≤ (∫_S g₀)^{1-θ} (∫_S g₁)^θ`, and the same inequality
  for averages over `S`; on each rectangle this gives
  `M_G g ≤ (M_G g₀)^{1-θ} (M_G g₁)^θ` when `g = g₀^{1-θ} g₁^θ`;
* the norm inequality `‖u^{1-θ} v^θ‖_p ≤ ‖u‖_{p₀}^{1-θ} ‖v‖_q^θ` when
  `1/p = (1-θ)/p₀ + θ/q`.

Functions take values in `[0, ∞]`; division by `ν S` is division in `[0, ∞]`, so an
average over a set of measure `0` or `∞` vanishes.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

variable {X : Type*} [MeasurableSpace X]

/-- Hölder's inequality on a set:
`∫_S g₀^{1-θ} g₁^θ dν ≤ (∫_S g₀ dν)^{1-θ} (∫_S g₁ dν)^θ` for `0 ≤ θ ≤ 1`. -/
theorem setLIntegral_rpow_mul_rpow_le {ν : Measure X} {S : Set X} {g₀ g₁ : X → ℝ≥0∞}
    (h₀ : AEMeasurable g₀ ν) (h₁ : AEMeasurable g₁ ν) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∫⁻ x in S, g₀ x ^ (1 - θ) * g₁ x ^ θ ∂ν ≤
      (∫⁻ x in S, g₀ x ∂ν) ^ (1 - θ) * (∫⁻ x in S, g₁ x ∂ν) ^ θ :=
  ENNReal.lintegral_mul_norm_pow_le h₀.restrict h₁.restrict (by linarith) hθ0 (by ring)

/-- Hölder's inequality for averages over a set:
`⟨g₀^{1-θ} g₁^θ⟩_S ≤ ⟨g₀⟩_S^{1-θ} ⟨g₁⟩_S^θ` for `0 ≤ θ ≤ 1`, where
`⟨g⟩_S = ν(S)⁻¹ ∫_S g dν`. -/
theorem setAverage_rpow_mul_rpow_le {ν : Measure X} {S : Set X} {g₀ g₁ : X → ℝ≥0∞}
    (h₀ : AEMeasurable g₀ ν) (h₁ : AEMeasurable g₁ ν) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∫⁻ x in S, g₀ x ^ (1 - θ) * g₁ x ^ θ ∂ν) / ν S ≤
      ((∫⁻ x in S, g₀ x ∂ν) / ν S) ^ (1 - θ) * ((∫⁻ x in S, g₁ x ∂ν) / ν S) ^ θ := by
  rcases eq_or_ne (ν S) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  rcases eq_or_ne (ν S) ⊤ with ht | ht
  · simp [ht]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ENNReal.mul_rpow_of_nonneg _ _ hθ0]
  have hsplit : (ν S)⁻¹ = (ν S)⁻¹ ^ (1 - θ) * (ν S)⁻¹ ^ θ := by
    rw [← ENNReal.rpow_add _ _ (ENNReal.inv_ne_zero.2 ht) (ENNReal.inv_ne_top.2 h0)]
    simp
  calc (∫⁻ x in S, g₀ x ^ (1 - θ) * g₁ x ^ θ ∂ν) * (ν S)⁻¹
      ≤ ((∫⁻ x in S, g₀ x ∂ν) ^ (1 - θ) * (∫⁻ x in S, g₁ x ∂ν) ^ θ) * (ν S)⁻¹ :=
        by gcongr; exact setLIntegral_rpow_mul_rpow_le h₀ h₁ hθ0 hθ1
    _ = _ := by
        conv_lhs => rw [hsplit]
        ring

/-- **Hölder's inequality for a product of powers.** If `0 < θ < 1`, `p₀, q > 0` and
`1/p = (1-θ)/p₀ + θ/q`, then
`(∫ (u^{1-θ} v^θ)^p dν)^{1/p} ≤ (∫ u^{p₀} dν)^{(1-θ)/p₀} (∫ v^q dν)^{θ/q}`. -/
theorem lintegral_rpow_mul_rpow_le {ν : Measure X} {u v : X → ℝ≥0∞}
    (hu : AEMeasurable u ν) (hv : AEMeasurable v ν) {θ p p₀ q : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hp₀ : 0 < p₀) (hq : 0 < q)
    (hexp : 1 / p = (1 - θ) / p₀ + θ / q) :
    (∫⁻ x, (u x ^ (1 - θ) * v x ^ θ) ^ p ∂ν) ^ (1 / p) ≤
      (∫⁻ x, u x ^ p₀ ∂ν) ^ ((1 - θ) / p₀) * (∫⁻ x, v x ^ q ∂ν) ^ (θ / q) := by
  have h1θ : 0 < 1 - θ := by linarith
  -- Hölder with the exponents `p₀ / (1 - θ)` and `q / θ`, whose reciprocals add to `1 / p`.
  have htriple : (p₀ / (1 - θ)).HolderTriple (q / θ) p :=
    Real.HolderTriple.mk (by rw [inv_div, inv_div, ← one_div p, hexp])
      (div_pos hp₀ h1θ) (div_pos hq hθ0)
  have key := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr htriple ν (hu.pow_const (1 - θ))
    (hv.pow_const θ)
  have e1 : ∀ x, (u x ^ (1 - θ)) ^ (p₀ / (1 - θ)) = u x ^ p₀ := fun x => by
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  have e2 : ∀ x, (v x ^ θ) ^ (q / θ) = v x ^ q := fun x => by
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  simp only [Pi.mul_apply, e1, e2, one_div_div] at key
  exact key

end Zygmund.Weighted
