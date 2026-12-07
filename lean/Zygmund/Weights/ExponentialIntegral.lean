module

public import Zygmund.Rectangles.Definitions
public import Zygmund.Weights.LayerCake
public import Zygmund.Weights.ExponentialTail
public import Zygmund.Weights.SparseDuality
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential integrability from an exponential tail

If `μ({H > t} ∩ S) ≤ C₀ exp(-c₀ t^{1/k}) μ(S)` for all `t ≥ 0` and `0 < c < c₀`, then
`∫_S exp(c H^{1/k}) dμ ≤ (1 + C₀ c / (c₀ - c)) μ(S)`. This is the last step of the proof of
the sparse exponential overlap bound (the sparse overlap): write `e^{cu} = 1 + ∫_0^u c e^{cs} ds`, apply
Tonelli's theorem, and use `μ{H^{1/k} > s} = μ{H > s^k}`. Combined with the tail bound of
`Zygmund.Weights.ExponentialTail`, moment bounds `∫_S H^q ≤ (A q^k)^q μ(S)` give
`∫_S exp(c₀/2 · H^{1/k}) dμ ≤ (1 + e⁴) μ(S)`.

Here `exp` is the exponential on `[0, ∞]` of `Zygmund.RectangleGeometry`, with
`exp ∞ = ∞`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {X : Type*} [MeasurableSpace X]

noncomputable section

/-! ## The exponential on `[0, ∞]` -/

/-- `exp x = e^x` for real `x ≥ 0`. -/
theorem exp_ofReal {x : ℝ} (hx : 0 ≤ x) : exp (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp x) := by
  simp only [exp, EReal.coe_ennreal_ofReal, max_eq_left hx, EReal.exp_coe]

theorem exp_top : exp ⊤ = ⊤ := by
  simp [exp]

theorem exp_monotone_ennreal : Monotone exp := fun _ _ h =>
  EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.2 h)

/-! ## The identity `e^{cu} = 1 + ∫_0^u c e^{cs} ds` -/

/-- `∫_0^u c e^{cs} ds = e^{cu} - 1`, over the open interval `(0, u)`. -/
theorem integral_Ioo_mul_exp_mul {c u : ℝ} (hu : 0 ≤ u) :
    ∫ s in Set.Ioo 0 u, c * Real.exp (c * s) = Real.exp (c * u) - 1 := by
  have hd : ∀ s ∈ Set.uIcc 0 u, HasDerivAt (fun s => Real.exp (c * s))
      (c * Real.exp (c * s)) s := by
    intro s _
    have h := ((hasDerivAt_id s).const_mul c).exp
    simp only [id_eq, mul_one] at h
    exact h.congr_deriv (mul_comm _ _)
  have hcont : Continuous fun s : ℝ => c * Real.exp (c * s) := by fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 u)]
  simp

/-- **Exponential as a layer integral.** For `c > 0` and `a ∈ [0, ∞]`,
`exp(c a) = 1 + ∫_0^∞ c e^{cs} 1_{s < a} ds`. -/
theorem exp_ofReal_mul_eq {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) :
    exp (ENNReal.ofReal c * a) =
      1 + ∫⁻ s in Set.Ioi (0 : ℝ),
        {s : ℝ | ENNReal.ofReal s < a}.indicator
          (fun s => ENNReal.ofReal (c * Real.exp (c * s))) s := by
  have hmeas : MeasurableSet {s : ℝ | ENNReal.ofReal s < a} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator hmeas, Measure.restrict_restrict hmeas]
  rcases eq_or_ne a ⊤ with ha | ha
  · -- `a = ∞`: both sides are infinite.
    subst ha
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', exp_top]
    have hset : {s : ℝ | ENNReal.ofReal s < ⊤} ∩ Set.Ioi 0 = Set.Ioi 0 := by
      ext s
      simp
    rw [hset]
    refine (top_unique ?_).symm
    calc (⊤ : ℝ≥0∞) = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
      _ ≤ ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (c * Real.exp (c * s)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
          refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hc.le ?_)
          exact Real.one_le_exp (mul_nonneg hc.le (le_of_lt hs))
      _ ≤ _ := le_add_self
  · -- `a = u < ∞`: the layer integral is `e^{cu} - 1`.
    have hu : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    have hset : {s : ℝ | ENNReal.ofReal s < a} ∩ Set.Ioi 0 = Set.Ioo 0 a.toReal := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨h, hs⟩
        exact ⟨hs, (ENNReal.ofReal_lt_iff_lt_toReal hs.le ha).1 h⟩
      · rintro ⟨hs, h⟩
        exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal hs.le ha).2 h, hs⟩
    have hcont : Continuous fun s : ℝ => c * Real.exp (c * s) := by fun_prop
    have hint : Integrable (fun s : ℝ => c * Real.exp (c * s))
        (volume.restrict (Set.Ioo 0 a.toReal)) :=
      (hcont.integrableOn_Icc (a := 0) (b := a.toReal)).mono_set Set.Ioo_subset_Icc_self
    rw [hset, ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun s => (mul_pos hc (Real.exp_pos _)).le),
      integral_Ioo_mul_exp_mul hu, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one
        (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hc.le hu))),
      add_sub_cancel, ← exp_ofReal (mul_nonneg hc.le hu), ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_toReal ha]

/-- `∫_0^∞ C e^{-bs} ds = C / b` for `b > 0`. -/
theorem lintegral_Ioi_ofReal_mul_exp {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (C * Real.exp (-b * s)) =
      ENNReal.ofReal (C / b) := by
  have hint : Integrable (fun s : ℝ => C * Real.exp (-b * s)) (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun s => mul_nonneg hC (Real.exp_pos _).le),
    integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  congr 1
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-! ## Exponential integrability -/

/-- The case of a measurable `H`. -/
theorem setLIntegral_exp_le_of_tail_of_measurable {μ : Measure X} [SFinite μ] {S : Set X}
    {H : X → ℝ≥0∞} (hH : Measurable H) {k c₀ C₀ c : ℝ} (hk : 0 < k)
    (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hcc : c < c₀)
    (htail : ∀ t : ℝ, 0 ≤ t → μ ({x | ENNReal.ofReal t < H x} ∩ S) ≤
      ENNReal.ofReal (C₀ * Real.exp (-(c₀ * t ^ (1 / k)))) * μ S) :
    ∫⁻ x in S, exp (ENNReal.ofReal c * H x ^ (1 / k)) ∂μ ≤
      ENNReal.ofReal (1 + C₀ * c / (c₀ - c)) * μ S := by
  have hk' : 0 < 1 / k := one_div_pos.2 hk
  have hb : 0 < c₀ - c := by linarith
  set φ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (c * Real.exp (c * s)) with hφ
  have hφm : Measurable φ := by
    have : Continuous fun s : ℝ => c * Real.exp (c * s) := by fun_prop
    exact this.measurable.ennreal_ofReal
  have hHk : Measurable fun x => H x ^ (1 / k) := hH.pow_const _
  have hP : MeasurableSet {p : X × ℝ | ENNReal.ofReal p.2 < H p.1 ^ (1 / k)} :=
    measurableSet_lt measurable_snd.ennreal_ofReal (hHk.comp measurable_fst)
  have hsec : ∀ s : ℝ, MeasurableSet {x | ENNReal.ofReal s < H x ^ (1 / k)} := fun s =>
    measurableSet_lt measurable_const hHk
  -- The level sets of `H^{1/k}` are level sets of `H`.
  have hlevel : ∀ s : ℝ, 0 ≤ s →
      {x | ENNReal.ofReal s < H x ^ (1 / k)} = {x | ENNReal.ofReal (s ^ k) < H x} := by
    intro s hs
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [ofReal_lt_rpow_iff hk' hs, one_div_one_div]
  -- The tail bound in the variable `s = t^{1/k}`.
  have hbound : ∀ s ∈ Set.Ioi (0 : ℝ),
      φ s * μ ({x | ENNReal.ofReal s < H x ^ (1 / k)} ∩ S) ≤
        ENNReal.ofReal (C₀ * c * Real.exp (-(c₀ - c) * s)) * μ S := by
    intro s hs
    have hs : 0 < s := hs
    rw [hlevel s hs.le]
    calc φ s * μ ({x | ENNReal.ofReal (s ^ k) < H x} ∩ S)
        ≤ φ s * (ENNReal.ofReal (C₀ * Real.exp (-(c₀ * (s ^ k) ^ (1 / k)))) * μ S) :=
          mul_le_mul' le_rfl (htail _ (Real.rpow_nonneg hs.le k))
      _ = ENNReal.ofReal (C₀ * c * Real.exp (-(c₀ - c) * s)) * μ S := by
          rw [one_div, Real.rpow_rpow_inv hs.le hk.ne', hφ, ← mul_assoc,
            ← ENNReal.ofReal_mul (mul_pos hc (Real.exp_pos _)).le]
          congr 2
          rw [show -(c₀ - c) * s = c * s + -(c₀ * s) by ring, Real.exp_add]
          ring
  calc ∫⁻ x in S, exp (ENNReal.ofReal c * H x ^ (1 / k)) ∂μ
      = ∫⁻ x in S, (1 + ∫⁻ s in Set.Ioi (0 : ℝ),
          {s : ℝ | ENNReal.ofReal s < H x ^ (1 / k)}.indicator φ s) ∂μ :=
        lintegral_congr fun x => exp_ofReal_mul_eq hc _
    _ = μ S + ∫⁻ x in S, (∫⁻ s in Set.Ioi (0 : ℝ),
          {s : ℝ | ENNReal.ofReal s < H x ^ (1 / k)}.indicator φ s) ∂μ := by
        rw [lintegral_add_left measurable_const, setLIntegral_one]
    _ = μ S + ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ x in S,
          {s : ℝ | ENNReal.ofReal s < H x ^ (1 / k)}.indicator φ s ∂μ := by
        congr 1
        exact lintegral_lintegral_swap
          (f := fun x s => {s : ℝ | ENNReal.ofReal s < H x ^ (1 / k)}.indicator φ s)
          ((hφm.comp measurable_snd).indicator hP).aemeasurable
    _ = μ S + ∫⁻ s in Set.Ioi (0 : ℝ),
          φ s * μ ({x | ENNReal.ofReal s < H x ^ (1 / k)} ∩ S) := by
        congr 1
        refine lintegral_congr fun s => ?_
        rw [← Measure.restrict_apply (hsec s), ← lintegral_indicator_const (hsec s)]
        rfl
    _ ≤ μ S + ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (C₀ * c * Real.exp (-(c₀ - c) * s)) * μ S :=
        add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioi hbound)
    _ = μ S + ENNReal.ofReal (C₀ * c / (c₀ - c)) * μ S := by
        rw [lintegral_mul_const _ (by
            have : Continuous fun s : ℝ => C₀ * c * Real.exp (-(c₀ - c) * s) := by fun_prop
            exact this.measurable.ennreal_ofReal),
          lintegral_Ioi_ofReal_mul_exp (mul_nonneg hC₀ hc.le) hb]
    _ = ENNReal.ofReal (1 + C₀ * c / (c₀ - c)) * μ S := by
        rw [ENNReal.ofReal_add zero_le_one (div_nonneg (mul_nonneg hC₀ hc.le) hb.le),
          ENNReal.ofReal_one, add_mul, one_mul]

/-- **Exponential integrability from an exponential tail.** If
`μ({H > t} ∩ S) ≤ C₀ exp(-c₀ t^{1/k}) μ(S)` for all `t ≥ 0` and `0 < c < c₀`, then
`∫_S exp(c H^{1/k}) dμ ≤ (1 + C₀ c / (c₀ - c)) μ(S)`. -/
theorem setLIntegral_exp_le_of_tail {μ : Measure X} [SFinite μ] {S : Set X}
    {H : X → ℝ≥0∞} (hH : AEMeasurable H μ) {k c₀ C₀ c : ℝ}
    (hk : 0 < k) (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hcc : c < c₀)
    (htail : ∀ t : ℝ, 0 ≤ t → μ ({x | ENNReal.ofReal t < H x} ∩ S) ≤
      ENNReal.ofReal (C₀ * Real.exp (-(c₀ * t ^ (1 / k)))) * μ S) :
    ∫⁻ x in S, exp (ENNReal.ofReal c * H x ^ (1 / k)) ∂μ ≤
      ENNReal.ofReal (1 + C₀ * c / (c₀ - c)) * μ S := by
  -- Pass to a measurable representative of `H`.
  have hcongr : ∀ t : ℝ, μ ({x | ENNReal.ofReal t < hH.mk H x} ∩ S) =
      μ ({x | ENNReal.ofReal t < H x} ∩ S) := by
    intro t
    apply measure_congr
    filter_upwards [hH.ae_eq_mk] with x hx
    change (ENNReal.ofReal t < hH.mk H x ∧ x ∈ S) ↔ (ENNReal.ofReal t < H x ∧ x ∈ S)
    rw [hx]
  have hint : ∫⁻ x in S, exp (ENNReal.ofReal c * H x ^ (1 / k)) ∂μ =
      ∫⁻ x in S, exp (ENNReal.ofReal c * hH.mk H x ^ (1 / k)) ∂μ :=
    lintegral_congr_ae (ae_restrict_of_ae (hH.ae_eq_mk.mono fun x hx => by simp only [hx]))
  rw [hint]
  exact setLIntegral_exp_le_of_tail_of_measurable hH.measurable_mk hk hC₀ hc hcc
    fun t ht => (hcongr t).symm ▸ htail t ht

/-- The exponent `c₀ / 2` used in the sparse exponential overlap bound. -/
def expConst (A k : ℝ) : ℝ := tailRate A k / 2

/-- The bound `1 + C₀ = 1 + e⁴` in the sparse exponential overlap bound. -/
def expBound : ℝ := 1 + tailConst

theorem expConst_pos {A : ℝ} (hA : 0 < A) (k : ℝ) : 0 < expConst A k :=
  half_pos (tailRate_pos hA k)

/-- **Exponential integrability from moments.** If `∫_S H^q dμ ≤ (A q^k)^q μ(S)` for
all `q ≥ 1`, then `∫_S exp(c H^{1/k}) dμ ≤ (1 + e⁴) μ(S)` with `c = expConst A k`. -/
theorem setLIntegral_exp_le_of_moments {μ : Measure X} [SFinite μ] {S : Set X}
    (hS : MeasurableSet S) {H : X → ℝ≥0∞} (hH : AEMeasurable H μ) {A k : ℝ} (hA : 0 < A)
    (hk : 0 < k)
    (hmom : ∀ q : ℝ, 1 ≤ q →
      ∫⁻ x in S, H x ^ q ∂μ ≤ ENNReal.ofReal ((A * q ^ k) ^ q) * μ S) :
    ∫⁻ x in S, exp (ENNReal.ofReal (expConst A k) * H x ^ (1 / k)) ∂μ ≤
      ENNReal.ofReal expBound * μ S := by
  have hc₀ := tailRate_pos hA k
  have h := setLIntegral_exp_le_of_tail hH hk tailConst_pos.le (expConst_pos hA k)
    (half_lt_self hc₀) fun t ht => measure_lt_inter_le_exp hS hH hA hk hmom ht
  have hb : tailConst * expConst A k / (tailRate A k - expConst A k) = tailConst := by
    rw [expConst]
    field_simp
    ring
  rwa [hb] at h

/-- Moments in norm form: `‖H‖_{L^q(μ)} ≤ A q^k μ(S)^{1/q}` gives
`∫_S H^q dμ ≤ (A q^k)^q μ(S)`. -/
theorem setLIntegral_rpow_le_of_eLpNorm_le {μ : Measure X} {S : Set X} {H : X → ℝ≥0∞}
    (hH : AEMeasurable H μ) {A k q : ℝ} (hA : 0 ≤ A) (hq : 0 < q)
    (h : eLpNorm H (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (A * q ^ k) * μ S ^ (1 / q)) :
    ∫⁻ x in S, H x ^ q ∂μ ≤ ENNReal.ofReal ((A * q ^ k) ^ q) * μ S := by
  rw [eLpNorm_ofReal_eq_lintegral hH hq] at h
  have h' := ENNReal.rpow_le_rpow h hq.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
    ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA (Real.rpow_nonneg hq.le k)) hq.le] at h'
  exact (setLIntegral_le_lintegral _ _).trans h'

/-- **Exponential integrability from norm moments.** If
`‖H‖_{L^q(μ)} ≤ A q^k μ(S)^{1/q}` for all `q ≥ 1`, then
`∫_S exp(c H^{1/k}) dμ ≤ (1 + e⁴) μ(S)` with `c = expConst A k`. -/
theorem setLIntegral_exp_le_of_eLpNorm_le {μ : Measure X} [SFinite μ] {S : Set X}
    (hS : MeasurableSet S) {H : X → ℝ≥0∞} (hH : AEMeasurable H μ) {A k : ℝ} (hA : 0 < A)
    (hk : 0 < k)
    (hmom : ∀ q : ℝ, 1 ≤ q →
      eLpNorm H (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (A * q ^ k) * μ S ^ (1 / q)) :
    ∫⁻ x in S, exp (ENNReal.ofReal (expConst A k) * H x ^ (1 / k)) ∂μ ≤
      ENNReal.ofReal expBound * μ S :=
  setLIntegral_exp_le_of_moments hS hH hA hk fun q hq =>
    setLIntegral_rpow_le_of_eLpNorm_le hH hA.le (by linarith) (hmom q hq)

end

end Zygmund.Weighted
