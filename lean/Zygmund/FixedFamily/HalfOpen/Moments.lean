module

public import Zygmund.FixedFamily.Forward
public import Zygmund.FixedFamily.Selection
public import Zygmund.FixedFamily.HalfOpen.Halo

/-!
# Moments and exponential integrability with explicit constants

An exponential tail bound gives exponential integrability of the overlap.

* `lintegral_exp_le_of_split_tail`: if `ν{G > s} ≤ e^{-2cs} ν(X)` for `s > a`, then
  `∫ exp(c G) dν ≤ (e^{ca} + e^{-ca}) ν(X)`. Write `e^{cG} = 1 + ∫_0^G c e^{cs} ds`,
  apply Tonelli's theorem, and use the trivial bound `ν(X)` for `s ≤ a`.
* `measure_lt_le_exp_neg_of_eLpNorm_le`: Chebyshev's inequality at `q = t ≥ 2`,
  `ν{H > eB t^β} ≤ e^{-t} ν(X)`.
* `lintegral_exp_le_of_eLpNorm_le_sharp`, `momentsToExponentialSharp`: part (1), the tail
  bound integrated with the split at `t = 2`.
* `eLpNorm_le_of_lintegral_exp_le_sharp`, `exponentialToMomentsSharp`: part (2), from
  `u^{βq} ≤ (βq/e)^{βq} e^u` with `u = c H^{1/β}`.

The core arguments are stated for `H` with values in `[0, ∞]`, where `exp` is the exponential
of `Zygmund.RectangleGeometry`; the real-valued statements follow by `H ↦ ofReal ∘ H`.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.DyadicFamilies.FixedFamily

open Zygmund.RectangleGeometry

noncomputable section

/-! ## Integration of a split exponential tail -/

section TailIntegration

variable {X : Type*} [MeasurableSpace X]

/-- `∫_0^a c e^{cs} ds = e^{ca} - 1`, over `(0, a]`. -/
theorem lintegral_Ioc_ofReal_mul_exp {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    ∫⁻ s in Ioc (0 : ℝ) a, ENNReal.ofReal (c * Real.exp (c * s)) =
      ENNReal.ofReal (Real.exp (c * a) - 1) := by
  have hcont : Continuous fun s : ℝ => c * Real.exp (c * s) := by fun_prop
  have hint : Integrable (fun s : ℝ => c * Real.exp (c * s)) (volume.restrict (Ioc 0 a)) :=
    (hcont.integrableOn_Icc (a := 0) (b := a)).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun s => (mul_pos hc (Real.exp_pos _)).le),
    integral_Ioc_eq_integral_Ioo, integral_Ioo_mul_exp_mul' ha]

/-- `∫_a^∞ c e^{-cs} ds = e^{-ca}`. -/
theorem lintegral_Ioi_ofReal_mul_exp_neg {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∫⁻ s in Ioi a, ENNReal.ofReal (c * Real.exp (-c * s)) =
      ENNReal.ofReal (Real.exp (-(c * a))) := by
  have hint : Integrable (fun s : ℝ => c * Real.exp (-c * s)) (volume.restrict (Ioi a)) :=
    (integrableOn_exp_mul_Ioi (by linarith) a).const_mul c
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun s => (mul_pos hc (Real.exp_pos _)).le),
    integral_const_mul, integral_exp_mul_Ioi (by linarith) a,
    show -(c * a) = -c * a by ring]
  congr 1
  field_simp

/-- **Integration of a split exponential tail.** Let `c > 0` and `a ≥ 0`. If
`ν{G > s} ≤ e^{-2cs} ν(X)` for every `s > a`, then
`∫ exp(c G) dν ≤ (e^{ca} + e^{-ca}) ν(X)`. Below `a` the trivial bound `ν{G > s} ≤ ν(X)`
contributes `∫_0^a c e^{cs} ds = e^{ca} - 1`; above `a` the tail contributes
`∫_a^∞ c e^{cs} e^{-2cs} ds = e^{-ca}`. -/
theorem lintegral_exp_le_of_split_tail {ν : Measure X} [SFinite ν] {G : X → ℝ≥0∞}
    (hG : Measurable G) {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a)
    (htail : ∀ s : ℝ, a < s →
      ν {x | ENNReal.ofReal s < G x} ≤ ENNReal.ofReal (Real.exp (-(2 * c * s))) * ν univ) :
    ∫⁻ x, exp (ENNReal.ofReal c * G x) ∂ν ≤
      ENNReal.ofReal (Real.exp (c * a) + Real.exp (-(c * a))) * ν univ := by
  set φ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (c * Real.exp (c * s)) with hφ
  have hφm : Measurable φ := by
    have : Continuous fun s : ℝ => c * Real.exp (c * s) := by fun_prop
    exact this.measurable.ennreal_ofReal
  have hP : MeasurableSet {p : X × ℝ | ENNReal.ofReal p.2 < G p.1} :=
    measurableSet_lt measurable_snd.ennreal_ofReal (hG.comp measurable_fst)
  have hsec : ∀ s : ℝ, MeasurableSet {x | ENNReal.ofReal s < G x} := fun s =>
    measurableSet_lt measurable_const hG
  -- Below `a`: the trivial bound.
  have hlow : ∫⁻ s in Ioc (0 : ℝ) a, φ s * ν {x | ENNReal.ofReal s < G x} ≤
      ENNReal.ofReal (Real.exp (c * a) - 1) * ν univ := by
    calc ∫⁻ s in Ioc (0 : ℝ) a, φ s * ν {x | ENNReal.ofReal s < G x}
        ≤ ∫⁻ s in Ioc (0 : ℝ) a, φ s * ν univ :=
          lintegral_mono fun s => mul_le_mul' le_rfl (measure_mono (subset_univ _))
      _ = (∫⁻ s in Ioc (0 : ℝ) a, φ s) * ν univ := lintegral_mul_const _ hφm
      _ = _ := by rw [hφ, lintegral_Ioc_ofReal_mul_exp hc ha]
  -- Above `a`: `c e^{cs} e^{-2cs} = c e^{-cs}`.
  have hψm : Measurable fun s : ℝ => ENNReal.ofReal (c * Real.exp (-c * s)) := by
    have : Continuous fun s : ℝ => c * Real.exp (-c * s) := by fun_prop
    exact this.measurable.ennreal_ofReal
  have hhigh : ∫⁻ s in Ioi a, φ s * ν {x | ENNReal.ofReal s < G x} ≤
      ENNReal.ofReal (Real.exp (-(c * a))) * ν univ := by
    calc ∫⁻ s in Ioi a, φ s * ν {x | ENNReal.ofReal s < G x}
        ≤ ∫⁻ s in Ioi a, ENNReal.ofReal (c * Real.exp (-c * s)) * ν univ := by
          refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
          calc φ s * ν {x | ENNReal.ofReal s < G x}
              ≤ φ s * (ENNReal.ofReal (Real.exp (-(2 * c * s))) * ν univ) :=
                mul_le_mul' le_rfl (htail s hs)
            _ = ENNReal.ofReal (c * Real.exp (-c * s)) * ν univ := by
                rw [hφ, ← mul_assoc, ← ENNReal.ofReal_mul (mul_pos hc (Real.exp_pos _)).le,
                  mul_assoc, ← Real.exp_add]
                congr 4
                ring
      _ = (∫⁻ s in Ioi a, ENNReal.ofReal (c * Real.exp (-c * s))) * ν univ :=
          lintegral_mul_const _ hψm
      _ = _ := by rw [lintegral_Ioi_ofReal_mul_exp_neg hc a]
  have hea : 0 ≤ Real.exp (c * a) - 1 := sub_nonneg.2 (Real.one_le_exp (mul_nonneg hc.le ha))
  calc ∫⁻ x, exp (ENNReal.ofReal c * G x) ∂ν
      = ∫⁻ x, (1 + ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | ENNReal.ofReal s < G x}.indicator φ s) ∂ν :=
        lintegral_congr fun x => exp_ofReal_mul_eq_one_add hc _
    _ = ν univ + ∫⁻ x, (∫⁻ s in Ioi (0 : ℝ),
          {s : ℝ | ENNReal.ofReal s < G x}.indicator φ s) ∂ν := by
        rw [lintegral_add_left measurable_const, lintegral_one]
    _ = ν univ + ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x,
          {s : ℝ | ENNReal.ofReal s < G x}.indicator φ s ∂ν := by
        congr 1
        exact lintegral_lintegral_swap
          (f := fun x s => {s : ℝ | ENNReal.ofReal s < G x}.indicator φ s)
          ((hφm.comp measurable_snd).indicator hP).aemeasurable
    _ = ν univ + ∫⁻ s in Ioi (0 : ℝ), φ s * ν {x | ENNReal.ofReal s < G x} := by
        congr 1
        refine lintegral_congr fun s => ?_
        rw [← lintegral_indicator_const (hsec s)]
        rfl
    _ = ν univ + ((∫⁻ s in Ioc (0 : ℝ) a, φ s * ν {x | ENNReal.ofReal s < G x}) +
          ∫⁻ s in Ioi a, φ s * ν {x | ENNReal.ofReal s < G x}) := by
        rw [← Ioc_union_Ioi_eq_Ioi ha, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    _ ≤ ν univ + (ENNReal.ofReal (Real.exp (c * a) - 1) * ν univ +
          ENNReal.ofReal (Real.exp (-(c * a))) * ν univ) :=
        add_le_add le_rfl (add_le_add hlow hhigh)
    _ = (ENNReal.ofReal 1 + ENNReal.ofReal (Real.exp (c * a) - 1 + Real.exp (-(c * a)))) *
          ν univ := by
        rw [ENNReal.ofReal_add hea (Real.exp_pos _).le, add_mul, add_mul, ENNReal.ofReal_one,
          one_mul]
    _ = _ := by
        rw [← ENNReal.ofReal_add zero_le_one (add_nonneg hea (Real.exp_pos _).le)]
        congr 2
        ring

end TailIntegration

/-! ## Moments give exponential integrability (the moments and exponential integrability (1)) -/

section MomentsToExponential

variable {X : Type*} [MeasurableSpace X]

/-- **Chebyshev's inequality at `q = t`** (first step of the moments and exponential integrability). If
`‖H‖_{L^t(ν)} ≤ B t^β ν(X)^{1/t}` with `t ≥ 2`, then
`ν{H > eB t^β} ≤ (eB t^β)^{-t} ‖H‖_{L^t(ν)}^t ≤ e^{-t} ν(X)`. -/
theorem measure_lt_le_exp_neg_of_eLpNorm_le {ν : Measure X} {H : X → ℝ≥0∞}
    (hH : AEMeasurable H ν) {β B t : ℝ} (hB : 0 < B) (ht : 2 ≤ t)
    (hmom : eLpNorm H (ENNReal.ofReal t) ν ≤ ENNReal.ofReal (B * t ^ β) * ν univ ^ (1 / t)) :
    ν {x | ENNReal.ofReal (Real.exp 1 * B * t ^ β) < H x} ≤
      ENNReal.ofReal (Real.exp (-t)) * ν univ := by
  have ht0 : 0 < t := by linarith
  have hBt : 0 < B * t ^ β := mul_pos hB (Real.rpow_pos_of_pos ht0 β)
  set L : ℝ := Real.exp 1 * B * t ^ β with hLdef
  have hL : 0 < L := by rw [hLdef, mul_assoc]; exact mul_pos (Real.exp_pos 1) hBt
  -- `(B t^β)^t = (eB t^β)^t e^{-t}`, since `(e^1)^t = e^t`.
  have hmoment : (B * t ^ β) ^ t = L ^ t * Real.exp (-t) := by
    rw [hLdef, mul_assoc, Real.mul_rpow (Real.exp_pos 1).le hBt.le, Real.exp_one_rpow,
      mul_comm (Real.exp t), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hint := lintegral_rpow_le_of_eLpNorm_le hH hB.le ht0 hmom
  have hLt0 : ENNReal.ofReal L ^ t ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hL) ENNReal.ofReal_ne_top).ne'
  have hLtt : ENNReal.ofReal L ^ t ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ht0.le ENNReal.ofReal_ne_top
  have hcheb : ENNReal.ofReal L ^ t * ν {x | ENNReal.ofReal L < H x} ≤
      ENNReal.ofReal L ^ t * (ENNReal.ofReal (Real.exp (-t)) * ν univ) :=
    calc ENNReal.ofReal L ^ t * ν {x | ENNReal.ofReal L < H x}
        ≤ ENNReal.ofReal L ^ t * ν {x | ENNReal.ofReal L ^ t ≤ H x ^ t} :=
          mul_le_mul' le_rfl (measure_mono fun x hx =>
            ENNReal.rpow_le_rpow (le_of_lt hx) ht0.le)
      _ ≤ ∫⁻ x, H x ^ t ∂ν := mul_meas_ge_le_lintegral₀ (hH.pow_const t) _
      _ ≤ ENNReal.ofReal ((B * t ^ β) ^ t) * ν univ := hint
      _ = ENNReal.ofReal L ^ t * (ENNReal.ofReal (Real.exp (-t)) * ν univ) := by
          rw [hmoment, ENNReal.ofReal_mul (Real.rpow_nonneg hL.le t),
            ← ENNReal.ofReal_rpow_of_nonneg hL.le ht0.le, mul_assoc]
  exact (ENNReal.mul_le_mul_iff_right hLt0 hLtt).1 hcheb

/-- **Moments give exponential integrability** on `[0, ∞]` (the moments and exponential integrability (1)).
Let `ν` be finite, `β > 0`, `B > 0`, and `‖H‖_{L^q(ν)} ≤ B q^β ν(X)^{1/q}` for `q ≥ 2`. With
`c = ½ (eB)^{-1/β}`, put `t = 2cs`, so that `s^β = eB t^β`. For `s > 1/c`, i.e. `t > 2`,
Chebyshev's inequality gives `ν{H^{1/β} > s} = ν{H > eB t^β} ≤ e^{-2cs} ν(X)`, and the
layer formula split at `s = 1/c` (that is, `t = 2`) gives
`∫ exp(c H^{1/β}) dν ≤ (e + e^{-1}) ν(X) ≤ (e + 1) ν(X)`. -/
theorem lintegral_exp_le_of_eLpNorm_le_sharp {ν : Measure X} [IsFiniteMeasure ν]
    {H : X → ℝ≥0∞} (hH : Measurable H) {β B : ℝ} (hβ : 0 < β) (hB : 0 < B)
    (hmom : ∀ q : ℝ, 2 ≤ q →
      eLpNorm H (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (B * q ^ β) * ν univ ^ (1 / q)) :
    ∫⁻ x, exp (ENNReal.ofReal (1 / 2 * (Real.exp 1 * B) ^ (-1 / β)) * H x ^ (1 / β)) ∂ν ≤
      ENNReal.ofReal (Real.exp 1 + 1) * ν univ := by
  have heB : 0 < Real.exp 1 * B := mul_pos (Real.exp_pos 1) hB
  set c : ℝ := 1 / 2 * (Real.exp 1 * B) ^ (-1 / β) with hcdef
  have hc : 0 < c := by positivity
  have h2c : 2 * c = (Real.exp 1 * B) ^ (-1 / β) := by rw [hcdef]; ring
  have hG : Measurable fun x => H x ^ (1 / β) := hH.pow_const _
  have h := lintegral_exp_le_of_split_tail hG hc (a := 1 / c) (by positivity) (fun s hs => by
    have hs0 : 0 < s := lt_trans (by positivity) hs
    -- `t = 2cs > 2`.
    have ht : 2 ≤ 2 * c * s := by
      have h1 := mul_lt_mul_of_pos_left hs hc
      rw [mul_one_div_cancel hc.ne'] at h1
      nlinarith
    -- `eB t^β = s^β`.
    have hkey : Real.exp 1 * B * (2 * c * s) ^ β = s ^ β := by
      rw [h2c, Real.mul_rpow (by positivity) hs0.le, ← Real.rpow_mul heB.le,
        show -1 / β * β = -1 by field_simp, Real.rpow_neg_one, ← mul_assoc,
        mul_inv_cancel₀ heB.ne', one_mul]
    have hlevel : {x | ENNReal.ofReal s < H x ^ (1 / β)} =
        {x | ENNReal.ofReal (Real.exp 1 * B * (2 * c * s) ^ β) < H x} := by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, ofReal_lt_rpow_one_div_iff hβ hs0.le, hkey]
    show ν {x | ENNReal.ofReal s < H x ^ (1 / β)} ≤ _
    rw [hlevel]
    exact measure_lt_le_exp_neg_of_eLpNorm_le hH.aemeasurable hB ht (hmom _ ht))
  refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  rw [mul_one_div_cancel hc.ne']
  have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  linarith

end MomentsToExponential

/-! ## Exponential integrability gives moments (the moments and exponential integrability (2)) -/

section ExponentialToMoments

variable {X : Type*} [MeasurableSpace X]

/-- **Exponential integrability gives moments** on `[0, ∞]` (the moments and exponential integrability (2)).
If `∫ exp(c H^{1/β}) dν ≤ C ν(X)`, then integrating `H^q ≤ (βq/(ec))^{βq} exp(c H^{1/β})`
(`rpow_le_ofReal_mul_exp`, from `u^{βq} ≤ (βq/e)^{βq} e^u` with `u = c H^{1/β}`) gives
`∫ H^q dν ≤ C (βq/(ec))^{βq} ν(X)`, and `C^{1/q} ≤ max(1, C)` for `q ≥ 1`. -/
theorem eLpNorm_le_of_lintegral_exp_le_sharp {ν : Measure X} {H : X → ℝ≥0∞}
    (hH : AEMeasurable H ν) {β c C : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hexp : ∫⁻ x, exp (ENNReal.ofReal c * H x ^ (1 / β)) ∂ν ≤ ENNReal.ofReal C * ν univ)
    {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm H (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (max 1 C * (β / (Real.exp 1 * c)) ^ β * q ^ β) * ν univ ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  set K : ℝ := (β / (Real.exp 1 * c)) ^ β * q ^ β with hKdef
  have hK : 0 ≤ K := by positivity
  -- Integrate the pointwise inequality.
  have hint : ∫⁻ x, H x ^ q ∂ν ≤ ENNReal.ofReal K ^ q * (ENNReal.ofReal C * ν univ) :=
    calc ∫⁻ x, H x ^ q ∂ν
        ≤ ∫⁻ x, ENNReal.ofReal K ^ q * exp (ENNReal.ofReal c * H x ^ (1 / β)) ∂ν :=
          lintegral_mono fun x => rpow_le_ofReal_mul_exp hβ hc hq0 (H x)
      _ = ENNReal.ofReal K ^ q * ∫⁻ x, exp (ENNReal.ofReal c * H x ^ (1 / β)) ∂ν :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
      _ ≤ _ := mul_le_mul' le_rfl hexp
  have hnorm : eLpNorm H (ENNReal.ofReal q) ν = (∫⁻ x, H x ^ q ∂ν) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
      hH.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
    simp only [eNorm_eq_self]
  -- `C^{1/q} ≤ max(1, C)` for `q ≥ 1`.
  have hC : ENNReal.ofReal C ^ (1 / q) ≤ ENNReal.ofReal (max 1 C) := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 C) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    calc ENNReal.ofReal C ^ (1 / q) ≤ ENNReal.ofReal (max 1 C) ^ (1 / q) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (by positivity)
      _ ≤ ENNReal.ofReal (max 1 C) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le h1 (by rw [div_le_one hq0]; exact hq)
      _ = _ := ENNReal.rpow_one _
  rw [hnorm]
  calc (∫⁻ x, H x ^ q ∂ν) ^ (1 / q)
      ≤ (ENNReal.ofReal K ^ q * (ENNReal.ofReal C * ν univ)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal K * ENNReal.ofReal C ^ (1 / q) * ν univ ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one, mul_assoc]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (max 1 C) * ν univ ^ (1 / q) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hK, hKdef]
        congr 2
        ring

end ExponentialToMoments

/-! ## The real-valued statements -/

section RealValued

variable {X : Type*} [MeasurableSpace X]

/-- For `H ≥ 0`, the `L^q` norm of `H` equals that of `ofReal ∘ H`. -/
theorem eLpNorm_ofReal_comp_eq {ν : Measure X} {H : X → ℝ} (hH : Measurable H)
    (hH0 : ∀ x, 0 ≤ H x) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun x => ENNReal.ofReal (H x)) (ENNReal.ofReal q) ν =
      eLpNorm H (ENNReal.ofReal q) ν := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
      hH.ennreal_ofReal.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
      hH.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [eNorm_eq_self, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hH0 x)]

/-- For `H ≥ 0` and `c ≥ 0`, `exp(c H^{1/β})` computed in `ℝ` and in `[0, ∞]` agree. -/
theorem ofReal_exp_mul_rpow_eq {c h β : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) (hβ : 0 < β) :
    ENNReal.ofReal (Real.exp (c * h ^ (1 / β))) =
      exp (ENNReal.ofReal c * ENNReal.ofReal h ^ (1 / β)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hh (by positivity), ← ENNReal.ofReal_mul hc,
    exp_ofReal' (mul_nonneg hc (Real.rpow_nonneg hh _))]

end RealValued

universe u

/-- **Moments give exponential integrability** (the moments and exponential integrability (1)), with
`c = ½ (eB)^{-1/β}` and the factor `e + 1`. -/
theorem momentsToExponentialSharp : MomentsToExponentialSharp.{u} := by
  intro β B hβ hB X _ ν _ H hH hH0 hmom
  have heB : 0 < Real.exp 1 * B := mul_pos (Real.exp_pos 1) hB
  have hc : 0 ≤ 1 / 2 * (Real.exp 1 * B) ^ (-1 / β) := by positivity
  have h := lintegral_exp_le_of_eLpNorm_le_sharp (ν := ν) hH.ennreal_ofReal hβ hB
    fun q hq => by
      rw [eLpNorm_ofReal_comp_eq hH hH0 (by linarith)]
      exact hmom q hq
  refine le_of_eq_of_le (lintegral_congr fun x => ?_) h
  exact ofReal_exp_mul_rpow_eq hc (hH0 x) hβ

/-- **Exponential integrability gives moments** (the moments and exponential integrability (2)), with the
constant `max(1, C) (β/(ec))^β` for every `q ≥ 1`. -/
theorem exponentialToMomentsSharp : ExponentialToMomentsSharp.{u} := by
  intro β c C hβ hc _ X _ ν _ H hH hH0 hexp q hq
  have hexp' : ∫⁻ x, exp (ENNReal.ofReal c * ENNReal.ofReal (H x) ^ (1 / β)) ∂ν ≤
      ENNReal.ofReal C * ν univ := by
    refine le_of_eq_of_le (lintegral_congr fun x => ?_) hexp
    exact (ofReal_exp_mul_rpow_eq hc.le (hH0 x) hβ).symm
  rw [← eLpNorm_ofReal_comp_eq hH hH0 (by linarith)]
  exact eLpNorm_le_of_lintegral_exp_le_sharp hH.ennreal_ofReal.aemeasurable hβ hc hexp' hq

end

end Zygmund.DyadicFamilies.FixedFamily
