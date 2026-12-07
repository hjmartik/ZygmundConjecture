module

public import Zygmund.FixedFamily.Statements
public import Zygmund.FixedFamily.Coefficients
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The forward fixed-family implications

For a fixed family the endpoint estimate implies the strong estimate, which in turn gives
sparse overlap. We pass from finite subfamilies to the whole family and use Hölder's
inequality above two. The statements are in
`Zygmund.FixedFamily.Statements`.

The first part collects the scalar and single-measure computations, which concern one
nonnegative function on one measure space:

* `rpow_le_rpow_div_exp_mul_exp`: `u^a ≤ (a/e)^a e^u` for `u ≥ 0`, `a > 0`.
* `eLpNorm_le_of_lintegral_exp_le`: exponential integrability
  `∫ exp(c H^{1/β}) dν ≤ C ν(X)` gives `‖H‖_{L^q(ν)} ≤ B q^β ν(X)^{1/q}` for `q ≥ 2`.
* `lintegral_exp_le_of_eLpNorm_le`: the converse, by Chebyshev's inequality and
  integration of the resulting tail.
* `lintegral_Ioc_rpow_mul_log_rpow_le`: `∫_0^1 u^{p-2} [log(e+1/u)]^α du ≲_α (p-1)^{-(α+1)}`.

The resulting estimates are as follows:

* `countableFiniteExhaustion`, `openFiniteExhaustion`, `dyadicOrOpenFamilyData`: countable
  families, families of open sets and the half-open dyadic and open rectangle families satisfy
  `FiniteExhaustion`.
* `fixedPower`: the strong estimate with power growth in p′.
* `fixedEndpointStrong`: the passage from the endpoint to strong L^p.
* `fixedStrongOverlap`, `sparseMomentsExponential`, `sparseExponentialMoments`:
  the passage from strong L^p to sparse overlap.

Here `exp : [0, ∞] → [0, ∞]` is the exponential of `Zygmund.RectangleGeometry`, with
`exp ∞ = ∞`, and `eLpNorm H (ENNReal.ofReal q) ν` is the `L^q(ν)` norm
`(∫ H^q dν)^{1/q}` of a function with values in `[0, ∞]`.
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.FixedFamily

open Zygmund.RectangleGeometry

universe u

noncomputable section

/-! ## The exponential on `[0, ∞]` -/

/-- On finite values, `exp` is the real exponential. -/
theorem exp_ofReal' {r : ℝ} (hr : 0 ≤ r) :
    exp (ENNReal.ofReal r) = ENNReal.ofReal (Real.exp r) := by
  simp only [exp, EReal.coe_ennreal_ofReal, max_eq_left hr, EReal.exp_coe]

theorem exp_top' : exp ⊤ = ⊤ := by
  simp [exp]

/-! ## Exponential integrability gives moments -/

/-- The scalar inequality `u^a ≤ (a/e)^a e^u` for `u ≥ 0` and `a > 0`, used for the converse
in the passage from strong L^p to sparse overlap. The function `u^a e^{-u}` is largest at `u = a`; equivalently
`log (u/a) ≤ u/a - 1`. -/
theorem rpow_le_rpow_div_exp_mul_exp {u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a) :
    u ^ a ≤ (a / Real.exp 1) ^ a * Real.exp u := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [Real.zero_rpow ha.ne']
    positivity
  have key : Real.log (u / a) ≤ u / a - 1 := Real.log_le_sub_one_of_pos (div_pos hu ha)
  rw [Real.log_div hu.ne' ha.ne'] at key
  have h2 : a * Real.log u ≤ a * (Real.log a - 1) + u := by
    have h := mul_le_mul_of_nonneg_left key ha.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at h
    linarith
  calc u ^ a = Real.exp (a * Real.log u) := by rw [Real.rpow_def_of_pos hu, mul_comm]
    _ ≤ Real.exp (a * (Real.log a - 1) + u) := Real.exp_le_exp.2 h2
    _ = (a / Real.exp 1) ^ a * Real.exp u := by
        rw [Real.rpow_def_of_pos (div_pos ha (Real.exp_pos 1)),
          Real.log_div ha.ne' (Real.exp_pos 1).ne', Real.log_exp, ← Real.exp_add]
        congr 1
        ring

/-- The pointwise form of the converse: for `h ≥ 0`, `q > 0`,
`h^q ≤ ((β/(e c))^β q^β)^q exp(c h^{1/β})`. This is `rpow_le_rpow_div_exp_mul_exp` with
`u = c h^{1/β}` and `a = β q`. -/
theorem rpow_le_mul_exp_mul_rpow {β c q h : ℝ} (hβ : 0 < β) (hc : 0 < c) (hq : 0 < q)
    (hh : 0 ≤ h) :
    h ^ q ≤ ((β / (Real.exp 1 * c)) ^ β * q ^ β) ^ q * Real.exp (c * h ^ (1 / β)) := by
  have ha : 0 < β * q := mul_pos hβ hq
  have hu : 0 ≤ c * h ^ (1 / β) := mul_nonneg hc.le (Real.rpow_nonneg hh _)
  have key := rpow_le_rpow_div_exp_mul_exp hu ha
  -- `(c h^{1/β})^{βq} = c^{βq} h^q`.
  have hlhs : (c * h ^ (1 / β)) ^ (β * q) = c ^ (β * q) * h ^ q := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hh _), ← Real.rpow_mul hh]
    congr 2
    field_simp
  -- `((β/(e c))^β q^β)^q = (βq/e)^{βq} / c^{βq}`.
  have hK : ((β / (Real.exp 1 * c)) ^ β * q ^ β) ^ q =
      (β * q / Real.exp 1) ^ (β * q) / c ^ (β * q) := by
    have hb : 0 ≤ β / (Real.exp 1 * c) := by positivity
    rw [← Real.mul_rpow hb hq.le, ← Real.rpow_mul (by positivity),
      ← Real.div_rpow (by positivity) hc.le]
    congr 1
    field_simp
  rw [hK, div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hc _)]
  rw [hlhs] at key
  linarith

/-- The pointwise converse on `[0, ∞]`. -/
theorem rpow_le_ofReal_mul_exp {β c q : ℝ} (hβ : 0 < β) (hc : 0 < c) (hq : 0 < q)
    (h : ℝ≥0∞) :
    h ^ q ≤ ENNReal.ofReal ((β / (Real.exp 1 * c)) ^ β * q ^ β) ^ q *
      exp (ENNReal.ofReal c * h ^ (1 / β)) := by
  have hK : 0 < (β / (Real.exp 1 * c)) ^ β * q ^ β := by positivity
  rcases eq_or_ne h ⊤ with rfl | hfin
  · rw [ENNReal.top_rpow_of_pos (one_div_pos.2 hβ), ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne',
      exp_top', ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hK) ENNReal.ofReal_ne_top).ne']
    exact le_top
  · obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ h = ENNReal.ofReal r :=
      ⟨h.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hfin).symm⟩
    have hr' : 0 ≤ r ^ (1 / β) := Real.rpow_nonneg hr _
    rw [ENNReal.ofReal_rpow_of_nonneg hr hq.le, ENNReal.ofReal_rpow_of_nonneg hr (by positivity),
      ← ENNReal.ofReal_mul hc.le, exp_ofReal' (mul_nonneg hc.le hr'),
      ENNReal.ofReal_rpow_of_nonneg hK.le hq.le, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (rpow_le_mul_exp_mul_rpow hβ hc hq hr)

/-- **Exponential integrability gives moment growth** (converse part of
the passage from strong L^p to sparse overlap). If `∫ exp(c H^{1/β}) dν ≤ C ν(X)`, then for every `q ≥ 2`,
`‖H‖_{L^q(ν)} ≤ (β/(e c))^β max(C, 1) q^β ν(X)^{1/q}`. -/
theorem eLpNorm_le_of_lintegral_exp_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {H : X → ℝ≥0∞} (hH : AEMeasurable H ν) {β c C : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hexp : ∫⁻ x, exp (ENNReal.ofReal c * H x ^ (1 / β)) ∂ν ≤ ENNReal.ofReal C * ν univ)
    {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm H (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal ((β / (Real.exp 1 * c)) ^ β * max C 1 * q ^ β) * ν univ ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  set K : ℝ := (β / (Real.exp 1 * c)) ^ β * q ^ β with hKdef
  have hK : 0 ≤ K := by positivity
  -- Integrate the pointwise converse.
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
  -- `C^{1/q} ≤ max(C, 1)` for `q ≥ 1`.
  have hC : ENNReal.ofReal C ^ (1 / q) ≤ ENNReal.ofReal (max C 1) := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max C 1) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    calc ENNReal.ofReal C ^ (1 / q) ≤ ENNReal.ofReal (max C 1) ^ (1 / q) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (by positivity)
      _ ≤ ENNReal.ofReal (max C 1) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le h1 (by rw [div_le_one hq0]; linarith)
      _ = _ := ENNReal.rpow_one _
  rw [hnorm]
  calc (∫⁻ x, H x ^ q ∂ν) ^ (1 / q)
      ≤ (ENNReal.ofReal K ^ q * (ENNReal.ofReal C * ν univ)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal K * ENNReal.ofReal C ^ (1 / q) * ν univ ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one, mul_assoc]
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (max C 1) * ν univ ^ (1 / q) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hK, hKdef]
        congr 2
        ring

/-- **Exponential integrability gives moment growth**, with the constant chosen in terms of
`β, c, C` only. -/
theorem exists_eLpNorm_le_of_lintegral_exp_le {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) (C : ℝ) :
    ∃ B : ℝ, ∀ {X : Type u} [MeasurableSpace X] (ν : Measure X) (H : X → ℝ≥0∞),
      AEMeasurable H ν →
      ∫⁻ x, exp (ENNReal.ofReal c * H x ^ (1 / β)) ∂ν ≤ ENNReal.ofReal C * ν univ →
      ∀ q : ℝ, 2 ≤ q →
        eLpNorm H (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (B * q ^ β) * ν univ ^ (1 / q) :=
  ⟨(β / (Real.exp 1 * c)) ^ β * max C 1, fun _ _ hH hexp _ hq =>
    eLpNorm_le_of_lintegral_exp_le hH hβ hc hexp hq⟩

/-! ## Moments give exponential integrability -/

section MomentsToExponential

variable {X : Type*} [MeasurableSpace X]

/-- Moments in norm form: `‖H‖_{L^q(ν)} ≤ A q^β ν(X)^{1/q}` gives
`∫ H^q dν ≤ (A q^β)^q ν(X)`. -/
theorem lintegral_rpow_le_of_eLpNorm_le {ν : Measure X} {H : X → ℝ≥0∞}
    (hH : AEMeasurable H ν) {A β q : ℝ} (hA : 0 ≤ A) (hq : 0 < q)
    (h : eLpNorm H (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (A * q ^ β) * ν univ ^ (1 / q)) :
    ∫⁻ x, H x ^ q ∂ν ≤ ENNReal.ofReal ((A * q ^ β) ^ q) * ν univ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
    hH.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le] at h
  simp only [eNorm_eq_self] at h
  have h' := ENNReal.rpow_le_rpow h hq.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
    ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA (Real.rpow_nonneg hq.le β)) hq.le] at h'
  exact h'

/-- **Exponential tail from moments** (Chebyshev step of the passage from strong L^p to sparse overlap).
If `∫ H^q dν ≤ (A q^β)^q ν(X)` for all `q ≥ 2`, then for `t ≥ 0`
`ν{H > t} ≤ e² exp(-c₀ t^{1/β}) ν(X)` with `c₀ = (e A)^{-1/β}`.
For `q = (t/(eA))^{1/β} ≥ 2`, Chebyshev's inequality gives `ν{H > t} ≤ (A q^β/t)^q ν(X) =
e^{-q} ν(X)`; for `q < 2` the trivial bound `ν(X) ≤ e² e^{-q} ν(X)` suffices. -/
theorem measure_lt_le_exp_of_lintegral_rpow_le {ν : Measure X} {H : X → ℝ≥0∞}
    (hH : AEMeasurable H ν) {A β : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (hmom : ∀ q : ℝ, 2 ≤ q → ∫⁻ x, H x ^ q ∂ν ≤ ENNReal.ofReal ((A * q ^ β) ^ q) * ν univ)
    {t : ℝ} (ht : 0 ≤ t) :
    ν {x | ENNReal.ofReal t < H x} ≤
      ENNReal.ofReal (Real.exp 2 *
        Real.exp (-(1 / (Real.exp 1 * A) ^ (1 / β) * t ^ (1 / β)))) * ν univ := by
  have hEA : 0 < Real.exp 1 * A := mul_pos (Real.exp_pos 1) hA
  set q : ℝ := (t / (Real.exp 1 * A)) ^ (1 / β) with hq_def
  have hrate : 1 / (Real.exp 1 * A) ^ (1 / β) * t ^ (1 / β) = q := by
    rw [hq_def, Real.div_rpow ht hEA.le]
    ring
  rw [hrate]
  rcases lt_or_ge q 2 with hsmall | hlarge
  · -- Small `q`: the trivial bound, since `e² e^{-q} ≥ 1`.
    have hone : (1 : ℝ) ≤ Real.exp 2 * Real.exp (-q) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ν {x | ENNReal.ofReal t < H x} ≤ 1 * ν univ := by
          rw [one_mul]; exact measure_mono (subset_univ _)
      _ ≤ _ := mul_le_mul' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hone)
          le_rfl
  · -- Large `q`: Chebyshev's inequality with exponent `q`.
    have hq0 : 0 < q := by linarith
    have ht0 : 0 < t := by
      rcases ht.eq_or_lt with rfl | ht0
      · rw [hq_def, zero_div, Real.zero_rpow (one_div_pos.2 hβ).ne'] at hq0
        exact absurd hq0 (lt_irrefl 0)
      · exact ht0
    have hqβ : q ^ β = t / (Real.exp 1 * A) := by
      rw [hq_def, one_div, Real.rpow_inv_rpow (div_nonneg ht hEA.le) hβ.ne']
    have hAq : A * q ^ β = t / Real.exp 1 := by
      rw [hqβ]
      field_simp
    -- The moment bound at this `q` is `t^q e^{-q} ν(X)`.
    have hmoment : (A * q ^ β) ^ q = t ^ q * Real.exp (-q) := by
      rw [hAq, Real.div_rpow ht (Real.exp_pos 1).le, ← Real.exp_mul, one_mul, Real.exp_neg,
        div_eq_mul_inv]
    have hHq : AEMeasurable (fun x => H x ^ q) ν := hH.pow_const q
    have htq0 : ENNReal.ofReal t ^ q ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht0) ENNReal.ofReal_ne_top).ne'
    have htqt : ENNReal.ofReal t ^ q ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
    have hcheb : ENNReal.ofReal t ^ q * ν {x | ENNReal.ofReal t < H x} ≤
        ENNReal.ofReal t ^ q * (ENNReal.ofReal (Real.exp (-q)) * ν univ) :=
      calc ENNReal.ofReal t ^ q * ν {x | ENNReal.ofReal t < H x}
          ≤ ENNReal.ofReal t ^ q * ν {x | ENNReal.ofReal t ^ q ≤ H x ^ q} :=
            mul_le_mul' le_rfl (measure_mono fun x hx =>
              ENNReal.rpow_le_rpow (le_of_lt hx) hq0.le)
        _ ≤ ∫⁻ x, H x ^ q ∂ν := mul_meas_ge_le_lintegral₀ hHq _
        _ ≤ ENNReal.ofReal ((A * q ^ β) ^ q) * ν univ := hmom q hlarge
        _ = ENNReal.ofReal t ^ q * (ENNReal.ofReal (Real.exp (-q)) * ν univ) := by
            rw [hmoment, ENNReal.ofReal_mul (Real.rpow_nonneg ht q),
              ← ENNReal.ofReal_rpow_of_nonneg ht hq0.le, mul_assoc]
    refine ((ENNReal.mul_le_mul_iff_right htq0 htqt).1 hcheb).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by norm_num))

/-- `∫_0^u c e^{cs} ds = e^{cu} - 1`, over the open interval `(0, u)`. -/
theorem integral_Ioo_mul_exp_mul' {c u : ℝ} (hu : 0 ≤ u) :
    ∫ s in Ioo 0 u, c * Real.exp (c * s) = Real.exp (c * u) - 1 := by
  have hd : ∀ s ∈ uIcc 0 u, HasDerivAt (fun s => Real.exp (c * s))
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
theorem exp_ofReal_mul_eq_one_add {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) :
    exp (ENNReal.ofReal c * a) =
      1 + ∫⁻ s in Ioi (0 : ℝ),
        {s : ℝ | ENNReal.ofReal s < a}.indicator
          (fun s => ENNReal.ofReal (c * Real.exp (c * s))) s := by
  have hmeas : MeasurableSet {s : ℝ | ENNReal.ofReal s < a} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  rw [lintegral_indicator hmeas, Measure.restrict_restrict hmeas]
  rcases eq_or_ne a ⊤ with ha | ha
  · -- `a = ∞`: both sides are infinite.
    subst ha
    rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', exp_top']
    have hset : {s : ℝ | ENNReal.ofReal s < ⊤} ∩ Ioi 0 = Ioi 0 := by
      ext s
      simp
    rw [hset]
    refine (top_unique ?_).symm
    calc (⊤ : ℝ≥0∞) = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
      _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (c * Real.exp (c * s)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
          refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hc.le ?_)
          exact Real.one_le_exp (mul_nonneg hc.le (le_of_lt hs))
      _ ≤ _ := le_add_self
  · -- `a = u < ∞`: the layer integral is `e^{cu} - 1`.
    have hu : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    have hset : {s : ℝ | ENNReal.ofReal s < a} ∩ Ioi 0 = Ioo 0 a.toReal := by
      ext s
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨h, hs⟩
        exact ⟨hs, (ENNReal.ofReal_lt_iff_lt_toReal hs.le ha).1 h⟩
      · rintro ⟨hs, h⟩
        exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal hs.le ha).2 h, hs⟩
    have hcont : Continuous fun s : ℝ => c * Real.exp (c * s) := by fun_prop
    have hint : Integrable (fun s : ℝ => c * Real.exp (c * s))
        (volume.restrict (Ioo 0 a.toReal)) :=
      (hcont.integrableOn_Icc (a := 0) (b := a.toReal)).mono_set Ioo_subset_Icc_self
    rw [hset, ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun s => (mul_pos hc (Real.exp_pos _)).le),
      integral_Ioo_mul_exp_mul' hu, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one
        (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hc.le hu))),
      add_sub_cancel, ← exp_ofReal' (mul_nonneg hc.le hu), ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_toReal ha]

/-- `∫_0^∞ C e^{-bs} ds = C / b` for `b > 0`. -/
theorem lintegral_Ioi_ofReal_mul_exp' {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (C * Real.exp (-b * s)) =
      ENNReal.ofReal (C / b) := by
  have hint : Integrable (fun s : ℝ => C * Real.exp (-b * s)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun s => mul_nonneg hC (Real.exp_pos _).le),
    integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  congr 1
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- Level sets of a power: `s < a ^ (1/β)` if and only if `s ^ β < a`, for `s ≥ 0`. -/
theorem ofReal_lt_rpow_one_div_iff {β s : ℝ} (hβ : 0 < β) (hs : 0 ≤ s) (a : ℝ≥0∞) :
    ENNReal.ofReal s < a ^ (1 / β) ↔ ENNReal.ofReal (s ^ β) < a := by
  have hβ' : 0 < 1 / β := one_div_pos.2 hβ
  constructor
  · intro h
    have h' := ENNReal.rpow_lt_rpow h hβ
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hβ.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hs hβ.le] at h'
  · intro h
    have h' := ENNReal.rpow_lt_rpow h hβ'
    rwa [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs _) hβ'.le, ← Real.rpow_mul hs,
      mul_one_div_cancel hβ.ne', Real.rpow_one] at h'

/-- **Integration of the exponential tail.** If `ν{H > t} ≤ C₀ exp(-c₀ t^{1/β}) ν(X)` for all
`t ≥ 0` and `0 < c < c₀`, then `∫ exp(c H^{1/β}) dν ≤ (1 + C₀ c/(c₀ - c)) ν(X)`.
Write `e^{cu} = 1 + ∫_0^u c e^{cs} ds`, apply Tonelli's theorem and use
`ν{H^{1/β} > s} = ν{H > s^β}`. -/
theorem lintegral_exp_le_of_tail_of_measurable {ν : Measure X} [SFinite ν]
    {H : X → ℝ≥0∞} (hH : Measurable H) {β c₀ C₀ c : ℝ} (hβ : 0 < β)
    (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hcc : c < c₀)
    (htail : ∀ t : ℝ, 0 ≤ t → ν {x | ENNReal.ofReal t < H x} ≤
      ENNReal.ofReal (C₀ * Real.exp (-(c₀ * t ^ (1 / β)))) * ν univ) :
    ∫⁻ x, exp (ENNReal.ofReal c * H x ^ (1 / β)) ∂ν ≤
      ENNReal.ofReal (1 + C₀ * c / (c₀ - c)) * ν univ := by
  have hb : 0 < c₀ - c := by linarith
  set φ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (c * Real.exp (c * s)) with hφ
  have hφm : Measurable φ := by
    have : Continuous fun s : ℝ => c * Real.exp (c * s) := by fun_prop
    exact this.measurable.ennreal_ofReal
  have hHβ : Measurable fun x => H x ^ (1 / β) := hH.pow_const _
  have hP : MeasurableSet {p : X × ℝ | ENNReal.ofReal p.2 < H p.1 ^ (1 / β)} :=
    measurableSet_lt measurable_snd.ennreal_ofReal (hHβ.comp measurable_fst)
  have hsec : ∀ s : ℝ, MeasurableSet {x | ENNReal.ofReal s < H x ^ (1 / β)} := fun s =>
    measurableSet_lt measurable_const hHβ
  -- The tail bound in the variable `s = t^{1/β}`.
  have hbound : ∀ s ∈ Ioi (0 : ℝ),
      φ s * ν {x | ENNReal.ofReal s < H x ^ (1 / β)} ≤
        ENNReal.ofReal (C₀ * c * Real.exp (-(c₀ - c) * s)) * ν univ := by
    intro s hs
    have hs : 0 < s := hs
    have hlevel : {x | ENNReal.ofReal s < H x ^ (1 / β)} = {x | ENNReal.ofReal (s ^ β) < H x} := by
      ext x
      exact ofReal_lt_rpow_one_div_iff hβ hs.le (H x)
    rw [hlevel]
    calc φ s * ν {x | ENNReal.ofReal (s ^ β) < H x}
        ≤ φ s * (ENNReal.ofReal (C₀ * Real.exp (-(c₀ * (s ^ β) ^ (1 / β)))) * ν univ) :=
          mul_le_mul' le_rfl (htail _ (Real.rpow_nonneg hs.le β))
      _ = ENNReal.ofReal (C₀ * c * Real.exp (-(c₀ - c) * s)) * ν univ := by
          rw [one_div, Real.rpow_rpow_inv hs.le hβ.ne', hφ, ← mul_assoc,
            ← ENNReal.ofReal_mul (mul_pos hc (Real.exp_pos _)).le]
          congr 2
          rw [show -(c₀ - c) * s = c * s + -(c₀ * s) by ring, Real.exp_add]
          ring
  calc ∫⁻ x, exp (ENNReal.ofReal c * H x ^ (1 / β)) ∂ν
      = ∫⁻ x, (1 + ∫⁻ s in Ioi (0 : ℝ),
          {s : ℝ | ENNReal.ofReal s < H x ^ (1 / β)}.indicator φ s) ∂ν :=
        lintegral_congr fun x => exp_ofReal_mul_eq_one_add hc _
    _ = ν univ + ∫⁻ x, (∫⁻ s in Ioi (0 : ℝ),
          {s : ℝ | ENNReal.ofReal s < H x ^ (1 / β)}.indicator φ s) ∂ν := by
        rw [lintegral_add_left measurable_const, lintegral_one]
    _ = ν univ + ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x,
          {s : ℝ | ENNReal.ofReal s < H x ^ (1 / β)}.indicator φ s ∂ν := by
        congr 1
        exact lintegral_lintegral_swap
          (f := fun x s => {s : ℝ | ENNReal.ofReal s < H x ^ (1 / β)}.indicator φ s)
          ((hφm.comp measurable_snd).indicator hP).aemeasurable
    _ = ν univ + ∫⁻ s in Ioi (0 : ℝ),
          φ s * ν {x | ENNReal.ofReal s < H x ^ (1 / β)} := by
        congr 1
        refine lintegral_congr fun s => ?_
        rw [← lintegral_indicator_const (hsec s)]
        rfl
    _ ≤ ν univ + ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (C₀ * c * Real.exp (-(c₀ - c) * s)) * ν univ :=
        add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioi hbound)
    _ = ν univ + ENNReal.ofReal (C₀ * c / (c₀ - c)) * ν univ := by
        rw [lintegral_mul_const _ (by
            have : Continuous fun s : ℝ => C₀ * c * Real.exp (-(c₀ - c) * s) := by fun_prop
            exact this.measurable.ennreal_ofReal),
          lintegral_Ioi_ofReal_mul_exp' (mul_nonneg hC₀ hc.le) hb]
    _ = ENNReal.ofReal (1 + C₀ * c / (c₀ - c)) * ν univ := by
        rw [ENNReal.ofReal_add zero_le_one (div_nonneg (mul_nonneg hC₀ hc.le) hb.le),
          ENNReal.ofReal_one, add_mul, one_mul]

/-- The tail integration for an a.e.-measurable `H`, through a measurable representative. -/
theorem lintegral_exp_le_of_tail {ν : Measure X} [SFinite ν]
    {H : X → ℝ≥0∞} (hH : AEMeasurable H ν) {β c₀ C₀ c : ℝ} (hβ : 0 < β)
    (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hcc : c < c₀)
    (htail : ∀ t : ℝ, 0 ≤ t → ν {x | ENNReal.ofReal t < H x} ≤
      ENNReal.ofReal (C₀ * Real.exp (-(c₀ * t ^ (1 / β)))) * ν univ) :
    ∫⁻ x, exp (ENNReal.ofReal c * H x ^ (1 / β)) ∂ν ≤
      ENNReal.ofReal (1 + C₀ * c / (c₀ - c)) * ν univ := by
  have hcongr : ∀ t : ℝ, ν {x | ENNReal.ofReal t < hH.mk H x} =
      ν {x | ENNReal.ofReal t < H x} := by
    intro t
    apply measure_congr
    filter_upwards [hH.ae_eq_mk] with x hx
    rw [hx]
  have hint : ∫⁻ x, exp (ENNReal.ofReal c * H x ^ (1 / β)) ∂ν =
      ∫⁻ x, exp (ENNReal.ofReal c * hH.mk H x ^ (1 / β)) ∂ν :=
    lintegral_congr_ae (hH.ae_eq_mk.mono fun x hx => by simp only [hx])
  rw [hint]
  exact lintegral_exp_le_of_tail_of_measurable hH.measurable_mk hβ hC₀ hc hcc
    fun t ht => (hcongr t).symm ▸ htail t ht

/-- **Moment growth gives exponential integrability** (first half of the equivalence in
the passage from strong L^p to sparse overlap). On a finite measure space, if
`‖H‖_{L^q(ν)} ≤ B q^β ν(X)^{1/q}` for all `q ≥ 2`, then
`∫ exp(c H^{1/β}) dν ≤ (1 + e²) ν(X)` with `c = (e max(B, 1))^{-1/β} / 2`. -/
theorem lintegral_exp_le_of_eLpNorm_le {ν : Measure X} (hν : ν univ ≠ ∞)
    {H : X → ℝ≥0∞} (hH : AEMeasurable H ν) {β B : ℝ} (hβ : 0 < β)
    (hmom : ∀ q : ℝ, 2 ≤ q →
      eLpNorm H (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (B * q ^ β) * ν univ ^ (1 / q)) :
    ∫⁻ x, exp (ENNReal.ofReal (1 / (Real.exp 1 * max B 1) ^ (1 / β) / 2) * H x ^ (1 / β)) ∂ν ≤
      ENNReal.ofReal (1 + Real.exp 2) * ν univ := by
  have : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.2 hν⟩
  set A : ℝ := max B 1 with hAdef
  have hA : 0 < A := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c₀ : ℝ := 1 / (Real.exp 1 * A) ^ (1 / β) with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  -- Replace `B` by `A = max(B, 1) > 0` and pass to integral moments.
  have hmomA : ∀ q : ℝ, 2 ≤ q → ∫⁻ x, H x ^ q ∂ν ≤ ENNReal.ofReal ((A * q ^ β) ^ q) * ν univ := by
    intro q hq
    have hq0 : 0 < q := by linarith
    refine lintegral_rpow_le_of_eLpNorm_le hH hA.le hq0 ((hmom q hq).trans ?_)
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hq0.le β)
  have h := lintegral_exp_le_of_tail hH hβ (Real.exp_pos 2).le (half_pos hc₀) (half_lt_self hc₀)
    fun t ht => measure_lt_le_exp_of_lintegral_rpow_le hH hA hβ hmomA ht
  have hconst : Real.exp 2 * (c₀ / 2) / (c₀ - c₀ / 2) = Real.exp 2 := by
    field_simp
    ring
  rwa [hconst] at h

/-- **Moment growth gives exponential integrability**, with constants depending only on
`β` and `B`. -/
theorem exists_lintegral_exp_le_of_eLpNorm_le {β : ℝ} (hβ : 0 < β) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ {X : Type u} [MeasurableSpace X] (ν : Measure X)
      (H : X → ℝ≥0∞), ν univ ≠ ∞ → AEMeasurable H ν →
      (∀ q : ℝ, 2 ≤ q →
        eLpNorm H (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (B * q ^ β) * ν univ ^ (1 / q)) →
      ∫⁻ x, exp (ENNReal.ofReal c * H x ^ (1 / β)) ∂ν ≤ ENNReal.ofReal C * ν univ :=
  ⟨1 / (Real.exp 1 * max B 1) ^ (1 / β) / 2, by
      have : 0 < Real.exp 1 * max B 1 :=
        mul_pos (Real.exp_pos 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
      positivity,
    1 + Real.exp 2, fun _ _ hν hH hmom => lintegral_exp_le_of_eLpNorm_le hν hH hβ hmom⟩

end MomentsToExponential

/-! ## The scalar integral in the endpoint-to-strong estimate -/

/-- `log(e + e^v) ≤ 2 + v` for `v ≥ 0`, since `e + e^v ≤ e² e^v`. -/
theorem log_exp_one_add_exp_le {v : ℝ} (hv : 0 ≤ v) :
    Real.log (Real.exp 1 + Real.exp v) ≤ 2 + v := by
  have he : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hev : 1 ≤ Real.exp v := Real.one_le_exp hv
  have hpos : 0 < Real.exp 1 + Real.exp v := by positivity
  rw [← Real.log_exp (2 + v)]
  refine Real.log_le_log hpos ?_
  rw [Real.exp_add, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have h1 : 0 ≤ Real.exp 1 * Real.exp 1 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hev h1]

/-- `(2 + v)^α ≤ 2^α 2^α + 2^α v^α` for `v ≥ 0` and `α ≥ 0`. -/
theorem two_add_rpow_le {v α : ℝ} (hv : 0 ≤ v) (hα : 0 ≤ α) :
    (2 + v) ^ α ≤ 2 ^ α * 2 ^ α + 2 ^ α * v ^ α := by
  have h2 : (0 : ℝ) ≤ 2 ^ α := by positivity
  have hvα : 0 ≤ v ^ α := Real.rpow_nonneg hv α
  rcases le_total 2 v with h | h
  · calc (2 + v) ^ α ≤ (2 * v) ^ α := Real.rpow_le_rpow (by linarith) (by linarith) hα
      _ = 2 ^ α * v ^ α := Real.mul_rpow (by norm_num) hv
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg h2 h2)
  · calc (2 + v) ^ α ≤ (2 * 2) ^ α := Real.rpow_le_rpow (by linarith) (by linarith) hα
      _ = 2 ^ α * 2 ^ α := Real.mul_rpow (by norm_num) (by norm_num)
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg h2 hvα)

/-- The integrand after the substitution `u = e^{-v}`, `du = e^{-v} dv`: for `v ≥ 0`,
`e^{-v} (e^{-v})^{p-2} [log(e + e^v)]^α ≤ e^{-(p-1)v} (2 + v)^α`, and the last factor is split
as in `two_add_rpow_le`. -/
theorem exp_neg_mul_rpow_log_le {p α v : ℝ} (hα : 0 ≤ α) (hv : 0 ≤ v) :
    Real.exp (-v) * (Real.exp (-v) ^ (p - 2) *
        Real.log (Real.exp 1 + 1 / Real.exp (-v)) ^ α) ≤
      2 ^ α * 2 ^ α * Real.exp (-(p - 1) * v) +
        2 ^ α * (v ^ (α + 1 - 1) * Real.exp (-((p - 1) * v))) := by
  have hexp : Real.exp (-v) * Real.exp (-v) ^ (p - 2) = Real.exp (-((p - 1) * v)) := by
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hinv : 1 / Real.exp (-v) = Real.exp v := by rw [one_div, Real.exp_neg, inv_inv]
  have hlog0 : 0 ≤ Real.log (Real.exp 1 + Real.exp v) :=
    Real.log_nonneg (by linarith [Real.exp_pos 1, Real.one_le_exp hv])
  have hlog := Real.rpow_le_rpow hlog0 (log_exp_one_add_exp_le hv) hα
  rw [← mul_assoc, hexp, hinv, add_sub_cancel_right, neg_mul]
  calc Real.exp (-((p - 1) * v)) * Real.log (Real.exp 1 + Real.exp v) ^ α
      ≤ Real.exp (-((p - 1) * v)) * (2 ^ α * 2 ^ α + 2 ^ α * v ^ α) :=
        mul_le_mul_of_nonneg_left (hlog.trans (two_add_rpow_le hv hα)) (Real.exp_pos _).le
    _ = _ := by ring

/-- **The scalar integral of the passage from the endpoint to strong L^p.** For `α ≥ 0` and `1 < p ≤ 2`,
`∫_0^1 u^{p-2} [log(e + 1/u)]^α du ≤ 2^α (2^α + Γ(α+1)) (p-1)^{-(α+1)}`.
Writing `u = e^{-v}`, the integral is at most `∫_0^∞ e^{-(p-1)v} (2+v)^α dv`, which is
computed with the Gamma integral `∫_0^∞ v^α e^{-(p-1)v} dv = Γ(α+1) (p-1)^{-(α+1)}`. -/
theorem lintegral_Ioc_rpow_mul_log_rpow_le {α p : ℝ} (hα : 0 ≤ α) (hp : 1 < p) (hp2 : p ≤ 2) :
    ∫⁻ u in Ioc 0 1, ENNReal.ofReal (u ^ (p - 2) * Real.log (Real.exp 1 + 1 / u) ^ α) ≤
      ENNReal.ofReal (2 ^ α * (2 ^ α + Real.Gamma (α + 1)) * (p - 1) ^ (-(α + 1))) := by
  have hs : 0 < p - 1 := by linarith
  have hs1 : p - 1 ≤ 1 := by linarith
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2α : (0 : ℝ) ≤ 2 ^ α := by positivity
  -- The substitution `u = e^{-v}` maps `(0, ∞)` onto `(0, 1)`.
  have himage : (fun v : ℝ => Real.exp (-v)) '' Ioi 0 = Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨Real.exp_pos _, ?_⟩
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (neg_lt_zero.2 hv)
    · rintro ⟨hu0, hu1⟩
      refine ⟨-Real.log u, neg_pos.2 (Real.log_neg hu0 hu1), ?_⟩
      simp only [neg_neg, Real.exp_log hu0]
  have hderiv : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun v => Real.exp (-v)) (-Real.exp (-v)) (Ioi 0) v := by
    intro v _
    have h := (hasDerivAt_id v).neg.exp
    simp only [mul_neg, mul_one] at h
    exact h.hasDerivWithinAt
  have hinj : InjOn (fun v : ℝ => Real.exp (-v)) (Ioi 0) :=
    fun x _ y _ h => neg_injective (Real.exp_injective h)
  have hsubst : ∫⁻ u in Ioc 0 1,
        ENNReal.ofReal (u ^ (p - 2) * Real.log (Real.exp 1 + 1 / u) ^ α) =
      ∫⁻ v in Ioi 0, ENNReal.ofReal |-Real.exp (-v)| *
        ENNReal.ofReal (Real.exp (-v) ^ (p - 2) *
          Real.log (Real.exp 1 + 1 / Real.exp (-v)) ^ α) := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc, ← himage]
    exact lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
      (fun u => ENNReal.ofReal (u ^ (p - 2) * Real.log (Real.exp 1 + 1 / u) ^ α))
  -- The Gamma integral `∫_0^∞ v^α e^{-(p-1)v} dv = (1/(p-1))^{α+1} Γ(α+1)`.
  have hint2 : Integrable
      (fun v : ℝ => 2 ^ α * (v ^ (α + 1 - 1) * Real.exp (-((p - 1) * v))))
      (volume.restrict (Ioi 0)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := α) (p := 1) (b := p - 1)
      (by linarith) one_pos hs
    refine (h.const_mul (2 ^ α)).congr (ae_of_all _ fun v => ?_)
    simp only [add_sub_cancel_right, Real.rpow_one, neg_mul]
  have hlint2 : ∫⁻ v in Ioi 0,
        ENNReal.ofReal (2 ^ α * (v ^ (α + 1 - 1) * Real.exp (-((p - 1) * v)))) =
      ENNReal.ofReal (2 ^ α * ((1 / (p - 1)) ^ (α + 1) * Real.Gamma (α + 1))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint2
        ((ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) => by
          show (0 : ℝ) ≤ _
          exact mul_nonneg h2α (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_pos _).le)),
      integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hs]
  -- `(p-1)^{-(α+1)} = (1/(p-1))^{α+1} ≥ 1/(p-1)`, since `p - 1 ≤ 1`.
  have hP : (p - 1) ^ (-(α + 1)) = (1 / (p - 1)) ^ (α + 1) := by
    rw [Real.rpow_neg hs.le, one_div, Real.inv_rpow hs.le]
  have h1 : 1 / (p - 1) ≤ (1 / (p - 1)) ^ (α + 1) := by
    calc 1 / (p - 1) = (1 / (p - 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (one_le_one_div hs hs1) (by linarith)
  have hP0 : 0 ≤ (1 / (p - 1)) ^ (α + 1) := Real.rpow_nonneg (one_div_pos.2 hs).le _
  calc ∫⁻ u in Ioc 0 1, ENNReal.ofReal (u ^ (p - 2) * Real.log (Real.exp 1 + 1 / u) ^ α)
      = ∫⁻ v in Ioi 0, ENNReal.ofReal |-Real.exp (-v)| *
          ENNReal.ofReal (Real.exp (-v) ^ (p - 2) *
            Real.log (Real.exp 1 + 1 / Real.exp (-v)) ^ α) := hsubst
    _ ≤ ∫⁻ v in Ioi 0, (ENNReal.ofReal (2 ^ α * 2 ^ α * Real.exp (-(p - 1) * v)) +
          ENNReal.ofReal (2 ^ α * (v ^ (α + 1 - 1) * Real.exp (-((p - 1) * v))))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun v hv => ?_
        have hv : 0 < v := hv
        rw [abs_neg, abs_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg h2α h2α) (Real.exp_pos _).le)
            (mul_nonneg h2α (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_pos _).le))]
        exact ENNReal.ofReal_le_ofReal (exp_neg_mul_rpow_log_le hα hv.le)
    _ = ENNReal.ofReal (2 ^ α * 2 ^ α / (p - 1)) +
          ENNReal.ofReal (2 ^ α * ((1 / (p - 1)) ^ (α + 1) * Real.Gamma (α + 1))) := by
        rw [lintegral_add_left (by
            have : Continuous fun v : ℝ => 2 ^ α * 2 ^ α * Real.exp (-(p - 1) * v) := by
              fun_prop
            exact this.measurable.ennreal_ofReal),
          lintegral_Ioi_ofReal_mul_exp' (mul_nonneg h2α h2α) hs, hlint2]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg h2α h2α) hs.le)
          (mul_nonneg h2α (mul_nonneg hP0 hΓ.le))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hP, div_eq_mul_one_div (2 ^ α * 2 ^ α)]
        calc 2 ^ α * 2 ^ α * (1 / (p - 1)) +
              2 ^ α * ((1 / (p - 1)) ^ (α + 1) * Real.Gamma (α + 1))
            ≤ 2 ^ α * 2 ^ α * (1 / (p - 1)) ^ (α + 1) +
              2 ^ α * ((1 / (p - 1)) ^ (α + 1) * Real.Gamma (α + 1)) := by
              gcongr
          _ = _ := by ring

/-- **The scalar integral of the passage from the endpoint to strong L^p**, with a constant depending only
on `α`. -/
theorem exists_lintegral_Ioc_rpow_mul_log_rpow_le {α : ℝ} (hα : 0 ≤ α) :
    ∃ C : ℝ, ∀ p : ℝ, 1 < p → p ≤ 2 →
      ∫⁻ u in Ioc 0 1, ENNReal.ofReal (u ^ (p - 2) * Real.log (Real.exp 1 + 1 / u) ^ α) ≤
        ENNReal.ofReal (C * (p - 1) ^ (-(α + 1))) :=
  ⟨_, fun _ hp hp2 => lintegral_Ioc_rpow_mul_log_rpow_le hα hp hp2⟩

/-! ## Averaged Hölder inequality -/

/-- **Averaged Hölder inequality** (the step behind the strong estimate with power growth in p′): for `r ≥ 1`,
`⟨|f|⟩_S ≤ ⟨|f|^r⟩_S^{1/r}`, where `⟨g⟩_S = μ(S)⁻¹ ∫_S g dμ`. In `[0, ∞]` both sides
vanish when `μ(S) = 0` or `μ(S) = ∞`. -/
theorem setLIntegral_ofReal_abs_div_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} {f : X → ℝ} (hf : AEMeasurable f μ) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ x in S, ENNReal.ofReal |f x| ∂μ) / μ S ≤
      ((∫⁻ x in S, ENNReal.ofReal (|f x| ^ r) ∂μ) / μ S) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  rcases eq_or_ne (μ S) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure, ENNReal.zero_div]
    exact zero_le
  rcases eq_or_ne (μ S) ⊤ with htop | htop
  · rw [htop, ENNReal.div_top]
    exact zero_le
  have hfS : AEStronglyMeasurable f (μ.restrict S) := hf.restrict.aestronglyMeasurable
  -- Hölder's inequality on `S`: `∫_S |f| ≤ (∫_S |f|^r)^{1/r} μ(S)^{1 - 1/r}`.
  have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := ENNReal.ofReal r)
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr) hfS
  rw [eLpNorm_one_eq_lintegral_eNorm hfS,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr0) ENNReal.ofReal_ne_top hfS,
    ENNReal.toReal_ofReal hr0.le, Measure.restrict_apply_univ, ENNReal.toReal_one] at hH
  simp only [Real.eNorm_eq_ofReal_abs] at hH
  have hrpow : ∀ x, ENNReal.ofReal |f x| ^ r = ENNReal.ofReal (|f x| ^ r) := fun x =>
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le
  simp only [hrpow] at hH
  calc (∫⁻ x in S, ENNReal.ofReal |f x| ∂μ) / μ S
      ≤ (∫⁻ x in S, ENNReal.ofReal (|f x| ^ r) ∂μ) ^ (1 / r) * μ S ^ (1 / 1 - 1 / r) / μ S := by
        gcongr
    _ = (∫⁻ x in S, ENNReal.ofReal (|f x| ^ r) ∂μ) ^ (1 / r) * μ S ^ (-(1 / r)) := by
        rw [div_eq_mul_inv, mul_assoc, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_add _ _ h0 htop]
        congr 2
        ring
    _ = _ := by
        rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_neg]
        exact (div_eq_mul_inv _ _).symm

/-! ## Passage from finite subfamilies

The last paragraph before the passage from strong L^p to sparse overlap's converse: "A dyadic grid is
countable, and for open rectangles the union at each rational maximal level has a
countable subcover." -/

section Exhaustion

open Zygmund.Endpoint.Specification

/-- Enumeration of a countable family by increasing finite initial sets: for countable `E`
there are finite `F 0 ⊆ F 1 ⊆ ⋯ ⊆ E` such that every supremum over `E` is the supremum of
the suprema over the `F N`. -/
theorem exists_monotone_finite_biSup_eq {α : Type*} {E : Set α} (hE : E.Countable) :
    ∃ F : ℕ → Set α, Monotone F ∧ (∀ N, F N ⊆ E ∧ (F N).Finite) ∧
      ∀ g : α → ℝ≥0∞, ⨆ R ∈ E, g R = ⨆ N, ⨆ R ∈ F N, g R := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅, fun _ _ _ => le_rfl, fun _ => ⟨subset_rfl, finite_empty⟩, fun g => ?_⟩
    simp
  obtain ⟨e, rfl⟩ := hE.exists_eq_range hne
  refine ⟨fun N => e '' Iic N, fun N N' h => image_mono (Iic_subset_Iic.2 h),
    fun N => ⟨image_subset_range _ _, (finite_Iic N).image e⟩, fun g => ?_⟩
  simp only [iSup_range, iSup_image]
  refine le_antisymm (iSup_le fun k => ?_)
    (iSup_le fun N => iSup₂_le fun k _ => le_iSup (fun k => g (e k)) k)
  exact le_iSup_of_le k (le_iSup₂_of_le k (mem_Iic.2 le_rfl) le_rfl)

variable {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}

/-- The maximal function increases with the family. -/
theorem setAverageMaximal_mono_family {E E' : Set (Rectangle d)} (h : E' ⊆ E)
    (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal μ S E' f x ≤ setAverageMaximal μ S E f x :=
  biSup_mono fun _ hR => h hR

/-- For a countable family, increasing finite initial sets exhaust the maximal function at
every point. -/
theorem exists_finite_exhaustion_of_countable {E : Set (Rectangle d)} (hE : E.Countable)
    (f : Point d → ℝ) :
    ∃ F : ℕ → Set (Rectangle d), Monotone F ∧ (∀ N, F N ⊆ E ∧ (F N).Finite) ∧
      ∀ x, setAverageMaximal μ S E f x = ⨆ N, setAverageMaximal μ S (F N) f x := by
  obtain ⟨F, hFm, hFE, hsup⟩ := exists_monotone_finite_biSup_eq hE
  exact ⟨F, hFm, hFE, fun x => hsup fun R =>
    ⨆ (_ : x ∈ S R), (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)⟩

/-- Countable families satisfy `FiniteExhaustion`. -/
theorem finiteExhaustion_of_countable {E : Set (Rectangle d)} (hE : E.Countable) :
    FiniteExhaustion μ S E := fun f => by
  obtain ⟨F, hFm, hFE, hsup⟩ := exists_finite_exhaustion_of_countable (μ := μ) (S := S) hE f
  exact ⟨F, hFm, hFE, ae_of_all _ hsup⟩

/-- **Countable families** (`CountableFiniteExhaustion`). -/
theorem countableFiniteExhaustion : CountableFiniteExhaustion :=
  fun _ _ _ _ _ hE => finiteExhaustion_of_countable hE

/-- **Rational levels have countable subcovers.** For a family of open sets and a fixed `f`,
some countable subfamily has the same maximal function at every point. For each rational
`q ≥ 0`, the union of the members with average above `q` is open, so a countable subfamily
covers it (Lindelöf); the union of these subfamilies over `q ∈ ℚ` suffices, since a rational
number lies between any two distinct values of the two maximal functions. -/
theorem exists_countable_setAverageMaximal_eq {E : Set (Rectangle d)}
    (hS : ∀ R ∈ E, IsOpen (S R)) (f : Point d → ℝ) :
    ∃ E' ⊆ E, E'.Countable ∧
      ∀ x, setAverageMaximal μ S E' f x = setAverageMaximal μ S E f x := by
  set a : Rectangle d → ℝ≥0∞ := fun R => (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)
    with ha
  have hcount : ∀ q : ℚ, ∃ T : Set {R // R ∈ E ∧ ((Real.toNNReal q : NNReal) : ℝ≥0∞) < a R},
      T.Countable ∧
        ⋃ (i : {R // R ∈ E ∧ ((Real.toNNReal q : NNReal) : ℝ≥0∞) < a R}) (_ : i ∈ T), S i.1 =
          ⋃ i : {R // R ∈ E ∧ ((Real.toNNReal q : NNReal) : ℝ≥0∞) < a R}, S i.1 := fun q =>
    TopologicalSpace.isOpen_iUnion_countable
      (fun i : {R // R ∈ E ∧ ((Real.toNNReal q : NNReal) : ℝ≥0∞) < a R} => S i.1)
      fun i => hS i.1 i.2.1
  choose T hTc hTU using hcount
  have hsub : (⋃ q, Subtype.val '' T q) ⊆ E := by
    intro R hR
    obtain ⟨q, i, -, rfl⟩ := mem_iUnion.1 hR
    exact i.2.1
  refine ⟨⋃ q, Subtype.val '' T q, hsub, countable_iUnion fun q => (hTc q).image _, fun x => ?_⟩
  refine le_antisymm (setAverageMaximal_mono_family hsub f x) ?_
  refine le_of_not_gt fun h => ?_
  obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
  obtain ⟨R, h2⟩ := lt_iSup_iff.1 h2
  obtain ⟨hR, h2⟩ := lt_iSup_iff.1 h2
  obtain ⟨hx, h2⟩ := lt_iSup_iff.1 h2
  have hxU : x ∈ ⋃ (i : {R // R ∈ E ∧ ((Real.toNNReal q : NNReal) : ℝ≥0∞) < a R})
      (_ : i ∈ T q), S i.1 := by
    rw [hTU q]
    exact mem_iUnion.2 ⟨⟨R, hR, h2⟩, hx⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxU
  have hlt : ((Real.toNNReal q : NNReal) : ℝ≥0∞) < setAverageMaximal μ S (⋃ q, Subtype.val '' T q) f x :=
    lt_of_lt_of_le i.2.2 (le_iSup₂_of_le i.1 (mem_iUnion.2 ⟨q, mem_image_of_mem _ hi⟩)
      (le_iSup_of_le hxi le_rfl))
  exact lt_irrefl _ (h1.trans hlt)

/-- Families of open sets satisfy `FiniteExhaustion`. -/
theorem finiteExhaustion_of_isOpen {E : Set (Rectangle d)} (hS : ∀ R ∈ E, IsOpen (S R)) :
    FiniteExhaustion μ S E := fun f => by
  obtain ⟨E', hE'E, hE', heq⟩ := exists_countable_setAverageMaximal_eq (μ := μ) hS f
  obtain ⟨F, hFm, hFE, hsup⟩ := exists_finite_exhaustion_of_countable (μ := μ) (S := S) hE' f
  exact ⟨F, hFm, fun N => ⟨(hFE N).1.trans hE'E, (hFE N).2⟩,
    ae_of_all _ fun x => (heq x).symm.trans (hsup x)⟩

/-- **Families of open sets** (`OpenFiniteExhaustion`). -/
theorem openFiniteExhaustion : OpenFiniteExhaustion :=
  fun _ _ _ _ _ hS => finiteExhaustion_of_isOpen hS

end Exhaustion

/-!
## Half-open dyadic families and open rectangle families
-/

section HalfOpenDyadicAndOpenFamilies

open Zygmund.Endpoint.Specification

variable {m : ℕ} {d : Fin m → ℕ}

/-- The cubes of one scale of a grid are countable: they are pairwise disjoint and have
nonempty interior. -/
theorem cubeGrid_cubes_countable {n : ℕ} (D : CubeGrid n) (k : ℤ) : (D.cubes k).Countable := by
  refine Set.PairwiseDisjoint.countable_of_nonempty_interior
    (s := fun Q : BoxIntegral.Box (Fin n) => (Q : Set (Fin n → ℝ))) (D.pairwise_disjoint k)
    fun Q _ => ⟨fun j => (Q.lower j + Q.upper j) / 2, ?_⟩
  refine interior_maximal (BoxIntegral.Box.Ioo_subset_coe Q) ?_ ?_
  · exact isOpen_set_pi finite_univ fun j _ => isOpen_Ioo
  · intro j _
    have := Q.lower_lt_upper j
    exact ⟨by linarith, by linarith⟩

/-- The products of grid cubes form a countable family. -/
theorem gridRectangles_countable (D : ∀ i, CubeGrid (d i)) : (gridRectangles D).Countable := by
  refine (countable_pi fun i => countable_iUnion fun k => cubeGrid_cubes_countable (D i) k).mono ?_
  intro R hR i
  obtain ⟨k, hk⟩ := hR i
  exact mem_iUnion.2 ⟨k, hk⟩

/-- `rectangleIco R` lies in the coordinate box between the lower and upper corners. -/
theorem rectangleIco_subset_Icc (R : Rectangle d) :
    rectangleIco R ⊆ Icc (fun k => (R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
      (fun k => (R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) := by
  intro x hx
  constructor <;> intro k <;> have h := hx (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 <;>
    simp only [Sigma.eta, Equiv.apply_symm_apply] at h
  · exact h.1
  · exact h.2.le

/-- `rectangle R` lies in the coordinate box between the lower and upper corners. -/
theorem rectangle_subset_Icc (R : Rectangle d) :
    rectangle R ⊆ Icc (fun k => (R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
      (fun k => (R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) := by
  intro x hx
  constructor <;> intro k <;> have h := hx (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 <;>
    simp only [Sigma.eta, Equiv.apply_symm_apply] at h
  · exact h.1.le
  · exact h.2

theorem measurableSet_rectangleIco (R : Rectangle d) : MeasurableSet (rectangleIco R) := by
  simp only [rectangleIco, ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    (measurableSet_le measurable_const (measurable_pi_apply _)).inter
      (measurableSet_lt (measurable_pi_apply _) measurable_const)

/-- **Dyadic and open rectangle families** (`DyadicOrOpenFamilyData`). Their members are bounded, hence
of finite measure for a locally finite measure, and measurable. A family of dyadic
rectangles is countable, and the open rectangles are open sets. -/
theorem dyadicOrOpenFamilyData : DyadicOrOpenFamilyData := by
  intro m d μ S E hμ hE
  have := hμ
  rcases hE with ⟨rfl, D, -, hED⟩ | ⟨rfl, -⟩
  · exact ⟨fun R _ => ⟨measurableSet_rectangleIco R,
      ((measure_mono (rectangleIco_subset_Icc R)).trans_lt isCompact_Icc.measure_lt_top).ne⟩,
      finiteExhaustion_of_countable ((gridRectangles_countable D).mono hED)⟩
  · exact ⟨fun R _ => ⟨isOpen_interior.measurableSet,
      ((measure_mono (interior_subset.trans (rectangle_subset_Icc R))).trans_lt
        isCompact_Icc.measure_lt_top).ne⟩,
      finiteExhaustion_of_isOpen fun R _ => isOpen_interior⟩

end HalfOpenDyadicAndOpenFamilies

/-! ## Powers above two (the strong estimate with power growth in p′) -/

section Power

open Zygmund.Endpoint.Specification

variable {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
  {E : Set (Rectangle d)}

/-- The maximal function depends only on the `μ`-a.e. class of `f`. -/
theorem setAverageMaximal_congr_ae {f g : Point d → ℝ} (h : f =ᵐ[μ] g) :
    setAverageMaximal μ S E f = setAverageMaximal μ S E g := by
  have hR : ∀ R, ∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ = ∫⁻ y in S R, ENNReal.ofReal |g y| ∂μ :=
    fun R => lintegral_congr_ae (ae_restrict_of_ae (h.mono fun y hy => by simp only [hy]))
  funext x
  simp only [setAverageMaximal, hR]

/-- **Hölder for `p ≥ 2`, pointwise** (the strong estimate with power growth in p′): `M f ≤ [M(|f|^{p/2})]^{2/p}`, from
the averaged Hölder inequality `⟨|f|⟩_I ≤ ⟨|f|^{p/2}⟩_I^{2/p}` on each member. -/
theorem setAverageMaximal_le_rpow {f : Point d → ℝ} (hf : AEMeasurable f μ) {p : ℝ}
    (hp : 2 ≤ p) (x : Point d) :
    setAverageMaximal μ S E f x ≤
      setAverageMaximal μ S E (fun y => |f y| ^ (p / 2)) x ^ (2 / p) := by
  have hr : 1 ≤ p / 2 := by linarith
  have hp0 : 0 ≤ 2 / p := div_nonneg (by norm_num) (by linarith)
  have habs : ∀ y, |(|f y| ^ (p / 2))| = |f y| ^ (p / 2) :=
    fun y => abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f y)) (p / 2))
  refine iSup₂_le fun R hR => iSup_le fun hx => ?_
  have key := setLIntegral_ofReal_abs_div_le (μ := μ) (S := S R) hf hr
  rw [one_div_div] at key
  refine key.trans (ENNReal.rpow_le_rpow ?_ hp0)
  refine le_iSup₂_of_le R hR (le_iSup_of_le hx (le_of_eq ?_))
  simp only [habs]

/-- **Exhaustion by indicators.** If measurable sets `s₀ ⊆ s₁ ⊆ ⋯` cover the support of a
measurable `f`, then `M f = sup_k M(f 1_{s_k})` pointwise, by monotone convergence in each
average. -/
theorem setAverageMaximal_eq_iSup_indicator {f : Point d → ℝ} (hf : Measurable f)
    {s : ℕ → Set (Point d)} (hsm : ∀ k, MeasurableSet (s k)) (hs : Monotone s)
    (hcover : ∀ y, f y ≠ 0 → ∃ k, y ∈ s k) (x : Point d) :
    setAverageMaximal μ S E f x = ⨆ k, setAverageMaximal μ S E ((s k).indicator f) x := by
  have hmono : Monotone fun k y => ENNReal.ofReal |(s k).indicator f y| := by
    intro k k' hkk' y
    dsimp only
    by_cases hy : y ∈ s k
    · rw [indicator_of_mem hy, indicator_of_mem (hs hkk' hy)]
    · rw [indicator_of_notMem hy, abs_zero, ENNReal.ofReal_zero]
      exact zero_le
  have hsup : ∀ y, ⨆ k, ENNReal.ofReal |(s k).indicator f y| = ENNReal.ofReal |f y| := by
    intro y
    refine le_antisymm (iSup_le fun k => ENNReal.ofReal_le_ofReal ?_) ?_
    · by_cases hy : y ∈ s k
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, abs_zero]
        exact abs_nonneg _
    · rcases eq_or_ne (f y) 0 with h0 | h0
      · rw [h0, abs_zero, ENNReal.ofReal_zero]
        exact zero_le
      · obtain ⟨k, hk⟩ := hcover y h0
        exact le_iSup_of_le k (le_of_eq (by rw [indicator_of_mem hk]))
  have hint : ∀ R, ∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ =
      ⨆ k, ∫⁻ y in S R, ENNReal.ofReal |(s k).indicator f y| ∂μ := by
    intro R
    have h := lintegral_iSup (μ := μ.restrict (S R))
      (f := fun k y => ENNReal.ofReal |(s k).indicator f y|)
      (fun k => (continuous_abs.measurable.comp (hf.indicator (hsm k))).ennreal_ofReal) hmono
    simp only [hsup] at h
    exact h
  simp only [setAverageMaximal, hint, ENNReal.iSup_div]
  exact le_antisymm
    (iSup₂_le fun R hR => iSup_le fun hx => iSup_le fun k =>
      le_iSup_of_le k (le_iSup₂_of_le R hR (le_iSup_of_le hx le_rfl)))
    (iSup_le fun k => iSup₂_le fun R hR => iSup_le fun hx =>
      le_iSup₂_of_le R hR (le_iSup_of_le hx (le_iSup_of_le k le_rfl)))

/-- On `{|f| > 1/(k+1)}`, `|f| ≤ (k+1)^{p/2-1} |f|^{p/2}` for `p ≥ 2`. Hence the truncation
`f 1_{|f| > 1/(k+1)}` of `f ∈ Lᵖ` lies in `L²`. -/
theorem norm_indicator_le_mul_rpow {X : Type*} {f : X → ℝ} {p : ℝ} (hp : 2 ≤ p) (k : ℕ)
    (y : X) :
    ‖{y | 1 / ((k : ℝ) + 1) < |f y|}.indicator f y‖ ≤
      ((k : ℝ) + 1) ^ (p / 2 - 1) * ‖|f y| ^ (p / 2)‖ := by
  have hK : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (f y)) (p / 2))]
  by_cases hy : y ∈ {y | 1 / ((k : ℝ) + 1) < |f y|}
  · rw [indicator_of_mem hy]
    have hy : 1 / ((k : ℝ) + 1) < |f y| := hy
    have ha : 0 < |f y| := lt_trans (by positivity) hy
    have he : 0 ≤ p / 2 - 1 := by linarith
    have hsplit : |f y| ^ (p / 2) = |f y| * |f y| ^ (p / 2 - 1) := by
      conv_lhs => rw [show p / 2 = 1 + (p / 2 - 1) by ring]
      rw [Real.rpow_add ha, Real.rpow_one]
    have hlow : (1 / ((k : ℝ) + 1)) ^ (p / 2 - 1) ≤ |f y| ^ (p / 2 - 1) :=
      Real.rpow_le_rpow (by positivity) hy.le he
    have hone : ((k : ℝ) + 1) ^ (p / 2 - 1) * (1 / ((k : ℝ) + 1)) ^ (p / 2 - 1) = 1 := by
      rw [← Real.mul_rpow hK.le (by positivity), mul_one_div_cancel hK.ne', Real.one_rpow]
    rw [hsplit]
    calc |f y| = |f y| * (((k : ℝ) + 1) ^ (p / 2 - 1) * (1 / ((k : ℝ) + 1)) ^ (p / 2 - 1)) := by
          rw [hone, mul_one]
      _ ≤ |f y| * (((k : ℝ) + 1) ^ (p / 2 - 1) * |f y| ^ (p / 2 - 1)) := by gcongr
      _ = _ := by ring
  · rw [indicator_of_notMem hy, abs_zero]
    positivity

/-- **Hölder for `p > 2`, norms** (the strong estimate with power growth in p′): an `L²(μ)` bound `A` for `M_{E,μ}`
gives the `Lᵖ(μ)` bound `A^{2/p}`, since `‖M f‖_p ≤ ‖[M(|f|^{p/2})]^{2/p}‖_p =
‖M(|f|^{p/2})‖_2^{2/p} ≤ A^{2/p} ‖f‖_p`. As `eLpNorm` is `∞` for functions that are not
a.e. strongly measurable, the a.e. measurability of `M f` is proved first: `M f` is the
supremum of the maximal functions of the truncations `f 1_{|f| > 1/(k+1)} ∈ L²(μ)`, which are
a.e. measurable by the `L²` bound. -/
theorem strongBound_rpow {p A : ℝ} (hp : 2 < p) (hA : 0 ≤ A) (h2 : StrongBound μ S E 2 A) :
    StrongBound μ S E p (A ^ (2 / p)) := by
  intro f hf
  rw [setAverageMaximal_congr_ae hf.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  have hf' : Measurable (hf.mk f) := hf.measurable_mk
  generalize hf.mk f = f' at hf' ⊢
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p / 2 := by linarith
  have h2p : 0 < 2 / p := by positivity
  set Nf := eLpNorm f' (ENNReal.ofReal p) μ with hNf
  by_cases hfin : ENNReal.ofReal (A ^ (2 / p)) * Nf = ∞
  · rw [hfin]
    exact le_top
  -- Either `A = 0` or `f' ∈ Lᵖ`; in both cases the `L²` bounds below are finite.
  have hcase : A = 0 ∨ Nf ≠ ∞ := by
    rcases hA.eq_or_lt with h | h
    · exact Or.inl h.symm
    · refine Or.inr fun htop => hfin ?_
      rw [htop]
      exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos h _)).ne'
  have hfinRHS : ∀ c : ℝ, ENNReal.ofReal A * (ENNReal.ofReal c * Nf ^ (p / 2)) ≠ ∞ := by
    intro c
    rcases hcase with h0 | hN
    · rw [h0, ENNReal.ofReal_zero, zero_mul]
      exact ENNReal.zero_ne_top
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hp2.le hN))
  -- The function `g = |f'|^{p/2}`, with `‖g‖_2 = ‖f'‖_p^{p/2}`.
  have hgnorm : eLpNorm (fun y => |f' y| ^ (p / 2)) (ENNReal.ofReal 2) μ = Nf ^ (p / 2) := by
    have h := eLpNorm_norm_rpow (μ := μ) f' hf'.aestronglyMeasurable hp2 (p := ENNReal.ofReal 2)
    simp only [Real.norm_eq_abs] at h
    rw [h, ← ENNReal.ofReal_mul (by norm_num), show 2 * (p / 2) = p by ring]
  -- The truncations are in `L²`, so their maximal functions are a.e. measurable.
  have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable
      (setAverageMaximal μ S E ({y | 1 / ((k : ℝ) + 1) < |f' y|}.indicator f')) μ := by
    intro k
    have hsm : MeasurableSet {y | 1 / ((k : ℝ) + 1) < |f' y|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hf')
    have hk := hf'.indicator hsm
    have hL2 : eLpNorm ({y | 1 / ((k : ℝ) + 1) < |f' y|}.indicator f') (ENNReal.ofReal 2) μ ≤
        ENNReal.ofReal (((k : ℝ) + 1) ^ (p / 2 - 1)) * Nf ^ (p / 2) := by
      rw [← hgnorm]
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hk.aestronglyMeasurable
        (ae_of_all _ fun y => norm_indicator_le_mul_rpow hp.le k y) _
    exact aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top
      (hfinRHS (((k : ℝ) + 1) ^ (p / 2 - 1)))
      ((h2 _ hk.aemeasurable).trans (mul_le_mul' le_rfl hL2)))
  have hMf : AEStronglyMeasurable (setAverageMaximal μ S E f') μ := by
    have heq : setAverageMaximal μ S E f' = fun x => ⨆ k : ℕ,
        setAverageMaximal μ S E ({y | 1 / ((k : ℝ) + 1) < |f' y|}.indicator f') x := by
      funext x
      refine setAverageMaximal_eq_iSup_indicator hf'
        (fun k => measurableSet_lt measurable_const (continuous_abs.measurable.comp hf'))
        (fun k k' hkk' y hy => lt_of_le_of_lt ?_ hy) (fun y hy => ?_) x
      · exact Nat.one_div_le_one_div hkk'
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hy)
        exact ⟨k, hk⟩
    rw [heq]
    exact (AEMeasurable.iSup fun k => (hmeas_k k).aemeasurable).aestronglyMeasurable
  -- The `L²` bound for `g`, and the a.e. measurability of `M g`.
  have hg : AEMeasurable (fun y => |f' y| ^ (p / 2)) μ :=
    ((continuous_abs.measurable.comp hf').pow_const _).aemeasurable
  have hMg : eLpNorm (setAverageMaximal μ S E fun y => |f' y| ^ (p / 2)) (ENNReal.ofReal 2) μ ≤
      ENNReal.ofReal A * Nf ^ (p / 2) := hgnorm ▸ h2 _ hg
  have hMg_meas : AEStronglyMeasurable (setAverageMaximal μ S E fun y => |f' y| ^ (p / 2)) μ := by
    refine aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top ?_ hMg)
    simpa using hfinRHS 1
  -- `∫ (M f')^p ≤ ∫ (M g)^2`, from the pointwise bound.
  have hpt : ∫⁻ x, setAverageMaximal μ S E f' x ^ p ∂μ ≤
      ∫⁻ x, setAverageMaximal μ S E (fun y => |f' y| ^ (p / 2)) x ^ (2 : ℝ) ∂μ := by
    refine lintegral_mono fun x => ?_
    calc setAverageMaximal μ S E f' x ^ p
        ≤ (setAverageMaximal μ S E (fun y => |f' y| ^ (p / 2)) x ^ (2 / p)) ^ p :=
          ENNReal.rpow_le_rpow (setAverageMaximal_le_rpow hf'.aemeasurable hp.le x) hp0.le
      _ = _ := by rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp0.ne']
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hMf,
    ENNReal.toReal_ofReal hp0.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top hMg_meas,
    ENNReal.toReal_ofReal (by norm_num)] at hMg
  simp only [eNorm_eq_self] at hMg ⊢
  calc (∫⁻ x, setAverageMaximal μ S E f' x ^ p ∂μ) ^ (1 / p)
      ≤ (∫⁻ x, setAverageMaximal μ S E (fun y => |f' y| ^ (p / 2)) x ^ (2 : ℝ) ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hpt (by positivity)
    _ = ((∫⁻ x, setAverageMaximal μ S E (fun y => |f' y| ^ (p / 2)) x ^ (2 : ℝ) ∂μ) ^
          (1 / 2 : ℝ)) ^ (2 / p) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp
    _ ≤ (ENNReal.ofReal A * Nf ^ (p / 2)) ^ (2 / p) := ENNReal.rpow_le_rpow hMg h2p.le
    _ = ENNReal.ofReal (A ^ (2 / p)) * Nf := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h2p.le, ← ENNReal.rpow_mul,
          show p / 2 * (2 / p) = 1 by field_simp, ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg hA h2p.le]

/-- **Hölder for `p > 2`** (the strong estimate with power growth in p′). -/
theorem fixedPower : FixedPower := fun _ _ _ _ _ _ _ hp hA =>
  ⟨fun _ hf x => setAverageMaximal_le_rpow hf hp.le x, strongBound_rpow hp hA⟩

end Power

/-! ## Sparse moments and exponential integrability (the passage from strong L^p to sparse overlap)

The equivalence of moment growth and exponential integrability is the scalar statement of
`exists_lintegral_exp_le_of_eLpNorm_le` and `exists_eLpNorm_le_of_lintegral_exp_le`, applied
to `H = η h_G` on the shadow with `μ` restricted to it ("normalize `μ` on the shadow"). -/

section SparseOverlap

open Zygmund.Endpoint.Specification

variable {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}

/-- The overlap of a finite family of measurable sets is measurable. -/
theorem measurable_setOverlap {G : Set (Rectangle d)} (hG : G.Finite)
    (hS : ∀ R ∈ G, MeasurableSet (S R)) : Measurable (setOverlap S G) := by
  have := hG.fintype
  have h : setOverlap S G = fun x => ∑ R : G, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    funext x
    exact tsum_fintype _
  rw [h]
  exact Finset.measurable_sum _ fun R _ => measurable_const.indicator (hS R.1 R.2)

/-- The overlap vanishes off the shadow. -/
theorem setOverlap_eq_zero_of_notMem {G : Set (Rectangle d)} {x : Point d}
    (hx : x ∉ setShadow S G) : setOverlap S G x = 0 :=
  tsum_eq_zero_iff.2 fun R => indicator_of_notMem (fun h => hx (mem_iUnion.2 ⟨R, h⟩)) _

/-- The shadow of a finite family of sets of finite measure has finite measure. -/
theorem measure_setShadow_lt_top {G : Set (Rectangle d)} (hG : G.Finite)
    (hS : ∀ R ∈ G, μ (S R) ≠ ⊤) : μ (setShadow S G) < ⊤ := by
  have h : setShadow S G = ⋃ R ∈ G, S R := (biUnion_eq_iUnion G fun R _ => S R).symm
  rw [h]
  exact measure_biUnion_lt_top hG fun R hR => (hS R hR).lt_top

/-- The overlap of a finite family is at most its number of members. -/
theorem setOverlap_le_card {G : Set (Rectangle d)} (hG : G.Finite) (x : Point d) :
    setOverlap S G x ≤ Nat.card G := by
  have := hG.fintype
  calc setOverlap S G x ≤ ∑' _ : G, (1 : ℝ≥0∞) := by
        refine tsum_le_tsum fun R => ?_
        by_cases h : x ∈ S R.1 <;> simp [h]
    _ = Nat.card G := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Nat.card_eq_fintype_card]

/-- **Testing the sparse overlap** (first display in the proof of the passage from strong L^p to sparse overlap):
for a finite `η`-sparse `G ⊆ E` with sparse pieces `E_I ⊆ I`,
`η ∫ h_G |g| dμ = ∑_{I ∈ G} η μ(I) ⟨|g|⟩_I ≤ ∑_{I ∈ G} ∫_{E_I} M_{E,μ} g dμ
≤ ∫_{sh G} M_{E,μ} g dμ`, since `μ(E_I) ≥ η μ(I)`, `M_{E,μ} g ≥ ⟨|g|⟩_I` on `E_I` and the
pieces are disjoint. -/
theorem lintegral_mul_setOverlap_le {E G : Set (Rectangle d)} (hGE : G ⊆ E) (hG : G.Finite)
    (hS : ∀ R ∈ G, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) {eta : ℝ} (hsp : SetSparse μ S eta G)
    {g : Point d → ℝ} (hg : Measurable g) :
    ∫⁻ x, ENNReal.ofReal eta * setOverlap S G x * ENNReal.ofReal |g x| ∂μ ≤
      ∫⁻ x in setShadow S G, setAverageMaximal μ S E g x ∂μ := by
  obtain ⟨F, hF, hFd⟩ := hsp
  have := hG.to_subtype
  have hgm : Measurable fun y => ENNReal.ofReal |g y| :=
    (continuous_abs.measurable.comp hg).ennreal_ofReal
  have hexp : ∀ x, ENNReal.ofReal eta * setOverlap S G x * ENNReal.ofReal |g x| =
      ENNReal.ofReal eta * ∑' R : G, (S R.1).indicator (fun y => ENNReal.ofReal |g y|) x := by
    intro x
    rw [mul_assoc, setOverlap, ← ENNReal.tsum_mul_right]
    congr 1
    refine tsum_congr fun R => ?_
    by_cases hx : x ∈ S R.1
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  have hdisj : Pairwise fun R R' : G => AEDisjoint μ (F R.1) (F R'.1) := fun R R' hRR' =>
    (hFd R.2 R'.2 fun h => hRR' (Subtype.ext h)).aedisjoint
  calc ∫⁻ x, ENNReal.ofReal eta * setOverlap S G x * ENNReal.ofReal |g x| ∂μ
      = ∑' R : G, ENNReal.ofReal eta * ∫⁻ x in S R.1, ENNReal.ofReal |g x| ∂μ := by
        rw [lintegral_congr hexp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_tsum (f := fun (R : G) => (S R.1).indicator fun y => ENNReal.ofReal |g y|)
            fun R => (hgm.indicator (hS R.1 R.2).1).aemeasurable,
          ENNReal.tsum_mul_left]
        congr 1
        exact tsum_congr fun R => lintegral_indicator (hS R.1 R.2).1 _
    _ ≤ ∑' R : G, ∫⁻ x in F R.1, setAverageMaximal μ S E g x ∂μ := by
        refine tsum_le_tsum fun R => ?_
        obtain ⟨hFm, hFS, hFμ⟩ := hF R.1 R.2
        have hlow : ∀ x ∈ F R.1, (∫⁻ y in S R.1, ENNReal.ofReal |g y| ∂μ) / μ (S R.1) ≤
            setAverageMaximal μ S E g x := fun x hx =>
          le_iSup₂_of_le R.1 (hGE R.2) (le_iSup_of_le (hFS hx) le_rfl)
        have hcancel : μ (S R.1) * ((∫⁻ y in S R.1, ENNReal.ofReal |g y| ∂μ) / μ (S R.1)) =
            ∫⁻ y in S R.1, ENNReal.ofReal |g y| ∂μ :=
          ENNReal.mul_div_cancel' (fun h => by rw [Measure.restrict_eq_zero.2 h,
            lintegral_zero_measure]) fun h => absurd h (hS R.1 R.2).2
        calc ENNReal.ofReal eta * ∫⁻ x in S R.1, ENNReal.ofReal |g x| ∂μ
            = ENNReal.ofReal eta * μ (S R.1) *
                ((∫⁻ y in S R.1, ENNReal.ofReal |g y| ∂μ) / μ (S R.1)) := by
              rw [mul_assoc, hcancel]
          _ ≤ μ (F R.1) * ((∫⁻ y in S R.1, ENNReal.ofReal |g y| ∂μ) / μ (S R.1)) :=
              mul_le_mul' hFμ le_rfl
          _ = ∫⁻ _ in F R.1, (∫⁻ y in S R.1, ENNReal.ofReal |g y| ∂μ) / μ (S R.1) ∂μ := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ x in F R.1, setAverageMaximal μ S E g x ∂μ :=
              lintegral_mono_ae ((ae_restrict_mem₀ hFm).mono hlow)
    _ = ∫⁻ x in ⋃ R : G, F R.1, setAverageMaximal μ S E g x ∂μ :=
        (lintegral_iUnion₀ (s := fun R : G => F R.1) (fun R => (hF R.1 R.2).1) hdisj _).symm
    _ ≤ ∫⁻ x in setShadow S G, setAverageMaximal μ S E g x ∂μ :=
        lintegral_mono_set (iUnion_mono fun R : G => (hF R.1 R.2).2.1)

/-- **Strong bound to sparse moments** (the passage from strong L^p to sparse overlap). Test the overlap
`H = η h_G` against `g = H^{q-1}` (duality at the extremal function): with
`q' = q/(q-1) ∈ (1, 2]` and `(q')' = q`,
`∫ H^q = η ∫ h_G g ≤ ∫_{sh G} M g ≤ μ(sh G)^{1/q} ‖M g‖_{q'} ≤ μ(sh G)^{1/q} B q^β ‖g‖_{q'}`
and `‖g‖_{q'} = (∫ H^q)^{1/q'}`; since `∫ H^q < ∞`, this gives `‖H‖_q ≤ B q^β μ(sh G)^{1/q}`. -/
theorem fixedStrongOverlap : FixedStrongOverlap := by
  intro β B hβ m d μ S E _ hE _ hstrong eta _ _ G hGE hG hsp q hq
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hq1' : q - 1 ≠ 0 := by linarith
  set p : ℝ := q / (q - 1) with hpdef
  have hpq : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq1
  have hp0 : 0 < p := div_pos hq0 (by linarith)
  have hp1 : 1 < p := by
    rw [hpdef, lt_div_iff₀ (by linarith)]
    linarith
  have hp2 : p ≤ 2 := by
    rw [hpdef, div_le_iff₀ (by linarith)]
    linarith
  have hpp : p / (p - 1) = q := by
    rw [hpdef]
    field_simp
    ring
  have hexp1 : 1 / p + 1 / q = 1 := by
    rw [hpdef]
    field_simp
    ring
  have hSG : ∀ R ∈ G, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤ := fun R hR => hE R (hGE hR)
  have := hG.to_subtype
  have hsh : MeasurableSet (setShadow S G) :=
    MeasurableSet.iUnion fun R : G => (hSG R.1 R.2).1
  have hshfin : μ (setShadow S G) ≠ ⊤ :=
    (measure_setShadow_lt_top hG fun R hR => (hSG R hR).2).ne
  -- The overlap `H = η h_G`: measurable, bounded and supported on the shadow.
  set H : Point d → ℝ≥0∞ := fun x => ENNReal.ofReal eta * setOverlap S G x with hHdef
  have hH : Measurable H := (measurable_setOverlap hG fun R hR => (hSG R hR).1).const_mul _
  have hHfin : ∀ x, H x ≠ ⊤ := fun x => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top (Nat.card G)))
    (mul_le_mul' le_rfl (setOverlap_le_card hG x))
  have hHq_le : ∀ x, H x ^ q ≤ (setShadow S G).indicator
      (fun _ => (ENNReal.ofReal eta * Nat.card G) ^ q) x := by
    intro x
    by_cases hx : x ∈ setShadow S G
    · rw [indicator_of_mem hx]
      exact ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (setOverlap_le_card hG x)) hq0.le
    · rw [indicator_of_notMem hx, hHdef]
      simp only [setOverlap_eq_zero_of_notMem hx, mul_zero, ENNReal.zero_rpow_of_pos hq0,
        le_refl]
  have hIfin : ∫⁻ x, H x ^ q ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hHq_le)
    rw [lintegral_indicator_const hsh]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))) hshfin
  -- The test function `g = H^{q-1}`.
  set g : Point d → ℝ := fun x => (H x ^ (q - 1)).toReal with hgdef
  have hg : Measurable g := (hH.pow_const _).ennreal_toReal
  have hgabs : ∀ x, ENNReal.ofReal |g x| = H x ^ (q - 1) := fun x => by
    rw [hgdef, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by linarith) (hHfin x))]
  have hI : ∫⁻ x, H x ^ q ∂μ = ∫⁻ x, H x * ENNReal.ofReal |g x| ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [hgabs]
    rcases eq_or_ne (H x) 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_pos hq0, zero_mul]
    · conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [ENNReal.rpow_add _ _ h0 (hHfin x), ENNReal.rpow_one]
  have hgnorm : eLpNorm g (ENNReal.ofReal p) μ = (∫⁻ x, H x ^ q ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, hgabs, ← ENNReal.rpow_mul]
    congr 1
    rw [hpdef]
    field_simp
  -- The strong bound at `p = q'`, whose conjugate exponent is `q`.
  have hSB := hstrong p hp1 hp2 g hg.aemeasurable
  rw [hpp, hgnorm] at hSB
  have hMg : AEStronglyMeasurable (setAverageMaximal μ S E g) μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hIfin)) hSB)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hMg,
    ENNReal.toReal_ofReal hp0.le] at hSB
  simp only [eNorm_eq_self] at hSB
  -- Hölder's inequality on the shadow.
  have hHold : ∫⁻ x in setShadow S G, setAverageMaximal μ S E g x ∂μ ≤
      μ (setShadow S G) ^ (1 / q) * (∫⁻ x, setAverageMaximal μ S E g x ^ p ∂μ) ^ (1 / p) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (setShadow S G)) hpq
      (f := fun _ => 1) (g := setAverageMaximal μ S E g) aemeasurable_const
      hMg.aemeasurable.restrict
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ] at h
    exact h.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (lintegral_mono' Measure.restrict_le_self le_rfl) (by positivity)))
  have key : ∫⁻ x, H x ^ q ∂μ ≤ μ (setShadow S G) ^ (1 / q) *
      (ENNReal.ofReal (B * q ^ β) * (∫⁻ x, H x ^ q ∂μ) ^ (1 / p)) :=
    calc ∫⁻ x, H x ^ q ∂μ = ∫⁻ x, H x * ENNReal.ofReal |g x| ∂μ := hI
      _ ≤ ∫⁻ x in setShadow S G, setAverageMaximal μ S E g x ∂μ :=
          lintegral_mul_setOverlap_le hGE hG hSG hsp hg
      _ ≤ μ (setShadow S G) ^ (1 / q) * (∫⁻ x, setAverageMaximal μ S E g x ^ p ∂μ) ^ (1 / p) :=
          hHold
      _ ≤ _ := mul_le_mul' le_rfl hSB
  -- Divide by `(∫ H^q)^{1/p}`.
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
    hH.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  simp only [eNorm_eq_self]
  rcases eq_or_ne (∫⁻ x, H x ^ q ∂μ) 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  have hIp0 : (∫⁻ x, H x ^ q ∂μ) ^ (1 / p) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hIfin).ne'
  have hIpt : (∫⁻ x, H x ^ q ∂μ) ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hIfin
  refine (ENNReal.mul_le_mul_iff_right hIp0 hIpt).1 ?_
  calc (∫⁻ x, H x ^ q ∂μ) ^ (1 / p) * (∫⁻ x, H x ^ q ∂μ) ^ (1 / q)
      = ∫⁻ x, H x ^ q ∂μ := by
        rw [← ENNReal.rpow_add _ _ h0 hIfin, hexp1, ENNReal.rpow_one]
    _ ≤ _ := key
    _ = (∫⁻ x, H x ^ q ∂μ) ^ (1 / p) *
          (ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)) := by ring

/-- **Moments to exponential integrability** (the passage from strong L^p to sparse overlap, first half of the
equivalence). With `μ` restricted to the shadow, the moment bound for `H = η h_G` gives
exponential integrability through the Chebyshev tail `P(H > t) ≤ e^{-q}`,
`q = (t/(eB))^{1/β}`, integrated in `t`. -/
theorem sparseMomentsExponential : SparseMomentsExponential := by
  intro β B hβ
  obtain ⟨c, hc, C, hC⟩ := exists_lintegral_exp_le_of_eLpNorm_le.{0} hβ B
  refine ⟨c, C, hc, fun m d μ S E hE eta _ hmom G hGE hG hsp => ?_⟩
  have hSG : ∀ R ∈ G, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤ := fun R hR => hE R (hGE hR)
  have hH : Measurable fun x => ENNReal.ofReal eta * setOverlap S G x :=
    (measurable_setOverlap hG fun R hR => (hSG R hR).1).const_mul _
  have huniv : (μ.restrict (setShadow S G)) univ = μ (setShadow S G) :=
    Measure.restrict_apply_univ _
  have h := hC (μ.restrict (setShadow S G)) (fun x => ENNReal.ofReal eta * setOverlap S G x)
    (by rw [huniv]; exact (measure_setShadow_lt_top hG fun R hR => (hSG R hR).2).ne)
    hH.aemeasurable (fun q hq => by
      rw [huniv]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hmom G hGE hG hsp q hq))
  rw [huniv] at h
  exact h

/-- **Exponential integrability to moments** (the passage from strong L^p to sparse overlap, second half of the
equivalence), from `u^{βq} ≤ (βq/e)^{βq} e^u` applied to `u = c H^{1/β}`. The overlap
vanishes off the shadow, so its `L^q(μ)` norm is computed on the shadow. -/
theorem sparseExponentialMoments : SparseExponentialMoments := by
  intro β c C hβ hc
  obtain ⟨B, hB⟩ := exists_eLpNorm_le_of_lintegral_exp_le.{0} hβ hc C
  refine ⟨B, fun m d μ S E hE eta _ hexp G hGE hG hsp q hq => ?_⟩
  have hSG : ∀ R ∈ G, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤ := fun R hR => hE R (hGE hR)
  have hH : Measurable fun x => ENNReal.ofReal eta * setOverlap S G x :=
    (measurable_setOverlap hG fun R hR => (hSG R hR).1).const_mul _
  have huniv : (μ.restrict (setShadow S G)) univ = μ (setShadow S G) :=
    Measure.restrict_apply_univ _
  have h := hB (μ.restrict (setShadow S G)) (fun x => ENNReal.ofReal eta * setOverlap S G x)
    hH.aemeasurable (by rw [huniv]; exact hexp G hGE hG hsp) q hq
  have hsupp : (Function.support fun x => ENNReal.ofReal eta * setOverlap S G x) ⊆
      setShadow S G := by
    intro x hx
    by_contra hxs
    exact hx (by simp only [setOverlap_eq_zero_of_notMem hxs, mul_zero])
  rw [huniv, eLpNorm_restrict_eq_of_support_subset hH.aestronglyMeasurable hsupp] at h
  exact h

end SparseOverlap

/-! ## From the endpoint to the strong bound

The layer-cake formula `lintegral_rpow_eq_lintegral_meas_lt` and the dilation
`lintegral_Ioi_comp_mul_left` on `(0, ∞)` are those of
`Zygmund.FixedFamily.Coefficients`, and the a.e. measurability of the maximal
function, `aemeasurable_setAverageMaximal`, is that of
`Zygmund.FixedFamily.Selection`. -/

section EndpointToStrong

open Zygmund.Endpoint.Specification

variable {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
  {E : Set (Rectangle d)}

/-- On `{|f| > s}`, `|f| ≤ s^{1-p} |f|^p` for `s > 0` and `p ≥ 1`. -/
theorem abs_indicator_le_rpow_mul {X : Type*} {f : X → ℝ} {s p : ℝ} (hs : 0 < s) (hp : 1 ≤ p)
    (y : X) : |{y | s < |f y|}.indicator f y| ≤ s ^ (1 - p) * |f y| ^ p := by
  by_cases hy : y ∈ {y | s < |f y|}
  · rw [indicator_of_mem hy]
    have hy : s < |f y| := hy
    have ha : 0 < |f y| := hs.trans hy
    have hsplit : |f y| ^ p = |f y| * |f y| ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add ha, Real.rpow_one]
    have hlow : s ^ (p - 1) ≤ |f y| ^ (p - 1) := Real.rpow_le_rpow hs.le hy.le (by linarith)
    have hone : s ^ (1 - p) * s ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hs, show 1 - p + (p - 1) = 0 by ring, Real.rpow_zero]
    rw [hsplit]
    calc |f y| = |f y| * (s ^ (1 - p) * s ^ (p - 1)) := by rw [hone, mul_one]
      _ ≤ |f y| * (s ^ (1 - p) * |f y| ^ (p - 1)) := by gcongr
      _ = _ := by ring
  · rw [indicator_of_notMem hy, abs_zero]
    positivity

/-- **Truncation** (first step of the passage from the endpoint to strong L^p): the averages of
`f 1_{|f| ≤ s}` are at most `s`, so `M f ≤ M(f 1_{|f| > s}) + s`. -/
theorem setAverageMaximal_le_truncation_add {f : Point d → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (x : Point d) :
    setAverageMaximal μ S E f x ≤
      setAverageMaximal μ S E ({y | s < |f y|}.indicator f) x + ENNReal.ofReal s := by
  refine iSup₂_le fun R hR => iSup_le fun hx => ?_
  have hpt : ∀ y, ENNReal.ofReal |f y| ≤
      ENNReal.ofReal |{y | s < |f y|}.indicator f y| + ENNReal.ofReal s := by
    intro y
    rw [← ENNReal.ofReal_add (abs_nonneg _) hs]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hy : y ∈ {y | s < |f y|}
    · rw [indicator_of_mem hy]
      linarith
    · rw [indicator_of_notMem hy, abs_zero, zero_add]
      exact not_lt.1 hy
  have hint : ∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ ≤
      ∫⁻ y in S R, ENNReal.ofReal |{y | s < |f y|}.indicator f y| ∂μ +
        ENNReal.ofReal s * μ (S R) :=
    calc ∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ
        ≤ ∫⁻ y in S R, (ENNReal.ofReal |{y | s < |f y|}.indicator f y| + ENNReal.ofReal s) ∂μ :=
          lintegral_mono hpt
      _ = _ := by rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  calc (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)
      ≤ (∫⁻ y in S R, ENNReal.ofReal |{y | s < |f y|}.indicator f y| ∂μ +
          ENNReal.ofReal s * μ (S R)) / μ (S R) := ENNReal.div_le_div_right hint _
    _ = (∫⁻ y in S R, ENNReal.ofReal |{y | s < |f y|}.indicator f y| ∂μ) / μ (S R) +
          ENNReal.ofReal s * μ (S R) / μ (S R) := ENNReal.add_div
    _ ≤ setAverageMaximal μ S E ({y | s < |f y|}.indicator f) x + ENNReal.ofReal s :=
        add_le_add (le_iSup₂_of_le R hR (le_iSup_of_le hx le_rfl))
          (ENNReal.div_le_of_le_mul le_rfl)

/-- **The substitution `t = 2a u`** in the passage from the endpoint to strong L^p: for `a ≥ 0`, `1 < p ≤ 2`
and `Φ(v) = v [log(e+v)]^α`,
`∫_{0<t<2a} Φ(2a/t) p t^{p-1} dt = p (2a)^p ∫_0^1 u^{p-2} [log(e+1/u)]^α du
  ≤ p 2^p · 2^α (2^α + Γ(α+1)) (p-1)^{-(α+1)} a^p`. -/
theorem lintegral_Ioi_logPowerOrlicz_le {α p a : ℝ} (hα : 0 ≤ α) (hp : 1 < p) (hp2 : p ≤ 2)
    (ha : 0 ≤ a) :
    ∫⁻ t in Ioi 0, {t : ℝ | t < 2 * a}.indicator
        (fun t => ENNReal.ofReal (logPowerOrlicz α (2 * a / t)) *
          ENNReal.ofReal (p * t ^ (p - 1))) t ≤
      ENNReal.ofReal (p * 2 ^ p * (2 ^ α * (2 ^ α + Real.Gamma (α + 1)) *
        (p - 1) ^ (-(α + 1)))) * ENNReal.ofReal (a ^ p) := by
  rcases ha.eq_or_lt with rfl | ha
  · calc _ = ∫⁻ _ in Ioi (0 : ℝ), (0 : ℝ≥0∞) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          refine indicator_of_notMem ?_ _
          show ¬ t < 2 * 0
          have : (0 : ℝ) < t := ht
          linarith
      _ = 0 := lintegral_zero
      _ ≤ _ := zero_le
  set b : ℝ := 2 * a with hb
  have hb0 : 0 < b := by positivity
  have hp0 : 0 < p := by linarith
  set G : ℝ → ℝ≥0∞ := {t : ℝ | t < b}.indicator
    (fun t => ENNReal.ofReal (logPowerOrlicz α (b / t)) * ENNReal.ofReal (p * t ^ (p - 1)))
    with hGdef
  have hGm : Measurable G := by
    refine Measurable.indicator ?_ (measurableSet_lt measurable_id measurable_const)
    unfold logPowerOrlicz
    fun_prop
  -- `∫ G = b ∫ G(b u) du`.
  have hscale : ∫⁻ t in Ioi 0, G t = ENNReal.ofReal b * ∫⁻ u in Ioi 0, G (b * u) := by
    rw [lintegral_Ioi_comp_mul_left hb0 hGm, ← mul_assoc, ← ENNReal.ofReal_mul hb0.le,
      mul_inv_cancel₀ hb0.ne', ENNReal.ofReal_one, one_mul]
  -- After the substitution, the integrand is `p b^{p-1} 1_{u<1} u^{p-2} [log(e+1/u)]^α`.
  have hpt : ∀ u : ℝ, 0 < u → G (b * u) = (Iio 1).indicator (fun u =>
      ENNReal.ofReal (p * b ^ (p - 1)) *
        ENNReal.ofReal (u ^ (p - 2) * Real.log (Real.exp 1 + 1 / u) ^ α)) u := by
    intro u hu
    by_cases hu1 : u < 1
    · have hmem : b * u ∈ {t : ℝ | t < b} := by
        show b * u < b
        nlinarith
      have hlog : 0 ≤ Real.log (Real.exp 1 + b / (b * u)) := by
        refine Real.log_nonneg ?_
        have h1 := Real.add_one_le_exp 1
        have h2 : 0 ≤ b / (b * u) := by positivity
        linarith
      rw [hGdef, indicator_of_mem hmem, indicator_of_mem (show u ∈ Iio 1 from hu1),
        ← ENNReal.ofReal_mul (show 0 ≤ logPowerOrlicz α (b / (b * u)) from
          mul_nonneg (by positivity) (Real.rpow_nonneg hlog _)),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hbu : b / (b * u) = 1 / u := by field_simp
      have hu2 : u ^ (p - 2) = u ^ (p - 1) / u := by
        rw [show p - 2 = p - 1 - 1 by ring, Real.rpow_sub_one hu.ne']
      rw [logPowerOrlicz, hbu, Real.mul_rpow hb0.le hu.le, hu2]
      field_simp
    · have hmem : b * u ∉ {t : ℝ | t < b} := by
        show ¬ b * u < b
        nlinarith
      rw [hGdef, indicator_of_notMem hmem, indicator_of_notMem (show u ∉ Iio 1 from hu1)]
  have hbp : b * (p * b ^ (p - 1)) = p * 2 ^ p * a ^ p := by
    rw [Real.rpow_sub_one hb0.ne', hb, Real.mul_rpow (by norm_num) ha.le]
    field_simp
  calc ∫⁻ t in Ioi 0, G t
      = ENNReal.ofReal b * ∫⁻ u in Ioi 0, (Iio 1).indicator (fun u =>
          ENNReal.ofReal (p * b ^ (p - 1)) *
            ENNReal.ofReal (u ^ (p - 2) * Real.log (Real.exp 1 + 1 / u) ^ α)) u := by
        rw [hscale]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact hpt u hu
    _ = ENNReal.ofReal b * (ENNReal.ofReal (p * b ^ (p - 1)) * ∫⁻ u in Ioc 0 1,
          ENNReal.ofReal (u ^ (p - 2) * Real.log (Real.exp 1 + 1 / u) ^ α)) := by
        congr 1
        rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          show Iio (1 : ℝ) ∩ Ioi 0 = Ioo 0 1 by ext u; simp [and_comm],
          Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal b * (ENNReal.ofReal (p * b ^ (p - 1)) *
          ENNReal.ofReal (2 ^ α * (2 ^ α + Real.Gamma (α + 1)) * (p - 1) ^ (-(α + 1)))) := by
        gcongr
        exact lintegral_Ioc_rpow_mul_log_rpow_le hα hp hp2
    _ = _ := by
        have hK : 0 ≤ 2 ^ α * (2 ^ α + Real.Gamma (α + 1)) * (p - 1) ^ (-(α + 1)) := by
          have := Real.Gamma_pos_of_pos (show 0 < α + 1 by linarith)
          positivity
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hb0.le,
          ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, hbp]
        congr 1
        ring

/-- **Endpoint to strong bound** (the passage from the endpoint to strong L^p). For `f ≥ 0` and `1 < p ≤ 2`,
the endpoint applied to `f 1_{f > t/2}` gives
`μ{M f > t} ≤ C ∫_{f > t/2} (2f/t) [log(e + 2f/t)]^α dμ`. Multiplying by `p t^{p-1}`,
integrating (layer cake and Tonelli) and substituting `t = 2 f(x) u` give
`‖M f‖_p^p ≤ C p 2^p ‖f‖_p^p ∫_0^1 u^{p-2} [log(e+1/u)]^α du
  ≲_α C (p-1)^{-(α+1)} ‖f‖_p^p`; take `p`th roots. The constant is
`C' = max(8 max(C, 1) 2^α (2^α + Γ(α+1)), 1)`. -/
theorem fixedEndpointStrong : FixedEndpointStrong := by
  intro α C hα
  have hΓ := Real.Gamma_pos_of_pos (show 0 < α + 1 by linarith)
  set K : ℝ := 2 ^ α * (2 ^ α + Real.Gamma (α + 1)) with hKdef
  have hK : 0 < K := by positivity
  refine ⟨max (8 * max C 1 * K) 1, fun m d μ S E hμ hE hexh hend p hp1 hp2 f hf => ?_⟩
  have := hμ
  set C' : ℝ := max (8 * max C 1 * K) 1 with hC'
  have hp0 : 0 < p := by linarith
  have hs : 0 < p - 1 := by linarith
  set P : ℝ := (p / (p - 1)) ^ (α + 1) with hPdef
  have hP1 : 1 ≤ P := Real.one_le_rpow (by rw [le_div_iff₀ hs]; linarith) (by linarith)
  have hC'1 : 1 ≤ C' := le_max_right _ _
  -- Reduce to a measurable representative.
  rw [setAverageMaximal_congr_ae hf.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  have hg : Measurable (hf.mk f) := hf.measurable_mk
  generalize hf.mk f = g at hg ⊢
  set A : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (|g x| ^ p) ∂μ with hAdef
  have hNfA : eLpNorm g (ENNReal.ofReal p) μ = A ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, hAdef]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  rw [hNfA]
  by_cases hA : A = ⊤
  · rw [hA, ENNReal.top_rpow_of_pos (by positivity),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by nlinarith)).ne']
    exact le_top
  -- The truncations `g 1_{|g| > t/2}` are integrable.
  have hloc : ∀ t : ℝ, 0 < t → LocallyIntegrable ({y | t / 2 < |g y|}.indicator g) μ := by
    intro t ht
    have hm : Measurable ({y | t / 2 < |g y|}.indicator g) :=
      hg.indicator (measurableSet_lt measurable_const (continuous_abs.measurable.comp hg))
    refine Integrable.locallyIntegrable ⟨hm.aestronglyMeasurable, ?_⟩
    show ∫⁻ x, ‖{y | t / 2 < |g y|}.indicator g x‖ₑ ∂μ < ⊤
    calc ∫⁻ x, ‖{y | t / 2 < |g y|}.indicator g x‖ₑ ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal ((t / 2) ^ (1 - p)) * ENNReal.ofReal (|g x| ^ p) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (abs_indicator_le_rpow_mul (by positivity) hp1.le x)
      _ = ENNReal.ofReal ((t / 2) ^ (1 - p)) * A :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hA)
  -- The distribution bound, from the truncation and the endpoint estimate.
  have hdist : ∀ t : ℝ, 0 < t → μ {x | ENNReal.ofReal t < setAverageMaximal μ S E g x} ≤
      ENNReal.ofReal C * ∫⁻ x, {t' : ℝ | t' < 2 * |g x|}.indicator
        (fun t' => ENNReal.ofReal (logPowerOrlicz α (2 * |g x| / t'))) t ∂μ := by
    intro t ht
    have hsub : {x | ENNReal.ofReal t < setAverageMaximal μ S E g x} ⊆
        {x | ENNReal.ofReal (t / 2) <
          setAverageMaximal μ S E ({y | t / 2 < |g y|}.indicator g) x} := by
      intro x hx
      have h1 := setAverageMaximal_le_truncation_add (μ := μ) (S := S) (E := E) (f := g)
        (s := t / 2) (by positivity) x
      show ENNReal.ofReal (t / 2) < setAverageMaximal μ S E ({y | t / 2 < |g y|}.indicator g) x
      refine lt_of_not_ge fun h2 => ?_
      have hx' : ENNReal.ofReal t < setAverageMaximal μ S E g x := hx
      refine (not_lt.2 ?_) hx'
      calc setAverageMaximal μ S E g x
          ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := h1.trans (add_le_add_left h2 _)
        _ = ENNReal.ofReal t := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
    refine (measure_mono hsub).trans ((hend _ (hloc t ht) (t / 2) (by positivity)).trans
      (le_of_eq ?_))
    congr 1
    refine lintegral_congr fun x => ?_
    by_cases hx : t / 2 < |g x|
    · have hx' : t < 2 * |g x| := by linarith
      rw [indicator_of_mem (show x ∈ {y | t / 2 < |g y|} from hx),
        indicator_of_mem (show t ∈ {t' : ℝ | t' < 2 * |g x|} from hx')]
      congr 2
      field_simp
    · have hx' : ¬ t < 2 * |g x| := by linarith
      rw [indicator_of_notMem (show x ∉ {y | t / 2 < |g y|} from hx),
        indicator_of_notMem (show t ∉ {t' : ℝ | t' < 2 * |g x|} from hx')]
      simp [logPowerOrlicz]
  -- Layer cake for `M g`, through a measurable representative.
  have hMae := aemeasurable_setAverageMaximal (fun R hR => (hE R hR).1) hexh g
  have hlayer : ∫⁻ x, setAverageMaximal μ S E g x ^ p ∂μ =
      ∫⁻ t in Ioi 0, μ {x | ENNReal.ofReal t < setAverageMaximal μ S E g x} *
        ENNReal.ofReal (p * t ^ (p - 1)) := by
    rw [lintegral_congr_ae (hMae.ae_eq_mk.mono fun x hx => by rw [hx]),
      lintegral_rpow_eq_lintegral_meas_lt hMae.measurable_mk hp0]
    refine lintegral_congr fun t => ?_
    congr 1
    apply measure_congr
    filter_upwards [hMae.ae_eq_mk] with x hx
    rw [hx]
  -- The joint integrand of the Tonelli step.
  have hJm : AEMeasurable (Function.uncurry fun (t : ℝ) (x : Point d) =>
      {t' : ℝ | t' < 2 * |g x|}.indicator (fun t' =>
        ENNReal.ofReal (logPowerOrlicz α (2 * |g x| / t')) *
          ENNReal.ofReal (p * t' ^ (p - 1))) t) ((volume.restrict (Ioi 0)).prod μ) := by
    have h : (Function.uncurry fun (t : ℝ) (x : Point d) =>
        {t' : ℝ | t' < 2 * |g x|}.indicator (fun t' =>
          ENNReal.ofReal (logPowerOrlicz α (2 * |g x| / t')) *
            ENNReal.ofReal (p * t' ^ (p - 1))) t) =
        {z : ℝ × Point d | z.1 < 2 * |g z.2|}.indicator (fun z =>
          ENNReal.ofReal (logPowerOrlicz α (2 * |g z.2| / z.1)) *
            ENNReal.ofReal (p * z.1 ^ (p - 1))) := by
      ext z
      simp [Function.uncurry, indicator]
    rw [h]
    refine (Measurable.indicator ?_ (measurableSet_lt measurable_fst ?_)).aemeasurable
    · unfold logPowerOrlicz
      fun_prop
    · fun_prop
  have hI : ∫⁻ x, setAverageMaximal μ S E g x ^ p ∂μ ≤
      ENNReal.ofReal C * (ENNReal.ofReal (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1)))) * A) := by
    rw [hlayer]
    calc ∫⁻ t in Ioi 0, μ {x | ENNReal.ofReal t < setAverageMaximal μ S E g x} *
          ENNReal.ofReal (p * t ^ (p - 1))
        ≤ ∫⁻ t in Ioi 0, (ENNReal.ofReal C * ∫⁻ x, {t' : ℝ | t' < 2 * |g x|}.indicator
            (fun t' => ENNReal.ofReal (logPowerOrlicz α (2 * |g x| / t'))) t ∂μ) *
              ENNReal.ofReal (p * t ^ (p - 1)) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht => mul_le_mul' (hdist t ht) le_rfl
      _ = ENNReal.ofReal C * ∫⁻ t in Ioi 0, ∫⁻ x, {t' : ℝ | t' < 2 * |g x|}.indicator
            (fun t' => ENNReal.ofReal (logPowerOrlicz α (2 * |g x| / t')) *
              ENNReal.ofReal (p * t' ^ (p - 1))) t ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun t => ?_
          rw [mul_assoc, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine lintegral_congr fun x => ?_
          by_cases ht : t < 2 * |g x|
          · rw [indicator_of_mem (show t ∈ {t' : ℝ | t' < 2 * |g x|} from ht),
              indicator_of_mem (show t ∈ {t' : ℝ | t' < 2 * |g x|} from ht)]
          · rw [indicator_of_notMem (show t ∉ {t' : ℝ | t' < 2 * |g x|} from ht),
              indicator_of_notMem (show t ∉ {t' : ℝ | t' < 2 * |g x|} from ht), zero_mul]
      _ = ENNReal.ofReal C * ∫⁻ x, (∫⁻ t in Ioi 0, {t' : ℝ | t' < 2 * |g x|}.indicator
            (fun t' => ENNReal.ofReal (logPowerOrlicz α (2 * |g x| / t')) *
              ENNReal.ofReal (p * t' ^ (p - 1))) t) ∂μ := by
          rw [lintegral_lintegral_swap hJm]
      _ ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1)))) *
            ENNReal.ofReal (|g x| ^ p) ∂μ := by
          gcongr with x
          exact lintegral_Ioi_logPowerOrlicz_le hα hp1 hp2 (abs_nonneg (g x))
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- The constant.
  have h2p : (2 : ℝ) ^ p ≤ 4 := by
    calc (2 : ℝ) ^ p ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
      _ = 4 := by rw [Real.rpow_two]; norm_num
  have hpp8 : p * 2 ^ p ≤ 8 := by
    have := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) p
    nlinarith
  have hQP : (p - 1) ^ (-(α + 1)) ≤ P := by
    rw [Real.rpow_neg hs.le, ← Real.inv_rpow hs.le, hPdef]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  have hreal : max C 1 * (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1)))) ≤ C' * P := by
    have hQ0 : 0 ≤ (p - 1) ^ (-(α + 1)) := Real.rpow_nonneg hs.le _
    calc max C 1 * (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1))))
        ≤ max C 1 * (8 * (K * P)) := by
          have hm1 : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
          gcongr
      _ = 8 * max C 1 * K * P := by ring
      _ ≤ C' * P := by
          gcongr
          exact le_max_left _ _
  have hconst : (ENNReal.ofReal C * ENNReal.ofReal (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1))))) ^
      (1 / p) ≤ ENNReal.ofReal (C' * P) := by
    have hone : 1 ≤ ENNReal.ofReal (C' * P) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    calc _ ≤ ENNReal.ofReal (C' * P) ^ (1 / p) := by
          refine ENNReal.rpow_le_rpow ?_ (by positivity)
          calc ENNReal.ofReal C * ENNReal.ofReal (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1))))
              ≤ ENNReal.ofReal (max C 1) *
                  ENNReal.ofReal (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1)))) :=
                mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
            _ = ENNReal.ofReal (max C 1 * (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1))))) :=
                (ENNReal.ofReal_mul (le_trans zero_le_one (le_max_right _ _))).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal (C' * P) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le hone (by rw [div_le_one hp0]; linarith)
      _ = _ := ENNReal.rpow_one _
  -- Take `p`th roots.
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
    hMae.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  calc (∫⁻ x, setAverageMaximal μ S E g x ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal C * (ENNReal.ofReal (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1)))) * A)) ^
          (1 / p) := ENNReal.rpow_le_rpow hI (by positivity)
    _ = (ENNReal.ofReal C * ENNReal.ofReal (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1))))) ^ (1 / p) *
          A ^ (1 / p) := by
        rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    _ ≤ ENNReal.ofReal (C' * P) * A ^ (1 / p) := mul_le_mul' hconst le_rfl

end EndpointToStrong

end

end Zygmund.DyadicFamilies.FixedFamily
