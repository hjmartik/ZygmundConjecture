module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Zygmund.FixedFamily.Selection

/-!
# The coefficient inequality and half-sparse moments to the strong bound

This file proves the coefficient estimate from sparse overlap (`fixedCoefficients`) and
the strong bound from sparse overlap (`fixedOverlapStrong`).

The first part collects the one-variable integration steps in the proof of
the coefficient estimate from sparse overlap. Throughout, `q > 0` and `dν(t) = q t^{q-1} dt` on `(0, ∞)`; all
integrals are lower Lebesgue integrals of `ℝ≥0∞`-valued functions.

* `lintegral_Ioi_indicator_Iio_rpow`, `lintegral_Ioi_indicator_lt_rpow`: the layer-cake
  identity `∫_0^c q t^{q-1} dt = c^q`, also for `c = ∞`.
* `lintegral_Ioi_comp_mul_left_weight`: the dilation `s = b t` in `∫ g(b t) dν(t)`, which
  produces the factor `b^{-q}`.
* `lintegral_rpow_lintegral_le_of_slice`: Minkowski's integral inequality in `L^p`, `p > 1`,
  when the slice norms are bounded by `r(y) W^{1/p}` with `0 < r < ∞`.
* `minkowski_coefficient_step` (and its `2q`-th power `lintegral_Ioi_rpow_lintegral_Ioc_le`):
  `‖∫_0^1 V(t u)^{1/(2q)} du‖_{L^{2q}(ν)} ≤ 2 (∫ V dν)^{1/(2q)}`, from the slice norms
  `u^{-1/2} (∫ V dν)^{1/(2q)}` (substitution `s = t u`) and `∫_0^1 u^{-1/2} du = 2`.
* `lintegral_rpow_eq_lintegral_meas_lt`: the layer-cake formula `∫ H^q dμ = ∫ μ{H > t} dν(t)`.
* `lintegral_rpow_le_of_distribution`: integration of the distribution bound
  `μ{H > D t} ≤ V(t) + (K ∫_0^1 V(t u)^{1/(2q)} du)^{2q}` into
  `∫ H^q dμ ≤ D^q (1 + (2K)^{2q}) ∫ V dν`.

The second part follows the proof of the passage from sparse overlap to strong L^p.

* `coefficient_distribution_le`: with `H = ∑_I c_I 1_I`, `G_s = {I : c_I > s}` and
  `V(s) = ∑_{I ∈ G_s} μ(I)`, Chebyshev's inequality at `2q`, Minkowski's integral inequality
  and the moment bound at `2q` give
  `μ{H > D t} ≤ V(t) + (B (2q)^β / D ∫_0^1 V(t u)^{1/(2q)} du)^{2q}`.
* `coefficient_lintegral_le` and `fixedCoefficients`: with `D = 2 B (2q)^β`, integration
  gives `D^{-q} ‖H‖_q^q ≤ 2 ∑_I c_I^q μ(I)`.
* `sum_measure_mul_average_rpow_le`: the discrete duality with `q = p'`.
* `lintegral_setAverageMaximal_finite_rpow_le`: for a finite subfamily ordered by
  decreasing averages, the ordered selection and the level-set integration give
  `‖M_{F,μ} f‖_p^p ≤ K ∑_{I ∈ G} μ(I) (⟨f⟩_I^μ)^p`.
* `fixedOverlapStrong`: the exhaustion by finite subfamilies.
-/

public section

namespace Zygmund.DyadicFamilies.FixedFamily

open MeasureTheory Set
open scoped ENNReal

/-- The layer-cake identity for a power: `∫_0^c q s^{q-1} ds = c^q` for real `c ≥ 0`. -/
theorem lintegral_Ioi_indicator_Iio_rpow {q : ℝ} (hq : 0 < q) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ s in Ioi 0, (Iio c).indicator (fun s => ENNReal.ofReal (q * s ^ (q - 1))) s
      = ENNReal.ofReal (c ^ q) := by
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio c ∩ Ioi 0 = Ioo 0 c := by
    ext s; simp [and_comm]
  rw [hset, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun s : ℝ => q * s ^ (q - 1)) (Ioc 0 c) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c)
      (by linarith : (-1 : ℝ) < q - 1)).const_mul q
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hc).1 this
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 c)] fun s : ℝ => q * s ^ (q - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg hq.le (Real.rpow_nonneg hs.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  congr 1
  rw [sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
  field_simp

/-- The layer-cake identity in `ℝ≥0∞`: `∫_{t>0, t<c} q t^{q-1} dt = c^q` for every
`c ∈ [0, ∞]`. -/
theorem lintegral_Ioi_indicator_lt_rpow {q : ℝ} (hq : 0 < q) (c : ℝ≥0∞) :
    ∫⁻ t in Ioi 0, {t : ℝ | ENNReal.ofReal t < c}.indicator
        (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t = c ^ q := by
  set g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (q * t ^ (q - 1)) with hg
  rcases eq_or_ne c ⊤ with rfl | hc
  · rw [ENNReal.top_rpow_of_pos hq]
    have hset : {t : ℝ | ENNReal.ofReal t < ⊤} = univ := by
      ext t; simp
    rw [hset, indicator_univ]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    set R : ℝ := (r : ℝ) ^ q⁻¹ with hR
    have hR0 : 0 ≤ R := Real.rpow_nonneg r.2 _
    have hRq : R ^ q = r := Real.rpow_inv_rpow r.2 hq.ne'
    calc (r : ℝ≥0∞) = ENNReal.ofReal (R ^ q) := by rw [hRq, ENNReal.ofReal_coe_nnreal]
      _ = ∫⁻ s in Ioi 0, (Iio R).indicator g s := (lintegral_Ioi_indicator_Iio_rpow hq hR0).symm
      _ ≤ ∫⁻ s in Ioi 0, g s := lintegral_mono (indicator_le_self _ _)
  · have hc' : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc).symm
    rw [hc', ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le,
      ← lintegral_Ioi_indicator_Iio_rpow hq ENNReal.toReal_nonneg]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp [indicator, hg, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt ht)]

/-- Dilation on `(0, ∞)`: `∫_{t>0} g(b t) dt = b⁻¹ ∫_{s>0} g(s) ds` for `b > 0`. -/
theorem lintegral_Ioi_comp_mul_left {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t in Ioi 0, g (b * t) = ENNReal.ofReal b⁻¹ * ∫⁻ s in Ioi 0, g s := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have h1 : (Ioi (0 : ℝ)).indicator (fun t => g (b * t))
      = fun t => (Ioi (0 : ℝ)).indicator g (b * t) := by
    ext t
    by_cases ht : 0 < t
    · simp [indicator, ht, mul_pos hb ht]
    · have : ¬ 0 < b * t := fun h => ht (pos_of_mul_pos_right h hb.le)
      simp [indicator, ht, this]
  rw [h1, ← lintegral_map (hg.indicator measurableSet_Ioi) (measurable_const_mul b),
    Real.map_volume_mul_left hb.ne', lintegral_smul_measure, abs_of_pos (inv_pos.2 hb),
    smul_eq_mul]

/-- The dilation `s = b t` for the measure `dν(t) = q t^{q-1} dt` on `(0, ∞)`:
`∫ g(b t) dν(t) = b^{-q} ∫ g(s) dν(s)` for `b > 0`. -/
theorem lintegral_Ioi_comp_mul_left_weight {q b : ℝ} (hb : 0 < b) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ t in Ioi 0, g (b * t) * ENNReal.ofReal (q * t ^ (q - 1))
      = ENNReal.ofReal (b ^ (-q)) * ∫⁻ s in Ioi 0, g s * ENNReal.ofReal (q * s ^ (q - 1)) := by
  have hw : Measurable fun t : ℝ => ENNReal.ofReal (q * t ^ (q - 1)) := by fun_prop
  -- On `t > 0`, `q t^{q-1} = b^{1-q} · q (b t)^{q-1}`.
  have hpt : ∀ t : ℝ, 0 < t → g (b * t) * ENNReal.ofReal (q * t ^ (q - 1))
      = ENNReal.ofReal (b ^ (1 - q)) * (g (b * t) * ENNReal.ofReal (q * (b * t) ^ (q - 1))) := by
    intro t ht
    rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
    congr 2
    rw [Real.mul_rpow hb.le ht.le, ← mul_assoc, mul_left_comm, ← mul_assoc,
      ← mul_assoc (b ^ (q - 1)), ← Real.rpow_add hb, show q - 1 + (1 - q) = 0 by ring,
      Real.rpow_zero, one_mul]
  calc ∫⁻ t in Ioi 0, g (b * t) * ENNReal.ofReal (q * t ^ (q - 1))
      = ∫⁻ t in Ioi 0, ENNReal.ofReal (b ^ (1 - q)) *
          (fun s => g s * ENNReal.ofReal (q * s ^ (q - 1))) (b * t) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact hpt t ht
    _ = ENNReal.ofReal (b ^ (1 - q)) *
          ∫⁻ t in Ioi 0, (fun s => g s * ENNReal.ofReal (q * s ^ (q - 1))) (b * t) := by
        rw [lintegral_const_mul]
        exact (hg.mul hw).comp (measurable_const_mul b)
    _ = ENNReal.ofReal (b ^ (-q)) * ∫⁻ s in Ioi 0, g s * ENNReal.ofReal (q * s ^ (q - 1)) := by
        rw [lintegral_Ioi_comp_mul_left (g := fun s => g s * ENNReal.ofReal (q * s ^ (q - 1)))
            hb (hg.mul hw), ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
        congr 2
        rw [← Real.rpow_neg_one, ← Real.rpow_add hb]
        ring_nf

/-- `x^s · x = x^{s+1}` in `ℝ≥0∞` for `s > 0`, including `x = 0` and `x = ∞`. -/
theorem ennreal_rpow_mul_self {x : ℝ≥0∞} {s : ℝ} (hs : 0 < s) : x ^ s * x = x ^ (s + 1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · rw [ENNReal.zero_rpow_of_pos hs, ENNReal.zero_rpow_of_pos (by linarith), zero_mul]
  rcases eq_or_ne x ⊤ with rfl | htop
  · rw [ENNReal.top_rpow_of_pos hs, ENNReal.top_rpow_of_pos (by linarith), ENNReal.top_mul_top]
  · rw [ENNReal.rpow_add _ _ h0 htop, ENNReal.rpow_one]

/-- Minkowski's integral inequality in `L^p(μ)`, `p > 1`, for slices with prescribed norms:
if `‖F(·, y)‖_{L^p(μ)}^p ≤ r(y)^p W` with `0 < r(y) < ∞` for `ν`-a.e. `y`, then
`‖∫ F(·, y) dν(y)‖_{L^p(μ)}^p ≤ (∫ r dν)^p W`.

The proof is Hölder's inequality in `y` against the weight `r`:
`∫ F(x, y) dν(y) ≤ (∫ F(x, y)^p r(y)^{1-p} dν(y))^{1/p} (∫ r dν)^{1-1/p}`,
followed by Tonelli's theorem in `x`. -/
theorem lintegral_rpow_lintegral_le_of_slice {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {p : ℝ}
    (hp : 1 < p) {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {r : β → ℝ≥0∞} (hr : Measurable r) (hr0 : ∀ᵐ y ∂ν, r y ≠ 0) (hrtop : ∀ᵐ y ∂ν, r y ≠ ⊤)
    {W : ℝ≥0∞} (hslice : ∀ᵐ y ∂ν, ∫⁻ x, F x y ^ p ∂μ ≤ r y ^ p * W) :
    ∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ ≤ (∫⁻ y, r y ∂ν) ^ p * W := by
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hp'0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  have ha : 1 / (p / (p - 1)) = (p - 1) / p := one_div_div _ _
  set C := ∫⁻ y, r y ∂ν with hC
  -- Hölder's inequality in `y` for each fixed `x`.
  have hpt : ∀ x, (∫⁻ y, F x y ∂ν) ^ p
      ≤ (∫⁻ y, F x y ^ p * r y ^ (1 - p) ∂ν) * C ^ (p - 1) := by
    intro x
    have hFx : Measurable fun y => F x y := hF.of_uncurry_left
    have hid : (fun y => F x y) =ᵐ[ν]
        fun y => (F x y * r y ^ (-(1 / (p / (p - 1))))) * r y ^ (1 / (p / (p - 1))) := by
      filter_upwards [hr0, hrtop] with y h0 htop
      rw [mul_assoc, ← ENNReal.rpow_add _ _ h0 htop, neg_add_cancel, ENNReal.rpow_zero, mul_one]
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
      ((hFx.mul (hr.pow_const (-(1 / (p / (p - 1)))))).aemeasurable)
      ((hr.pow_const (1 / (p / (p - 1)))).aemeasurable)
    have h1 : ∀ y, (F x y * r y ^ (-(1 / (p / (p - 1))))) ^ p = F x y ^ p * r y ^ (1 - p) := by
      intro y
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ha]
      congr 2
      rw [neg_mul, div_mul_cancel₀ _ hp0.ne']
      ring
    have h2 : ∀ y, (r y ^ (1 / (p / (p - 1)))) ^ (p / (p - 1)) = r y := by
      intro y
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp'0.ne', ENNReal.rpow_one]
    simp only [Pi.mul_apply, h1, h2] at hH
    rw [lintegral_congr_ae hid]
    calc (∫⁻ y, F x y * r y ^ (-(1 / (p / (p - 1)))) * r y ^ (1 / (p / (p - 1))) ∂ν) ^ p
        ≤ ((∫⁻ y, F x y ^ p * r y ^ (1 - p) ∂ν) ^ (1 / p) * C ^ (1 / (p / (p - 1)))) ^ p :=
          ENNReal.rpow_le_rpow hH hp0.le
      _ = (∫⁻ y, F x y ^ p * r y ^ (1 - p) ∂ν) * C ^ (p - 1) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ha, div_mul_cancel₀ _ hp0.ne']
  have hG1 : Measurable fun z : α × β => F z.1 z.2 ^ p := hF.pow_const p
  have hG2 : Measurable fun z : α × β => r z.2 ^ (1 - p) := (hr.comp measurable_snd).pow_const _
  have hG : Measurable (Function.uncurry fun x y => F x y ^ p * r y ^ (1 - p)) := hG1.mul hG2
  -- Integrate in `x` and exchange the order of integration.
  calc ∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ
      ≤ ∫⁻ x, (∫⁻ y, F x y ^ p * r y ^ (1 - p) ∂ν) * C ^ (p - 1) ∂μ := lintegral_mono hpt
    _ = (∫⁻ x, ∫⁻ y, F x y ^ p * r y ^ (1 - p) ∂ν ∂μ) * C ^ (p - 1) :=
        lintegral_mul_const _ hG.lintegral_prod_right'
    _ = (∫⁻ y, ∫⁻ x, F x y ^ p * r y ^ (1 - p) ∂μ ∂ν) * C ^ (p - 1) := by
        rw [lintegral_lintegral_swap hG.aemeasurable]
    _ ≤ (∫⁻ y, r y * W ∂ν) * C ^ (p - 1) := by
        gcongr ?_ * _
        refine lintegral_mono_ae ?_
        filter_upwards [hr0, hrtop, hslice] with y h0 htop hs
        rw [lintegral_mul_const _ (hF.of_uncurry_right.pow_const p)]
        calc (∫⁻ x, F x y ^ p ∂μ) * r y ^ (1 - p) ≤ r y ^ p * W * r y ^ (1 - p) := by gcongr
          _ = r y * W := by
            rw [mul_right_comm, ← ENNReal.rpow_add _ _ h0 htop,
              show p + (1 - p) = 1 by ring, ENNReal.rpow_one]
    _ = C ^ p * W := by
        rw [lintegral_mul_const _ hr, ← hC, mul_comm, ← mul_assoc,
          ennreal_rpow_mul_self (by linarith), sub_add_cancel]

/-- `∫_0^1 u^{-1/2} du = 2`. -/
theorem lintegral_Ioc_rpow_neg_half :
    ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) = 2 := by
  have hint : IntegrableOn (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun u : ℝ => u ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact Real.rpow_nonneg hu.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num))]
  rw [Real.one_rpow, Real.zero_rpow (by norm_num)]
  norm_num

/-- The Minkowski step in the proof of the coefficient estimate from sparse overlap, raised to the power `2q`:
with `dν(t) = q t^{q-1} dt`,
`∫ (∫_0^1 V(t u)^{1/(2q)} du)^{2q} dν(t) ≤ 2^{2q} ∫ V dν`.
Each slice `t ↦ V(t u)^{1/(2q)}` has `L^{2q}(ν)`-norm `u^{-1/2} (∫ V dν)^{1/(2q)}` by the
substitution `s = t u`, and `∫_0^1 u^{-1/2} du = 2`. -/
theorem lintegral_Ioi_rpow_lintegral_Ioc_le {q : ℝ} (hq : 1 ≤ q) {V : ℝ → ℝ≥0∞}
    (hV : Measurable V) :
    ∫⁻ t in Ioi 0, (∫⁻ u in Ioc 0 1, V (t * u) ^ (1 / (2 * q))) ^ (2 * q) *
        ENNReal.ofReal (q * t ^ (q - 1))
      ≤ 2 ^ (2 * q) * ∫⁻ s in Ioi 0, V s * ENNReal.ofReal (q * s ^ (q - 1)) := by
  have hp : 1 < 2 * q := by linarith
  have hp0 : 0 < 2 * q := by linarith
  have hw : Measurable fun t : ℝ => ENNReal.ofReal (q * t ^ (q - 1)) := by fun_prop
  have hpow : ∀ a : ℝ≥0∞, (a ^ (1 / (2 * q))) ^ (2 * q) = a := fun a => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  -- The weight is placed inside: `F(t, u) = V(t u)^{1/(2q)} (q t^{q-1})^{1/(2q)}`.
  have hF : Measurable (Function.uncurry fun t u : ℝ =>
      V (t * u) ^ (1 / (2 * q)) * ENNReal.ofReal (q * t ^ (q - 1)) ^ (1 / (2 * q))) := by
    have h1 : Measurable fun z : ℝ × ℝ => V (z.1 * z.2) ^ (1 / (2 * q)) :=
      (hV.comp (measurable_fst.mul measurable_snd)).pow_const _
    have h2 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (q * z.1 ^ (q - 1)) ^ (1 / (2 * q)) :=
      (hw.comp measurable_fst).pow_const _
    exact h1.mul h2
  have hr : Measurable fun u : ℝ => ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) := by fun_prop
  have hr0 : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)), ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hu.1 _)).ne'
  have hrtop : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) ≠ ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_ne_top
  -- The slice norms, by the substitution `s = t u`.
  have hslice : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      ∫⁻ t in Ioi 0, (V (t * u) ^ (1 / (2 * q)) *
          ENNReal.ofReal (q * t ^ (q - 1)) ^ (1 / (2 * q))) ^ (2 * q)
        ≤ ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) ^ (2 * q) *
          ∫⁻ s in Ioi 0, V s * ENNReal.ofReal (q * s ^ (q - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hFp : ∀ t : ℝ, (V (t * u) ^ (1 / (2 * q)) *
        ENNReal.ofReal (q * t ^ (q - 1)) ^ (1 / (2 * q))) ^ (2 * q)
          = V (u * t) * ENNReal.ofReal (q * t ^ (q - 1)) := by
      intro t
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hpow, hpow, mul_comm t u]
    simp_rw [hFp]
    rw [lintegral_Ioi_comp_mul_left_weight hu.1 hV]
    apply le_of_eq
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hu.1.le _) hp0.le,
      ← Real.rpow_mul hu.1.le]
    congr 2
    ring
  have key := lintegral_rpow_lintegral_le_of_slice (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioc (0 : ℝ) 1)) hp hF hr hr0 hrtop hslice
  rw [lintegral_Ioc_rpow_neg_half] at key
  refine le_trans (le_of_eq ?_) key
  refine lintegral_congr fun t => ?_
  have hm : Measurable fun u : ℝ => V (t * u) ^ (1 / (2 * q)) :=
    (hV.comp (measurable_const_mul t)).pow_const _
  rw [lintegral_mul_const _ hm, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, hpow]

/-- The Minkowski step in the proof of the coefficient estimate from sparse overlap:
`‖∫_0^1 V(t u)^{1/(2q)} du‖_{L^{2q}(ν)} ≤ (∫_0^1 u^{-1/2} du) (∫ V dν)^{1/(2q)}
  = 2 (∫ V dν)^{1/(2q)}`, where `dν(t) = q t^{q-1} dt` on `(0, ∞)` and `q ≥ 1`. -/
theorem minkowski_coefficient_step {q : ℝ} (hq : 1 ≤ q) {V : ℝ → ℝ≥0∞} (hV : Measurable V) :
    (∫⁻ t in Ioi 0, (∫⁻ u in Ioc 0 1, V (t * u) ^ (1 / (2 * q))) ^ (2 * q) *
        ENNReal.ofReal (q * t ^ (q - 1))) ^ (1 / (2 * q))
      ≤ 2 * (∫⁻ s in Ioi 0, V s * ENNReal.ofReal (q * s ^ (q - 1))) ^ (1 / (2 * q)) := by
  have hp0 : 0 < 2 * q := by linarith
  calc _ ≤ (2 ^ (2 * q) * ∫⁻ s in Ioi 0, V s * ENNReal.ofReal (q * s ^ (q - 1))) ^ (1 / (2 * q)) :=
        ENNReal.rpow_le_rpow (lintegral_Ioi_rpow_lintegral_Ioc_le hq hV) (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- The layer-cake formula for a power of an `ℝ≥0∞`-valued function:
`∫ H^q dμ = ∫_0^∞ μ{H > t} q t^{q-1} dt`. It follows from
`lintegral_Ioi_indicator_lt_rpow` at `c = H(x)` and Tonelli's theorem. -/
theorem lintegral_rpow_eq_lintegral_meas_lt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {H : X → ℝ≥0∞} (hH : Measurable H) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, H x ^ q ∂μ
      = ∫⁻ t in Ioi 0, μ {x | ENNReal.ofReal t < H x} * ENNReal.ofReal (q * t ^ (q - 1)) := by
  have hw : Measurable fun t : ℝ => ENNReal.ofReal (q * t ^ (q - 1)) := by fun_prop
  have hS : MeasurableSet {z : X × ℝ | ENNReal.ofReal z.2 < H z.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hH.comp measurable_fst)
  have hm : Measurable (Function.uncurry fun (x : X) (t : ℝ) =>
      {t : ℝ | ENNReal.ofReal t < H x}.indicator
        (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t) := by
    have h : (Function.uncurry fun (x : X) (t : ℝ) =>
        {t : ℝ | ENNReal.ofReal t < H x}.indicator
          (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t)
        = {z : X × ℝ | ENNReal.ofReal z.2 < H z.1}.indicator
          (fun z => ENNReal.ofReal (q * z.2 ^ (q - 1))) := by
      ext z
      simp [Function.uncurry, indicator]
    rw [h]
    exact (hw.comp measurable_snd).indicator hS
  calc ∫⁻ x, H x ^ q ∂μ
      = ∫⁻ x, (∫⁻ t in Ioi 0, {t : ℝ | ENNReal.ofReal t < H x}.indicator
          (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t) ∂μ :=
        lintegral_congr fun x => (lintegral_Ioi_indicator_lt_rpow hq (H x)).symm
    _ = ∫⁻ t in Ioi 0, ∫⁻ x, {t : ℝ | ENNReal.ofReal t < H x}.indicator
          (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t ∂μ :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun t => ?_
        have h : (fun x => {t : ℝ | ENNReal.ofReal t < H x}.indicator
            (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t)
            = {x | ENNReal.ofReal t < H x}.indicator
              (fun _ => ENNReal.ofReal (q * t ^ (q - 1))) := by
          ext x
          simp [indicator]
        rw [h, lintegral_indicator_const (measurableSet_lt measurable_const hH), mul_comm]

/-- Integration of the distribution bound in the proof of the coefficient estimate from sparse overlap. If, for
every `t > 0`,
`μ{H > D t} ≤ V(t) + (K ∫_0^1 V(t u)^{1/(2q)} du)^{2q}`,
then `∫ H^q dμ ≤ D^q (1 + (2K)^{2q}) ∫ V dν` with `dν(t) = q t^{q-1} dt`.
The proof is the layer-cake formula, the dilation `t ↦ D t`, and the Minkowski step
`lintegral_Ioi_rpow_lintegral_Ioc_le`. -/
theorem lintegral_rpow_le_of_distribution_of_measurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {H : X → ℝ≥0∞} (hH : Measurable H) {q D K : ℝ} (hq : 1 ≤ q)
    (hD : 0 < D)
    {V : ℝ → ℝ≥0∞} (hV : Measurable V)
    (hdist : ∀ t > 0, μ {x | ENNReal.ofReal (D * t) < H x}
      ≤ V t + ENNReal.ofReal K ^ (2 * q) *
          (∫⁻ u in Ioc 0 1, V (t * u) ^ (1 / (2 * q))) ^ (2 * q)) :
    ∫⁻ x, H x ^ q ∂μ ≤ ENNReal.ofReal (D ^ q) * (1 + ENNReal.ofReal (2 * K) ^ (2 * q)) *
      ∫⁻ s in Ioi 0, V s * ENNReal.ofReal (q * s ^ (q - 1)) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < 2 * q := by linarith
  have hw : Measurable fun t : ℝ => ENNReal.ofReal (q * t ^ (q - 1)) := by fun_prop
  have hg_anti : Antitone fun t : ℝ => μ {x | ENNReal.ofReal t < H x} :=
    fun s t hst => measure_mono fun x hx => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hst) hx
  have hscale := lintegral_Ioi_comp_mul_left_weight (q := q) hD hg_anti.measurable
  have hDD : ENNReal.ofReal (D ^ q) * ENNReal.ofReal (D ^ (-q)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _), ← Real.rpow_add hD, add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  -- Layer cake and the dilation `t = D s`.
  have hlayer : ∫⁻ x, H x ^ q ∂μ = ENNReal.ofReal (D ^ q) *
      ∫⁻ s in Ioi 0, μ {x | ENNReal.ofReal (D * s) < H x} * ENNReal.ofReal (q * s ^ (q - 1)) := by
    rw [lintegral_rpow_eq_lintegral_meas_lt hH hq0, hscale, ← mul_assoc, hDD, one_mul]
  have hKtop : ENNReal.ofReal K ^ (2 * q) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  rw [hlayer, mul_assoc (ENNReal.ofReal (D ^ q))]
  gcongr ENNReal.ofReal (D ^ q) * ?_
  calc ∫⁻ s in Ioi 0, μ {x | ENNReal.ofReal (D * s) < H x} * ENNReal.ofReal (q * s ^ (q - 1))
      ≤ ∫⁻ s in Ioi 0, (V s + ENNReal.ofReal K ^ (2 * q) *
          (∫⁻ u in Ioc 0 1, V (s * u) ^ (1 / (2 * q))) ^ (2 * q)) *
            ENNReal.ofReal (q * s ^ (q - 1)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        gcongr
        exact hdist s hs
    _ = (∫⁻ s in Ioi 0, V s * ENNReal.ofReal (q * s ^ (q - 1))) + ENNReal.ofReal K ^ (2 * q) *
          ∫⁻ s in Ioi 0, (∫⁻ u in Ioc 0 1, V (s * u) ^ (1 / (2 * q))) ^ (2 * q) *
            ENNReal.ofReal (q * s ^ (q - 1)) := by
        have hVw : Measurable fun s : ℝ => V s * ENNReal.ofReal (q * s ^ (q - 1)) := hV.mul hw
        rw [← lintegral_const_mul' _ _ hKtop, ← lintegral_add_left hVw]
        refine lintegral_congr fun s => ?_
        ring
    _ ≤ (∫⁻ s in Ioi 0, V s * ENNReal.ofReal (q * s ^ (q - 1))) + ENNReal.ofReal K ^ (2 * q) *
          (2 ^ (2 * q) * ∫⁻ s in Ioi 0, V s * ENNReal.ofReal (q * s ^ (q - 1))) := by
        gcongr
        exact lintegral_Ioi_rpow_lintegral_Ioc_le hq hV
    _ = (1 + ENNReal.ofReal (2 * K) ^ (2 * q)) *
          ∫⁻ s in Ioi 0, V s * ENNReal.ofReal (q * s ^ (q - 1)) := by
        have h2K : ENNReal.ofReal (2 * K) ^ (2 * q)
            = 2 ^ (2 * q) * ENNReal.ofReal K ^ (2 * q) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
          simp
        rw [h2K]
        ring

/-- Integration of the distribution bound in the proof of the coefficient estimate from sparse overlap, for an
a.e.-measurable `H`: if `μ{H > D t} ≤ V(t) + (K ∫_0^1 V(t u)^{1/(2q)} du)^{2q}` for every
`t > 0`, then `∫ H^q dμ ≤ D^q (1 + (2K)^{2q}) ∫ V dν` with `dν(t) = q t^{q-1} dt`. -/
theorem lintegral_rpow_le_of_distribution {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {H : X → ℝ≥0∞} (hH : AEMeasurable H μ) {q D K : ℝ} (hq : 1 ≤ q) (hD : 0 < D)
    {V : ℝ → ℝ≥0∞} (hV : Measurable V)
    (hdist : ∀ t > 0, μ {x | ENNReal.ofReal (D * t) < H x}
      ≤ V t + ENNReal.ofReal K ^ (2 * q) *
          (∫⁻ u in Ioc 0 1, V (t * u) ^ (1 / (2 * q))) ^ (2 * q)) :
    ∫⁻ x, H x ^ q ∂μ ≤ ENNReal.ofReal (D ^ q) * (1 + ENNReal.ofReal (2 * K) ^ (2 * q)) *
      ∫⁻ s in Ioi 0, V s * ENNReal.ofReal (q * s ^ (q - 1)) := by
  have hae : H =ᵐ[μ] hH.mk H := hH.ae_eq_mk
  have hset : ∀ t : ℝ, μ {x | ENNReal.ofReal t < hH.mk H x} = μ {x | ENNReal.ofReal t < H x} :=
    fun t => measure_congr (hae.mono fun x hx => by
      show (ENNReal.ofReal t < hH.mk H x) ↔ (ENNReal.ofReal t < H x)
      rw [hx])
  rw [lintegral_congr_ae (hae.mono fun x hx => by rw [hx])]
  exact lintegral_rpow_le_of_distribution_of_measurable hH.measurable_mk hq hD hV
    fun t ht => (hset _).le.trans (hdist t ht)

/-! ## The coefficient estimate from sparse overlap -/

section CoefficientInequality

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

variable {m : ℕ} {d : Fin m → ℕ}

/-- `∫_0^1 1_{u < a} du = a` for `a ≤ 1`, with `ofReal a = 0` for `a ≤ 0`. -/
theorem lintegral_Ioc_indicator_Iio {a : ℝ} (ha1 : a ≤ 1) :
    ∫⁻ u in Ioc (0 : ℝ) 1, (Iio a).indicator 1 u = ENNReal.ofReal a := by
  rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
  have : Iio a ∩ Ioc (0 : ℝ) 1 = Ioo 0 a := by
    ext u
    simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [this, Real.volume_Ioo, sub_zero]

/-- The distribution bound in the proof of the coefficient estimate from sparse overlap, for a finite family `T`
of measurable members of positive measure and a finite measure. Write
`H = ∑_I c_I 1_I`, `G_s = {I : c_I > s}` and `V(s) = ∑_{I ∈ G_s} μ(I)`. If every subfamily
satisfies `‖h_{G'}‖_r ≤ B r^β μ(sh G')^{1/r}` for `r ≥ 2`, then for `D, t > 0`,
`μ{H > D t} ≤ V(t) + (B (2q)^β / D ∫_0^1 V(t u)^{1/(2q)} du)^{2q}`.

Outside `sh(G_t)` every coefficient contributing to `H` is at most `t`, so there
`H = t ∫_0^1 h_{G_{tu}} du`. Chebyshev's inequality at `2q`, the triangle inequality for the
integral (Minkowski's integral inequality `lintegral_rpow_lintegral_le_of_slice`) and the
moment bound at `2q` for the subfamilies `G_{tu}` bound the measure of the rest. Positions
`u` with `V(tu) = 0` contribute nothing, since then `G_{tu}` is empty. -/
theorem coefficient_distribution_le {μ : Measure (Point d)} [IsFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {T : Finset (Rectangle d)} {β B : ℝ} (hB : 0 < B)
    (hS : ∀ R ∈ T, MeasurableSet (S R)) (hpos : ∀ R ∈ T, μ (S R) ≠ 0)
    (hmom : ∀ T' ⊆ T, ∀ r : ℝ, 2 ≤ r →
      eLpNorm (setOverlap S ↑T') (ENNReal.ofReal r) μ ≤
        ENNReal.ofReal (B * r ^ β) * μ (setShadow S ↑T') ^ (1 / r))
    (c : Rectangle d → ℝ) {q : ℝ} (hq : 1 ≤ q) {D : ℝ} (hD : 0 < D)
    {t : ℝ} (ht : 0 < t) :
    μ {x | ENNReal.ofReal (D * t) <
        ∑ R ∈ T, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x} ≤
      (fun s => ∑ R ∈ T, (Iio (c R)).indicator (fun _ => μ (S R)) s) t +
        ENNReal.ofReal (B * (2 * q) ^ β / D) ^ (2 * q) *
          (∫⁻ u in Ioc 0 1,
            (fun s => ∑ R ∈ T, (Iio (c R)).indicator (fun _ => μ (S R)) s) (t * u) ^
              (1 / (2 * q))) ^ (2 * q) := by
  set V : ℝ → ℝ≥0∞ := fun s => ∑ R ∈ T, (Iio (c R)).indicator (fun _ => μ (S R)) s with hV_def
  have hp : 1 < 2 * q := by linarith
  have hp0 : 0 < 2 * q := by linarith
  have hBq : 0 < B * (2 * q) ^ β := mul_pos hB (Real.rpow_pos_of_pos hp0 _)
  set K0 : ℝ≥0∞ := ENNReal.ofReal (B * (2 * q) ^ β) with hK0
  have hK0ne : K0 ≠ 0 := (ENNReal.ofReal_pos.2 hBq).ne'
  have hVm : Measurable V :=
    Finset.measurable_sum T fun R _ => measurable_const.indicator measurableSet_Iio
  have hVfin : ∀ s, V s ≠ ⊤ := by
    intro s
    refine ENNReal.sum_ne_top.2 fun R hR => ?_
    by_cases hs : s ∈ Iio (c R)
    · rw [indicator_of_mem hs]; exact measure_ne_top μ _
    · rw [indicator_of_notMem hs]; exact ENNReal.zero_ne_top
  -- `V(s)` is the total measure of `G_s`.
  have hV_filter : ∀ s, V s = ∑ R ∈ T.filter (fun R => s < c R), μ (S R) := by
    intro s
    simp only [hV_def, indicator_apply, mem_Iio]
    rw [Finset.sum_filter]
  -- The overlaps `h_{G_{tu}}`, jointly in `x` and `u`.
  set G : Point d → ℝ → ℝ≥0∞ := fun x u =>
    ∑ R ∈ T, (S R).indicator (fun _ => 1) x * (Iio (c R / t)).indicator 1 u with hG_def
  have hGm : Measurable (Function.uncurry G) := by
    show Measurable fun z : Point d × ℝ => ∑ R ∈ T,
      (S R).indicator (fun _ => (1 : ℝ≥0∞)) z.1 * (Iio (c R / t)).indicator 1 z.2
    exact Finset.measurable_sum T fun R hR =>
      ((measurable_const.indicator (hS R hR)).comp measurable_fst).mul
        ((measurable_one.indicator measurableSet_Iio).comp measurable_snd)
  have hG_overlap : ∀ u x, G x u = setOverlap S ↑(T.filter (fun R => u < c R / t)) x := by
    intro u x
    rw [setOverlap_coe_finset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hu : u < c R / t
    · simp [hu]
    · simp [hu]
  set J : Point d → ℝ≥0∞ := fun x => ∫⁻ u in Ioc 0 1, G x u with hJ_def
  have hJm : Measurable J := hGm.lintegral_prod_right'
  set Tt := T.filter (fun R => t < c R) with hTt
  -- Outside `sh(G_t)`, `H = t ∫_0^1 h_{G_{tu}} du`.
  have hHJ : ∀ x, x ∉ setShadow S ↑Tt →
      ∑ R ∈ T, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x =
        ENNReal.ofReal t * J x := by
    intro x hx
    have hJx : J x = ∑ R ∈ T, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x *
        ∫⁻ u in Ioc 0 1, (Iio (c R / t)).indicator 1 u := by
      simp only [hJ_def, hG_def]
      rw [lintegral_finsetSum T (f := fun R u => (S R).indicator (fun _ => (1 : ℝ≥0∞)) x *
          (Iio (c R / t)).indicator 1 u) fun R _ =>
        measurable_const.mul (measurable_one.indicator measurableSet_Iio)]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Iio)]
    rw [hJx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R hR => ?_
    by_cases hxR : x ∈ S R
    · have hcR : c R ≤ t := by
        by_contra h
        push Not at h
        apply hx
        rw [setShadow_eq_biUnion]
        exact mem_biUnion (show R ∈ (↑Tt : Set _) by simp [hTt, hR, h]) hxR
      have h1 : c R / t ≤ 1 := (div_le_one ht).2 hcR
      rw [indicator_of_mem hxR, lintegral_Ioc_indicator_Iio h1, mul_one, one_mul,
        ← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ _ ht.ne']
    · simp [indicator_of_notMem hxR]
  -- The measure of `sh(G_t)` is at most `V(t)`.
  have hsh : μ (setShadow S ↑Tt) ≤ V t := by
    rw [hV_filter]; exact measure_setShadow_coe_finset_le μ S Tt
  -- Minkowski's integral inequality and the moment bound at `2q` for `G_{tu}`.
  set Z : Set ℝ := (fun u => V (t * u)) ⁻¹' {0}ᶜ with hZ_def
  have hZm : MeasurableSet Z :=
    (measurableSet_singleton 0).compl.preimage (hVm.comp (measurable_const_mul t))
  have hGZ : ∀ x u, u ∉ Z → G x u = 0 := by
    intro x u hu
    have hV0 : V (t * u) = 0 := by simpa [hZ_def] using hu
    rw [hV_filter] at hV0
    rw [hG_overlap, setOverlap_coe_finset]
    refine Finset.sum_eq_zero fun R hR => ?_
    have hR' := Finset.mem_filter.1 hR
    exfalso
    have : μ (S R) = 0 := (Finset.sum_eq_zero_iff.1 hV0) R (Finset.mem_filter.2
      ⟨hR'.1, by rw [lt_div_iff₀ ht, mul_comm] at hR'; exact hR'.2⟩)
    exact hpos R hR'.1 this
  have hJZ : ∀ x, J x = ∫⁻ u in Z ∩ Ioc 0 1, G x u := by
    intro x
    rw [hJ_def, ← Measure.restrict_restrict hZm, ← lintegral_indicator hZm]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ Z
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu, hGZ x u hu]
  set r : ℝ → ℝ≥0∞ := fun u => K0 * V (t * u) ^ (1 / (2 * q)) with hr_def
  have hrm : Measurable r := measurable_const.mul
    ((hVm.comp (measurable_const_mul t)).pow_const _)
  have hr0 : ∀ᵐ u ∂(volume.restrict (Z ∩ Ioc 0 1)), r u ≠ 0 := by
    filter_upwards [ae_restrict_mem (hZm.inter measurableSet_Ioc)] with u hu
    have hVu : V (t * u) ≠ 0 := hu.1
    exact mul_ne_zero hK0ne
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 hVu) (hVfin _)).ne'
  have hrtop : ∀ᵐ u ∂(volume.restrict (Z ∩ Ioc 0 1)), r u ≠ ⊤ :=
    ae_of_all _ fun u => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hVfin _))
  have hslice : ∀ᵐ u ∂(volume.restrict (Z ∩ Ioc 0 1)),
      ∫⁻ x, G x u ^ (2 * q) ∂μ ≤ r u ^ (2 * q) * 1 := by
    refine ae_of_all _ fun u => ?_
    set T' := T.filter (fun R => u < c R / t)
    have hT'm : Measurable (setOverlap S ↑T') := by
      have : setOverlap S ↑T' = fun x => ∑ R ∈ T', (S R).indicator (fun _ => (1 : ℝ≥0∞)) x :=
        funext (setOverlap_coe_finset S T')
      rw [this]
      exact Finset.measurable_sum T' fun R hR =>
        measurable_const.indicator (hS R (Finset.mem_filter.1 hR).1)
    have hmomu := hmom T' (Finset.filter_subset _ _) (2 * q) (by linarith)
    have h2q : (ENNReal.ofReal (2 * q)).toReal = 2 * q := ENNReal.toReal_ofReal hp0.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      hT'm.aestronglyMeasurable, h2q] at hmomu
    simp only [eNorm_eq_self] at hmomu
    have hpow := ENNReal.rpow_le_rpow hmomu hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
    have hshT' : μ (setShadow S ↑T') ≤ V (t * u) := by
      rw [hV_filter]
      refine (measure_setShadow_coe_finset_le μ S T').trans (le_of_eq ?_)
      congr 1
      ext R
      simp only [Finset.mem_filter, T']
      rw [lt_div_iff₀ ht, mul_comm]
    calc ∫⁻ x, G x u ^ (2 * q) ∂μ = ∫⁻ x, setOverlap S ↑T' x ^ (2 * q) ∂μ := by
          simp only [hG_overlap u]; rfl
      _ ≤ K0 ^ (2 * q) * μ (setShadow S ↑T') := hpow
      _ ≤ K0 ^ (2 * q) * V (t * u) := by gcongr
      _ = r u ^ (2 * q) * 1 := by
          rw [mul_one, hr_def, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hmink := lintegral_rpow_lintegral_le_of_slice (μ := μ)
    (ν := volume.restrict (Z ∩ Ioc 0 1)) hp hGm hrm hr0 hrtop hslice
  set I := ∫⁻ u in Ioc 0 1, V (t * u) ^ (1 / (2 * q)) with hI
  have hJint : ∫⁻ x, J x ^ (2 * q) ∂μ ≤ (K0 * I) ^ (2 * q) := by
    calc ∫⁻ x, J x ^ (2 * q) ∂μ
        = ∫⁻ x, (∫⁻ u in Z ∩ Ioc 0 1, G x u) ^ (2 * q) ∂μ := by simp only [hJZ]
      _ ≤ (∫⁻ u in Z ∩ Ioc 0 1, r u) ^ (2 * q) * 1 := hmink
      _ ≤ (∫⁻ u in Ioc 0 1, r u) ^ (2 * q) := by
          rw [mul_one]
          gcongr
          exact inter_subset_right
      _ = (K0 * I) ^ (2 * q) := by
          congr 1
          exact lintegral_const_mul K0 ((hVm.comp (measurable_const_mul t)).pow_const _)
  -- Chebyshev's inequality at `2q` for `J`.
  have hDne : ENNReal.ofReal D ^ (2 * q) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hD) ENNReal.ofReal_ne_top).ne'
  have hDtop : ENNReal.ofReal D ^ (2 * q) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hcheb : μ {x | ENNReal.ofReal D ≤ J x} ≤
      ENNReal.ofReal (B * (2 * q) ^ β / D) ^ (2 * q) * I ^ (2 * q) := by
    have h1 := mul_meas_ge_le_lintegral₀ ((hJm.pow_const (2 * q)).aemeasurable (μ := μ))
      (ENNReal.ofReal D ^ (2 * q))
    have hset : {x | ENNReal.ofReal D ^ (2 * q) ≤ J x ^ (2 * q)} = {x | ENNReal.ofReal D ≤ J x} := by
      ext x
      exact ENNReal.rpow_le_rpow_iff hp0
    rw [hset] at h1
    have h2 : μ {x | ENNReal.ofReal D ≤ J x} ≤ (K0 * I) ^ (2 * q) / ENNReal.ofReal D ^ (2 * q) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hDne) (Or.inl hDtop), mul_comm]
      exact h1.trans hJint
    refine h2.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos hD, ENNReal.div_rpow_of_nonneg _ _ hp0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  -- Combine the bounds on the level sets.
  have hcont : {x | ENNReal.ofReal (D * t) <
      ∑ R ∈ T, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x} ⊆
      setShadow S ↑Tt ∪ {x | ENNReal.ofReal D ≤ J x} := by
    intro x hx
    by_cases hxs : x ∈ setShadow S ↑Tt
    · exact Or.inl hxs
    · right
      have hx' : ENNReal.ofReal (D * t) < ENNReal.ofReal t * J x := by
        rw [← hHJ x hxs]; exact hx
      show ENNReal.ofReal D ≤ J x
      refine le_of_not_gt fun hJD => lt_irrefl _ (hx'.trans_le ?_)
      calc ENNReal.ofReal t * J x ≤ ENNReal.ofReal t * ENNReal.ofReal D :=
            mul_le_mul_of_nonneg_left hJD.le (by positivity)
        _ = ENNReal.ofReal (D * t) := by rw [← ENNReal.ofReal_mul ht.le, mul_comm]
  calc _ ≤ μ (setShadow S ↑Tt ∪ {x | ENNReal.ofReal D ≤ J x}) := measure_mono hcont
    _ ≤ μ (setShadow S ↑Tt) + μ {x | ENNReal.ofReal D ≤ J x} := measure_union_le _ _
    _ ≤ V t + ENNReal.ofReal (B * (2 * q) ^ β / D) ^ (2 * q) * I ^ (2 * q) := by
        gcongr

/-- `∫ V dν = ∑_I c_I^q μ(I)` for `V(s) = ∑_{c_I > s} μ(I)` and `dν(s) = q s^{q-1} ds`. -/
theorem lintegral_Ioi_sum_indicator_rpow (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (T : Finset (Rectangle d)) (c : Rectangle d → ℝ)
    (hc : ∀ R, 0 ≤ c R) {q : ℝ} (hq : 0 < q) :
    ∫⁻ s in Ioi 0, (∑ R ∈ T, (Iio (c R)).indicator (fun _ => μ (S R)) s) *
        ENNReal.ofReal (q * s ^ (q - 1)) =
      ∑ R ∈ T, ENNReal.ofReal (c R ^ q) * μ (S R) := by
  have hw : Measurable fun s : ℝ => ENNReal.ofReal (q * s ^ (q - 1)) := by fun_prop
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum T (f := fun R s => (Iio (c R)).indicator (fun _ => μ (S R)) s *
      ENNReal.ofReal (q * s ^ (q - 1)))
    fun R _ => (measurable_const.indicator measurableSet_Iio).mul hw]
  refine Finset.sum_congr rfl fun R _ => ?_
  have h : (fun s => (Iio (c R)).indicator (fun _ => μ (S R)) s *
      ENNReal.ofReal (q * s ^ (q - 1))) =
      fun s => μ (S R) * (Iio (c R)).indicator (fun s => ENNReal.ofReal (q * s ^ (q - 1))) s := by
    ext s
    by_cases hs : s ∈ Iio (c R)
    · simp [indicator_of_mem hs, mul_comm]
    · simp [indicator_of_notMem hs]
  rw [h, lintegral_const_mul _ (hw.indicator measurableSet_Iio),
    lintegral_Ioi_indicator_Iio_rpow hq (hc R), mul_comm]

/-- The coefficient estimate from sparse overlap in integrated form, for a finite
family of measurable members of positive measure and a finite measure:
`∫ H^q dμ ≤ 2 D^q ∑_I c_I^q μ(I)` with `H = ∑_I c_I 1_I` and `D = 2 B (2q)^β`. It is the
integration of the distribution bound `coefficient_distribution_le` against
`dν(t) = q t^{q-1} dt` (`lintegral_rpow_le_of_distribution`); with this `D` the constant
`B (2q)^β / D` equals `1/2`. -/
theorem coefficient_lintegral_le {μ : Measure (Point d)} [IsFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {T : Finset (Rectangle d)} {β B : ℝ} (hB : 0 < B)
    (hS : ∀ R ∈ T, MeasurableSet (S R)) (hpos : ∀ R ∈ T, μ (S R) ≠ 0)
    (hmom : ∀ T' ⊆ T, ∀ r : ℝ, 2 ≤ r →
      eLpNorm (setOverlap S ↑T') (ENNReal.ofReal r) μ ≤
        ENNReal.ofReal (B * r ^ β) * μ (setShadow S ↑T') ^ (1 / r))
    (c : Rectangle d → ℝ) (hc : ∀ R, 0 ≤ c R) {q : ℝ} (hq : 1 ≤ q) :
    ∫⁻ x, (∑ R ∈ T, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x) ^ q ∂μ ≤
      ENNReal.ofReal ((2 * B * (2 * q) ^ β) ^ q) * 2 *
        ∑ R ∈ T, ENNReal.ofReal (c R ^ q) * μ (S R) := by
  have hp0 : 0 < 2 * q := by linarith
  have hBq : 0 < B * (2 * q) ^ β := mul_pos hB (Real.rpow_pos_of_pos hp0 _)
  set D := 2 * B * (2 * q) ^ β with hD_def
  have hD : 0 < D := by rw [hD_def, mul_assoc]; positivity
  have hHm : Measurable fun x => ∑ R ∈ T, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x :=
    Finset.measurable_sum T fun R hR => measurable_const.mul (measurable_const.indicator (hS R hR))
  have hVm : Measurable fun s => ∑ R ∈ T, (Iio (c R)).indicator (fun _ => μ (S R)) s :=
    Finset.measurable_sum T fun R _ => measurable_const.indicator measurableSet_Iio
  have h := lintegral_rpow_le_of_distribution hHm.aemeasurable hq hD hVm
    (K := B * (2 * q) ^ β / D)
    fun t ht => coefficient_distribution_le hB hS hpos hmom c hq hD ht
  have hK : 2 * (B * (2 * q) ^ β / D) = 1 := by
    have hD0 : 2 * B * (2 * q) ^ β ≠ 0 := by positivity
    rw [hD_def, mul_div_assoc', div_eq_one_iff_eq hD0]
    ring
  rw [hK, ENNReal.ofReal_one, ENNReal.one_rpow, one_add_one_eq_two,
    lintegral_Ioi_sum_indicator_rpow μ S T c hc (by linarith)] at h
  exact h

/-- **The coefficient inequality** (the coefficient estimate from sparse overlap). The members of measure zero
are removed (they change `H` only on a null set and do not contribute to the right side),
and the measure is restricted to the shadow, where it is finite. Then
`‖H‖_q ≤ 2^{1/q} D (∑_I c_I^q μ(I))^{1/q}` from `coefficient_lintegral_le`, and
`2^{1/q} D ≤ 4 B (2q)^β = 2^{β+2} B q^β`. -/
theorem fixedCoefficients : FixedCoefficients := by
  intro β hβ
  refine ⟨2 ^ (β + 2), ?_⟩
  intro m d μ S G B hB hS hG _hsp hmom c hc q hq
  obtain ⟨T, rfl⟩ := hG.exists_finset_coe
  have hq0 : 0 < q := by linarith
  -- Finite sums.
  rw [Finset.tsum_subtype' T (fun R => ENNReal.ofReal (c R ^ q) * μ (S R))]
  have hH : (fun x => ∑' R : (↑T : Set (Rectangle d)),
      ENNReal.ofReal (c R.1) * (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x) =
      fun x => ∑ R ∈ T, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x :=
    funext fun x => Finset.tsum_subtype' T
      (fun R => ENNReal.ofReal (c R) * (S R).indicator (fun _ => (1 : ℝ≥0∞)) x)
  rw [hH]
  -- Remove the members of measure zero.
  set Tp := T.filter (fun R => μ (S R) ≠ 0) with hTp
  have hTpT : Tp ⊆ T := Finset.filter_subset _ _
  have hSm : ∀ R ∈ T, MeasurableSet (S R) := fun R hR => (hS R (by simpa using hR)).1
  have hSfin : ∀ R ∈ T, μ (S R) ≠ ⊤ := fun R hR => (hS R (by simpa using hR)).2
  have hsumRHS : ∑ R ∈ T, ENNReal.ofReal (c R ^ q) * μ (S R) =
      ∑ R ∈ Tp, ENNReal.ofReal (c R ^ q) * μ (S R) :=
    (Finset.sum_filter_of_ne fun R _ h => right_ne_zero_of_mul h).symm
  have hN : μ (⋃ R ∈ T.filter (fun R => μ (S R) = 0), S R) = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun R hR => (Finset.mem_filter.1 hR).2
  have hae : (fun x => ∑ R ∈ T, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x) =ᵐ[μ]
      fun x => ∑ R ∈ Tp, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hx
    refine (Finset.sum_filter_of_ne fun R hR h => ?_).symm
    intro h0
    have hxR : x ∈ S R := by
      by_contra hxR; simp [indicator_of_notMem hxR] at h
    exact hx (mem_biUnion (Finset.mem_filter.2 ⟨hR, h0⟩) hxR)
  rw [eLpNorm_congr_ae hae, hsumRHS]
  -- Restrict the measure to the shadow `U` of the remaining members.
  set U := ⋃ R ∈ Tp, S R with hU
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion Tp fun R hR => hSm R (hTpT hR)
  have hUfin : μ U ≠ ⊤ :=
    ((measure_biUnion_finset_le Tp S).trans_lt
      (ENNReal.sum_lt_top.2 fun R hR => (hSfin R (hTpT hR)).lt_top)).ne
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.2 hUfin
  have hSU : ∀ R ∈ Tp, S R ⊆ U := fun R hR => subset_biUnion_of_mem (u := S) hR
  have hrestrict : ∀ R ∈ Tp, μ.restrict U (S R) = μ (S R) := fun R hR => by
    rw [Measure.restrict_apply (hSm R (hTpT hR)), inter_eq_left.2 (hSU R hR)]
  set H := fun x => ∑ R ∈ Tp, ENNReal.ofReal (c R) * (S R).indicator (fun _ => (1 : ℝ≥0∞)) x
    with hH_def
  have hHm : Measurable H :=
    Finset.measurable_sum Tp fun R hR => measurable_const.mul
      (measurable_const.indicator (hSm R (hTpT hR)))
  have hsupp : Function.support H ⊆ U := by
    intro x hx
    obtain ⟨R, hR, hxR⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have : x ∈ S R := by
      by_contra hxR'; simp [indicator_of_notMem hxR'] at hxR
    exact mem_biUnion hR this
  rw [← eLpNorm_restrict_eq_of_support_subset hHm.aestronglyMeasurable hsupp]
  -- The moment hypothesis for the restricted measure.
  have hmom' : ∀ T' ⊆ Tp, ∀ r : ℝ, 2 ≤ r →
      eLpNorm (setOverlap S ↑T') (ENNReal.ofReal r) (μ.restrict U) ≤
        ENNReal.ofReal (B * r ^ β) * (μ.restrict U) (setShadow S ↑T') ^ (1 / r) := by
    intro T' hT' r hr
    have hshU : setShadow S ↑T' ⊆ U := by
      rw [setShadow_eq_biUnion]
      exact biUnion_subset_biUnion_left fun R hR => hT' hR
    have hshm : MeasurableSet (setShadow S ↑T') := by
      rw [setShadow_eq_biUnion]
      exact Finset.measurableSet_biUnion T' fun R hR => hSm R (hTpT (hT' hR))
    rw [Measure.restrict_apply hshm, inter_eq_left.2 hshU]
    refine le_trans (eLpNorm_mono_measure _ Measure.restrict_le_self) ?_
    exact hmom ↑T' (by exact_mod_cast hT'.trans hTpT) r hr
  have hpos' : ∀ R ∈ Tp, μ.restrict U (S R) ≠ 0 := fun R hR => by
    rw [hrestrict R hR]; exact (Finset.mem_filter.1 hR).2
  have hint := coefficient_lintegral_le (μ := μ.restrict U) hB (fun R hR => hSm R (hTpT hR))
    hpos' hmom' c hc (by linarith : (1 : ℝ) ≤ q)
  have hX : ∑ R ∈ Tp, ENNReal.ofReal (c R ^ q) * (μ.restrict U) (S R) =
      ∑ R ∈ Tp, ENNReal.ofReal (c R ^ q) * μ (S R) :=
    Finset.sum_congr rfl fun R hR => by rw [hrestrict R hR]
  rw [hX] at hint
  -- From the integral to the norm.
  set X := ∑ R ∈ Tp, ENNReal.ofReal (c R ^ q) * μ (S R)
  set D := 2 * B * (2 * q) ^ β with hD_def
  have hD : 0 ≤ D := by rw [hD_def]; positivity
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
    hHm.aestronglyMeasurable, hqr]
  simp only [eNorm_eq_self]
  have h1q : 0 ≤ 1 / q := by positivity
  calc (∫⁻ x, H x ^ q ∂μ.restrict U) ^ (1 / q)
      ≤ (ENNReal.ofReal (D ^ q) * 2 * X) ^ (1 / q) := ENNReal.rpow_le_rpow hint h1q
    _ = ENNReal.ofReal D * 2 ^ (1 / q) * X ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1q, ENNReal.mul_rpow_of_nonneg _ _ h1q,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hD _) h1q, one_div,
          Real.rpow_rpow_inv hD hq0.ne']
    _ ≤ ENNReal.ofReal D * 2 * X ^ (1 / q) := by
        gcongr
        calc (2 : ℝ≥0∞) ^ (1 / q) ≤ 2 ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by
                rw [div_le_one hq0]; linarith)
          _ = 2 := ENNReal.rpow_one 2
    _ = ENNReal.ofReal (2 ^ (β + 2) * B * q ^ β) * X ^ (1 / q) := by
        congr 1
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hD]
        congr 1
        rw [hD_def, Real.mul_rpow (by norm_num) hq0.le, Real.rpow_add two_pos,
          Real.rpow_two]
        ring

end CoefficientInequality

/-! ## Half-sparse moments to the strong bound (the passage from sparse overlap to strong L^p) -/

section OverlapStrong

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

variable {m : ℕ} {d : Fin m → ℕ}

/-- A subfamily of an `η`-sparse family is `η`-sparse, with the same sparse sets. -/
theorem SetSparse.mono {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {η : ℝ}
    {G G' : Set (Rectangle d)} (h : SetSparse μ S η G) (hG' : G' ⊆ G) :
    SetSparse μ S η G' := by
  obtain ⟨E, hE, hdisj⟩ := h
  exact ⟨E, fun R hR => hE R (hG' hR), hdisj.mono hG'⟩

/-- In a list ordered by decreasing values `a`, the members with value above a threshold
form an initial segment. -/
theorem exists_take_iff_of_pairwise {α : Type*} (a : α → ℝ≥0∞) (s : ℝ≥0∞) :
    ∀ l : List α, l.Pairwise (fun R R' => a R' ≤ a R) →
      ∃ k, ∀ R, R ∈ l.take k ↔ R ∈ l ∧ s < a R
  | [], _ => ⟨0, fun R => by simp⟩
  | R0 :: rest, h => by
    rw [List.pairwise_cons] at h
    by_cases h0 : s < a R0
    · obtain ⟨k, hk⟩ := exists_take_iff_of_pairwise a s rest h.2
      refine ⟨k + 1, fun R => ?_⟩
      rw [List.take_succ_cons, List.mem_cons, hk, List.mem_cons]
      constructor
      · rintro (rfl | ⟨hR, hs⟩)
        · exact ⟨Or.inl rfl, h0⟩
        · exact ⟨Or.inr hR, hs⟩
      · rintro ⟨rfl | hR, hs⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hR, hs⟩
    · refine ⟨0, fun R => ?_⟩
      simp only [List.take_zero, List.mem_nil_iff, false_iff, not_and, List.mem_cons]
      rintro (rfl | hR)
      · exact h0
      · exact fun hs => h0 (lt_of_lt_of_le hs (h.1 R hR))

/-- **The discrete duality** in the proof of the passage from sparse overlap to strong L^p. Let `G` be a finite
family of measurable members of finite measure, and suppose that the adjoint map
`(c_I) ↦ ∑_I c_I 1_I` satisfies the coefficient estimate from sparse overlap with constant `Φ` at `q = p'`. Then
the averages `a_I = ⟨|f|⟩_I^μ` satisfy `∑_I μ(I) a_I^p ≤ Φ^p ‖f‖_p^p`.

With `c_I = a_I^{p-1}` one has `∑_I μ(I) a_I^p = ∑_I c_I ∫_I |f| = ∫ |f| ∑_I c_I 1_I`, and
Hölder's inequality and the coefficient estimate from sparse overlap bound this by
`‖f‖_p Φ (∑_I μ(I) a_I^p)^{1/q}`, since `c_I^q = a_I^p`. -/
theorem sum_measure_mul_average_rpow_le {μ : Measure (Point d)}
    {S : Rectangle d → Set (Point d)} (Gf : Finset (Rectangle d))
    (hS : ∀ R ∈ Gf, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) {f : Point d → ℝ}
    (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 < p) {Φ : ℝ≥0∞} (hΦ : Φ ≠ 0)
    (hcoef : ∀ c : Rectangle d → ℝ, (∀ R, 0 ≤ c R) →
      eLpNorm (fun x => ∑ R ∈ Gf, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x)
          (ENNReal.ofReal (p / (p - 1))) μ ≤
        Φ * (∑ R ∈ Gf, ENNReal.ofReal (c R ^ (p / (p - 1))) * μ (S R)) ^ (1 / (p / (p - 1)))) :
    ∑ R ∈ Gf, μ (S R) * ((∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)) ^ p ≤
      Φ ^ p * eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set q := p / (p - 1) with hq_def
  have hq0 : 0 < q := div_pos hp0 hp1
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  set N := eLpNorm f (ENNReal.ofReal p) μ with hN_def
  have hNint : N = (∫⁻ x, ENNReal.ofReal |f x| ^ p ∂μ) ^ (1 / p) := by
    rw [hN_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, hpr]
    simp only [Real.eNorm_eq_ofReal_abs]
  rcases eq_or_ne N ⊤ with hNtop | hNtop
  · have hΦp : Φ ^ p ≠ 0 := (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hΦ) hp0.le).ne'
    rw [hNtop, ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top hΦp]
    exact le_top
  -- The averages are finite: `∫_I |f| ≤ ‖f‖_p μ(I)^{1/q}` by Hölder's inequality.
  set I : Rectangle d → ℝ≥0∞ := fun R => ∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ with hI_def
  set a : Rectangle d → ℝ≥0∞ := fun R => I R / μ (S R) with ha_def
  have hfa : AEMeasurable (fun y => ENNReal.ofReal |f y|) μ :=
    (continuous_abs.measurable.comp_aemeasurable hf).ennreal_ofReal
  have hIfin : ∀ R ∈ Gf, I R ≠ ⊤ := by
    intro R hR
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (S R)) hpq hfa.restrict
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, univ_inter,
      Measure.restrict_apply MeasurableSet.univ, one_mul] at hH
    refine ne_top_of_le_ne_top ?_ hH
    refine ENNReal.mul_ne_top ?_ (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hS R hR).2)
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) (ne_top_of_le_ne_top ?_
      (setLIntegral_le_lintegral (S R) _))
    have := hNtop
    rw [hNint] at this
    exact fun htop => this (by rw [htop, ENNReal.top_rpow_of_pos (by positivity)])
  have hafin : ∀ R ∈ Gf, a R ≠ ⊤ := by
    intro R hR
    by_cases h0 : μ (S R) = 0
    · have : I R = 0 := setLIntegral_measure_zero _ _ h0
      simp [ha_def, this]
    · exact ENNReal.div_ne_top (hIfin R hR) h0
  -- The coefficients `c_I = a_I^{p-1}`, with `c_I^q = a_I^p`.
  set c : Rectangle d → ℝ := fun R => (a R ^ (p - 1)).toReal with hc_def
  have hc0 : ∀ R, 0 ≤ c R := fun R => ENNReal.toReal_nonneg
  have hcR : ∀ R ∈ Gf, ENNReal.ofReal (c R) = a R ^ (p - 1) := fun R hR =>
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hp1.le (hafin R hR))
  have hcq : ∀ R ∈ Gf, ENNReal.ofReal (c R ^ q) = a R ^ p := by
    intro R hR
    rw [← ENNReal.ofReal_rpow_of_nonneg (hc0 R) hq0.le, hcR R hR, ← ENNReal.rpow_mul]
    congr 1
    rw [hq_def]
    field_simp
  -- `μ(I) a_I^p = c_I ∫_I |f|`.
  have hterm : ∀ R ∈ Gf, μ (S R) * a R ^ p = ENNReal.ofReal (c R) * I R := by
    intro R hR
    rw [hcR R hR]
    by_cases h0 : μ (S R) = 0
    · have : I R = 0 := setLIntegral_measure_zero _ _ h0
      rw [h0, this, zero_mul, mul_zero]
    · have hap : a R ^ p = a R ^ (p - 1) * a R := by
        rw [ennreal_rpow_mul_self hp1, sub_add_cancel]
      rw [hap, mul_left_comm, ha_def]
      simp only
      rw [ENNReal.mul_div_cancel h0 (hS R hR).2]
  -- `∑_I c_I ∫_I |f| = ∫ |f| H` with `H = ∑_I c_I 1_I`.
  set H : Point d → ℝ≥0∞ := fun x =>
    ∑ R ∈ Gf, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x with hH_def
  have hHm : Measurable H :=
    Finset.measurable_sum Gf fun R hR => measurable_const.mul
      (measurable_const.indicator (hS R hR).1)
  have hsum : ∑ R ∈ Gf, ENNReal.ofReal (c R) * I R =
      ∫⁻ x, ENNReal.ofReal |f x| * H x ∂μ := by
    calc ∑ R ∈ Gf, ENNReal.ofReal (c R) * I R
        = ∑ R ∈ Gf, ∫⁻ x, ENNReal.ofReal (c R) *
            (S R).indicator (fun y => ENNReal.ofReal |f y|) x ∂μ := by
          refine Finset.sum_congr rfl fun R hR => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator (hS R hR).1]
      _ = ∫⁻ x, ∑ R ∈ Gf, ENNReal.ofReal (c R) *
            (S R).indicator (fun y => ENNReal.ofReal |f y|) x ∂μ :=
          (lintegral_finsetSum' Gf fun R hR =>
            (hfa.indicator (hS R hR).1).const_mul _).symm
      _ = ∫⁻ x, ENNReal.ofReal |f x| * H x ∂μ := by
          refine lintegral_congr fun x => ?_
          rw [hH_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun R _ => ?_
          by_cases hx : x ∈ S R
          · simp [hx, mul_comm]
          · simp [hx]
  -- Hölder's inequality and the coefficient estimate from sparse overlap.
  set X := ∑ R ∈ Gf, μ (S R) * a R ^ p with hX_def
  have hXc : ∑ R ∈ Gf, ENNReal.ofReal (c R ^ q) * μ (S R) = X :=
    Finset.sum_congr rfl fun R hR => by rw [hcq R hR, mul_comm]
  have hHq : eLpNorm H (ENNReal.ofReal q) μ = (∫⁻ x, H x ^ q ∂μ) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
      hHm.aestronglyMeasurable, hqr]
    simp only [eNorm_eq_self]
  have hcoef' := hcoef c hc0
  rw [hXc] at hcoef'
  have hXle : X ≤ N * (Φ * X ^ (1 / q)) := by
    calc X = ∑ R ∈ Gf, ENNReal.ofReal (c R) * I R := Finset.sum_congr rfl hterm
      _ = ∫⁻ x, ENNReal.ofReal |f x| * H x ∂μ := hsum
      _ ≤ (∫⁻ x, ENNReal.ofReal |f x| ^ p ∂μ) ^ (1 / p) * (∫⁻ x, H x ^ q ∂μ) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hfa hHm.aemeasurable
      _ = N * eLpNorm H (ENNReal.ofReal q) μ := by rw [hNint, hHq]
      _ ≤ N * (Φ * X ^ (1 / q)) := by gcongr
  -- Cancel `X^{1/q}`, using `1/p + 1/q = 1` and `X < ∞`.
  have hXfin : X ≠ ⊤ := ENNReal.sum_ne_top.2 fun R hR =>
    ENNReal.mul_ne_top (hS R hR).2 (ENNReal.rpow_ne_top_of_nonneg hp0.le (hafin R hR))
  rcases eq_or_ne X 0 with hX0 | hX0
  · rw [hX0]; exact zero_le
  have hpq1 : 1 / q + 1 / p = 1 := by
    rw [hq_def, one_div_div]; field_simp; ring
  have hsplit : X = X ^ (1 / q) * X ^ (1 / p) := by
    rw [← ENNReal.rpow_add _ _ hX0 hXfin, hpq1, ENNReal.rpow_one]
  have hXq0 : X ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hX0) hXfin).ne'
  have hXqtop : X ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hXfin
  have h1 : X ^ (1 / p) ≤ Φ * N := by
    rw [← ENNReal.mul_le_mul_iff_right hXq0 hXqtop, ← hsplit]
    calc X ≤ N * (Φ * X ^ (1 / q)) := hXle
      _ = X ^ (1 / q) * (Φ * N) := by ring
  calc X = (X ^ (1 / p)) ^ p := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (Φ * N) ^ p := ENNReal.rpow_le_rpow h1 hp0.le
    _ = Φ ^ p * N ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0.le

/-- **The finite-family step** of the passage from sparse overlap to strong L^p. For a finite `F ⊆ E`, order
its members by decreasing average `⟨f⟩_I^μ` and let `G` be the family kept by the ordered
selection. At every level `t` the members with average greater than `t` form an initial
segment, so
`μ{M_{F,μ} f > t} ≤ K ∑_{I ∈ G, ⟨f⟩_I^μ > t} μ(I)` and, integrating,
`‖M_{F,μ} f‖_p^p ≤ K ∑_{I ∈ G} μ(I) (⟨f⟩_I^μ)^p`, with `K = 4 A²`. The discrete duality
`sum_measure_mul_average_rpow_le` bounds the last sum. -/
theorem lintegral_setAverageMaximal_finite_rpow_le {μ : Measure (Point d)} [SFinite μ]
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)} {A : ℝ}
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) (hex : FiniteExhaustion μ S E)
    (h2 : StrongBound μ S E 2 A) {F : Set (Rectangle d)} (hFE : F ⊆ E) (hF : F.Finite)
    {p : ℝ} (hp : 1 < p) {Φ : ℝ≥0∞} (hΦ : Φ ≠ 0)
    (hcoef : ∀ Gf : Finset (Rectangle d), (↑Gf : Set (Rectangle d)) ⊆ E →
      SetSparse μ S (1 / 2) ↑Gf → ∀ c : Rectangle d → ℝ, (∀ R, 0 ≤ c R) →
        eLpNorm (fun x => ∑ R ∈ Gf, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x)
            (ENNReal.ofReal (p / (p - 1))) μ ≤
          Φ * (∑ R ∈ Gf, ENNReal.ofReal (c R ^ (p / (p - 1))) * μ (S R)) ^ (1 / (p / (p - 1))))
    {f : Point d → ℝ} (hf : AEMeasurable f μ) :
    ∫⁻ x, setAverageMaximal μ S F f x ^ p ∂μ ≤
      ENNReal.ofReal (4 * A ^ 2) * (Φ ^ p * eLpNorm f (ENNReal.ofReal p) μ ^ p) := by
  classical
  have hp0 : 0 < p := by linarith
  set a : Rectangle d → ℝ≥0∞ := fun R => (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)
    with ha_def
  -- The members of `F`, listed by decreasing average.
  set l := hF.toFinset.toList.mergeSort (fun R R' => decide (a R' ≤ a R)) with hl_def
  have hperm : l.Perm hF.toFinset.toList := List.mergeSort_perm _ _
  have hnodup : l.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hmem : ∀ R, R ∈ l ↔ R ∈ F := fun R => by
    rw [hperm.mem_iff, Finset.mem_toList, Set.Finite.mem_toFinset]
  have hsorted : l.Pairwise (fun R R' => a R' ≤ a R) := by
    have h := List.pairwise_mergeSort (le := fun R R' => decide (a R' ≤ a R))
      (fun x y z hxy hyz => by simp only [decide_eq_true_eq] at *; exact hyz.trans hxy)
      (fun x y => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) hF.toFinset.toList
    simpa using h
  -- The ordered selection.
  obtain ⟨keep, -, hsparse, hseg⟩ := orderedHalfSparseSelection m d μ S E A hE hex h2 l hnodup
    fun R hR => hFE ((hmem R).1 hR)
  set Gf := l.toFinset.filter keep with hGf_def
  have hGf : (↑Gf : Set (Rectangle d)) = {R | R ∈ l ∧ keep R} := by
    ext R; simp [hGf_def]
  have hGfE : (↑Gf : Set (Rectangle d)) ⊆ E := by
    rw [hGf]; exact fun R hR => hFE ((hmem R).1 hR.1)
  -- The level sets of `M_{F,μ} f`.
  set K := ENNReal.ofReal (4 * A ^ 2)
  have hlevel : ∀ t : ℝ, μ {x | ENNReal.ofReal t < setAverageMaximal μ S F f x} ≤
      K * ∑ R ∈ Gf, {t : ℝ | ENNReal.ofReal t < a R}.indicator (fun _ => μ (S R)) t := by
    intro t
    obtain ⟨k, hk⟩ := exists_take_iff_of_pairwise a (ENNReal.ofReal t) l hsorted
    have hset : {x | ENNReal.ofReal t < setAverageMaximal μ S F f x} =
        setShadow S {R | R ∈ l.take k} := by
      ext x
      rw [mem_ofPred_eq, lt_setAverageMaximal_iff, setShadow_eq_biUnion, mem_iUnion₂]
      constructor
      · rintro ⟨R, hRF, hxR, hlt⟩
        exact ⟨R, (hk R).2 ⟨(hmem R).2 hRF, hlt⟩, hxR⟩
      · rintro ⟨R, hR, hxR⟩
        obtain ⟨hRl, hlt⟩ := (hk R).1 hR
        exact ⟨R, (hmem R).1 hRl, hxR, hlt⟩
    have hsub : {R | R ∈ l.take k ∧ keep R} =
        ↑(Gf.filter (fun R => ENNReal.ofReal t < a R)) := by
      ext R
      simp only [mem_ofPred_eq, Finset.coe_filter, hGf_def, Finset.mem_filter,
        List.mem_toFinset, hk]
      tauto
    rw [hset]
    refine (hseg k).2.trans ?_
    gcongr
    rw [hsub]
    refine (measure_setShadow_coe_finset_le μ S _).trans (le_of_eq ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun R _ => ?_
    simp only [indicator_apply, mem_ofPred_eq]
  -- Integration of the level-set bound.
  have hMm : Measurable (setAverageMaximal μ S F f) :=
    measurable_setAverageMaximal hF.countable (fun R hR => (hE R (hFE hR)).1) f
  have hw : Measurable fun t : ℝ => ENNReal.ofReal (p * t ^ (p - 1)) := by fun_prop
  have hlev_m : ∀ R, MeasurableSet {t : ℝ | ENNReal.ofReal t < a R} := fun R =>
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have hint : ∫⁻ x, setAverageMaximal μ S F f x ^ p ∂μ ≤
      K * ∑ R ∈ Gf, μ (S R) * a R ^ p := by
    rw [lintegral_rpow_eq_lintegral_meas_lt hMm hp0]
    calc ∫⁻ t in Ioi 0, μ {x | ENNReal.ofReal t < setAverageMaximal μ S F f x} *
          ENNReal.ofReal (p * t ^ (p - 1))
        ≤ ∫⁻ t in Ioi 0, K * ∑ R ∈ Gf, μ (S R) *
            {t : ℝ | ENNReal.ofReal t < a R}.indicator
              (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t := by
          refine lintegral_mono fun t => ?_
          calc μ {x | ENNReal.ofReal t < setAverageMaximal μ S F f x} *
                ENNReal.ofReal (p * t ^ (p - 1))
              ≤ (K * ∑ R ∈ Gf, {t : ℝ | ENNReal.ofReal t < a R}.indicator
                  (fun _ => μ (S R)) t) * ENNReal.ofReal (p * t ^ (p - 1)) := by
                gcongr
                exact hlevel t
            _ = K * ∑ R ∈ Gf, μ (S R) * {t : ℝ | ENNReal.ofReal t < a R}.indicator
                  (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t := by
                rw [mul_assoc, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun R _ => ?_
                by_cases ht : t ∈ {t : ℝ | ENNReal.ofReal t < a R}
                · rw [indicator_of_mem ht, indicator_of_mem ht]
                · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul, mul_zero]
      _ = K * ∑ R ∈ Gf, μ (S R) * a R ^ p := by
          have hmR : ∀ R ∈ Gf, Measurable fun t : ℝ => μ (S R) *
              {t : ℝ | ENNReal.ofReal t < a R}.indicator
                (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t := fun R _ =>
            measurable_const.mul (hw.indicator (hlev_m R))
          rw [lintegral_const_mul K (f := fun t => ∑ R ∈ Gf, μ (S R) *
              {t : ℝ | ENNReal.ofReal t < a R}.indicator
                (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t) (Finset.measurable_sum Gf hmR),
            lintegral_finsetSum Gf (f := fun R t => μ (S R) *
              {t : ℝ | ENNReal.ofReal t < a R}.indicator
                (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t) hmR]
          congr 1
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [lintegral_const_mul _ (hw.indicator (hlev_m R)),
            lintegral_Ioi_indicator_lt_rpow hp0 (a R)]
  -- The discrete duality for the kept family.
  have hdual := sum_measure_mul_average_rpow_le Gf (fun R hR => hE R (hGfE hR)) hf hp hΦ
    (hcoef Gf hGfE (by rw [hGf]; exact hsparse))
  exact hint.trans (by gcongr)

/-- **Half-sparse moments to the strong bound** (the passage from sparse overlap to strong L^p). For a finite
subfamily, the bound comes from the ordered selection, the level-set integration and the
discrete duality with `q = p'` against the coefficient estimate from sparse overlap
(`lintegral_setAverageMaximal_finite_rpow_le`). `FiniteExhaustion` and monotone convergence
pass to `E`. The constant is `max(1, 4A²) · max(C_β, 1)`, where `C_β` is the constant of
the coefficient estimate from sparse overlap; `(4A²)^{1/p} ≤ max(1, 4A²)`. -/
theorem fixedOverlapStrong : FixedOverlapStrong := by
  intro β A hβ
  obtain ⟨Cβ, hCβ⟩ := fixedCoefficients β hβ
  refine ⟨max 1 (4 * A ^ 2) * max Cβ 1, ?_⟩
  intro m d μ S E B hB hlf hE hex h2 hmomE p hp1 hp2 f hf
  have hp0 : 0 < p := by linarith
  set q := p / (p - 1) with hq_def
  have hq2 : 2 ≤ q := by
    rw [hq_def, le_div_iff₀ (by linarith)]; linarith
  have hq0 : 0 < q := by linarith
  set Φ := ENNReal.ofReal (max Cβ 1 * B * q ^ β) with hΦ_def
  have hΦ : Φ ≠ 0 := by
    rw [hΦ_def]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  -- The coefficient estimate from sparse overlap for the finite `1/2`-sparse subfamilies of `E`.
  have hcoef : ∀ Gf : Finset (Rectangle d), (↑Gf : Set (Rectangle d)) ⊆ E →
      SetSparse μ S (1 / 2) ↑Gf → ∀ c : Rectangle d → ℝ, (∀ R, 0 ≤ c R) →
        eLpNorm (fun x => ∑ R ∈ Gf, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x)
            (ENNReal.ofReal q) μ ≤
          Φ * (∑ R ∈ Gf, ENNReal.ofReal (c R ^ q) * μ (S R)) ^ (1 / q) := by
    intro Gf hGfE hsp c hc
    have h := hCβ m d μ S ↑Gf B hB (fun R hR => hE R (hGfE hR)) Gf.finite_toSet hsp
      (fun G' hG' r hr => hmomE G' (hG'.trans hGfE) (Gf.finite_toSet.subset hG')
        (hsp.mono hG') r hr) c hc q hq2
    have hL : (fun x => ∑' R : (↑Gf : Set (Rectangle d)),
        ENNReal.ofReal (c R.1) * (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x) =
        fun x => ∑ R ∈ Gf, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x :=
      funext fun x => Finset.tsum_subtype' Gf
        (fun R => ENNReal.ofReal (c R) * (S R).indicator (fun _ => (1 : ℝ≥0∞)) x)
    rw [hL, Finset.tsum_subtype' Gf (fun R => ENNReal.ofReal (c R ^ q) * μ (S R))] at h
    refine h.trans ?_
    have hΦle : ENNReal.ofReal (Cβ * B * q ^ β) ≤ Φ := by
      rw [hΦ_def]
      apply ENNReal.ofReal_le_ofReal
      have hBq : 0 ≤ B * q ^ β := by positivity
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hBq
    exact mul_le_mul_of_nonneg_right hΦle (by positivity)
  have hfin : ∀ F : Set (Rectangle d), F ⊆ E → F.Finite →
      ∫⁻ x, setAverageMaximal μ S F f x ^ p ∂μ ≤
        ENNReal.ofReal (4 * A ^ 2) * (Φ ^ p * eLpNorm f (ENNReal.ofReal p) μ ^ p) :=
    fun F hFE hF => lintegral_setAverageMaximal_finite_rpow_le hE hex h2 hFE hF hp1 hΦ hcoef hf
  -- Exhaustion by finite subfamilies and monotone convergence.
  obtain ⟨F, hFmono, hF, hae⟩ := hex f
  have hFm : ∀ N, Measurable (setAverageMaximal μ S (F N) f) := fun N =>
    measurable_setAverageMaximal (hF N).2.countable (fun R hR => (hE R ((hF N).1 hR)).1) f
  have hlint : ∫⁻ x, setAverageMaximal μ S E f x ^ p ∂μ ≤
      ENNReal.ofReal (4 * A ^ 2) * (Φ ^ p * eLpNorm f (ENNReal.ofReal p) μ ^ p) := by
    calc ∫⁻ x, setAverageMaximal μ S E f x ^ p ∂μ
        = ∫⁻ x, ⨆ N, setAverageMaximal μ S (F N) f x ^ p ∂μ := by
          refine lintegral_congr_ae (hae.mono fun x hx => ?_)
          show setAverageMaximal μ S E f x ^ p = ⨆ N, setAverageMaximal μ S (F N) f x ^ p
          rw [hx]
          exact (ENNReal.orderIsoRpow p hp0).map_iSup _
      _ = ⨆ N, ∫⁻ x, setAverageMaximal μ S (F N) f x ^ p ∂μ :=
          lintegral_iSup (fun N => (hFm N).pow_const p) fun N M hNM x =>
            ENNReal.rpow_le_rpow (setAverageMaximal_mono (hFmono hNM) f x) hp0.le
      _ ≤ _ := iSup_le fun N => hfin (F N) (hF N).1 (hF N).2
  -- From the integral to the norm.
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
    (aemeasurable_setAverageMaximal (fun R hR => (hE R hR).1) hex
      f).aestronglyMeasurable, hpr]
  simp only [eNorm_eq_self]
  have h1p : 0 ≤ 1 / p := by positivity
  set N := eLpNorm f (ENNReal.ofReal p) μ
  have hKle : ENNReal.ofReal (4 * A ^ 2) ^ (1 / p) ≤ ENNReal.ofReal (max 1 (4 * A ^ 2)) := by
    calc ENNReal.ofReal (4 * A ^ 2) ^ (1 / p) ≤ ENNReal.ofReal (max 1 (4 * A ^ 2)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_right _ _)) h1p
      _ ≤ ENNReal.ofReal (max 1 (4 * A ^ 2)) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _))
            (by rw [div_le_one hp0]; linarith)
      _ = ENNReal.ofReal (max 1 (4 * A ^ 2)) := ENNReal.rpow_one _
  calc (∫⁻ x, setAverageMaximal μ S E f x ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal (4 * A ^ 2) * (Φ ^ p * N ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint h1p
    _ = ENNReal.ofReal (4 * A ^ 2) ^ (1 / p) * (Φ * N) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1p, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (max 1 (4 * A ^ 2)) * (Φ * N) := by gcongr
    _ = ENNReal.ofReal (max 1 (4 * A ^ 2) * max Cβ 1 * B * (p / (p - 1)) ^ β) * N := by
        rw [hΦ_def, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

end OverlapStrong

end Zygmund.DyadicFamilies.FixedFamily
