module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Scalar integrals in the proof of the sparse `Φ`-Zygmund overlap

This file contains two calculus steps of the sparse overlap under the slice condition: the logarithmic integral below,
and the passage from moments to exponential integrability of the sparse overlap, described in the
section "From moments to exponential integrability".

## The logarithmic integral

In the proof of the sparse overlap under the slice condition, the layer-cake formula and the dyadic Zygmund estimate
lead to the integral
`∫_0^a t^{p-2} [log(e + a/t)]^k dt`, with `a = 2 f(x)`, `k = m - 2` and `1 < p ≤ 2`.
This file proves the bound `≲_k (p - 1)^{-(k+1)} a^{p-1}` by the substitutions of the
source: `t = a u` and `u = e^{-v}` (performed together as `t = a e^{-v}`), which give
`a^{p-1} ∫_0^∞ e^{-(p-1)v} [log(e + e^v)]^k dv`; then `log(e + e^v) ≤ 2 + v` and the
substitution `z = (p - 1) v` reduce the estimate to the finiteness of
`∫_0^∞ e^{-z} (2 + z)^k dz`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Nat

public section

namespace Zygmund.Endpoint

/-- `log(e + e^v) ≤ 2 + v` for `v ≥ 0`, since `e + e^v ≤ 2 e^{1+v} ≤ e^{2+v}`. -/
theorem log_exp_one_add_exp_le {v : ℝ} (hv : 0 ≤ v) :
    Real.log (Real.exp 1 + Real.exp v) ≤ 2 + v := by
  have hE : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hX : 1 ≤ Real.exp v := Real.one_le_exp hv
  have h : Real.exp 1 + Real.exp v ≤ Real.exp (2 + v) := by
    have h' : Real.exp (2 + v) = Real.exp 1 * (Real.exp 1 * Real.exp v) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have a1 : 2 * (Real.exp 1 * Real.exp v) ≤ Real.exp 1 * (Real.exp 1 * Real.exp v) :=
      mul_le_mul_of_nonneg_right hE (by positivity)
    have a2 : Real.exp 1 ≤ Real.exp 1 * Real.exp v :=
      le_mul_of_one_le_right (by positivity) hX
    have a3 : Real.exp v ≤ Real.exp 1 * Real.exp v :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    rw [h']; linarith
  calc Real.log (Real.exp 1 + Real.exp v) ≤ Real.log (Real.exp (2 + v)) :=
        Real.log_le_log (by positivity) h
    _ = 2 + v := Real.log_exp _

/-- The map `v ↦ a e^{-v}` sends `[0, ∞)` onto `(0, a]`. -/
theorem image_mul_exp_neg_Ici {a : ℝ} (ha : 0 < a) :
    (fun v => a * Real.exp (-v)) '' Ici 0 = Ioc 0 a := by
  ext t
  simp only [mem_image, mem_Ici, mem_Ioc]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨by positivity, ?_⟩
    have h1 : Real.exp (-v) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    nlinarith [Real.exp_pos (-v)]
  · rintro ⟨ht, hta⟩
    refine ⟨Real.log (a / t), Real.log_nonneg ((one_le_div ht).mpr hta), ?_⟩
    rw [Real.exp_neg, Real.exp_log (div_pos ha ht)]
    field_simp

/-- The substitution `t = a e^{-v}`, i.e. `t = a u` followed by `u = e^{-v}`:
`∫_{(0,a]} g(t) dt = ∫_{[0,∞)} a e^{-v} g(a e^{-v}) dv`. -/
theorem lintegral_Ioc_eq_lintegral_exp_neg {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioc 0 a, g t =
      ∫⁻ v in Ici 0, ENNReal.ofReal (a * Real.exp (-v)) * g (a * Real.exp (-v)) := by
  have hderiv : ∀ v ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun v => a * Real.exp (-v)) (-(a * Real.exp (-v))) (Ici 0) v := by
    intro v _
    have h : HasDerivAt (fun v => a * Real.exp (-v)) (a * (Real.exp (-v) * -1)) v :=
      ((Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)).const_mul a
    convert h.hasDerivWithinAt using 1
    ring
  have hinj : InjOn (fun v => a * Real.exp (-v)) (Ici 0) := by
    intro v _ w _ h
    have h' : Real.exp (-v) = Real.exp (-w) := mul_left_cancel₀ ha.ne' h
    have h'' : -v = -w := Real.exp_injective h'
    linarith
  calc ∫⁻ t in Ioc 0 a, g t
      = ∫⁻ t in (fun v => a * Real.exp (-v)) '' Ici 0, g t := by rw [image_mul_exp_neg_Ici ha]
    _ = ∫⁻ v in Ici 0, ENNReal.ofReal |-(a * Real.exp (-v))| * g (a * Real.exp (-v)) :=
        lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici hderiv hinj g
    _ = ∫⁻ v in Ici 0, ENNReal.ofReal (a * Real.exp (-v)) * g (a * Real.exp (-v)) := by
        refine lintegral_congr (fun v => ?_)
        rw [abs_neg, abs_of_pos (by positivity)]

/-- After `t = a e^{-v}`:
`∫_0^a t^{p-2} [log(e + a/t)]^k dt = a^{p-1} ∫_0^∞ e^{-(p-1)v} [log(e + e^v)]^k dv`. -/
theorem lintegral_rpow_log_eq (k : ℕ) (p : ℝ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (t ^ (p - 2) * Real.log (Real.exp 1 + a / t) ^ k) =
      ENNReal.ofReal (a ^ (p - 1)) *
        ∫⁻ v in Ici (0 : ℝ),
          ENNReal.ofReal (Real.exp (-((p - 1) * v)) * Real.log (Real.exp 1 + Real.exp v) ^ k) := by
  rw [lintegral_Ioc_eq_lintegral_exp_neg ha, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr (fun v => ?_)
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ a * Real.exp (-v)),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ a ^ (p - 1))]
  congr 1
  have h1 : a / (a * Real.exp (-v)) = Real.exp v := by rw [Real.exp_neg]; field_simp
  have h2 : (a * Real.exp (-v)) ^ (p - 2) = a ^ (p - 2) * Real.exp (-v * (p - 2)) := by
    rw [Real.mul_rpow ha.le (Real.exp_pos _).le, ← Real.exp_mul]
  have h3 : a ^ (p - 1) = a ^ (p - 2) * a := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ha, Real.rpow_one]
  have h4 : Real.exp (-((p - 1) * v)) = Real.exp (-v) * Real.exp (-v * (p - 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1, h2, h3, h4]; ring

/-- The substitution `z = ε v` for `0 < ε ≤ 1`:
`∫_0^∞ e^{-εv} (2 + v)^k dv ≤ ε^{-(k+1)} ∫_0^∞ e^{-z} (2 + z)^k dz`. -/
theorem lintegral_exp_neg_mul_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ) :
    ∫⁻ v in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(ε * v)) * (2 + v) ^ k) ≤
      ENNReal.ofReal (ε⁻¹ ^ (k + 1)) *
        ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-z) * (2 + z) ^ k) := by
  have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
  have hεinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have himage : (fun z => ε⁻¹ * z) '' Ici 0 = Ici 0 := by
    ext v
    simp only [mem_image, mem_Ici]
    constructor
    · rintro ⟨z, hz, rfl⟩; positivity
    · intro hv; exact ⟨ε * v, by positivity, by field_simp⟩
  have hderiv : ∀ z ∈ Ici (0 : ℝ), HasDerivWithinAt (fun z => ε⁻¹ * z) ε⁻¹ (Ici 0) z := by
    intro z _
    have h := (hasDerivAt_id' z).const_mul ε⁻¹
    convert h.hasDerivWithinAt using 1
    ring
  have hinj : InjOn (fun z => ε⁻¹ * z) (Ici 0) :=
    fun z _ w _ h => mul_left_cancel₀ hεinv.ne' h
  calc ∫⁻ v in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(ε * v)) * (2 + v) ^ k)
      = ∫⁻ v in (fun z => ε⁻¹ * z) '' Ici 0,
          ENNReal.ofReal (Real.exp (-(ε * v)) * (2 + v) ^ k) := by rw [himage]
    _ = ∫⁻ z in Ici 0, ENNReal.ofReal |ε⁻¹| *
          ENNReal.ofReal (Real.exp (-(ε * (ε⁻¹ * z))) * (2 + ε⁻¹ * z) ^ k) :=
        lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici hderiv hinj _
    _ ≤ ∫⁻ z in Ici 0, ENNReal.ofReal (ε⁻¹ ^ (k + 1)) *
          ENNReal.ofReal (Real.exp (-z) * (2 + z) ^ k) := by
        refine setLIntegral_mono' measurableSet_Ici (fun z hz => ?_)
        have hz : 0 ≤ z := hz
        rw [abs_of_pos hεinv, ← ENNReal.ofReal_mul hεinv.le,
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : ε * (ε⁻¹ * z) = z := by field_simp
        rw [h1]
        -- `2 + z/ε ≤ (2 + z)/ε` because `ε ≤ 1`.
        have h2 : 2 + ε⁻¹ * z ≤ ε⁻¹ * (2 + z) := by nlinarith
        have h3 : (2 + ε⁻¹ * z) ^ k ≤ (ε⁻¹ * (2 + z)) ^ k :=
          pow_le_pow_left₀ (by positivity) h2 k
        calc ε⁻¹ * (Real.exp (-z) * (2 + ε⁻¹ * z) ^ k)
            ≤ ε⁻¹ * (Real.exp (-z) * (ε⁻¹ * (2 + z)) ^ k) := by gcongr
          _ = ε⁻¹ ^ (k + 1) * (Real.exp (-z) * (2 + z) ^ k) := by
              rw [mul_pow, pow_succ]; ring
    _ = ENNReal.ofReal (ε⁻¹ ^ (k + 1)) *
          ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-z) * (2 + z) ^ k) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- `∫_0^∞ e^{-z} (2 + z)^k dz < ∞`, from `(2 + z)^k ≤ 2^k k! e^{(2+z)/2}`. -/
theorem lintegral_exp_neg_mul_two_add_pow_lt_top (k : ℕ) :
    ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-z) * (2 + z) ^ k) < ∞ := by
  have hint : IntegrableOn (fun z : ℝ => Real.exp (-(1 / 2) * z)) (Ici 0) :=
    (exp_neg_integrableOn_Ioi (-1) (by norm_num)).mono_set (Ici_subset_Ioi.mpr (by norm_num))
  have hfin := hint.lintegral_lt_top
  have hbound : ∀ z ∈ Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-z) * (2 + z) ^ k) ≤
      ENNReal.ofReal (2 ^ k * k ! * Real.exp 1) *
        ENNReal.ofReal (Real.exp (-(1 / 2) * z)) := by
    intro z hz
    have hz : 0 ≤ z := hz
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := Real.pow_div_factorial_le_exp ((2 + z) / 2) (by positivity) k
    have hk : (0 : ℝ) < k ! := by positivity
    have h2 : (2 + z) ^ k ≤ 2 ^ k * k ! * Real.exp ((2 + z) / 2) := by
      rw [div_le_iff₀ hk, div_pow, div_le_iff₀ (by positivity)] at h1
      linarith
    have h3 : Real.exp (-z) * Real.exp ((2 + z) / 2) = Real.exp 1 * Real.exp (-(1 / 2) * z) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc Real.exp (-z) * (2 + z) ^ k
        ≤ Real.exp (-z) * (2 ^ k * k ! * Real.exp ((2 + z) / 2)) := by gcongr
      _ = 2 ^ k * k ! * (Real.exp (-z) * Real.exp ((2 + z) / 2)) := by ring
      _ = 2 ^ k * k ! * Real.exp 1 * Real.exp (-(1 / 2) * z) := by rw [h3]; ring
  calc ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-z) * (2 + z) ^ k)
      ≤ ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal (2 ^ k * k ! * Real.exp 1) *
          ENNReal.ofReal (Real.exp (-(1 / 2) * z)) := setLIntegral_mono' measurableSet_Ici hbound
    _ = ENNReal.ofReal (2 ^ k * k ! * Real.exp 1) *
          ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-(1 / 2) * z)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- The logarithmic integral of the sparse overlap under the slice condition: there is `C_k`, depending only on `k`, with
`∫_0^a t^{p-2} [log(e + a/t)]^k dt ≤ C_k (p - 1)^{-(k+1)} a^{p-1}`
for `1 < p ≤ 2` and `a > 0`. -/
theorem lintegral_rpow_log_le (k : ℕ) :
    ∃ Ck : ℝ, 0 < Ck ∧ ∀ p : ℝ, 1 < p → p ≤ 2 → ∀ a : ℝ, 0 < a →
      ∫⁻ t in Set.Ioc (0 : ℝ) a,
          ENNReal.ofReal (t ^ (p - 2) * Real.log (Real.exp 1 + a / t) ^ k) ≤
        ENNReal.ofReal (Ck * ((p - 1)⁻¹) ^ (k + 1) * a ^ (p - 1)) := by
  set J := ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-z) * (2 + z) ^ k) with hJ_def
  have hJ : J < ∞ := lintegral_exp_neg_mul_two_add_pow_lt_top k
  refine ⟨J.toReal + 1, by positivity, fun p hp1 hp2 a ha => ?_⟩
  have hε : 0 < p - 1 := by linarith
  have hε1 : p - 1 ≤ 1 := by linarith
  rw [lintegral_rpow_log_eq k p ha]
  calc ENNReal.ofReal (a ^ (p - 1)) *
        ∫⁻ v in Ici (0 : ℝ),
          ENNReal.ofReal (Real.exp (-((p - 1) * v)) * Real.log (Real.exp 1 + Real.exp v) ^ k)
      ≤ ENNReal.ofReal (a ^ (p - 1)) *
          ∫⁻ v in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-((p - 1) * v)) * (2 + v) ^ k) := by
        -- `log(e + e^v) ≤ 2 + v ≲ 1 + v`
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine setLIntegral_mono' measurableSet_Ici (fun v hv => ENNReal.ofReal_le_ofReal ?_)
        have hv : 0 ≤ v := hv
        have h0 : 0 ≤ Real.log (Real.exp 1 + Real.exp v) :=
          Real.log_nonneg (by linarith [Real.add_one_le_exp 1, Real.exp_pos v])
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (log_exp_one_add_exp_le hv) k)
          (Real.exp_pos _).le
    _ ≤ ENNReal.ofReal (a ^ (p - 1)) * (ENNReal.ofReal ((p - 1)⁻¹ ^ (k + 1)) * J) :=
        mul_le_mul_of_nonneg_left (lintegral_exp_neg_mul_le hε hε1 k) (by positivity)
    _ = ENNReal.ofReal (J.toReal * ((p - 1)⁻¹) ^ (k + 1) * a ^ (p - 1)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_toReal hJ.ne]
        ring
    _ ≤ ENNReal.ofReal ((J.toReal + 1) * ((p - 1)⁻¹) ^ (k + 1) * a ^ (p - 1)) := by
        apply ENNReal.ofReal_le_ofReal
        gcongr
        linarith

/-! ## From moments to exponential integrability

The last step of the sparse overlap under the slice condition is the passage from moments to exponential integrability in
the proof of the sparse overlap (the sparse exponential overlap bound). Write `u = H/K`. The moment bounds
`∫ H^q dμ ≤ (K q^j)^q μ(S)`, real `q ≥ 2`, give by Chebyshev's inequality
`μ({u > t}) ≤ (q^j/t)^q μ(S)`. For large `t` the choice `q = (t/e²)^{1/j} ≥ 2` gives
`(q^j/t)^q = e^{-2q}`; for small `t` the trivial bound `μ(S ∩ {u > t}) ≤ μ(S)` is used. Hence
`μ(S ∩ {u > t}) ≤ C₀ exp(-c₀ t^{1/j}) μ(S)` for all `t ≥ 0`, with `c₀ = 2 e^{-2/j}` and
`C₀ = e^4`. For `0 < c < c₀` the exponential layer-cake formula
```
∫_S e^{c u^{1/j}} dμ = μ(S) + ∫_S ∫_0^{u^{1/j}} c e^{cs} ds dμ
                    = μ(S) + ∫_0^∞ c e^{cs} μ(S ∩ {u^{1/j} > s}) ds
```
then gives `∫_S e^{c u^{1/j}} dμ ≤ (1 + C₀ c ∫_0^∞ e^{-(c₀-c)s} ds) μ(S)`. -/

/-- Chebyshev's inequality for one moment: if `∫ H^q dμ ≤ (K q^j)^q μ(S)` with `q > 0`, then
`μ({H/K > t}) ≤ (q^j/t)^q μ(S)` for every `t > 0`. -/
theorem measure_lt_div_le_of_moment {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {H : α → ℝ} {K : ℝ} (hH : Measurable H) (hK : 0 < K)
    (j : ℕ) {q : ℝ} (hq : 0 < q)
    (hmom : ∫⁻ x, ENNReal.ofReal (H x ^ q) ∂μ ≤ ENNReal.ofReal ((K * q ^ j) ^ q) * μ S)
    {t : ℝ} (ht : 0 < t) :
    μ {x | t < H x / K} ≤ ENNReal.ofReal ((q ^ j / t) ^ q) * μ S := by
  have htK : 0 < (t * K) ^ q := Real.rpow_pos_of_pos (mul_pos ht hK) q
  -- `(tK)^q 1_{u > t} ≤ H^q`
  have hsub : {x | t < H x / K} ⊆
      {x | ENNReal.ofReal ((t * K) ^ q) ≤ ENNReal.ofReal (H x ^ q)} := by
    intro x hx
    have hx' : t * K < H x := by
      have := (lt_div_iff₀ hK).mp hx
      linarith
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_pos ht hK).le hx'.le hq.le)
  have hcheb : ENNReal.ofReal ((t * K) ^ q) * μ {x | t < H x / K} ≤
      ENNReal.ofReal ((K * q ^ j) ^ q) * μ S :=
    (mul_le_mul' le_rfl (measure_mono hsub)).trans
      ((mul_meas_ge_le_lintegral₀ (hH.pow_const q).ennreal_ofReal.aemeasurable _).trans hmom)
  have hscal : ((t * K) ^ q)⁻¹ * (K * q ^ j) ^ q = (q ^ j / t) ^ q := by
    rw [← div_eq_inv_mul, ← Real.div_rpow (by positivity) (mul_pos ht hK).le]
    congr 1
    field_simp
  calc μ {x | t < H x / K}
      = ENNReal.ofReal ((t * K) ^ q)⁻¹ * (ENNReal.ofReal ((t * K) ^ q) * μ {x | t < H x / K}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr htK.le), inv_mul_cancel₀ htK.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal ((t * K) ^ q)⁻¹ * (ENNReal.ofReal ((K * q ^ j) ^ q) * μ S) :=
        mul_le_mul' le_rfl hcheb
    _ = ENNReal.ofReal ((q ^ j / t) ^ q) * μ S := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr htK.le), hscal]

/-- The optimized exponent in the proof of the sparse overlap: for `t > 0` and
`q = (t/e²)^{1/j}` one has `q^j = t/e²`, hence `(q^j/t)^q = e^{-2q}`. -/
theorem rpow_div_pow_optimal (j : ℕ) (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t) :
    (((t / Real.exp 2) ^ ((j : ℝ)⁻¹)) ^ j / t) ^ ((t / Real.exp 2) ^ ((j : ℝ)⁻¹)) =
      Real.exp (-2 * (t / Real.exp 2) ^ ((j : ℝ)⁻¹)) := by
  rw [Real.rpow_inv_natCast_pow (by positivity) (by omega),
    show t / Real.exp 2 / t = Real.exp (-2) by rw [Real.exp_neg]; field_simp, ← Real.exp_mul]

/-- The stretched-exponential tail in the proof of the sparse overlap: if
`∫ H^q dμ ≤ (K q^j)^q μ(S)` for all real `q ≥ 2`, then for every `t ≥ 0`
`μ(S ∩ {H/K > t}) ≤ C₀ exp(-c₀ t^{1/j}) μ(S)`, with `c₀ = 2 e^{-2/j}` and `C₀ = e^4`.
For `q = (t/e²)^{1/j} ≥ 2` this is Chebyshev's inequality with the optimized exponent;
otherwise `c₀ t^{1/j} = 2q < 4` and the trivial bound `μ(S ∩ {H/K > t}) ≤ μ(S)` suffices. -/
theorem measure_inter_lt_le_tail (j : ℕ) (hj : 1 ≤ j) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {H : α → ℝ} {K : ℝ} (hH : Measurable H) (hK : 0 < K)
    (hmom : ∀ q : ℝ, 2 ≤ q →
      ∫⁻ x, ENNReal.ofReal (H x ^ q) ∂μ ≤ ENNReal.ofReal ((K * q ^ j) ^ q) * μ S)
    {t : ℝ} (ht : 0 ≤ t) :
    μ (S ∩ {x | t < H x / K}) ≤
      ENNReal.ofReal (Real.exp 4 *
        Real.exp (-(2 / Real.exp 2 ^ ((j : ℝ)⁻¹) * t ^ ((j : ℝ)⁻¹)))) * μ S := by
  set q := (t / Real.exp 2) ^ ((j : ℝ)⁻¹) with hq_def
  -- `c₀ t^{1/j} = 2 q`
  have hc₀q : 2 / Real.exp 2 ^ ((j : ℝ)⁻¹) * t ^ ((j : ℝ)⁻¹) = 2 * q := by
    rw [hq_def, Real.div_rpow ht (Real.exp_pos 2).le]
    ring
  rw [hc₀q]
  rcases lt_or_ge q 2 with hq2 | hq2
  · -- small `t`: the trivial bound
    have h1 : (1 : ℝ) ≤ Real.exp 4 * Real.exp (-(2 * q)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc μ (S ∩ {x | t < H x / K}) ≤ μ S := measure_mono inter_subset_left
      _ = ENNReal.ofReal 1 * μ S := by rw [ENNReal.ofReal_one, one_mul]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal h1) le_rfl
  · -- large `t`: Chebyshev with the optimized exponent `q = (t/e²)^{1/j}`
    have ht0 : 0 < t := by
      rcases ht.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [hq_def, ← h, zero_div, Real.zero_rpow (inv_ne_zero (by exact_mod_cast (by omega : j ≠ 0)))] at hq2
        norm_num at hq2
    have h1 : Real.exp (-(2 * q)) ≤ Real.exp 4 * Real.exp (-(2 * q)) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by norm_num))
    calc μ (S ∩ {x | t < H x / K}) ≤ μ {x | t < H x / K} := measure_mono inter_subset_right
      _ ≤ ENNReal.ofReal ((q ^ j / t) ^ q) * μ S :=
          measure_lt_div_le_of_moment hH hK j (by linarith) (hmom q hq2) ht0
      _ = ENNReal.ofReal (Real.exp (-(2 * q))) * μ S := by
          rw [hq_def, rpow_div_pow_optimal j hj ht0, neg_mul]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal h1) le_rfl

/-- The exponential layer-cake formula: for `c ∈ ℝ` and `y ≥ 0`,
`e^{cy} - 1 = ∫_0^y c e^{cs} ds`. -/
theorem integral_mul_exp_mul (c y : ℝ) :
    ∫ s in (0 : ℝ)..y, c * Real.exp (c * s) = Real.exp (c * y) - 1 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y)
    (f := fun s => Real.exp (c * s)) (f' := fun s => c * Real.exp (c * s))
    (fun s _ => by
      have := ((hasDerivAt_id' s).const_mul c).exp
      convert this using 1
      ring)
    ((by fun_prop : Continuous fun s : ℝ => c * Real.exp (c * s)).intervalIntegrable _ _)
  simp only [mul_zero, Real.exp_zero] at h
  exact h

/-- Moments to exponential integrability, the sparse exponential overlap bound in the proof of
the sparse overlap: for `j ≥ 1` there are `c, C > 0`, depending only on `j`, such that whenever
`H ≥ 0` is measurable, `K > 0` and `∫ H^q dμ ≤ (K q^j)^q μ(S)` for all real `q ≥ 2`, then
`∫_S exp(c (H/K)^{1/j}) dμ ≤ C μ(S)`. Here `c = c₀/2` and
`C = 1 + C₀ c ∫_0^∞ e^{-(c₀-c)s} ds`, with `c₀, C₀` from `measure_inter_lt_le_tail`. -/
theorem lintegral_exp_le_of_moments_tail (j : ℕ) (hj : 1 ≤ j) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α) (H : α → ℝ) (K : ℝ),
        Measurable H → (∀ x, 0 ≤ H x) → 0 < K →
        (∀ q : ℝ, 2 ≤ q →
          ∫⁻ x, ENNReal.ofReal (H x ^ q) ∂μ ≤ ENNReal.ofReal ((K * q ^ j) ^ q) * μ S) →
        ∫⁻ x in S, ENNReal.ofReal (Real.exp (c * (H x / K) ^ ((j : ℝ)⁻¹))) ∂μ ≤
          ENNReal.ofReal C * μ S := by
  set c₀ : ℝ := 2 / Real.exp 2 ^ ((j : ℝ)⁻¹) with hc₀_def
  have hc₀ : 0 < c₀ := by rw [hc₀_def]; positivity
  set c : ℝ := c₀ / 2 with hc_def
  have hc : 0 < c := by rw [hc_def]; positivity
  have hc₀c : 0 < c₀ - c := by rw [hc_def]; linarith
  -- `I = C₀ c ∫_0^∞ e^{-(c₀-c)s} ds < ∞`
  set I : ℝ≥0∞ := ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp 4 * c * Real.exp (-(c₀ - c) * s))
    with hI_def
  have hI : I < ∞ :=
    (Integrable.const_mul (exp_neg_integrableOn_Ioi 0 hc₀c) (Real.exp 4 * c)).lintegral_lt_top
  refine ⟨c, 1 + I.toReal, hc, by positivity, ?_⟩
  intro α _ μ S H K hH hH0 hK hmom
  set v : α → ℝ := fun x => (H x / K) ^ ((j : ℝ)⁻¹) with hv_def
  have hvm : Measurable v := (hH.div_const K).pow_const _
  have hv0 : ∀ x, 0 ≤ v x := fun x => Real.rpow_nonneg (div_nonneg (hH0 x) hK.le) _
  have hj0 : j ≠ 0 := by omega
  -- the tail in the variable `s = t^{1/j}`: `{v > s} = {H/K > s^j}`
  have htail : ∀ s : ℝ, 0 < s → μ.restrict S {x | s < v x} ≤
      ENNReal.ofReal (Real.exp 4 * Real.exp (-(c₀ * s))) * μ S := by
    intro s hs
    have hset : {x | s < v x} = {x | s ^ j < H x / K} := by
      ext x
      show s < v x ↔ s ^ j < H x / K
      have hvj : v x ^ j = H x / K := Real.rpow_inv_natCast_pow (div_nonneg (hH0 x) hK.le) hj0
      constructor
      · intro h
        rw [← hvj]
        exact pow_lt_pow_left₀ h hs.le hj0
      · intro h
        rw [← hvj] at h
        exact lt_of_pow_lt_pow_left₀ j (hv0 x) h
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hvm), hset, inter_comm]
    have := measure_inter_lt_le_tail j hj hH hK hmom (pow_nonneg hs.le j)
    rwa [Real.pow_rpow_inv_natCast hs.le hj0] at this
  -- the exponential layer-cake formula
  have hcake : ∫⁻ x in S, ENNReal.ofReal (∫ s in (0 : ℝ)..v x, c * Real.exp (c * s)) ∂μ =
      ∫⁻ s in Ioi 0, μ.restrict S {x | s < v x} * ENNReal.ofReal (c * Real.exp (c * s)) :=
    lintegral_comp_eq_lintegral_meas_lt_mul (μ.restrict S) (Eventually.of_forall hv0)
      hvm.aemeasurable
      (fun _ _ => (by fun_prop : Continuous fun s : ℝ => c * Real.exp (c * s)).intervalIntegrable _ _)
      (Eventually.of_forall fun s => by positivity)
  have hIm : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp 4 * c * Real.exp (-(c₀ - c) * s)) :=
    ENNReal.measurable_ofReal.comp
      (by fun_prop : Continuous fun s : ℝ => Real.exp 4 * c * Real.exp (-(c₀ - c) * s)).measurable
  show ∫⁻ x in S, ENNReal.ofReal (Real.exp (c * v x)) ∂μ ≤ _
  calc ∫⁻ x in S, ENNReal.ofReal (Real.exp (c * v x)) ∂μ
      = ∫⁻ x in S, (1 + ENNReal.ofReal (∫ s in (0 : ℝ)..v x, c * Real.exp (c * s))) ∂μ := by
        refine lintegral_congr fun x => ?_
        have h1 : 0 ≤ Real.exp (c * v x) - 1 := by
          have := Real.one_le_exp (mul_nonneg hc.le (hv0 x))
          linarith
        rw [integral_mul_exp_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h1]
        congr 1
        ring
    _ = μ S + ∫⁻ x in S, ENNReal.ofReal (∫ s in (0 : ℝ)..v x, c * Real.exp (c * s)) ∂μ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    _ = μ S + ∫⁻ s in Ioi 0, μ.restrict S {x | s < v x} * ENNReal.ofReal (c * Real.exp (c * s)) := by
        rw [hcake]
    _ ≤ μ S + ∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp 4 * c * Real.exp (-(c₀ - c) * s)) * μ S := by
        refine add_le_add le_rfl (setLIntegral_mono' measurableSet_Ioi fun s hs => ?_)
        calc μ.restrict S {x | s < v x} * ENNReal.ofReal (c * Real.exp (c * s))
            ≤ ENNReal.ofReal (Real.exp 4 * Real.exp (-(c₀ * s))) * μ S *
                ENNReal.ofReal (c * Real.exp (c * s)) :=
              mul_le_mul' (htail s hs) le_rfl
          _ = ENNReal.ofReal (Real.exp 4 * c * Real.exp (-(c₀ - c) * s)) * μ S := by
              rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              rw [show -(c₀ - c) * s = -(c₀ * s) + c * s by ring, Real.exp_add]
              ring
    _ = μ S + I * μ S := by rw [lintegral_mul_const _ hIm]
    _ = ENNReal.ofReal (1 + I.toReal) * μ S := by
        rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal hI.ne, add_mul, one_mul]

/-! ### An auxiliary series argument

The following alternative passage from integer moments to exponential integrability expands the
exponential in its power series. It is an auxiliary fact; the proof of the sparse overlap under the slice condition uses
`lintegral_exp_le_of_moments_tail` above. -/

/-- The exponential series `exp y = ∑ y^n / n!`. -/
theorem exp_eq_tsum_pow_div_factorial (y : ℝ) : Real.exp y = ∑' n : ℕ, y ^ n / n ! := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Integer moments `∫ G^p dμ ≤ p^p μ(S)` for `p ≥ N` give
`∫_S exp(G / (2e)) dμ ≤ (e (1 + N^N) + 2) μ(S)`.
Expand the exponential; the terms with `p ≥ N` are at most `(p^p / p!) (2e)^{-p} ≤ 2^{-p}`,
and the terms with `p < N` use `G^p ≤ 1 + G^N`. -/
theorem lintegral_exp_le_of_nat_moments {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} {G : α → ℝ} (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (N : ℕ)
    (hmom : ∀ p : ℕ, N ≤ p →
      ∫⁻ x, ENNReal.ofReal (G x ^ p) ∂μ ≤ ENNReal.ofReal ((p : ℝ) ^ p) * μ S) :
    ∫⁻ x in S, ENNReal.ofReal (Real.exp ((2 * Real.exp 1)⁻¹ * G x)) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 * (1 + (N : ℝ) ^ N) + 2) * μ S := by
  have hc0 : 0 < (2 * Real.exp 1)⁻¹ := by positivity
  have hce : (2 * Real.exp 1)⁻¹ * Real.exp 1 = 1 / 2 := by
    field_simp
  have hc1 : (2 * Real.exp 1)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]; linarith [Real.add_one_le_exp (1 : ℝ)]
  -- The exponential series, term by term.
  have hseries : ∀ x, ENNReal.ofReal (Real.exp ((2 * Real.exp 1)⁻¹ * G x)) =
      ∑' p : ℕ, ENNReal.ofReal ((2 * Real.exp 1)⁻¹ ^ p / p !) * ENNReal.ofReal (G x ^ p) := by
    intro x
    have hx := hG0 x
    rw [exp_eq_tsum_pow_div_factorial,
      ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial _)]
    refine tsum_congr (fun p => ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow]; ring
  -- Each moment over `S`, using `G^p ≤ 1 + G^{max p N}`.
  have hterm : ∀ p : ℕ, ∫⁻ x in S, ENNReal.ofReal (G x ^ p) ∂μ ≤
      ENNReal.ofReal (1 + ((max p N : ℕ) : ℝ) ^ (max p N)) * μ S := by
    intro p
    have hpt : ∀ x, ENNReal.ofReal (G x ^ p) ≤ 1 + ENNReal.ofReal (G x ^ (max p N)) := by
      intro x
      have h : G x ^ p ≤ 1 + G x ^ (max p N) := by
        rcases le_total (G x) 1 with h1 | h1
        · have h2 : G x ^ p ≤ 1 := pow_le_one₀ (hG0 x) h1
          have h3 : 0 ≤ G x ^ (max p N) := pow_nonneg (hG0 x) _
          linarith
        · have h2 : G x ^ p ≤ G x ^ (max p N) := pow_le_pow_right₀ h1 (le_max_left p N)
          linarith
      calc ENNReal.ofReal (G x ^ p) ≤ ENNReal.ofReal (1 + G x ^ (max p N)) :=
            ENNReal.ofReal_le_ofReal h
        _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (G x ^ (max p N)) := ENNReal.ofReal_add_le
        _ = 1 + ENNReal.ofReal (G x ^ (max p N)) := by rw [ENNReal.ofReal_one]
    calc ∫⁻ x in S, ENNReal.ofReal (G x ^ p) ∂μ
        ≤ ∫⁻ x in S, (1 + ENNReal.ofReal (G x ^ (max p N))) ∂μ := lintegral_mono hpt
      _ = ∫⁻ x in S, (1 : ℝ≥0∞) ∂μ + ∫⁻ x in S, ENNReal.ofReal (G x ^ (max p N)) ∂μ :=
          lintegral_add_left measurable_const _
      _ ≤ μ S + ENNReal.ofReal (((max p N : ℕ) : ℝ) ^ (max p N)) * μ S := by
          refine add_le_add (le_of_eq ?_) ?_
          · rw [setLIntegral_const, one_mul]
          · exact (setLIntegral_le_lintegral _ _).trans (hmom _ (le_max_right p N))
      _ = ENNReal.ofReal (1 + ((max p N : ℕ) : ℝ) ^ (max p N)) * μ S := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul,
            one_mul]
  -- The scalar comparison of the series coefficients.
  have hreal : ∀ p : ℕ, (2 * Real.exp 1)⁻¹ ^ p / p ! * (1 + ((max p N : ℕ) : ℝ) ^ (max p N)) ≤
      (2 * Real.exp 1)⁻¹ ^ p / p ! * (1 + (N : ℝ) ^ N) + (1 / 2) ^ p := by
    intro p
    have hcp : 0 ≤ (2 * Real.exp 1)⁻¹ ^ p / p ! := by positivity
    rcases le_total N p with hNp | hpN
    · rw [max_eq_left hNp]
      -- `p^p / p! ≤ e^p`, hence `(2e)^{-p} p^p / p! ≤ 2^{-p}`.
      have hfac := Real.pow_div_factorial_le_exp (p : ℝ) (Nat.cast_nonneg p) p
      have h1 : (2 * Real.exp 1)⁻¹ ^ p / p ! * (p : ℝ) ^ p ≤ (1 / 2) ^ p := by
        calc (2 * Real.exp 1)⁻¹ ^ p / p ! * (p : ℝ) ^ p
            = (2 * Real.exp 1)⁻¹ ^ p * ((p : ℝ) ^ p / p !) := by ring
          _ ≤ (2 * Real.exp 1)⁻¹ ^ p * Real.exp p := by gcongr
          _ = ((2 * Real.exp 1)⁻¹ * Real.exp 1) ^ p := by
              rw [mul_pow, ← Real.exp_nat_mul, mul_one]
          _ = (1 / 2) ^ p := by rw [hce]
      have h2 : (2 * Real.exp 1)⁻¹ ^ p / p ! * 1 ≤
          (2 * Real.exp 1)⁻¹ ^ p / p ! * (1 + (N : ℝ) ^ N) := by
        gcongr; linarith [pow_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) N]
      rw [mul_add]
      linarith
    · rw [max_eq_right hpN]
      have : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
      linarith
  have hsum₁ : Summable (fun p : ℕ => (2 * Real.exp 1)⁻¹ ^ p / p ! * (1 + (N : ℝ) ^ N)) :=
    (Real.summable_pow_div_factorial _).mul_right _
  have hsum : Summable (fun p : ℕ =>
      (2 * Real.exp 1)⁻¹ ^ p / p ! * (1 + (N : ℝ) ^ N) + (1 / 2 : ℝ) ^ p) :=
    hsum₁.add summable_geometric_two
  calc ∫⁻ x in S, ENNReal.ofReal (Real.exp ((2 * Real.exp 1)⁻¹ * G x)) ∂μ
      = ∫⁻ x in S, ∑' p : ℕ,
          ENNReal.ofReal ((2 * Real.exp 1)⁻¹ ^ p / p !) * ENNReal.ofReal (G x ^ p) ∂μ :=
        lintegral_congr hseries
    _ = ∑' p : ℕ, ∫⁻ x in S,
          ENNReal.ofReal ((2 * Real.exp 1)⁻¹ ^ p / p !) * ENNReal.ofReal (G x ^ p) ∂μ :=
        lintegral_tsum (fun p => ((hG.pow_const p).ennreal_ofReal.const_mul _).aemeasurable)
    _ = ∑' p : ℕ, ENNReal.ofReal ((2 * Real.exp 1)⁻¹ ^ p / p !) *
          ∫⁻ x in S, ENNReal.ofReal (G x ^ p) ∂μ := by
        congr 1; funext p; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∑' p : ℕ, ENNReal.ofReal ((2 * Real.exp 1)⁻¹ ^ p / p ! *
          (1 + ((max p N : ℕ) : ℝ) ^ (max p N))) * μ S := by
        refine tsum_le_tsum (fun p => ?_)
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hterm p) (by positivity)
    _ ≤ ∑' p : ℕ, ENNReal.ofReal ((2 * Real.exp 1)⁻¹ ^ p / p ! * (1 + (N : ℝ) ^ N) +
          (1 / 2 : ℝ) ^ p) * μ S := by
        refine tsum_le_tsum (fun p => ?_)
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hreal p)) (by positivity)
    _ = ENNReal.ofReal (∑' p : ℕ, ((2 * Real.exp 1)⁻¹ ^ p / p ! * (1 + (N : ℝ) ^ N) +
          (1 / 2 : ℝ) ^ p)) * μ S := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg (fun p => by positivity) hsum]
    _ = ENNReal.ofReal (Real.exp ((2 * Real.exp 1)⁻¹) * (1 + (N : ℝ) ^ N) + 2) * μ S := by
        rw [hsum₁.tsum_add summable_geometric_two,
          (Real.summable_pow_div_factorial _).tsum_mul_right, ← exp_eq_tsum_pow_div_factorial,
          tsum_geometric_two]
    _ ≤ ENNReal.ofReal (Real.exp 1 * (1 + (N : ℝ) ^ N) + 2) * μ S := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
        have h := Real.exp_le_exp.mpr hc1
        have hN : 0 ≤ 1 + (N : ℝ) ^ N := by positivity
        nlinarith

/-- The series form of `lintegral_exp_le_of_moments_tail`, with the same statement:
for `j ≥ 1` there are `c, C > 0`, depending only on `j`, such that whenever `H ≥ 0` is measurable, `K > 0` and
`∫ H^q dμ ≤ (K q^j)^q μ(S)` for all real `q ≥ 2`, then
`∫_S exp(c (H/K)^{1/j}) dμ ≤ C μ(S)`.
With `G = (H/K)^{1/j}` the hypothesis gives `∫ G^p dμ ≤ (p/j)^p μ(S) ≤ p^p μ(S)` for
integers `p ≥ 2j`, and `lintegral_exp_le_of_nat_moments` applies. -/
theorem lintegral_exp_le_of_moments (j : ℕ) (hj : 1 ≤ j) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α) (H : α → ℝ) (K : ℝ),
        Measurable H → (∀ x, 0 ≤ H x) → 0 < K →
        (∀ q : ℝ, 2 ≤ q →
          ∫⁻ x, ENNReal.ofReal (H x ^ q) ∂μ ≤ ENNReal.ofReal ((K * q ^ j) ^ q) * μ S) →
        ∫⁻ x in S, ENNReal.ofReal (Real.exp (c * (H x / K) ^ ((j : ℝ)⁻¹))) ∂μ ≤
          ENNReal.ofReal C * μ S := by
  refine ⟨(2 * Real.exp 1)⁻¹, Real.exp 1 * (1 + ((2 * j : ℕ) : ℝ) ^ (2 * j)) + 2,
    by positivity, by positivity, ?_⟩
  intro α _ μ S H K hH hH0 hK hmom
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  refine lintegral_exp_le_of_nat_moments (G := fun x => (H x / K) ^ ((j : ℝ)⁻¹))
    ((hH.div_const K).pow_const _) (fun x => Real.rpow_nonneg (div_nonneg (hH0 x) hK.le) _)
    (2 * j) ?_
  intro p hp
  -- The real exponent `q = p / j ≥ 2`.
  have hq2 : 2 ≤ (j : ℝ)⁻¹ * p := by
    rw [inv_mul_eq_div, le_div_iff₀ hj0]
    exact_mod_cast hp
  have hq0 : 0 ≤ (j : ℝ)⁻¹ * p := by linarith
  have hKq : 0 < K ^ ((j : ℝ)⁻¹ * p) := Real.rpow_pos_of_pos hK _
  have hpt : ∀ x, ((H x / K) ^ ((j : ℝ)⁻¹)) ^ p =
      (K ^ ((j : ℝ)⁻¹ * p))⁻¹ * H x ^ ((j : ℝ)⁻¹ * p) := by
    intro x
    rw [← Real.rpow_mul_natCast (div_nonneg (hH0 x) hK.le), Real.div_rpow (hH0 x) hK.le,
      div_eq_inv_mul]
  -- `(K^q)⁻¹ (K q^j)^q = q^{jq} = q^p ≤ p^p`.
  have hscal : (K ^ ((j : ℝ)⁻¹ * p))⁻¹ * (K * ((j : ℝ)⁻¹ * p) ^ j) ^ ((j : ℝ)⁻¹ * p) ≤
      (p : ℝ) ^ p := by
    rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_natCast_mul hq0, ← mul_assoc,
      inv_mul_cancel₀ hKq.ne', one_mul,
      show (j : ℝ) * ((j : ℝ)⁻¹ * p) = (p : ℝ) by
        rw [← mul_assoc, mul_inv_cancel₀ hj0.ne', one_mul],
      Real.rpow_natCast]
    have hqp : (j : ℝ)⁻¹ * p ≤ p := by
      rw [inv_mul_eq_div]
      exact div_le_self (Nat.cast_nonneg p) (by exact_mod_cast hj)
    exact pow_le_pow_left₀ hq0 hqp p
  calc ∫⁻ x, ENNReal.ofReal (((H x / K) ^ ((j : ℝ)⁻¹)) ^ p) ∂μ
      = ∫⁻ x, ENNReal.ofReal ((K ^ ((j : ℝ)⁻¹ * p))⁻¹) *
          ENNReal.ofReal (H x ^ ((j : ℝ)⁻¹ * p)) ∂μ := by
        refine lintegral_congr (fun x => ?_)
        rw [hpt x, ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((K ^ ((j : ℝ)⁻¹ * p))⁻¹) *
          ∫⁻ x, ENNReal.ofReal (H x ^ ((j : ℝ)⁻¹ * p)) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((K ^ ((j : ℝ)⁻¹ * p))⁻¹) *
          (ENNReal.ofReal ((K * ((j : ℝ)⁻¹ * p) ^ j) ^ ((j : ℝ)⁻¹ * p)) * μ S) :=
        mul_le_mul_of_nonneg_left (hmom _ hq2) (by positivity)
    _ = ENNReal.ofReal ((K ^ ((j : ℝ)⁻¹ * p))⁻¹ *
          (K * ((j : ℝ)⁻¹ * p) ^ j) ^ ((j : ℝ)⁻¹ * p)) * μ S := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    _ ≤ ENNReal.ofReal ((p : ℝ) ^ p) * μ S :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hscal) (by positivity)

end Zygmund.Endpoint
