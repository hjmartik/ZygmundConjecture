module

public import Zygmund.Endpoint.Specification.Statements
public import Zygmund.Endpoint.SparseLayerCake
public import Zygmund.Endpoint.YoungOrlicz
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The `L^p` bound for the maximal function in the proof of the sparse overlap under the slice condition

The first half of the proof of the sparse overlap under the slice condition derives, from a weighted
`L log^{m-2} L` endpoint estimate for a maximal function `M`,
the bound `‖M f‖_{L^p(μ)}^p ≲ (p - 1)^{-(m-1)} ‖f‖_{L^p(μ)}^p` for `1 < p ≤ 2`.

* Truncation: `M f ≤ t/2 + M(f 1_{|f| > t/2})`, so the endpoint estimate at level `t/2` gives
  `μ{M f > t} ≲ ∫_{|f| > t/2} (2|f|/t) [log(e + 2|f|/t)]^{m-2} dμ`.
* Layer cake: `∫ (M f)^p dμ ≤ ∫_0^∞ p t^{p-1} μ{M f > t} dt`.
* Tonelli and the logarithmic integral `lintegral_rpow_log_le` with `a = 2|f(x)|`.

Here `m = n + 1`, so the logarithmic power is `n - 1` and the loss is `(p - 1)^{-n}`.
The measure `μ`, the sets `S R` and the family `G` are arbitrary; no measurability of
the maximal function is needed, since the layer-cake inequality is applied to a measurable
minorant with the same integral.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

noncomputable section

/-! ## Truncation -/

section Truncation

variable {m : ℕ} {d : Fin m → ℕ}

/-- `M f ≤ t/2 + M(f 1_{|f| > t/2})` pointwise, since `|f| ≤ t/2 + |f| 1_{|f| > t/2}`. -/
theorem setAverageMaximal_le_add_truncation (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (f : Point d → ℝ) (t : ℝ)
    (x : Point d) :
    setAverageMaximal μ S G f x ≤ ENNReal.ofReal (t / 2) +
      setAverageMaximal μ S G (fun y => if t / 2 < |f y| then f y else 0) x := by
  unfold setAverageMaximal
  refine iSup₂_le fun R hR => iSup_le fun hx => ?_
  have h1 : ∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ ≤
      ∫⁻ y in S R, (ENNReal.ofReal (t / 2) +
        ENNReal.ofReal |(if t / 2 < |f y| then f y else 0)|) ∂μ := by
    refine lintegral_mono fun y => ?_
    split_ifs with h
    · exact le_add_self
    · rw [abs_zero, ENNReal.ofReal_zero, add_zero]
      exact ENNReal.ofReal_le_ofReal (not_lt.mp h)
  rw [lintegral_add_left measurable_const, setLIntegral_const] at h1
  calc (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)
      ≤ (ENNReal.ofReal (t / 2) * μ (S R) +
          ∫⁻ y in S R, ENNReal.ofReal |(if t / 2 < |f y| then f y else 0)| ∂μ) / μ (S R) :=
        ENNReal.div_le_div_right h1 _
    _ = ENNReal.ofReal (t / 2) * μ (S R) / μ (S R) +
          (∫⁻ y in S R, ENNReal.ofReal |(if t / 2 < |f y| then f y else 0)| ∂μ) / μ (S R) :=
        ENNReal.add_div
    _ ≤ _ := by
        refine add_le_add ?_ (le_iSup₂_of_le R hR (le_iSup_of_le hx le_rfl))
        rw [mul_div_assoc]
        exact mul_le_of_le_one_right' ENNReal.div_self_le_one

/-- If `∫ |f|^p dμ < ∞` with `p ≥ 1` and `t > 0`, then `f 1_{|f| > t/2}` is integrable,
since `|f| ≤ (2/t)^{p-1} |f|^p` where `|f| > t/2`. -/
theorem integrable_truncation {μ : Measure (Point d)} {f : Point d → ℝ}
    (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 1 ≤ p)
    (hfin : ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ < ∞) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y => if t / 2 < |f y| then f y else 0) μ := by
  have hg : Measurable fun y : ℝ => if t / 2 < |y| then y else 0 :=
    Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      measurable_id measurable_const
  refine ⟨(hg.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc ∫⁻ y, ENNReal.ofReal ‖(if t / 2 < |f y| then f y else 0)‖ ∂μ
      ≤ ∫⁻ y, ENNReal.ofReal ((2 / t) ^ (p - 1)) * ENNReal.ofReal (|f y| ^ p) ∂μ := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        split_ifs with h
        · have hy : 0 < |f y| := lt_trans (by positivity) h
          rw [Real.norm_eq_abs]
          have h1 : 1 ≤ (2 / t * |f y|) ^ (p - 1) := by
            refine Real.one_le_rpow ?_ (by linarith)
            rw [div_mul_eq_mul_div, le_div_iff₀ ht]
            linarith
          calc |f y| ≤ |f y| * (2 / t * |f y|) ^ (p - 1) := le_mul_of_one_le_right hy.le h1
            _ = (2 / t) ^ (p - 1) * |f y| ^ p := by
                rw [Real.mul_rpow (by positivity) hy.le, Real.rpow_sub_one hy.ne']
                field_simp
        · rw [norm_zero]
          positivity
    _ = ENNReal.ofReal ((2 / t) ^ (p - 1)) * ∫⁻ y, ENNReal.ofReal (|f y| ^ p) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

end Truncation

/-- The distribution bound of the sparse overlap under the slice condition: from the endpoint estimate at level `t/2`
applied to `f 1_{|f| > t/2}`,
`μ{M f > t} ≤ C ∫_{|f| > t/2} (2|f|/t) [log(e + 2|f|/t)]^{m-2} dμ`. -/
theorem measure_lt_setAverageMaximal_le {n : ℕ} {d : Fin (n + 1) → ℕ} {μ : Measure (Point d)}
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)} {C : ℝ}
    (hC : LogEndpointBound μ S G C) {f : Point d → ℝ} {t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun y => if t / 2 < |f y| then f y else 0) μ) :
    μ {x | ENNReal.ofReal t < setAverageMaximal μ S G f x} ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal
        (if t / 2 < |f x| then logOrlicz (n - 1) (2 * |f x| / t) else 0) ∂μ := by
  have hsub : {x | ENNReal.ofReal t < setAverageMaximal μ S G f x} ⊆
      {x | ENNReal.ofReal (t / 2) <
        setAverageMaximal μ S G (fun y => if t / 2 < |f y| then f y else 0) x} := by
    intro x (hx : ENNReal.ofReal t < setAverageMaximal μ S G f x)
    show ENNReal.ofReal (t / 2) <
      setAverageMaximal μ S G (fun y => if t / 2 < |f y| then f y else 0) x
    by_contra hle
    rw [not_lt] at hle
    have h := (setAverageMaximal_le_add_truncation μ S G f t x).trans (add_le_add le_rfl hle)
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves] at h
    exact absurd hx (not_lt.mpr h)
  refine (measure_mono hsub).trans ((hC _ hint.locallyIntegrable _ (half_pos ht)).trans ?_)
  refine mul_le_mul' le_rfl (lintegral_mono fun x => le_of_eq ?_)
  congr 1
  split_ifs with h
  · congr 1
    field_simp
  · simp [logOrlicz]

/-! ## Layer cake -/

/-- `∫_0^b p t^{p-1} dt = b^p` for `b ≥ 0` and `p > 0`. -/
theorem lintegral_Ioc_mul_rpow {p : ℝ} (hp : 0 < p) {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (p * t ^ (p - 1)) = ENNReal.ofReal (b ^ p) := by
  have hr : -1 < p - 1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => p * t ^ (p - 1)) (Ioc 0 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp
      ((intervalIntegral.intervalIntegrable_rpow' hr).const_mul p)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall
      fun t ht => by have := ht.1; positivity)),
    ← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hr)]
  congr 1
  rw [sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
  field_simp

/-- For `p ≥ 1` and every `a ∈ [0, ∞]`, `a^p ≤ ∫_0^∞ p t^{p-1} 1_{t < a} dt`. -/
theorem rpow_le_lintegral_indicator {p : ℝ} (hp : 1 ≤ p) (a : ℝ≥0∞) :
    a ^ p ≤ ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (p * t ^ (p - 1)) * (if ENNReal.ofReal t < a then 1 else 0) := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne a ∞ with rfl | ha
  · rw [ENNReal.top_rpow_of_pos hp0]
    refine (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_).ge
    set b : ℝ := max (r : ℝ) 1
    have hb1 : 1 ≤ b := le_max_right _ _
    calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (b ^ p) :=
          ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (Real.self_le_rpow_of_one_le hb1 hp))
      _ = ∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (p * t ^ (p - 1)) :=
          (lintegral_Ioc_mul_rpow hp0 (by linarith)).symm
      _ ≤ ∫⁻ t in Ioc (0 : ℝ) b,
            ENNReal.ofReal (p * t ^ (p - 1)) * (if ENNReal.ofReal t < ∞ then 1 else 0) := by
          simp
      _ ≤ _ := lintegral_mono_set Ioc_subset_Ioi_self
  · set b := a.toReal
    have hab : a = ENNReal.ofReal b := (ENNReal.ofReal_toReal ha).symm
    rw [hab, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
      ← lintegral_Ioc_mul_rpow hp0 ENNReal.toReal_nonneg, ← setLIntegral_congr Ioo_ae_eq_Ioc]
    calc ∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal (p * t ^ (p - 1))
        ≤ ∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal (p * t ^ (p - 1)) *
            (if ENNReal.ofReal t < ENNReal.ofReal b then 1 else 0) := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
          split_ifs with h
          · rw [mul_one]
          · exact absurd ((ENNReal.ofReal_lt_ofReal_iff (ht.1.trans ht.2)).mpr ht.2) h
      _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self

/-- The layer-cake inequality `∫ g^p dμ ≤ ∫_0^∞ p t^{p-1} μ{g > t} dt` for `p ≥ 1` and an
arbitrary `g : α → [0, ∞]`. It is proved for a measurable minorant of `g^p` with the same
integral, by Tonelli's theorem. -/
theorem lintegral_rpow_le_lintegral_meas_lt {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SFinite μ] {p : ℝ} (hp : 1 ≤ p) (g : α → ℝ≥0∞) :
    ∫⁻ x, g x ^ p ∂μ ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * μ {x | ENNReal.ofReal t < g x} := by
  have hp0 : 0 < p := by linarith
  obtain ⟨φ, hφm, hφle, hφeq⟩ := exists_measurable_le_lintegral_eq μ (fun x => g x ^ p)
  have hψm : Measurable fun x => φ x ^ p⁻¹ := hφm.pow_const _
  have hψg : ∀ x, φ x ^ p⁻¹ ≤ g x := fun x => by
    calc φ x ^ p⁻¹ ≤ (g x ^ p) ^ p⁻¹ := ENNReal.rpow_le_rpow (hφle x) (by positivity)
      _ = g x := ENNReal.rpow_rpow_inv hp0.ne' _
  have hmeas : Measurable (Function.uncurry fun (t : ℝ) (x : α) =>
      ENNReal.ofReal (p * t ^ (p - 1)) *
        (if ENNReal.ofReal t < φ x ^ p⁻¹ then (1 : ℝ≥0∞) else 0)) := by
    refine (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_fst.pow_const _))).mul ?_
    exact Measurable.ite (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
      (hψm.comp measurable_snd)) measurable_const measurable_const
  calc ∫⁻ x, g x ^ p ∂μ = ∫⁻ x, (φ x ^ p⁻¹) ^ p ∂μ := by
        rw [hφeq]
        exact lintegral_congr fun x => (ENNReal.rpow_inv_rpow hp0.ne' _).symm
    _ ≤ ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
          (if ENNReal.ofReal t < φ x ^ p⁻¹ then 1 else 0)) ∂μ :=
        lintegral_mono fun x => rpow_le_lintegral_indicator hp _
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (p * t ^ (p - 1)) *
          (if ENNReal.ofReal t < φ x ^ p⁻¹ then 1 else 0) ∂μ :=
        (lintegral_lintegral_swap hmeas.aemeasurable).symm
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
          μ {x | ENNReal.ofReal t < φ x ^ p⁻¹} := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        rw [← lintegral_indicator_one (measurableSet_lt measurable_const hψm)]
        refine lintegral_congr fun x => ?_
        simp [Set.indicator_apply]
    _ ≤ _ := lintegral_mono fun t =>
        mul_le_mul' le_rfl (measure_mono fun x hx => lt_of_lt_of_le hx (hψg x))

/-! ## The `L^p` bound -/

/-- The inner integral after Tonelli's theorem: with `a = 2|y|` and the substitution
bound `lintegral_rpow_log_le`,
`∫_0^∞ p t^{p-1} 1_{t < a} (a/t) [log(e + a/t)]^k dt ≤ 8 C_k (p - 1)^{-(k+1)} |y|^p`. -/
theorem lintegral_truncated_logOrlicz_le {k : ℕ} {Ck p : ℝ} (hCk : 0 ≤ Ck) (hp : 1 < p)
    (hp2 : p ≤ 2)
    (hlog : ∀ a : ℝ, 0 < a → ∫⁻ t in Ioc (0 : ℝ) a,
      ENNReal.ofReal (t ^ (p - 2) * Real.log (Real.exp 1 + a / t) ^ k) ≤
        ENNReal.ofReal (Ck * ((p - 1)⁻¹) ^ (k + 1) * a ^ (p - 1))) (y : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
        ENNReal.ofReal (if t / 2 < |y| then logOrlicz k (2 * |y| / t) else 0) ≤
      ENNReal.ofReal (8 * Ck * ((p - 1)⁻¹) ^ (k + 1) * |y| ^ p) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [logOrlicz]
  set a := 2 * |y| with ha_def
  have ha : 0 < a := by positivity
  have hp0 : 0 < p := by linarith
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
        ENNReal.ofReal (if t / 2 < |y| then logOrlicz k (a / t) else 0)
      ≤ ∫⁻ t in Ioi (0 : ℝ), (Ioc 0 a).indicator (fun t => ENNReal.ofReal (p * a) *
          ENNReal.ofReal (t ^ (p - 2) * Real.log (Real.exp 1 + a / t) ^ k)) t := by
        refine setLIntegral_mono' measurableSet_Ioi fun t (ht : 0 < t) => ?_
        split_ifs with h
        · have hta : t ∈ Ioc 0 a := ⟨ht, by rw [ha_def]; linarith⟩
          rw [indicator_of_mem hta, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine le_of_eq (congrArg ENNReal.ofReal ?_)
          have hpow : t ^ (p - 2) = t ^ (p - 1) / t := by
            rw [show p - 2 = (p - 1) - 1 by ring, Real.rpow_sub_one ht.ne']
          rw [hpow, logOrlicz]
          field_simp
        · simp
    _ ≤ ∫⁻ t, (Ioc 0 a).indicator (fun t => ENNReal.ofReal (p * a) *
          ENNReal.ofReal (t ^ (p - 2) * Real.log (Real.exp 1 + a / t) ^ k)) t :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (p * a) * ∫⁻ t in Ioc 0 a,
          ENNReal.ofReal (t ^ (p - 2) * Real.log (Real.exp 1 + a / t) ^ k) := by
        rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (p * a) * ENNReal.ofReal (Ck * ((p - 1)⁻¹) ^ (k + 1) * a ^ (p - 1)) :=
        mul_le_mul' le_rfl (hlog a ha)
    _ = ENNReal.ofReal (p * Ck * ((p - 1)⁻¹) ^ (k + 1) * (2 ^ p * |y| ^ p)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.mul_rpow (by norm_num) (abs_nonneg y), ← ha_def, Real.rpow_sub_one ha.ne']
        field_simp
    _ ≤ ENNReal.ofReal (8 * Ck * ((p - 1)⁻¹) ^ (k + 1) * |y| ^ p) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h2p : (2 : ℝ) ^ p ≤ 4 := by
          calc (2 : ℝ) ^ p ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
            _ = 4 := by norm_num
        have hpq : 0 ≤ Ck * ((p - 1)⁻¹) ^ (k + 1) * |y| ^ p := by
          have : 0 < p - 1 := by linarith
          positivity
        have h8 : p * 2 ^ p ≤ 8 := by nlinarith [Real.rpow_pos_of_pos (two_pos (α := ℝ)) p]
        nlinarith

/-- The `L^p` bound in the proof of the sparse overlap under the slice condition: an `L log^{n-1} L` endpoint
estimate with constant `C` gives
`∫ (M f)^p dμ ≤ K (p - 1)^{-n} ∫ |f|^p dμ` for `1 < p ≤ 2`, with `K` depending only on `n` and
`C`. Here `n = m - 1`, so `(p - 1)^{-n} = (p - 1)^{-(m-1)}`. -/
theorem lintegral_maximal_rpow_le (n : ℕ) (hn : 1 ≤ n) (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : Fin (n + 1) → ℕ} (μ : Measure (Point d)) [SFinite μ]
      (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)), LogEndpointBound μ S G C →
      ∀ p : ℝ, 1 < p → p ≤ 2 → ∀ f : Point d → ℝ, AEStronglyMeasurable f μ →
        ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ < ∞ →
        ∫⁻ x, setAverageMaximal μ S G f x ^ p ∂μ ≤
          ENNReal.ofReal (K * ((p - 1)⁻¹) ^ n) * ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ := by
  obtain ⟨Ck, hCk, hlog⟩ := lintegral_rpow_log_le (n - 1)
  have hk : n - 1 + 1 = n := Nat.sub_add_cancel hn
  refine ⟨max C 1 * (8 * Ck), by positivity, ?_⟩
  intro d μ _ S G hC p hp hp2 f hf hfin
  set k := n - 1
  set f' := hf.mk f
  have hf'm : Measurable f' := hf.stronglyMeasurable_mk.measurable
  have hff' : f =ᵐ[μ] f' := hf.ae_eq_mk
  -- the integrand of the distribution bound, as a function of `(t, x)`
  set Φ : ℝ → Point d → ℝ≥0∞ := fun t x => ENNReal.ofReal
    (if t / 2 < |f' x| then logOrlicz k (2 * |f' x| / t) else 0) with hΦ
  have hΦm : Measurable (Function.uncurry fun (t : ℝ) (x : Point d) =>
      ENNReal.ofReal (p * t ^ (p - 1)) * Φ t x) := by
    refine (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_fst.pow_const _))).mul ?_
    refine ENNReal.measurable_ofReal.comp (Measurable.ite
      (measurableSet_lt (measurable_fst.div_const _)
        (continuous_abs.measurable.comp (hf'm.comp measurable_snd))) ?_
      measurable_const)
    unfold logOrlicz
    fun_prop
  -- the distribution bound for `t > 0`
  have hdist : ∀ t ∈ Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < setAverageMaximal μ S G f x} ≤
      ENNReal.ofReal (max C 1) * ∫⁻ x, Φ t x ∂μ := by
    intro t (ht : 0 < t)
    refine (measure_lt_setAverageMaximal_le hC ht
      (integrable_truncation hf hp.le hfin ht)).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) (le_of_eq ?_)
    refine lintegral_congr_ae (hff'.mono fun x hx => ?_)
    simp only [hΦ, hx, k]
  have hK0 : 0 ≤ 8 * Ck * ((p - 1)⁻¹) ^ (k + 1) := by
    have : 0 < p - 1 := by linarith
    positivity
  calc ∫⁻ x, setAverageMaximal μ S G f x ^ p ∂μ
      ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
          μ {x | ENNReal.ofReal t < setAverageMaximal μ S G f x} :=
        lintegral_rpow_le_lintegral_meas_lt μ hp.le _
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) *
          (ENNReal.ofReal (max C 1) * ∫⁻ x, Φ t x ∂μ) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht => mul_le_mul' le_rfl (hdist t ht)
    _ = ENNReal.ofReal (max C 1) * ∫⁻ t in Ioi (0 : ℝ),
          ∫⁻ x, ENNReal.ofReal (p * t ^ (p - 1)) * Φ t x ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun t => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
    _ = ENNReal.ofReal (max C 1) * ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (p * t ^ (p - 1)) * Φ t x) ∂μ := by
        rw [lintegral_lintegral_swap hΦm.aemeasurable]
    _ ≤ ENNReal.ofReal (max C 1) * ∫⁻ x,
          ENNReal.ofReal (8 * Ck * ((p - 1)⁻¹) ^ (k + 1)) * ENNReal.ofReal (|f' x| ^ p) ∂μ := by
        refine mul_le_mul' le_rfl (lintegral_mono fun x => ?_)
        rw [← ENNReal.ofReal_mul hK0]
        exact lintegral_truncated_logOrlicz_le hCk.le hp hp2 (hlog p hp hp2) (f' x)
    _ = ENNReal.ofReal (max C 1 * (8 * Ck) * ((p - 1)⁻¹) ^ n) *
          ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), hk]
        congr 1
        · ring_nf
        · exact lintegral_congr_ae (hff'.mono fun x hx => by simp only [hx])

end

end Zygmund.Endpoint
