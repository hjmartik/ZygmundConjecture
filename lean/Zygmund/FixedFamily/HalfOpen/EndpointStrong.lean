module

public import Zygmund.FixedFamily.Forward
public import Zygmund.FixedFamily.HalfOpen.Halo

/-!
# From the endpoint to the strong bound, with the power of the endpoint constant

An endpoint estimate
`μ{M_{E,μ} f > λ} ≤ A ∫ (|f|/λ) [log(e + |f|/λ)]^α dμ` gives

  `‖M_{E,μ} f‖_{Lᵖ(μ)} ≤ C_α A^{1/p} (p')^{α+1} ‖f‖_{Lᵖ(μ)}`,  `1 < p ≤ 2`.

The statement is `FixedEndpointStrongPower` of
`Zygmund.FixedFamily.HalfOpen.Halo`. Integrate the level-set bound to obtain the strong estimate.
The truncation `M f ≤ M(f 1_{|f| > t/2}) + t/2` and the endpoint estimate at level `t/2` give

  `μ{M f > t} ≤ A ∫_{|f| > t/2} (2|f|/t) [log(e + 2|f|/t)]^α dμ`.

Integrating against `p t^{p-1} dt` (layer cake and Tonelli) and substituting `t = 2|f(x)| u`
give `‖M f‖_p^p ≤ A · p 2^p K (p-1)^{-(α+1)} ‖f‖_p^p` with `K = 2^α (2^α + Γ(α+1))`, using
the computations `setAverageMaximal_le_truncation_add` and `lintegral_Ioi_logPowerOrlicz_le`
of `Zygmund.FixedFamily.Forward`. Taking `p`th roots keeps the factor `A^{1/p}`:
`(p 2^p K)^{1/p} ≤ max(8K, 1)` and `((p-1)^{-(α+1)})^{1/p} ≤ (p-1)^{-(α+1)} ≤ (p')^{α+1}`,
since `0 < p - 1 ≤ 1`. The constant is `C_α = max(8K, 1)`.

When `A = 0` the endpoint estimate applied to `1_I` shows that every member `I` of `E` is
`μ`-null, so that `M_{E,μ} f = 0`; this covers functions with `‖f‖_p = ∞`.
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.FixedFamily

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

noncomputable section

section EndpointToStrongPower

variable {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
  {E : Set (Rectangle d)}

/-- An endpoint estimate with constant `0` makes every member of `E` a `μ`-null set, since the
average of `1_I` over `I` is `1` when `0 < μ(I) < ∞`. Consequently `M_{E,μ} f = 0`. -/
theorem setAverageMaximal_eq_zero_of_endpointEstimate_zero {α : ℝ}
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) (hend : EndpointEstimate μ S E α 0)
    (f : Point d → ℝ) (x : Point d) : setAverageMaximal μ S E f x = 0 := by
  have hnull : ∀ R ∈ E, μ (S R) = 0 := by
    intro R hR
    by_contra h0
    have hint : Integrable ((S R).indicator fun _ => (1 : ℝ)) μ :=
      (integrable_indicator_iff (hE R hR).1).2 (integrableOn_const (hE R hR).2)
    have h := hend _ hint.locallyIntegrable (1 / 2) (by norm_num)
    rw [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at h
    refine h0 (measure_mono_null (fun y hy => ?_) h)
    -- On `I`, the average of `1_I` over `I` is `1 > 1/2`.
    show ENNReal.ofReal (1 / 2) < setAverageMaximal μ S E ((S R).indicator fun _ => (1 : ℝ)) y
    have havg : (∫⁻ z in S R, ENNReal.ofReal |(S R).indicator (fun _ => (1 : ℝ)) z| ∂μ) /
        μ (S R) = 1 := by
      rw [setLIntegral_congr_fun (hE R hR).1 (fun z hz => by
          rw [indicator_of_mem hz, abs_one, ENNReal.ofReal_one]),
        setLIntegral_const, one_mul, ENNReal.div_self h0 (hE R hR).2]
    calc ENNReal.ofReal (1 / 2) < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
      _ = _ := havg.symm
      _ ≤ _ := by
          unfold setAverageMaximal
          refine le_iSup₂_of_le R hR ?_
          exact le_iSup_of_le (i := hy) le_rfl
  refine nonpos_iff_eq_zero.1 (iSup₂_le fun R hR => iSup_le fun _ => ?_)
  rw [Measure.restrict_eq_zero.2 (hnull R hR), lintegral_zero_measure, ENNReal.zero_div]

/-- **The constant of the passage from the endpoint to strong L^p.** For `A ≥ 0`, `α ≥ 0`, `1 < p ≤ 2` and
`K > 0`, `(A · p 2^p K (p-1)^{-(α+1)})^{1/p} ≤ max(8K, 1) A^{1/p} (p')^{α+1}`: the `p`th root
of `p 2^p K ≤ 8K` is at most `max(8K, 1)`, and since `0 < p - 1 ≤ 1`,
`((p-1)^{-(α+1)})^{1/p} ≤ (p-1)^{-(α+1)} ≤ (p')^{α+1}`. -/
theorem endpointStrong_rpow_constant_le {α p A K : ℝ} (hα : 0 ≤ α) (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hA : 0 ≤ A) (hK : 0 < K) :
    (A * (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1))))) ^ (1 / p) ≤
      max (8 * K) 1 * A ^ (1 / p) * (p / (p - 1)) ^ (α + 1) := by
  have hp0 : 0 < p := by linarith
  have hs : 0 < p - 1 := by linarith
  have hinv : 1 / p ≤ 1 := by rw [div_le_one hp0]; linarith
  set y : ℝ := (p - 1) ^ (-(α + 1)) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hs.le _
  have hy1 : 1 ≤ y :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs (by linarith) (by linarith)
  -- `y ≤ (p')^{α+1}`, since `1/(p-1) ≤ p/(p-1)`.
  have hyP : y ≤ (p / (p - 1)) ^ (α + 1) := by
    rw [hy, Real.rpow_neg hs.le, ← Real.inv_rpow hs.le]
    refine Real.rpow_le_rpow (by positivity) ?_ (by linarith)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  -- `(p 2^p K)^{1/p} ≤ max(8K, 1)`.
  have h2p : (2 : ℝ) ^ p ≤ 4 := by
    calc (2 : ℝ) ^ p ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
      _ = 4 := by rw [Real.rpow_two]; norm_num
  have h2p0 : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have hpp8 : p * 2 ^ p ≤ 8 := by nlinarith
  have hc0 : 0 ≤ p * 2 ^ p * K := by positivity
  have hC1 : (1 : ℝ) ≤ max (8 * K) 1 := le_max_right _ _
  have hc : (p * 2 ^ p * K) ^ (1 / p) ≤ max (8 * K) 1 :=
    calc (p * 2 ^ p * K) ^ (1 / p) ≤ (max (8 * K) 1) ^ (1 / p) := by
          refine Real.rpow_le_rpow hc0 ?_ (by positivity)
          calc p * 2 ^ p * K ≤ 8 * K := by gcongr
            _ ≤ _ := le_max_left _ _
      _ ≤ (max (8 * K) 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC1 hinv
      _ = _ := Real.rpow_one _
  -- `y^{1/p} ≤ y`, since `y ≥ 1`.
  have hyp : y ^ (1 / p) ≤ (p / (p - 1)) ^ (α + 1) :=
    calc y ^ (1 / p) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 hinv
      _ = y := Real.rpow_one _
      _ ≤ _ := hyP
  have hsplit : (A * (p * 2 ^ p * (K * y))) ^ (1 / p) =
      A ^ (1 / p) * ((p * 2 ^ p * K) ^ (1 / p) * y ^ (1 / p)) := by
    rw [show p * 2 ^ p * (K * y) = p * 2 ^ p * K * y by ring,
      Real.mul_rpow hA (mul_nonneg hc0 hy0), Real.mul_rpow hc0 hy0]
  rw [hsplit]
  calc A ^ (1 / p) * ((p * 2 ^ p * K) ^ (1 / p) * y ^ (1 / p))
      ≤ A ^ (1 / p) * (max (8 * K) 1 * (p / (p - 1)) ^ (α + 1)) := by
        gcongr
    _ = _ := by ring

/-- **Endpoint to strong bound, with the power of the constant** (the passage from the endpoint to strong L^p).
For `f ≥ 0` and `1 < p ≤ 2`, the endpoint estimate with constant `A` applied to
`f 1_{f > t/2}` gives `μ{M f > t} ≤ A ∫_{f > t/2} (2f/t) [log(e + 2f/t)]^α dμ`. Multiplying
by `p t^{p-1}`, integrating (layer cake and Tonelli) and substituting `t = 2 f(x) u` give
`‖M f‖_p^p ≤ A p 2^p K (p-1)^{-(α+1)} ‖f‖_p^p` with `K = 2^α (2^α + Γ(α+1))`. Taking `p`th
roots gives the constant `max(8K, 1) A^{1/p} (p')^{α+1}`. -/
theorem fixedEndpointStrongPower : FixedEndpointStrongPower := by
  intro α hα
  have hΓ := Real.Gamma_pos_of_pos (show 0 < α + 1 by linarith)
  set K : ℝ := 2 ^ α * (2 ^ α + Real.Gamma (α + 1)) with hKdef
  have hK : 0 < K := by positivity
  refine ⟨max (8 * K) 1, fun A hA m d μ S E hμ hE hexh hend p hp1 hp2 f hf => ?_⟩
  have := hμ
  have hp0 : 0 < p := by linarith
  have hs : 0 < p - 1 := by linarith
  have hP1 : 1 ≤ (p / (p - 1)) ^ (α + 1) :=
    Real.one_le_rpow (by rw [le_div_iff₀ hs]; linarith) (by linarith)
  have hC1 : (1 : ℝ) ≤ max (8 * K) 1 := le_max_right _ _
  -- A vanishing endpoint constant forces `M f = 0`.
  rcases hA.eq_or_lt with rfl | hApos
  · have h0 : setAverageMaximal μ S E f = 0 :=
      funext (setAverageMaximal_eq_zero_of_endpointEstimate_zero hE hend f)
    rw [h0]
    simp
  -- Reduce to a measurable representative.
  rw [setAverageMaximal_congr_ae hf.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  have hg : Measurable (hf.mk f) := hf.measurable_mk
  generalize hf.mk f = g at hg ⊢
  set N : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (|g x| ^ p) ∂μ with hNdef
  have hNorm : eLpNorm g (ENNReal.ofReal p) μ = N ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, hNdef]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  rw [hNorm]
  by_cases hN : N = ⊤
  · have hpos : 0 < max (8 * K) 1 * A ^ (1 / p) * (p / (p - 1)) ^ (α + 1) :=
      mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hApos _)) (by linarith)
    rw [hN, ENNReal.top_rpow_of_pos (by positivity),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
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
      _ = ENNReal.ofReal ((t / 2) ^ (1 - p)) * N :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hN)
  -- The distribution bound, from the truncation and the endpoint estimate at level `t/2`.
  have hdist : ∀ t : ℝ, 0 < t → μ {x | ENNReal.ofReal t < setAverageMaximal μ S E g x} ≤
      ENNReal.ofReal A * ∫⁻ x, {t' : ℝ | t' < 2 * |g x|}.indicator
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
  -- `‖M g‖_p^p ≤ A · p 2^p K (p-1)^{-(α+1)} ‖g‖_p^p`.
  have hI : ∫⁻ x, setAverageMaximal μ S E g x ^ p ∂μ ≤
      ENNReal.ofReal A * (ENNReal.ofReal (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1)))) * N) := by
    rw [hlayer]
    calc ∫⁻ t in Ioi 0, μ {x | ENNReal.ofReal t < setAverageMaximal μ S E g x} *
          ENNReal.ofReal (p * t ^ (p - 1))
        ≤ ∫⁻ t in Ioi 0, (ENNReal.ofReal A * ∫⁻ x, {t' : ℝ | t' < 2 * |g x|}.indicator
            (fun t' => ENNReal.ofReal (logPowerOrlicz α (2 * |g x| / t'))) t ∂μ) *
              ENNReal.ofReal (p * t ^ (p - 1)) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht => mul_le_mul' (hdist t ht) le_rfl
      _ = ENNReal.ofReal A * ∫⁻ t in Ioi 0, ∫⁻ x, {t' : ℝ | t' < 2 * |g x|}.indicator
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
      _ = ENNReal.ofReal A * ∫⁻ x, (∫⁻ t in Ioi 0, {t' : ℝ | t' < 2 * |g x|}.indicator
            (fun t' => ENNReal.ofReal (logPowerOrlicz α (2 * |g x| / t')) *
              ENNReal.ofReal (p * t' ^ (p - 1))) t) ∂μ := by
          rw [lintegral_lintegral_swap hJm]
      _ ≤ ENNReal.ofReal A * ∫⁻ x, ENNReal.ofReal (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1)))) *
            ENNReal.ofReal (|g x| ^ p) ∂μ := by
          gcongr with x
          exact lintegral_Ioi_logPowerOrlicz_le hα hp1 hp2 (abs_nonneg (g x))
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Take `p`th roots, keeping the factor `A^{1/p}`.
  have hQ0 : 0 ≤ p * 2 ^ p * (K * (p - 1) ^ (-(α + 1))) := by
    have := Real.rpow_nonneg hs.le (-(α + 1))
    positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
    hMae.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  calc (∫⁻ x, setAverageMaximal μ S E g x ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal A * (ENNReal.ofReal (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1)))) * N)) ^
          (1 / p) := ENNReal.rpow_le_rpow hI (by positivity)
    _ = ENNReal.ofReal ((A * (p * 2 ^ p * (K * (p - 1) ^ (-(α + 1))))) ^ (1 / p)) *
          N ^ (1 / p) := by
        rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.ofReal_mul hA, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA hQ0)
            (by positivity)]
    _ ≤ ENNReal.ofReal (max (8 * K) 1 * A ^ (1 / p) * (p / (p - 1)) ^ (α + 1)) *
          N ^ (1 / p) := by
        gcongr
        exact endpointStrong_rpow_constant_le hα hp1 hp2 hA hK

end EndpointToStrongPower

end

end Zygmund.DyadicFamilies.FixedFamily
