module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Layer-cake comparison of norms

On an arbitrary s-finite measure space, a distribution inequality
`μ{F > t} ≤ A μ{G > t / K}` for all `t > 0` gives
`∫ F^p dμ ≤ A K^p ∫ G^p dμ`, by the layer-cake formula and the substitution `t = K u`.
This is the last step of the proof of the comparison of weighted and Lebesgue maximal operators, from the
weighted distribution inequality to the norm inequality.

The functions take values in `[0, ∞]`, and `ENNReal.ofReal t` is the real number
`t ≥ 0` regarded as an element of `[0, ∞]`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

variable {X : Type*} [MeasurableSpace X]

/-- The level interval of a value `a ∈ [0, ∞]`: `|{t > 0 : t / c < a}| = c a`. -/
theorem volume_div_lt_inter_Ioi {c : ℝ} (hc : 0 < c) (a : ℝ≥0∞) :
    volume ({t : ℝ | ENNReal.ofReal (t / c) < a} ∩ Set.Ioi 0) = ENNReal.ofReal c * a := by
  by_cases ha : a = ⊤
  · subst ha
    have hset : {t : ℝ | ENNReal.ofReal (t / c) < ⊤} ∩ Set.Ioi 0 = Set.Ioi 0 := by
      ext t
      simp
    rw [hset, Real.volume_Ioi, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']
  · have hset : {t : ℝ | ENNReal.ofReal (t / c) < a} ∩ Set.Ioi 0 =
        Set.Ioo 0 (c * a.toReal) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioo]
      constructor
      · rintro ⟨h, ht⟩
        refine ⟨ht, ?_⟩
        rw [ENNReal.ofReal_lt_iff_lt_toReal (div_nonneg ht.le hc.le) ha, div_lt_iff₀ hc] at h
        simpa [mul_comm] using h
      · rintro ⟨ht, h⟩
        refine ⟨?_, ht⟩
        rw [ENNReal.ofReal_lt_iff_lt_toReal (div_nonneg ht.le hc.le) ha, div_lt_iff₀ hc]
        simpa [mul_comm] using h
    rw [hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal ha]

/-- Layer-cake formula with a dilation: for `c > 0`,
`∫_0^∞ μ{G > t / c} dt = c ∫ G dμ` (Tonelli's theorem). -/
theorem lintegral_meas_div_lt {μ : Measure X} [SFinite μ] {G : X → ℝ≥0∞}
    (hG : AEMeasurable G μ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | ENNReal.ofReal (t / c) < G x} =
      ENNReal.ofReal c * ∫⁻ x, G x ∂μ := by
  -- Replace `G` by a measurable representative.
  have hcongr : ∀ t : ℝ, μ {x | ENNReal.ofReal (t / c) < G x} =
      μ {x | ENNReal.ofReal (t / c) < hG.mk G x} := by
    intro t
    apply measure_congr
    filter_upwards [hG.ae_eq_mk] with x hx
    rw [hx]
  simp_rw [hcongr]
  rw [lintegral_congr_ae hG.ae_eq_mk]
  have hG' : Measurable (hG.mk G) := hG.measurable_mk
  set G' := hG.mk G
  have hP : MeasurableSet {q : ℝ × X | ENNReal.ofReal (q.1 / c) < G' q.2} :=
    measurableSet_lt (measurable_fst.div_const c).ennreal_ofReal (hG'.comp measurable_snd)
  calc ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | ENNReal.ofReal (t / c) < G' x}
      = ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x,
          {q : ℝ × X | ENNReal.ofReal (q.1 / c) < G' q.2}.indicator 1 (t, x) ∂μ := by
        refine lintegral_congr fun t => ?_
        rw [← lintegral_indicator_one (measurableSet_lt measurable_const hG')]
        rfl
    _ = ∫⁻ x, (∫⁻ t in Set.Ioi (0 : ℝ),
          {q : ℝ × X | ENNReal.ofReal (q.1 / c) < G' q.2}.indicator 1 (t, x)) ∂μ :=
        lintegral_lintegral_swap
          (f := fun t x => {q : ℝ × X | ENNReal.ofReal (q.1 / c) < G' q.2}.indicator 1 (t, x))
          (measurable_one.indicator hP).aemeasurable
    _ = ∫⁻ x, ENNReal.ofReal c * G' x ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [← volume_div_lt_inter_Ioi hc (G' x), ← Measure.restrict_apply' measurableSet_Ioi,
          ← lintegral_indicator_one (s := {t : ℝ | ENNReal.ofReal (t / c) < G' x})
            (measurableSet_lt (measurable_id.div_const c).ennreal_ofReal measurable_const)]
        rfl
    _ = ENNReal.ofReal c * ∫⁻ x, G' x ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Level sets of a power: `s < a ^ p` if and only if `s ^ (1 / p) < a`, for `s ≥ 0`. -/
theorem ofReal_lt_rpow_iff {p s : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (a : ℝ≥0∞) :
    ENNReal.ofReal s < a ^ p ↔ ENNReal.ofReal (s ^ (1 / p)) < a := by
  have hp' : 0 < 1 / p := one_div_pos.2 hp
  constructor
  · intro h
    have h' := ENNReal.rpow_lt_rpow h hp'
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hs hp'.le] at h'
  · intro h
    have h' := ENNReal.rpow_lt_rpow h hp
    rwa [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs _) hp.le, ← Real.rpow_mul hs,
      one_div_mul_cancel hp.ne', Real.rpow_one] at h'

/-- **Norm inequality from a distribution inequality.** If
`μ{F > t} ≤ A μ{G > t / K}` for every `t > 0`, then `∫ F^p dμ ≤ A K^p ∫ G^p dμ`.
Multiply by `p t^{p-1}`, integrate over `t > 0` and substitute `t = K u`. -/
theorem lintegral_rpow_le_of_meas_lt_le {μ : Measure X} [SFinite μ] {F G : X → ℝ≥0∞}
    (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) {A K p : ℝ} (hA : 0 ≤ A) (hK : 0 < K)
    (hp : 0 < p)
    (h : ∀ t : ℝ, 0 < t → μ {x | ENNReal.ofReal t < F x} ≤
      ENNReal.ofReal A * μ {x | ENNReal.ofReal (t / K) < G x}) :
    ∫⁻ x, F x ^ p ∂μ ≤ ENNReal.ofReal (A * K ^ p) * ∫⁻ x, G x ^ p ∂μ := by
  have hFp : AEMeasurable (fun x => F x ^ p) μ := hF.pow_const p
  have hGp : AEMeasurable (fun x => G x ^ p) μ := hG.pow_const p
  have hKp : 0 < K ^ p := Real.rpow_pos_of_pos hK p
  calc ∫⁻ x, F x ^ p ∂μ
      = ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | ENNReal.ofReal (t / 1) < F x ^ p} := by
        rw [lintegral_meas_div_lt hFp one_pos, ENNReal.ofReal_one, one_mul]
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal A * μ {x | ENNReal.ofReal (t / K ^ p) < G x ^ p} := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht : 0 < t := ht
        have e1 : {x | ENNReal.ofReal (t / 1) < F x ^ p} =
            {x | ENNReal.ofReal (t ^ (1 / p)) < F x} := by
          ext x
          simp only [div_one, Set.mem_ofPred_eq]
          exact ofReal_lt_rpow_iff hp ht.le (F x)
        have e2 : {x | ENNReal.ofReal (t / K ^ p) < G x ^ p} =
            {x | ENNReal.ofReal (t ^ (1 / p) / K) < G x} := by
          ext x
          simp only [Set.mem_ofPred_eq]
          rw [ofReal_lt_rpow_iff hp (div_nonneg ht.le hKp.le), Real.div_rpow ht.le hKp.le,
            ← Real.rpow_mul hK.le, mul_one_div_cancel hp.ne', Real.rpow_one]
        rw [e1, e2]
        exact h _ (Real.rpow_pos_of_pos ht _)
    _ = ENNReal.ofReal A * (ENNReal.ofReal (K ^ p) * ∫⁻ x, G x ^ p ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_meas_div_lt hGp hKp]
    _ = ENNReal.ofReal (A * K ^ p) * ∫⁻ x, G x ^ p ∂μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hA]

/-- **`L^p` form, uniform in `p ≥ 1`.** Under the distribution inequality
`μ{F > t} ≤ A μ{G > t / K}`, `‖F‖_{L^p(μ)} ≤ max(A, 1) K ‖G‖_{L^p(μ)}`. -/
theorem eLpNorm_le_of_meas_lt_le {μ : Measure X} [SFinite μ] {F G : X → ℝ≥0∞}
    (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) {A K p : ℝ} (hA : 0 ≤ A) (hK : 0 < K)
    (hp : 1 ≤ p)
    (h : ∀ t : ℝ, 0 < t → μ {x | ENNReal.ofReal t < F x} ≤
      ENNReal.ofReal A * μ {x | ENNReal.ofReal (t / K) < G x}) :
    eLpNorm F (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (max A 1 * K) * eLpNorm G (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hp' : 0 < 1 / p := one_div_pos.2 hp0
  have hpne : ENNReal.ofReal p ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]
    linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hG.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  have hconst : ENNReal.ofReal (A * K ^ p) ^ (1 / p) ≤ ENNReal.ofReal (max A 1 * K) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hA (Real.rpow_nonneg hK.le p)) hp'.le]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow hA (Real.rpow_nonneg hK.le p), ← Real.rpow_mul hK.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
    refine mul_le_mul_of_nonneg_right ?_ hK.le
    calc A ^ (1 / p) ≤ (max A 1) ^ (1 / p) := Real.rpow_le_rpow hA (le_max_left _ _) hp'.le
      _ ≤ (max A 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) ((div_le_one hp0).2 hp)
      _ = max A 1 := Real.rpow_one _
  calc (∫⁻ x, F x ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal (A * K ^ p) * ∫⁻ x, G x ^ p ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_rpow_le_of_meas_lt_le hF hG hA hK hp0 h) hp'.le
    _ = ENNReal.ofReal (A * K ^ p) ^ (1 / p) * (∫⁻ x, G x ^ p ∂μ) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ hp'.le
    _ ≤ ENNReal.ofReal (max A 1 * K) * (∫⁻ x, G x ^ p ∂μ) ^ (1 / p) := by
        gcongr

end Zygmund.Weighted
