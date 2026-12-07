module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Zygmund.FixedFamily.Selection

/-!
# Sparse exponential integrability to the endpoint

The fixed-family endpoint follows from sparse overlap using the logarithmic Young inequality: for
`γ, c, ε > 0` there is a constant `C_ε` such that, for all `u, v ≥ 0`,
`u v ≤ C_ε u [log(e+u)]^γ + ε exp(c v^{1/γ})`.

For a threshold `A`, if
`v ≤ A [log(e+u)]^γ` the first term suffices. Otherwise `u ≤ exp((v/A)^{1/γ})` and `v > A`,
and the second term suffices once `A` is large depending on `γ, c, ε`. We write `A = a^γ`, so
that `(v/A)^{1/γ} = v^{1/γ}/a`.

For the proposition, a finite family with averages above `λ` is reduced by the ordered
selection to a `1/2`-sparse family `G` with `μ(sh F) ≤ K μ(sh G)`; then
`μ(sh G) ≤ ∫_{sh G} (|f|/λ) h_G dμ`, and Young's inequality with `ε = 1/(2C)` and the
exponential bound absorb half of `μ(sh G)`. `FiniteExhaustion` passes to the whole family.
-/

public section

namespace Zygmund.DyadicFamilies.FixedFamily

open Real Filter

/-- The real-power Young inequality for logarithmic growth:
`u v ≤ C_ε u [log(e+u)]^γ + ε exp(c v^{1/γ})` for all `u, v ≥ 0`, with `C_ε` depending
only on `γ, c, ε`. Here `^` is the real power `Real.rpow`. -/
theorem young_log_exp (γ c ε : ℝ) (hγ : 0 < γ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 ≤ Cε ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      u * v ≤ Cε * (u * Real.log (Real.exp 1 + u) ^ γ) + ε * Real.exp (c * v ^ (1 / γ)) := by
  -- Large `x = v^{1/γ}` satisfy `x^γ exp(-(c/2) x) ≤ ε`.
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero γ (c / 2) (by positivity)).eventually
      (ge_mem_nhds hε))
  -- The threshold is `A = a^γ`, with `a ≥ 1`, `a ≥ 2/c` and `a ≥ X`.
  set a : ℝ := max (max 1 (2 / c)) X with ha_def
  have ha1 : 1 ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have ha2 : 2 / c ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  have haX : X ≤ a := le_max_right _ _
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha1
  refine ⟨a ^ γ, by positivity, fun u v hu hv => ?_⟩
  set L : ℝ := Real.log (Real.exp 1 + u) with hL_def
  have hL1 : 1 ≤ L := by
    rw [hL_def, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hexpL : Real.exp L = Real.exp 1 + u := Real.exp_log (by positivity)
  have hfirst : 0 ≤ a ^ γ * (u * L ^ γ) := by positivity
  have hsecond : 0 ≤ ε * Real.exp (c * v ^ (1 / γ)) := by positivity
  rcases le_or_gt v ((a * L) ^ γ) with hvle | hvgt
  · -- First case: `v ≤ A [log(e+u)]^γ`.
    have : u * v ≤ a ^ γ * (u * L ^ γ) := by
      calc u * v ≤ u * (a * L) ^ γ := mul_le_mul_of_nonneg_left hvle hu
        _ = a ^ γ * (u * L ^ γ) := by
          rw [Real.mul_rpow ha0.le hL0]; ring
    linarith
  · -- Second case: `x = v^{1/γ} > a log(e+u)`, so `u < exp(x/a)` and `x > a`.
    set x : ℝ := v ^ (1 / γ) with hx_def
    have hx0 : 0 ≤ x := Real.rpow_nonneg hv _
    have hvx : v = x ^ γ := by
      rw [hx_def, one_div, Real.rpow_inv_rpow hv hγ.ne']
    have hxgt : a * L < x := by
      have h := Real.rpow_lt_rpow (by positivity) hvgt (by positivity : (0 : ℝ) < 1 / γ)
      rwa [one_div, Real.rpow_rpow_inv (by positivity) hγ.ne', ← one_div] at h
    have hxa : a ≤ x := le_trans (le_mul_of_one_le_right ha0.le hL1) hxgt.le
    have hLx : L ≤ x / a := by rw [le_div_iff₀ ha0]; linarith
    have hux : u ≤ Real.exp (x / a) := by
      have : Real.exp L ≤ Real.exp (x / a) := Real.exp_le_exp.2 hLx
      rw [hexpL] at this
      linarith [Real.add_one_le_exp 0, Real.exp_pos 1]
    -- `1/a ≤ c/2`, hence `exp(x/a) ≤ exp((c/2) x)`.
    have hinv : 1 / a ≤ c / 2 := by
      rw [div_le_iff₀ ha0]
      have := (div_le_iff₀ hc).1 ha2
      linarith
    have hexp_le : Real.exp (x / a) ≤ Real.exp (c / 2 * x) := by
      apply Real.exp_le_exp.2
      calc x / a = (1 / a) * x := by ring
        _ ≤ c / 2 * x := mul_le_mul_of_nonneg_right hinv hx0
    have hsmall : x ^ γ * Real.exp (-(c / 2) * x) ≤ ε := hX x (le_trans haX hxa)
    have hmain : u * v ≤ ε * Real.exp (c * v ^ (1 / γ)) := by
      have hxγ : 0 ≤ x ^ γ := Real.rpow_nonneg hx0 _
      calc u * v ≤ Real.exp (c / 2 * x) * x ^ γ := by
            rw [hvx]
            exact mul_le_mul_of_nonneg_right (le_trans hux hexp_le) hxγ
        _ = (x ^ γ * Real.exp (-(c / 2) * x)) * Real.exp (c * x) := by
            rw [mul_assoc, ← Real.exp_add]
            have : -(c / 2) * x + c * x = c / 2 * x := by ring
            rw [this, mul_comm]
        _ ≤ ε * Real.exp (c * x) :=
            mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le
    linarith

/-- Young’s inequality for the logarithmic Young function used in the
endpoint estimate. -/
theorem fixedYoung : FixedYoung := by
  intro γ c ε hγ hc hε
  obtain ⟨Cε, -, h⟩ := young_log_exp γ c ε hγ hc hε
  exact ⟨Cε, fun u v hu hv => h u v hu hv⟩

/-! ## Sparse exponential integrability to the endpoint (the passage from sparse overlap to the endpoint) -/

section OverlapEndpoint

open MeasureTheory Set
open scoped ENNReal
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

variable {m : ℕ} {d : Fin m → ℕ}

/-- The exponential on `[0, ∞]` agrees with the real exponential at finite arguments. -/
theorem exp_ofReal {t : ℝ} (ht : 0 ≤ t) :
    Zygmund.RectangleGeometry.exp (ENNReal.ofReal t) = ENNReal.ofReal (Real.exp t) := by
  unfold Zygmund.RectangleGeometry.exp
  rw [EReal.coe_ennreal_ofReal, max_eq_left ht, EReal.exp_coe]

/-- The Orlicz function `u [log(e+u)]^γ` is nonnegative for `u ≥ 0`. -/
theorem logPowerOrlicz_nonneg {γ u : ℝ} (hu : 0 ≤ u) : 0 ≤ logPowerOrlicz γ u := by
  unfold logPowerOrlicz
  have : 0 ≤ Real.log (Real.exp 1 + u) :=
    Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
  positivity

theorem measurable_logPowerOrlicz (γ : ℝ) : Measurable (logPowerOrlicz γ) := by
  unfold logPowerOrlicz
  fun_prop

/-- **The finite step** of the passage from sparse overlap to the endpoint. Let `F ⊆ E` be finite with
`⟨f⟩_I^μ > λ` for every `I ∈ F`, and let `G` be the `1/2`-sparse family kept by the ordered
selection, `U = sh(G)` and `h = h_G`. Then `μ(sh F) ≤ K μ(U)` and
`μ(U) ≤ ∑_{I ∈ G} μ(I) ≤ ∫_U (|f|/λ) h dμ`. Young's inequality for logarithmic growth with
`ε = 1/(2C)` and the exponential bound `∫_U e^{c h^{1/γ}} dμ ≤ C μ(U)` give
`μ(U) ≤ C_ε ∫ (|f|/λ)[log(e + |f|/λ)]^γ dμ + μ(U)/2`; absorbing `μ(U)/2` proves the
bound. -/
theorem measure_setShadow_le_of_average_gt {μ : Measure (Point d)}
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)} {A γ c C₀ Cε : ℝ}
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) (hex : FiniteExhaustion μ S E)
    (h2 : StrongBound μ S E 2 A) (hγ : 0 < γ) (hc : 0 < c) (hC₀ : 0 < C₀)
    (hexp : HalfSparseExponential μ S E γ c C₀)
    (hCε : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      u * v ≤ Cε * (u * Real.log (Real.exp 1 + u) ^ γ) +
        1 / (2 * C₀) * Real.exp (c * v ^ (1 / γ)))
    (hCε0 : 0 ≤ Cε) {f : Point d → ℝ} (hf : AEMeasurable f μ) {lam : ℝ} (hlam : 0 < lam)
    {F : Set (Rectangle d)} (hFE : F ⊆ E) (hF : F.Finite)
    (havg : ∀ R ∈ F, ENNReal.ofReal lam < (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)) :
    μ (setShadow S F) ≤ ENNReal.ofReal (4 * A ^ 2 * (2 * Cε)) *
      ∫⁻ x, ENNReal.ofReal (logPowerOrlicz γ (|f x| / lam)) ∂μ := by
  classical
  -- The ordered selection applied to `F`, listed in any order.
  set l := hF.toFinset.toList with hl_def
  have hnodup : l.Nodup := Finset.nodup_toList _
  have hmem : ∀ R, R ∈ l ↔ R ∈ F := fun R => by
    rw [hl_def, Finset.mem_toList, Set.Finite.mem_toFinset]
  obtain ⟨keep, -, hsparse, hseg⟩ := orderedHalfSparseSelection m d μ S E A hE hex h2 l hnodup
    fun R hR => hFE ((hmem R).1 hR)
  set Gf := l.toFinset.filter keep with hGf_def
  have hGf : (↑Gf : Set (Rectangle d)) = {R | R ∈ l ∧ keep R} := by
    ext R; simp [hGf_def]
  have hGfE : (↑Gf : Set (Rectangle d)) ⊆ E := by
    rw [hGf]; exact fun R hR => hFE ((hmem R).1 hR.1)
  have hshF : μ (setShadow S F) ≤ ENNReal.ofReal (4 * A ^ 2) * μ (setShadow S ↑Gf) := by
    have h := (hseg l.length).2
    rw [List.take_length] at h
    have e1 : {R | R ∈ l} = F := by ext R; exact hmem R
    rw [e1, ← hGf] at h
    exact h
  set U := setShadow S ↑Gf with hU_def
  set Ψ := ∫⁻ x, ENNReal.ofReal (logPowerOrlicz γ (|f x| / lam)) ∂μ with hΨ_def
  have hSm : ∀ R ∈ Gf, MeasurableSet (S R) := fun R hR => (hE R (hGfE hR)).1
  have hUm : MeasurableSet U := by
    rw [hU_def, setShadow_eq_biUnion]
    exact Finset.measurableSet_biUnion Gf hSm
  have hUfin : μ U ≠ ⊤ :=
    ((measure_setShadow_coe_finset_le μ S Gf).trans_lt
      (ENNReal.sum_lt_top.2 fun R hR => (hE R (hGfE hR)).2.lt_top)).ne
  -- The overlap `h = h_G`: finite, measurable and supported in `U`.
  set h := setOverlap S ↑Gf with hh_def
  have hh : ∀ x, h x = ∑ R ∈ Gf, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x :=
    setOverlap_coe_finset S Gf
  have hhm : Measurable h := by
    have : h = fun x => ∑ R ∈ Gf, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x := funext hh
    rw [this]
    exact Finset.measurable_sum Gf fun R hR => measurable_const.indicator (hSm R hR)
  have hhfin : ∀ x, h x ≠ ⊤ := fun x => by
    rw [hh]
    exact ENNReal.sum_ne_top.2 fun R _ => by
      by_cases hx : x ∈ S R <;> simp [hx]
  have hh0 : ∀ x, x ∉ U → h x = 0 := by
    intro x hx
    rw [hh]
    refine Finset.sum_eq_zero fun R hR => ?_
    have : x ∉ S R := fun hxR => hx (by
      rw [hU_def, setShadow_eq_biUnion]; exact mem_biUnion (Finset.mem_coe.2 hR) hxR)
    simp [this]
  have hfa : AEMeasurable (fun y => ENNReal.ofReal |f y|) μ :=
    (continuous_abs.measurable.comp_aemeasurable hf).ennreal_ofReal
  -- `λ μ(U) ≤ ∑_{I ∈ G} λ μ(I) ≤ ∑_{I ∈ G} ∫_I |f| = ∫_U |f| h`.
  have hstep1 : ENNReal.ofReal lam * μ U ≤ ∫⁻ x in U, ENNReal.ofReal |f x| * h x ∂μ := by
    have hsupp : Function.support (fun x => ENNReal.ofReal |f x| * h x) ⊆ U := by
      intro x hx
      by_contra hxU
      exact hx (by simp [hh0 x hxU])
    rw [setLIntegral_eq_of_support_subset hsupp]
    calc ENNReal.ofReal lam * μ U
        ≤ ENNReal.ofReal lam * ∑ R ∈ Gf, μ (S R) := by
          gcongr; exact measure_setShadow_coe_finset_le μ S Gf
      _ = ∑ R ∈ Gf, ENNReal.ofReal lam * μ (S R) := Finset.mul_sum _ _ _
      _ ≤ ∑ R ∈ Gf, ∫⁻ x, (S R).indicator (fun y => ENNReal.ofReal |f y|) x ∂μ := by
          refine Finset.sum_le_sum fun R hR => ?_
          rw [lintegral_indicator (hSm R hR)]
          have hRF : R ∈ F := by
            rw [← hmem]
            have : R ∈ (↑Gf : Set (Rectangle d)) := hR
            rw [hGf] at this
            exact this.1
          by_cases h0 : μ (S R) = 0
          · rw [h0, mul_zero]; exact zero_le
          · exact (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl (hE R (hFE hRF)).2)).1
              (havg R hRF).le
      _ = ∫⁻ x, ∑ R ∈ Gf, (S R).indicator (fun y => ENNReal.ofReal |f y|) x ∂μ :=
          (lintegral_finsetSum' Gf fun R hR => hfa.indicator (hSm R hR)).symm
      _ = ∫⁻ x, ENNReal.ofReal |f x| * h x ∂μ := by
          refine lintegral_congr fun x => ?_
          rw [hh, Finset.mul_sum]
          refine Finset.sum_congr rfl fun R _ => ?_
          by_cases hx : x ∈ S R <;> simp [hx]
  -- Young's inequality, pointwise.
  set ε := 1 / (2 * C₀) with hε_def
  have hpt : ∀ x, ENNReal.ofReal |f x| * h x ≤ ENNReal.ofReal lam *
      (ENNReal.ofReal Cε * ENNReal.ofReal (logPowerOrlicz γ (|f x| / lam)) +
        ENNReal.ofReal ε *
          Zygmund.RectangleGeometry.exp (ENNReal.ofReal c * h x ^ (1 / γ))) := by
    intro x
    set u := |f x| / lam
    set v := (h x).toReal
    have hu : 0 ≤ u := div_nonneg (abs_nonneg _) hlam.le
    have hv : 0 ≤ v := ENNReal.toReal_nonneg
    have hhv : h x = ENNReal.ofReal v := (ENNReal.ofReal_toReal (hhfin x)).symm
    have hfu : |f x| = lam * u := by rw [mul_div_cancel₀ _ hlam.ne']
    have hexpv : Zygmund.RectangleGeometry.exp (ENNReal.ofReal c * h x ^ (1 / γ)) =
        ENNReal.ofReal (Real.exp (c * v ^ (1 / γ))) := by
      rw [hhv, ENNReal.ofReal_rpow_of_nonneg hv (by positivity), ← ENNReal.ofReal_mul hc.le]
      exact exp_ofReal (by positivity)
    rw [hexpv, hhv, hfu, ENNReal.ofReal_mul hlam.le, mul_assoc]
    gcongr
    rw [← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul hCε0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg hCε0 (logPowerOrlicz_nonneg hu)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hCε u v hu hv)
  -- Integrate over `U` and use the exponential bound.
  have hΦm : AEMeasurable (fun x => ENNReal.ofReal (logPowerOrlicz γ (|f x| / lam))) μ :=
    ((measurable_logPowerOrlicz γ).comp_aemeasurable
      ((continuous_abs.measurable.comp_aemeasurable hf).div_const lam)).ennreal_ofReal
  have hexpU := hexp ↑Gf hGfE Gf.finite_toSet (by rw [hGf]; exact hsparse)
  have hstep2 : ENNReal.ofReal lam * μ U ≤ ENNReal.ofReal lam *
      (ENNReal.ofReal Cε * Ψ + ENNReal.ofReal ε * (ENNReal.ofReal C₀ * μ U)) := by
    refine hstep1.trans ?_
    calc ∫⁻ x in U, ENNReal.ofReal |f x| * h x ∂μ
        ≤ ∫⁻ x in U, ENNReal.ofReal lam *
            (ENNReal.ofReal Cε * ENNReal.ofReal (logPowerOrlicz γ (|f x| / lam)) +
              ENNReal.ofReal ε *
                Zygmund.RectangleGeometry.exp (ENNReal.ofReal c * h x ^ (1 / γ))) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal lam *
            (ENNReal.ofReal Cε * ∫⁻ x in U, ENNReal.ofReal (logPowerOrlicz γ (|f x| / lam)) ∂μ +
              ENNReal.ofReal ε * ∫⁻ x in U,
                Zygmund.RectangleGeometry.exp (ENNReal.ofReal c * h x ^ (1 / γ)) ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' (hΦm.restrict.const_mul _),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
          gcongr
          exact setLIntegral_le_lintegral _ _
  -- Cancel `λ` and absorb `μ(U)/2`.
  have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
  have hstep3 := (ENNReal.mul_le_mul_iff_right hlam0 ENNReal.ofReal_ne_top).1 hstep2
  have hεC : ENNReal.ofReal ε * (ENNReal.ofReal C₀ * μ U) = 2⁻¹ * μ U := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hε_def,
      show 1 / (2 * C₀) * C₀ = 2⁻¹ by field_simp, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  rw [hεC] at hstep3
  have hhalf : 2⁻¹ * μ U + 2⁻¹ * μ U = μ U := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hUhalf : 2⁻¹ * μ U ≤ ENNReal.ofReal Cε * Ψ := by
    have hne : 2⁻¹ * μ U ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hUfin
    rw [← ENNReal.add_le_add_iff_right hne, hhalf]
    exact hstep3
  have hU : μ U ≤ ENNReal.ofReal (2 * Cε) * Ψ := by
    calc μ U = 2 * (2⁻¹ * μ U) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ 2 * (ENNReal.ofReal Cε * Ψ) := by gcongr
      _ = ENNReal.ofReal (2 * Cε) * Ψ := by
          rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  calc μ (setShadow S F) ≤ ENNReal.ofReal (4 * A ^ 2) * μ U := hshF
    _ ≤ ENNReal.ofReal (4 * A ^ 2) * (ENNReal.ofReal (2 * Cε) * Ψ) := by gcongr
    _ = ENNReal.ofReal (4 * A ^ 2 * (2 * Cε)) * Ψ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- **Sparse exponential integrability to the endpoint** (the passage from sparse overlap to the endpoint).
Replacing `C` by `C₀ = max(C, 1)` keeps the exponential hypothesis, and Young's inequality
for logarithmic growth is applied with `ε = 1/(2C₀)`. For a finite family with averages above `λ`
the bound is `measure_setShadow_le_of_average_gt`. By `FiniteExhaustion`, the level set
`{M_{E,μ} f > λ}` is, up to a null set, the increasing union of the shadows of the finite
families `{I ∈ F_N : ⟨f⟩_I^μ > λ}`, and continuity from below passes to `E`. -/
theorem fixedOverlapEndpoint : FixedOverlapEndpoint := by
  intro γ c C A hγ hc
  set C₀ := max C 1 with hC₀_def
  have hC₀ : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨Cε, hCε0, hCε⟩ := young_log_exp γ c (1 / (2 * C₀)) hγ hc (by positivity)
  refine ⟨4 * A ^ 2 * (2 * Cε), ?_⟩
  intro m d μ S E _hlf hE hex h2 hexpC f hf lam hlam
  have hexp : HalfSparseExponential μ S E γ c C₀ := fun G hGE hG hsp =>
    (hexpC G hGE hG hsp).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)
  have hfm : AEMeasurable f μ := hf.aestronglyMeasurable.aemeasurable
  obtain ⟨F, hFmono, hF, hae⟩ := hex f
  set F' : ℕ → Set (Rectangle d) := fun N =>
    {R | R ∈ F N ∧ ENNReal.ofReal lam < (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)}
    with hF'_def
  have hF'sh : ∀ N, {x | ENNReal.ofReal lam < setAverageMaximal μ S (F N) f x} =
      setShadow S (F' N) := by
    intro N
    ext x
    rw [mem_ofPred_eq, lt_setAverageMaximal_iff, setShadow_eq_biUnion, mem_iUnion₂]
    constructor
    · rintro ⟨R, hR, hxR, hlt⟩; exact ⟨R, ⟨hR, hlt⟩, hxR⟩
    · rintro ⟨R, ⟨hR, hlt⟩, hxR⟩; exact ⟨R, hR, hxR, hlt⟩
  have hsub : ∀ᵐ x ∂μ, x ∈ {x | ENNReal.ofReal lam < setAverageMaximal μ S E f x} →
      x ∈ ⋃ N, setShadow S (F' N) := by
    filter_upwards [hae] with x hx hlt
    have hlt' : ENNReal.ofReal lam < ⨆ N, setAverageMaximal μ S (F N) f x := by
      rw [← hx]; exact hlt
    obtain ⟨N, hN⟩ := lt_iSup_iff.1 hlt'
    exact mem_iUnion.2 ⟨N, by rw [← hF'sh N]; exact hN⟩
  have hmono : Monotone fun N => setShadow S (F' N) := by
    intro N M hNM
    simp only [setShadow_eq_biUnion]
    exact biUnion_subset_biUnion_left fun R hR => ⟨hFmono hNM hR.1, hR.2⟩
  calc μ {x | ENNReal.ofReal lam < setAverageMaximal μ S E f x}
      ≤ μ (⋃ N, setShadow S (F' N)) := measure_mono_ae hsub
    _ = ⨆ N, μ (setShadow S (F' N)) := hmono.measure_iUnion
    _ ≤ _ := iSup_le fun N =>
        measure_setShadow_le_of_average_gt hE hex h2 hγ hc hC₀ hexp hCε hCε0 hfm hlam
          (fun R hR => (hF N).1 hR.1) ((hF N).2.subset fun R hR => hR.1)
          fun R hR => hR.2

end OverlapEndpoint

end Zygmund.DyadicFamilies.FixedFamily
