module

public import Zygmund.FixedFamily.HalfOpen.Selection
public import Zygmund.FixedFamily.EndpointConverse

/-!
# From sparse exponential integrability to the endpoint under a halo hypothesis

The halo bound with constant `K` converts sparse exponential overlap to
an endpoint bound.

For a finite family `F` with averages above `λ`, selection in a prescribed order
(`haloSelection`) gives a `1/2`-sparse `G ⊆ F` with `μ(sh F) ≤ K μ(sh G)`. On `Ω = sh G`,
`μ(Ω) ≤ ∑_{I ∈ G} μ(I) ≤ ∫_Ω (|f|/λ) h_G dμ`, and Young's inequality
(`young_log_exp`) with `ε = 1/(2C)` together with the exponential bound absorbs half of
`μ(Ω)`. `FiniteExhaustion` and continuity from below pass to the whole family (the use of
the reduction to finite families).
-/

public section

namespace Zygmund.DyadicFamilies.FixedFamily

open MeasureTheory Set
open scoped ENNReal
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

variable {m : ℕ} {d : Fin m → ℕ}

/-- **The finite step** of the passage from sparse overlap to the endpoint under the fixed-family halo bound. Let `F ⊆ E`
be finite with `⟨f⟩_I^μ > λ` for every `I ∈ F`, and let `G` be the `1/2`-sparse family kept
by the selection in a prescribed order, `Ω = sh(G)` and `h = h_G`. Then `μ(sh F) ≤ K μ(Ω)` and
`μ(Ω) ≤ ∑_{I ∈ G} μ(I) ≤ ∫_Ω (|f|/λ) h dμ`. Young's inequality for logarithmic growth with
`ε = 1/(2C)` and the exponential bound `∫_Ω e^{c h^{1/γ}} dμ ≤ C μ(Ω)` give
`μ(Ω) ≤ C_ε ∫ (|f|/λ)[log(e + |f|/λ)]^γ dμ + μ(Ω)/2`; absorbing `μ(Ω)/2` proves the
bound. -/
theorem measure_setShadow_le_of_average_gt_of_halo {μ : Measure (Point d)}
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)} {K γ c C₀ Cε : ℝ}
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) (hhalo : HaloEstimate μ S E K)
    (hγ : 0 < γ) (hc : 0 < c) (hC₀ : 0 < C₀)
    (hexp : HalfSparseExponential μ S E γ c C₀)
    (hCε : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      u * v ≤ Cε * (u * Real.log (Real.exp 1 + u) ^ γ) +
        1 / (2 * C₀) * Real.exp (c * v ^ (1 / γ)))
    (hCε0 : 0 ≤ Cε) {f : Point d → ℝ} (hf : AEMeasurable f μ) {lam : ℝ} (hlam : 0 < lam)
    {F : Set (Rectangle d)} (hFE : F ⊆ E) (hF : F.Finite)
    (havg : ∀ R ∈ F, ENNReal.ofReal lam < (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)) :
    μ (setShadow S F) ≤ ENNReal.ofReal (K * (2 * Cε)) *
      ∫⁻ x, ENNReal.ofReal (logPowerOrlicz γ (|f x| / lam)) ∂μ := by
  classical
  -- List the members of `F` in any order for the ordered selection.
  set l := hF.toFinset.toList with hl_def
  have hnodup : l.Nodup := Finset.nodup_toList _
  have hmem : ∀ R, R ∈ l ↔ R ∈ F := fun R => by
    rw [hl_def, Finset.mem_toList, Set.Finite.mem_toFinset]
  obtain ⟨keep, -, hsparse, hseg⟩ := haloSelection m d μ S E K hE hhalo l hnodup
    fun R hR => hFE ((hmem R).1 hR)
  set Gf := l.toFinset.filter keep with hGf_def
  have hGf : (↑Gf : Set (Rectangle d)) = {R | R ∈ l ∧ keep R} := by
    ext R; simp [hGf_def]
  have hGfE : (↑Gf : Set (Rectangle d)) ⊆ E := by
    rw [hGf]; exact fun R hR => hFE ((hmem R).1 hR.1)
  have hshF : μ (setShadow S F) ≤ ENNReal.ofReal K * μ (setShadow S ↑Gf) := by
    have h := hseg l.length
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
  -- The overlap `h = h_G`: finite, measurable and supported in `Ω`.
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
  -- `λ μ(Ω) ≤ ∑_{I ∈ G} λ μ(I) ≤ ∑_{I ∈ G} ∫_I |f| = ∫_Ω |f| h`.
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
  -- Young's inequality for logarithmic growth, pointwise.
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
  -- Integrate over `Ω` and use the exponential bound.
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
  -- Cancel `λ` and absorb `μ(Ω)/2`.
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
  calc μ (setShadow S F) ≤ ENNReal.ofReal K * μ U := hshF
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (2 * Cε) * Ψ) := by gcongr
    _ = ENNReal.ofReal (K * (2 * Cε)) * Ψ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul' (by positivity)]

/-- **Sparse exponential integrability to the endpoint** (the passage from sparse overlap to the endpoint).
Replacing `C` by `C₀ = max(C, 1)` keeps the exponential hypothesis, and Young's inequality
for logarithmic growth is applied with `ε = 1/(2C₀)`. For a finite family with averages above `λ`
the bound is `measure_setShadow_le_of_average_gt_of_halo`. By `FiniteExhaustion`, the level
set `{M_{E,μ} f > λ}` is, up to a null set, the increasing union of the shadows of the finite
families `{I ∈ F_N : ⟨f⟩_I^μ > λ}`, and continuity from below passes to `E`. The constant is
`2 K C_ε`. -/
theorem haloOverlapEndpoint : HaloOverlapEndpoint := by
  intro γ c C K hγ hc
  set C₀ := max C 1 with hC₀_def
  have hC₀ : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨Cε, hCε0, hCε⟩ := young_log_exp γ c (1 / (2 * C₀)) hγ hc (by positivity)
  refine ⟨K * (2 * Cε), ?_⟩
  intro m d μ S E _hlf hE hex hhalo hexpC f hf lam hlam
  have hexp : HalfSparseExponential μ S E γ c C₀ := fun G hGE hG hsp =>
    (hexpC G hGE hG hsp).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)
  have hfm : AEMeasurable f μ := hf.aestronglyMeasurable.aemeasurable
  -- The passage to `E` (the reduction to finite families): exhaustion by finite subfamilies and
  -- continuity from below.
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
        measure_setShadow_le_of_average_gt_of_halo hE hhalo hγ hc hC₀ hexp hCε hCε0 hfm hlam
          (fun R hR => (hF N).1 hR.1) ((hF N).2.subset fun R hR => hR.1)
          fun R hR => hR.2

end Zygmund.DyadicFamilies.FixedFamily
