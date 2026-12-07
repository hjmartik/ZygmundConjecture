module

public import Zygmund.FixedFamily.HalfOpen.Selection
public import Zygmund.FixedFamily.Coefficients

/-!
# From sparse overlap to the strong bound under a halo hypothesis

This file proves the passage from sparse overlap to strong L^p, with the fixed-family halo bound (constant `K`) as the hypothesis.

* `lintegral_setAverageMaximal_finite_rpow_le_of_halo`: for a finite `F ⊆ E`, list its
  members by decreasing average `⟨f⟩_I^μ` and apply selection in that order
  (`haloSelection`) to obtain a `1/2`-sparse `G ⊆ F`. At each level `t` the members with
  average greater than `t` form an initial segment, so
  `μ{M_{F,μ} f > t} ≤ K ∑_{I ∈ G, ⟨f⟩_I^μ > t} μ(I)`; integrating in `p t^{p-1} dt` gives
  `‖M_{F,μ} f‖_p^p ≤ K ∑_{I ∈ G} (⟨f⟩_I^μ)^p μ(I)`, and the discrete duality with `q = p'`
  against the coefficient estimate from sparse overlap bounds the last sum.
* `haloOverlapStrong`: `FiniteExhaustion` and monotone convergence pass from the finite
  subfamilies to `E` (the use of the reduction to finite families).

The coefficient estimate from sparse overlap (`fixedCoefficients`), the level-set
integration and the discrete duality are those of `Zygmund.FixedFamily.Coefficients`.

-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.DyadicFamilies.FixedFamily

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

variable {m : ℕ} {d : Fin m → ℕ}

/-- **The finite-family step** of the passage from sparse overlap to strong L^p under the fixed-family halo bound. For a
finite `F ⊆ E`, order its members by decreasing average `⟨f⟩_I^μ` and let `G` be the family
kept by the selection in a prescribed order. At every level `t` the members with average greater than `t`
form an initial segment, so `μ{M_{F,μ} f > t} ≤ K ∑_{I ∈ G, ⟨f⟩_I^μ > t} μ(I)` and,
integrating, `‖M_{F,μ} f‖_p^p ≤ K ∑_{I ∈ G} μ(I) (⟨f⟩_I^μ)^p`. The discrete duality
`sum_measure_mul_average_rpow_le` bounds the last sum. -/
theorem lintegral_setAverageMaximal_finite_rpow_le_of_halo {μ : Measure (Point d)} [SFinite μ]
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)} {K : ℝ}
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) (hhalo : HaloEstimate μ S E K)
    {F : Set (Rectangle d)} (hFE : F ⊆ E) (hF : F.Finite)
    {p : ℝ} (hp : 1 < p) {Φ : ℝ≥0∞} (hΦ : Φ ≠ 0)
    (hcoef : ∀ Gf : Finset (Rectangle d), (↑Gf : Set (Rectangle d)) ⊆ E →
      SetSparse μ S (1 / 2) ↑Gf → ∀ c : Rectangle d → ℝ, (∀ R, 0 ≤ c R) →
        eLpNorm (fun x => ∑ R ∈ Gf, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x)
            (ENNReal.ofReal (p / (p - 1))) μ ≤
          Φ * (∑ R ∈ Gf, ENNReal.ofReal (c R ^ (p / (p - 1))) * μ (S R)) ^ (1 / (p / (p - 1))))
    {f : Point d → ℝ} (hf : AEMeasurable f μ) :
    ∫⁻ x, setAverageMaximal μ S F f x ^ p ∂μ ≤
      ENNReal.ofReal K * (Φ ^ p * eLpNorm f (ENNReal.ofReal p) μ ^ p) := by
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
  -- Select rectangles in decreasing order of their averages.
  obtain ⟨keep, -, hsparse, hseg⟩ := haloSelection m d μ S E K hE hhalo l hnodup
    fun R hR => hFE ((hmem R).1 hR)
  set Gf := l.toFinset.filter keep with hGf_def
  have hGf : (↑Gf : Set (Rectangle d)) = {R | R ∈ l ∧ keep R} := by
    ext R; simp [hGf_def]
  have hGfE : (↑Gf : Set (Rectangle d)) ⊆ E := by
    rw [hGf]; exact fun R hR => hFE ((hmem R).1 hR.1)
  -- The level sets of `M_{F,μ} f`.
  set Kₑ := ENNReal.ofReal K
  have hlevel : ∀ t : ℝ, μ {x | ENNReal.ofReal t < setAverageMaximal μ S F f x} ≤
      Kₑ * ∑ R ∈ Gf, {t : ℝ | ENNReal.ofReal t < a R}.indicator (fun _ => μ (S R)) t := by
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
    refine (hseg k).trans ?_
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
      Kₑ * ∑ R ∈ Gf, μ (S R) * a R ^ p := by
    rw [lintegral_rpow_eq_lintegral_meas_lt hMm hp0]
    calc ∫⁻ t in Ioi 0, μ {x | ENNReal.ofReal t < setAverageMaximal μ S F f x} *
          ENNReal.ofReal (p * t ^ (p - 1))
        ≤ ∫⁻ t in Ioi 0, Kₑ * ∑ R ∈ Gf, μ (S R) *
            {t : ℝ | ENNReal.ofReal t < a R}.indicator
              (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t := by
          refine lintegral_mono fun t => ?_
          calc μ {x | ENNReal.ofReal t < setAverageMaximal μ S F f x} *
                ENNReal.ofReal (p * t ^ (p - 1))
              ≤ (Kₑ * ∑ R ∈ Gf, {t : ℝ | ENNReal.ofReal t < a R}.indicator
                  (fun _ => μ (S R)) t) * ENNReal.ofReal (p * t ^ (p - 1)) := by
                gcongr
                exact hlevel t
            _ = Kₑ * ∑ R ∈ Gf, μ (S R) * {t : ℝ | ENNReal.ofReal t < a R}.indicator
                  (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t := by
                rw [mul_assoc, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun R _ => ?_
                by_cases ht : t ∈ {t : ℝ | ENNReal.ofReal t < a R}
                · rw [indicator_of_mem ht, indicator_of_mem ht]
                · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_mul, mul_zero]
      _ = Kₑ * ∑ R ∈ Gf, μ (S R) * a R ^ p := by
          have hmR : ∀ R ∈ Gf, Measurable fun t : ℝ => μ (S R) *
              {t : ℝ | ENNReal.ofReal t < a R}.indicator
                (fun t => ENNReal.ofReal (p * t ^ (p - 1))) t := fun R _ =>
            measurable_const.mul (hw.indicator (hlev_m R))
          rw [lintegral_const_mul Kₑ (f := fun t => ∑ R ∈ Gf, μ (S R) *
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

/-- **Sparse overlap to the strong bound** (the passage from sparse overlap to strong L^p). For a finite
subfamily, the bound comes from the selection in a prescribed order, the level-set integration and the
discrete duality with `q = p'` against the coefficient estimate from sparse overlap
(`lintegral_setAverageMaximal_finite_rpow_le_of_halo`). `FiniteExhaustion` and monotone
convergence pass to `E`. The constant is `max(1, K) · max(C_β, 1)`, where `C_β` is the
constant of the coefficient estimate from sparse overlap; `K^{1/p} ≤ max(1, K)`. -/
theorem haloOverlapStrong : HaloOverlapStrong := by
  intro β K hβ
  obtain ⟨Cβ, hCβ⟩ := fixedCoefficients β hβ
  refine ⟨max 1 K * max Cβ 1, ?_⟩
  intro m d μ S E B hB hlf hE hex hhalo hmomE p hp1 hp2 f hf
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
        ENNReal.ofReal K * (Φ ^ p * eLpNorm f (ENNReal.ofReal p) μ ^ p) :=
    fun F hFE hF => lintegral_setAverageMaximal_finite_rpow_le_of_halo hE hhalo hFE hF hp1 hΦ
      hcoef hf
  -- The passage to `E` (the reduction to finite families): exhaustion by finite subfamilies and
  -- monotone convergence.
  obtain ⟨F, hFmono, hF, hae⟩ := hex f
  have hFm : ∀ N, Measurable (setAverageMaximal μ S (F N) f) := fun N =>
    measurable_setAverageMaximal (hF N).2.countable (fun R hR => (hE R ((hF N).1 hR)).1) f
  have hlint : ∫⁻ x, setAverageMaximal μ S E f x ^ p ∂μ ≤
      ENNReal.ofReal K * (Φ ^ p * eLpNorm f (ENNReal.ofReal p) μ ^ p) := by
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
  have hKle : ENNReal.ofReal K ^ (1 / p) ≤ ENNReal.ofReal (max 1 K) := by
    calc ENNReal.ofReal K ^ (1 / p) ≤ ENNReal.ofReal (max 1 K) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_right _ _)) h1p
      _ ≤ ENNReal.ofReal (max 1 K) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _))
            (by rw [div_le_one hp0]; linarith)
      _ = ENNReal.ofReal (max 1 K) := ENNReal.rpow_one _
  calc (∫⁻ x, setAverageMaximal μ S E f x ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal K * (Φ ^ p * N ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint h1p
    _ = ENNReal.ofReal K ^ (1 / p) * (Φ * N) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1p, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (max 1 K) * (Φ * N) := by gcongr
    _ = ENNReal.ofReal (max 1 K * max Cβ 1 * B * (p / (p - 1)) ^ β) * N := by
        rw [hΦ_def, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

end Zygmund.DyadicFamilies.FixedFamily
