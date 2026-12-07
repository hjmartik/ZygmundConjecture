module

public import Zygmund.Continuous.Comparison
public import Zygmund.Continuous.GridTransport
public import Zygmund.Continuous.SliceTransport
public import Zygmund.Continuous.BoundsFromDyadicCounts
public import Zygmund.DependentSides.Soria.Rectangles.GraphEstimates

/-!
# Operator norms, all-`p` strong estimates and rectangular weight constants

This module establishes the `L^p(μ) → L^p(μ)` operator-norm and weight-constant foundation used
across the continuous-to-dyadic transfer, slicing and free-scale lower estimates:

* `maximalOpNorm μ S G p` is `‖M_{G,μ}‖_{L^p(μ) → L^p(μ)}` in `[0, ∞]`, connecting
  `FixedFamily.StrongBound` and `Continuous.NormLowerBound`, together with monotonicity in the
  family, a.e. invariance across boundary conventions, and the single-member lower test
  `1 ≤ ‖M_{G,μ}‖_{p → p}` used for `p > 2` in the lower bound from the free sides.
* the strong estimate with power growth in p′ for all `p ≥ 2` (`‖M_{G,μ}‖_{p → p} ≤ ‖M_{G,μ}‖_{2 → 2}^{2/p}`), upgrading
  strong estimates on `1 < p ≤ 2` and endpoint estimates (the passage from the endpoint to strong L^p) to
  `StrongEstimateAllP` on the full range `1 < p < ∞`.
* `apComparisonConst s w = 8^{ds} [w]_{A_s}`, the exact comparison constant of
  the transfer of dyadic maximal estimates for a rectangular `A_s` weight `w`, satisfying `1 ≤ K`.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal BigOperators

namespace Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted
  Zygmund.DyadicFamilies.Continuous

/-! ## Definitions -/

/-- The `L^p(μ) → L^p(μ)` operator norm `‖M_{G,μ}‖_{L^p(μ) → L^p(μ)}` in `[0, ∞]`, defined as
the infimum of constants `B ∈ [0, ∞]` satisfying `‖M_{G,μ} f‖_{L^p(μ)} ≤ B ‖f‖_{L^p(μ)}` for
every `f ∈ L^p(μ)`. -/
@[expose] public noncomputable def maximalOpNorm {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (G : Set (Rectangle d)) (p : ℝ) : ℝ≥0∞ :=
  sInf {B : ℝ≥0∞ | ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) μ →
    eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ ≤
      B * eLpNorm f (ENNReal.ofReal p) μ}

/-- Strong `L^p(μ)` maximal estimate with power `β` and constant `C` for all `1 < p < ∞`:
`‖M_{G,μ} f‖_{L^p(μ)} ≤ C (p')^β ‖f‖_{L^p(μ)}` for every `1 < p < ∞` and `μ`-measurable `f`,
where `p' = p / (p - 1)`. -/
@[expose] public def StrongEstimateAllP {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (G : Set (Rectangle d)) (β C : ℝ) : Prop :=
  ∀ p : ℝ, 1 < p →
    Zygmund.DyadicFamilies.FixedFamily.StrongBound μ S G p (C * (p / (p - 1)) ^ β)

/-- The explicit comparison constant `K = 8^{ds} [ϱ]_{A_s}` of the transfer of dyadic maximal estimates for
a rectangular `A_s` weight `ϱ`, where `d = d₁ + ⋯ + d_m`. -/
@[expose] public noncomputable def apComparisonConst {m : ℕ} {d : Fin m → ℕ}
    (s : ℝ) (w : Point d → ℝ) : ℝ :=
  (8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * (rectangularCharacteristic s w).toReal

/-! ## Characterization of the weighted operator norm -/

/-- Attainment of the operator norm on `L^p(μ)`: for `p > 0` and `f ∈ L^p(μ)`,
`‖M_{G,μ} f‖_{L^p(μ)} ≤ ‖M_{G,μ}‖_{L^p(μ) → L^p(μ)} ‖f‖_{L^p(μ)}`. -/
public theorem eLpNorm_le_maximalOpNorm_mul {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {p : ℝ} (hp : 0 < p) {f : Point d → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ ≤
      maximalOpNorm μ S G p * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) μ) 0 with hf0 | hf0
  · have hfz : f =ᵐ[μ] 0 := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp.le, ENNReal.rpow_eq_zero_iff] at hf0
      have hint0 : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = 0 := by
        rcases hf0 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · exact absurd h2 (not_lt.2 (by positivity))
      have hae0 : ∀ᵐ x ∂μ, ‖f x‖ₑ ^ p = 0 :=
        (lintegral_eq_zero_iff' (hf.aestronglyMeasurable.eNorm.pow_const p)).1 hint0
      filter_upwards [hae0] with x hx
      rw [ENNReal.rpow_eq_zero_iff] at hx
      rcases hx with ⟨h1, _⟩ | ⟨_, h2⟩
      · simpa [Pi.zero_apply] using h1
      · exact absurd h2 (not_lt.2 hp.le)
    have hM0 : setAverageMaximal μ S G f = 0 := by
      rw [Zygmund.DyadicFamilies.FixedFamily.setAverageMaximal_congr_ae hfz]
      funext x
      simp [setAverageMaximal]
    rw [hM0, eLpNorm_zero]
    exact zero_le
  · set a : ℝ≥0∞ := eLpNorm f (ENNReal.ofReal p) μ
    have hatop : a ≠ ⊤ := (memLp_iff.1 hf).ne
    have hinv : eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ * a⁻¹ ≤
        maximalOpNorm μ S G p := by
      refine le_sInf fun B hB => ?_
      calc eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ * a⁻¹
          ≤ (B * a) * a⁻¹ := by gcongr; exact hB f hf
        _ = B * (a * a⁻¹) := mul_assoc _ _ _
        _ = B := by rw [ENNReal.mul_inv_cancel hf0 hatop, mul_one]
    calc eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ
        = eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ * a⁻¹ * a := by
          rw [mul_assoc, ENNReal.inv_mul_cancel hf0 hatop, mul_one]
      _ ≤ maximalOpNorm μ S G p * a := by gcongr

/-- A `FixedFamily.StrongBound` with constant `B` bounds `maximalOpNorm` by `B`. -/
public theorem maximalOpNorm_le_of_strongBound {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {p B : ℝ} (h : Zygmund.DyadicFamilies.FixedFamily.StrongBound μ S G p B) :
    maximalOpNorm μ S G p ≤ ENNReal.ofReal B := by
  exact sInf_le fun f hf => h f hf.aestronglyMeasurable.aemeasurable

/-- Conversely, for `p > 0` and `B > 0`, `‖M_{G,μ}‖_{L^p(μ) → L^p(μ)} ≤ B` yields
`FixedFamily.StrongBound` for all `μ`-measurable inputs. -/
public theorem strongBound_of_maximalOpNorm_le {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {p B : ℝ} (hp : 0 < p) (hB : 0 < B)
    (h : maximalOpNorm μ S G p ≤ ENNReal.ofReal B) :
    Zygmund.DyadicFamilies.FixedFamily.StrongBound μ S G p B := by
  intro f _
  by_cases htop : eLpNorm f (ENNReal.ofReal p) μ = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hB).ne']
    exact le_top
  · have hmem : MemLp f (ENNReal.ofReal p) μ := lt_top_iff_ne_top.2 htop
    exact (eLpNorm_le_maximalOpNorm_mul hp hmem).trans (mul_le_mul' h le_rfl)

/-- For `c > 0`, `c ≤ ‖M_{G,μ}‖_{L^p(μ) → L^p(μ)}` is equivalent to `NormLowerBound μ S G p c`. -/
public theorem ofReal_le_maximalOpNorm_iff_normLowerBound {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {p c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c ≤ maximalOpNorm μ S G p ↔ NormLowerBound μ S G p c := by
  constructor
  · intro h B hB
    have hle : ENNReal.ofReal c ≤ ENNReal.ofReal B := h.trans (sInf_le hB)
    rcases ENNReal.ofReal_le_ofReal_iff'.1 hle with h1 | h2
    · exact h1
    · exact absurd h2 (not_le.2 hc)
  · intro h
    refine le_sInf fun B hB => ?_
    rcases eq_or_ne B ⊤ with rfl | hBtop
    · exact le_top
    · have hle : c ≤ B.toReal := h B.toReal fun f hf => by
        rw [ENNReal.ofReal_toReal hBtop]
        exact hB f hf
      rw [← ENNReal.ofReal_toReal hBtop]
      exact ENNReal.ofReal_le_ofReal hle

/-- Monotonicity of `maximalOpNorm` in the family when the smaller family's maximal function is
a.e. strongly measurable on `L^p(μ)`. -/
public theorem maximalOpNorm_mono {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {G H : Set (Rectangle d)}
    {p : ℝ} (hp : 0 < p) (hGH : G ⊆ H)
    (hmeas : ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) μ →
      AEStronglyMeasurable (setAverageMaximal μ S G f) μ) :
    maximalOpNorm μ S G p ≤ maximalOpNorm μ S H p := by
  refine le_sInf fun B hB => sInf_le fun f hf => ?_
  exact (eLpNorm_le_eLpNorm_of_le (hmeas f hf) (setAverageMaximal_mono hGH f) hp).trans (hB f hf)

/-- Families with `μ`-a.e. equal maximal functions have the same `L^p(μ)` operator norm. -/
public theorem maximalOpNorm_congr_ae {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S₁ S₂ : Rectangle d → Set (Point d)}
    {G₁ G₂ : Set (Rectangle d)} {p : ℝ}
    (h : ∀ f : Point d → ℝ,
      setAverageMaximal μ S₁ G₁ f =ᵐ[μ] setAverageMaximal μ S₂ G₂ f) :
    maximalOpNorm μ S₁ G₁ p = maximalOpNorm μ S₂ G₂ p := by
  unfold maximalOpNorm
  congr 1
  ext B
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun f => forall_congr' fun _ => by rw [eLpNorm_congr_ae (h f)]

/-- For `μ ≪ dx` and a countable family `G`, the `[lower, upper)` and `(lower, upper]` maximal
operators have the same `L^p(μ)` operator norm. -/
public theorem maximalOpNorm_rectangleIco_eq_rectangle {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} (hμ : μ ≪ volume) {G : Set (Rectangle d)} (hG : G.Countable)
    (p : ℝ) :
    maximalOpNorm μ rectangleIco G p = maximalOpNorm μ rectangle G p := by
  exact maximalOpNorm_congr_ae (setAverageMaximal_rectangleIco_ae_eq hμ hG)

/-- Single-member (one-cube) lower test: if `G` contains a measurable set `S R` of positive
finite `μ`-measure, then testing on `1_{S R}` gives `1 ≤ ‖M_{G,μ}‖_{L^p(μ) → L^p(μ)}` for every
`p > 0`. -/
public theorem one_le_maximalOpNorm_of_mem {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {p : ℝ} (hp : 0 < p) {R : Rectangle d} (hR : R ∈ G)
    (hm : MeasurableSet (S R)) (h0 : μ (S R) ≠ 0) (htop : μ (S R) ≠ ⊤) :
    1 ≤ maximalOpNorm μ S G p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have h1p : 0 < 1 / p := one_div_pos.2 hp
  refine le_sInf fun B hB => ?_
  let f : Point d → ℝ := (S R).indicator fun _ => 1
  have hfmem : MemLp f (ENNReal.ofReal p) μ :=
    memLp_indicator_const _ hm.nullMeasurableSet 1 (Or.inr htop)
  have hfnorm : eLpNorm f (ENNReal.ofReal p) μ = μ (S R) ^ (1 / p) := by
    rw [eLpNorm_indicator_const hm.nullMeasurableSet hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, Real.eNorm_eq_ofReal_abs, abs_one, ENNReal.ofReal_one, one_mul]
  have hpt : ∀ x, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ setAverageMaximal μ S G f x := by
    intro x
    by_cases hx : x ∈ S R
    · rw [Set.indicator_of_mem hx]
      have havg : (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R) = 1 := by
        rw [setLIntegral_congr_fun hm (fun y hy =>
            show ENNReal.ofReal |f y| = 1 by
              simp only [f, Set.indicator_of_mem hy, abs_one, ENNReal.ofReal_one]),
          setLIntegral_const, one_mul, ENNReal.div_self h0 htop]
      rw [← havg]
      exact le_setAverageMaximal hR hx
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  have hind_norm : eLpNorm ((S R).indicator (fun _ => (1 : ℝ≥0∞))) (ENNReal.ofReal p) μ =
      μ (S R) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (measurable_const.indicator hm).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    simp only [eNorm_eq_self]
    have hpow : (fun x => ((S R).indicator (fun _ => (1 : ℝ≥0∞)) x) ^ p) =
        (S R).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext x
      by_cases hx : x ∈ S R <;> simp [hx, ENNReal.zero_rpow_of_pos hp]
    rw [hpow, lintegral_indicator_const hm, one_mul]
  have hle : μ (S R) ^ (1 / p) ≤ B * μ (S R) ^ (1 / p) := by
    calc μ (S R) ^ (1 / p)
        = eLpNorm ((S R).indicator (fun _ => (1 : ℝ≥0∞))) (ENNReal.ofReal p) μ := hind_norm.symm
      _ ≤ eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ :=
          eLpNorm_le_eLpNorm_of_le (measurable_const.indicator hm).aestronglyMeasurable hpt hp
      _ ≤ B * eLpNorm f (ENNReal.ofReal p) μ := hB f hfmem
      _ = B * μ (S R) ^ (1 / p) := by rw [hfnorm]
  have ha0 : μ (S R) ^ (1 / p) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) htop).ne'
  have hatop : μ (S R) ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg h1p.le htop
  have hle' : 1 * μ (S R) ^ (1 / p) ≤ B * μ (S R) ^ (1 / p) := by simpa using hle
  exact (ENNReal.mul_le_mul_iff_left ha0 hatop).1 hle'

/-! ## Powers `p ≥ 2` (the strong estimate with power growth in p′) and all-`p` strong estimates -/

/-- The strong estimate with power growth in p′ for `p ≥ 2` in `FixedFamily.StrongBound` form, including the endpoint `p = 2`:
an `L^2(μ)` bound `A ≥ 0` gives the `L^p(μ)` bound `A^{2/p}`. -/
public theorem strongBound_rpow_of_two_le {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {p A : ℝ} (hp : 2 ≤ p) (hA : 0 ≤ A)
    (h2 : Zygmund.DyadicFamilies.FixedFamily.StrongBound μ S G 2 A) :
    Zygmund.DyadicFamilies.FixedFamily.StrongBound μ S G p (A ^ (2 / p)) := by
  rcases hp.eq_or_lt with rfl | hlt
  · have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h22, Real.rpow_one]
    exact h2
  · exact (Zygmund.DyadicFamilies.FixedFamily.fixedPower m d μ S G p A hlt hA).2 h2

/-- The strong estimate with power growth in p′ in exact operator-norm form: for every `p ≥ 2`,
`‖M_{G,μ}‖_{L^p(μ) → L^p(μ)} ≤ ‖M_{G,μ}‖_{L^2(μ) → L^2(μ)}^{2/p}`. -/
public theorem maximalOpNorm_le_rpow_two {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {p : ℝ} (hp : 2 ≤ p) :
    maximalOpNorm μ S G p ≤ maximalOpNorm μ S G 2 ^ (2 / p) := by
  rcases hp.eq_or_lt with rfl | _
  · have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h22, ENNReal.rpow_one]
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p / 2 := by linarith
  have h2p : 0 < 2 / p := by positivity
  set B : ℝ≥0∞ := maximalOpNorm μ S G 2 with hBdef
  rcases eq_or_ne B ⊤ with hBtop | hBtop
  · rw [hBtop, ENNReal.top_rpow_of_pos h2p]
    exact le_top
  refine sInf_le fun f hf => ?_
  have hfm : AEMeasurable f μ := hf.aestronglyMeasurable.aemeasurable
  rw [Zygmund.DyadicFamilies.FixedFamily.setAverageMaximal_congr_ae hfm.ae_eq_mk,
    eLpNorm_congr_ae hfm.ae_eq_mk]
  have hf' : Measurable (hfm.mk f) := hfm.measurable_mk
  have hf'mem : MemLp (hfm.mk f) (ENNReal.ofReal p) μ :=
    lt_top_iff_ne_top.2 (by rw [← eLpNorm_congr_ae hfm.ae_eq_mk]; exact (memLp_iff.1 hf).ne)
  generalize hfm.mk f = f' at hf' hf'mem ⊢
  set Nf : ℝ≥0∞ := eLpNorm f' (ENNReal.ofReal p) μ with hNf
  have hNf_ne_top : Nf ≠ ⊤ := (memLp_iff.1 hf'mem).ne
  have hgnorm : eLpNorm (fun y => |f' y| ^ (p / 2)) (ENNReal.ofReal 2) μ = Nf ^ (p / 2) := by
    have h := eLpNorm_norm_rpow (μ := μ) f' hf'.aestronglyMeasurable hp2 (p := ENNReal.ofReal 2)
    simp only [Real.norm_eq_abs] at h
    rw [h, ← ENNReal.ofReal_mul (by norm_num), show 2 * (p / 2) = p by ring]
  have hNfp2_ne_top : Nf ^ (p / 2) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp2.le hNf_ne_top
  have hgmem : MemLp (fun y => |f' y| ^ (p / 2)) (ENNReal.ofReal 2) μ :=
    lt_top_iff_ne_top.2 (by rw [hgnorm]; exact hNfp2_ne_top)
  have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable
      (setAverageMaximal μ S G ({y | 1 / ((k : ℝ) + 1) < |f' y|}.indicator f')) μ := by
    intro k
    have hsm : MeasurableSet {y | 1 / ((k : ℝ) + 1) < |f' y|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hf')
    have hk := hf'.indicator hsm
    have hL2 : eLpNorm ({y | 1 / ((k : ℝ) + 1) < |f' y|}.indicator f') (ENNReal.ofReal 2) μ ≤
        ENNReal.ofReal (((k : ℝ) + 1) ^ (p / 2 - 1)) * Nf ^ (p / 2) := by
      rw [← hgnorm]
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hk.aestronglyMeasurable
        (ae_of_all _ fun y => Zygmund.DyadicFamilies.FixedFamily.norm_indicator_le_mul_rpow hp k y) _
    have hkmem : MemLp ({y | 1 / ((k : ℝ) + 1) < |f' y|}.indicator f') (ENNReal.ofReal 2) μ :=
      lt_top_iff_ne_top.2 (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNfp2_ne_top) hL2)
    exact aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top hBtop (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNfp2_ne_top))
      ((eLpNorm_le_maximalOpNorm_mul (by norm_num : (0 : ℝ) < 2) hkmem).trans
        (mul_le_mul' le_rfl hL2)))
  have hMf : AEStronglyMeasurable (setAverageMaximal μ S G f') μ := by
    have heq : setAverageMaximal μ S G f' = fun x => ⨆ k : ℕ,
        setAverageMaximal μ S G ({y | 1 / ((k : ℝ) + 1) < |f' y|}.indicator f') x := by
      funext x
      refine Zygmund.DyadicFamilies.FixedFamily.setAverageMaximal_eq_iSup_indicator hf'
        (fun k => measurableSet_lt measurable_const (continuous_abs.measurable.comp hf'))
        (fun k k' hkk' y hy => lt_of_le_of_lt (Nat.one_div_le_one_div hkk') hy) (fun y hy => ?_) x
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hy)
      exact ⟨k, hk⟩
    rw [heq]
    exact (AEMeasurable.iSup fun k => (hmeas_k k).aemeasurable).aestronglyMeasurable
  have hMg : eLpNorm (setAverageMaximal μ S G fun y => |f' y| ^ (p / 2)) (ENNReal.ofReal 2) μ ≤
      B * Nf ^ (p / 2) := by
    rw [← hgnorm]
    exact eLpNorm_le_maximalOpNorm_mul (by norm_num : (0 : ℝ) < 2) hgmem
  have hMg_meas : AEStronglyMeasurable (setAverageMaximal μ S G fun y => |f' y| ^ (p / 2)) μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top hBtop hNfp2_ne_top) hMg)
  have hpt : ∫⁻ x, setAverageMaximal μ S G f' x ^ p ∂μ ≤
      ∫⁻ x, setAverageMaximal μ S G (fun y => |f' y| ^ (p / 2)) x ^ (2 : ℝ) ∂μ := by
    refine lintegral_mono fun x => ?_
    calc setAverageMaximal μ S G f' x ^ p
        ≤ (setAverageMaximal μ S G (fun y => |f' y| ^ (p / 2)) x ^ (2 / p)) ^ p :=
          ENNReal.rpow_le_rpow
            (Zygmund.DyadicFamilies.FixedFamily.setAverageMaximal_le_rpow hf'.aemeasurable hp x)
            hp0.le
      _ = _ := by rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ hp0.ne']
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hMf,
    ENNReal.toReal_ofReal hp0.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top hMg_meas,
    ENNReal.toReal_ofReal (by norm_num)] at hMg
  simp only [eNorm_eq_self] at hMg ⊢
  calc (∫⁻ x, setAverageMaximal μ S G f' x ^ p ∂μ) ^ (1 / p)
      ≤ (∫⁻ x, setAverageMaximal μ S G (fun y => |f' y| ^ (p / 2)) x ^ (2 : ℝ) ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hpt (by positivity)
    _ = ((∫⁻ x, setAverageMaximal μ S G (fun y => |f' y| ^ (p / 2)) x ^ (2 : ℝ) ∂μ) ^
          (1 / 2 : ℝ)) ^ (2 / p) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp
    _ ≤ (B * Nf ^ (p / 2)) ^ (2 / p) := ENNReal.rpow_le_rpow hMg h2p.le
    _ = B ^ (2 / p) * Nf := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h2p.le, ← ENNReal.rpow_mul,
          show p / 2 * (2 / p) = 1 by field_simp, ENNReal.rpow_one]

/-- Extending a strong `(p')^β` estimate from `1 < p ≤ 2` to all `1 < p < ∞` via
the strong estimate with power growth in p′, with constant `max (C · 2^β) 1`. -/
public theorem strongEstimateAllP_of_strongEstimate {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (h : Zygmund.DyadicFamilies.FixedFamily.StrongEstimate μ S G β C) :
    StrongEstimateAllP μ S G β (max (C * 2 ^ β) 1) := by
  intro p hp1
  have hp0 : 0 < p := by linarith
  have hp'1 : 1 ≤ p / (p - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hp'β : 1 ≤ (p / (p - 1)) ^ β := Real.one_le_rpow hp'1 hβ
  have h2β : 1 ≤ (2 : ℝ) ^ β := Real.one_le_rpow one_le_two hβ
  have hM1 : 1 ≤ max (C * 2 ^ β) 1 := le_max_right _ _
  rcases le_or_gt p 2 with hp2 | hp2
  · intro f hf
    refine (h p hp1 hp2 f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have hCM : C ≤ max (C * 2 ^ β) 1 :=
      (le_mul_of_one_le_right hC h2β).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hCM (zero_le_one.trans hp'β)
  · have h2 := h 2 one_lt_two le_rfl
    have h22 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
    rw [h22] at h2
    have hC2 : 0 ≤ C * 2 ^ β := mul_nonneg hC (zero_le_one.trans h2β)
    have hpow := strongBound_rpow_of_two_le hp2.le hC2 h2
    intro f hf
    refine (hpow f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    calc (C * 2 ^ β) ^ (2 / p)
        ≤ (max (C * 2 ^ β) 1) ^ (2 / p) :=
          Real.rpow_le_rpow hC2 (le_max_left _ _) (by positivity)
      _ ≤ (max (C * 2 ^ β) 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM1 (by rw [div_le_one hp0]; linarith)
      _ = max (C * 2 ^ β) 1 := Real.rpow_one _
      _ ≤ max (C * 2 ^ β) 1 * (p / (p - 1)) ^ β :=
          le_mul_of_one_le_right (zero_le_one.trans hM1) hp'β

/-- Combining the passage from the endpoint to strong L^p with the strong estimate with power growth in p′: an endpoint estimate with power
`α ≥ 0` and constant `C` yields `StrongEstimateAllP` with power `α + 1` for all `1 < p < ∞`,
with a constant depending only on `α` and `C`. -/
public theorem exists_strongEstimateAllP_of_endpointBound (α C : ℝ) (hα : 0 ≤ α) :
    ∃ C' : ℝ, ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
      (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)),
      IsLocallyFiniteMeasure μ →
      (∀ R ∈ G, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
      Zygmund.DyadicFamilies.FixedFamily.FiniteExhaustion μ S G →
      EndpointBound μ S G α C →
        StrongEstimateAllP μ S G (α + 1) C' := by
  obtain ⟨C₁, hC₁⟩ := Zygmund.DyadicFamilies.FixedFamily.fixedEndpointStrong α C hα
  refine ⟨max (max C₁ 0 * 2 ^ (α + 1)) 1, fun μ S G hμ hG hexh hend => ?_⟩
  have hstrong₁ := hC₁ _ _ μ S G hμ hG hexh hend
  have hstrong : Zygmund.DyadicFamilies.FixedFamily.StrongEstimate μ S G (α + 1) (max C₁ 0) := by
    intro p hp1 hp2 f hf
    refine (hstrong₁ p hp1 hp2 f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
  exact strongEstimateAllP_of_strongEstimate (by linarith) (le_max_right _ _) hstrong

/-! ## Exact rectangular `A_s` comparison constant -/

/-- For a rectangular `A_s` weight `w`, the comparison constant `K = 8^{ds} [w]_{A_s}` satisfies
`1 ≤ K`, since `[w]_{A_s} ≥ 1` and `8^{ds} ≥ 1`. -/
public theorem one_le_apComparisonConst {m : ℕ} {d : Fin m → ℕ} {s : ℝ} {w : Point d → ℝ}
    (hw : RectangularAp s w) :
    1 ≤ apComparisonConst s w := by
  obtain ⟨hs, ⟨hw0, hwli⟩, htop⟩ := hw
  have hc1 : 1 ≤ rectangularCharacteristic s w :=
    one_le_rectangularCharacteristic hs hw0 hwli.aestronglyMeasurable.aemeasurable
  have htoReal : 1 ≤ (rectangularCharacteristic s w).toReal := by
    rw [← ENNReal.ofReal_toReal htop.ne] at hc1
    exact ENNReal.one_le_ofReal.1 hc1
  have h8 : 1 ≤ (8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  exact one_le_mul_of_one_le_of_one_le h8 htoReal

/-- The `ℝ≥0∞` coercion of `apComparisonConst s w` equals the exact factor
`8^{ds} [w]_{A_s}` of the transfer of dyadic maximal estimates. -/
public theorem ofReal_apComparisonConst_eq {m : ℕ} {d : Fin m → ℕ} {s : ℝ}
    {w : Point d → ℝ} (hw : RectangularAp s w) :
    ENNReal.ofReal (apComparisonConst s w) =
      ENNReal.ofReal ((8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s)) *
        rectangularCharacteristic s w := by
  unfold apComparisonConst
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ENNReal.ofReal_toReal hw.2.2.ne]

/-- Upper bound `apComparisonConst s w ≤ 8^{ds} A` whenever `[w]_{A_s} ≤ A`. -/
public theorem apComparisonConst_le {m : ℕ} {d : Fin m → ℕ} {s A : ℝ}
    {w : Point d → ℝ} (hw : RectangularAp s w)
    (hA : rectangularCharacteristic s w ≤ ENNReal.ofReal A) :
    apComparisonConst s w ≤ (8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A := by
  unfold apComparisonConst
  have hc1 : 1 ≤ rectangularCharacteristic s w :=
    one_le_rectangularCharacteristic hw.1 hw.2.1.1
      hw.2.1.2.aestronglyMeasurable.aemeasurable
  have hA1 : 1 ≤ A := ENNReal.one_le_ofReal.1 (hc1.trans hA)
  have hle : (rectangularCharacteristic s w).toReal ≤ A := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num) _)

end Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm
