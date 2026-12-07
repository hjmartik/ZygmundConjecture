module

public import Zygmund.Counting.FiniteFamilies.Definitions
public import Zygmund.Weights.Definitions
public import Zygmund.Weights.SparseMoments
public import Zygmund.Weights.SetDensity
public import Zygmund.Weights.ExponentialIntegral
public import Zygmund.Counting.FiniteFamilies.Maximal
public import Zygmund.DyadicFamilies.Estimates.WeightedLabels
public import Zygmund.DyadicFamilies.Estimates.Tail
public import Zygmund.DyadicFamilies.Estimates.WeightedImplications
public import Zygmund.DyadicFamilies.SignedEstimates.RectangleEstimates
public import Zygmund.DependentSides.Soria.Estimates
public import Zygmund.FixedFamily.Implications.LowerWitnesses
public import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaStatements
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Weighted counting estimates for every exponent and every sparse subfamily

This module follows the proof of the counting principle for geometric maximal operators for the
statements of `Zygmund.DyadicFamilies.Estimates.WeightedLabels`. In the strong and
sparse parts for `β > 0`, the local overlap estimate
(`Zygmund.Counting.FiniteFamilies.LocalOverlap`) and the passage from sparse overlap to strong L^p
(`FixedOverlapStrongAllExponents`) enter as hypotheses. The endpoint part, the case `β = 0`
and the table sections below use neither.

* **Endpoint.** Selection with small mutual overlap (the selection with prescribed signs), the width case
  of the local overlap bound, the total mass bound for the labels with the passage from local overlap to L^q, Young's inequality for logarithmic growth and absorption; for `α = 0` the bound `h_𝒢 ≤ B₁`. This is
  `LabelCounting.labelCountEndpoint`.
* **Strong estimate, `β > 0`.** For a finite `1/2`-sparse `𝒢 ⊆ ℰ`, the distinct-label case of
  the local overlap bound, the total mass bound for the labels and the passage from local overlap to L^q give
  `∫_{sh 𝒢} exp(c h_𝒢^{1/β}) dμ ≤ C μ(sh 𝒢)`, and the moments and exponential integrability turns this into
  `‖h_𝒢‖_{L^q(μ)} ≲ q^β μ(sh 𝒢)^{1/q}`. For each finite union `U` of members of `ℰ`,
  Chebyshev's inequality and the full-grid bound `‖M_{𝒟,μ}‖_{L²(μ)} ≤ L`
  (the product of one-parameter dyadic maximal bounds with the change of measure) give the halo condition
  the fixed-family halo bound, `μ({M_{ℰ,μ} 1_U ≥ 1/2}) ≤ 4 L² μ(U)`. Passing from sparse overlap to the strong bound then gives the strong estimate for every `1 < p < ∞`.
* **Exponential estimate.** The passage from strong L^p to sparse overlap applied to the strong estimate gives
  the exponential bound for every finite `η`-sparse `𝒢 ⊆ ℰ`; an arbitrary `𝒢 ⊆ ℰ` is countable,
  and monotone convergence over finite subfamilies gives the estimate, as in the first
  sentence of the proof of the passage from strong L^p to sparse overlap.
* **Strong estimate, `β = 0`.** Rank labels show `h_ℱ ≤ B` for finite `ℱ ⊆ ℰ`; Jensen's
  inequality and exhaustion give `‖M_{ℰ,μ}‖_{L^p(μ)} ≤ B` for every `p > 1`
  (`LabelCounting.maximalBound_of_distinctCount_le_const`).

For a rectangular `A_∞` density `w`, the last section proves the upper bounds
of the table of dyadic classes for `dμ = w dx`. The endpoints come
directly from the width part of the counting principle for geometric maximal operators and the width count of each class, the
strong estimates pass from Lebesgue measure by the change of measure, and the sparse
exponential estimates follow by duality (the passage from strong L^p to sparse overlap). Lebesgue measure is the
case `w = 1`.

The final section proves sharpness for each class in the standard dyadic grid. Our three estimates
for a family `ℰ` are the fixed-family estimates for the sets `rectangle R`, so
the implications of the fixed-family estimates apply to a single witness family. Fixing the cube factors in the
coordinates `i ≥ k` leaves the full `k`-parameter maximal operator, of `Lᵖ` norm at least
`c (p')^k` (the lower bound from the free sides); this excludes strong powers below `k`, endpoint powers
`α` with `α + 1 < k` (the passage from the endpoint to strong L^p) and, with the `L²` bound of all dyadic
rectangles, exponential powers `1/γ` with `γ < k` (the passage from strong L^p to sparse overlap,
the passage from sparse overlap to strong L^p). For incomparable families the sparse examples
(`m ≥ 3`) or of Rey (`m = 2`) give the exponential and strong lower bounds, and the
volume-one family (the volume-one rectangle example) the endpoint lower bound.

-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted

noncomputable section

/-! ## From finite to countable subfamilies

For a countable family `𝒢 = {e 0, e 1, …}` the finite subfamilies `𝒢_N = {e k : k < N}`
increase to `𝒢`. Their overlaps `h_{𝒢_N}` increase to `h_𝒢`, and their shadows increase to
`sh 𝒢`. For a monotone continuous `g : [0, ∞] → [0, ∞]`, the functions
`1_{sh 𝒢_N} g(h_{𝒢_N})` increase, and their supremum dominates `1_{sh 𝒢} g(h_𝒢)`.
Monotone convergence passes an estimate `∫_{sh ℱ} g(h_ℱ) dμ ≤ K μ(sh ℱ)` from the finite
`ℱ ⊆ 𝒢` to `𝒢`. -/

section Exhaustion

variable {m : ℕ} {d : Fin m → ℕ}

/-- The overlap increases with the family. -/
theorem overlap_le_overlap_of_subset {G G' : Set (Rectangle d)} (h : G' ⊆ G) (x : Point d) :
    overlap G' x ≤ overlap G x := by
  unfold overlap
  exact tsum_mono_subtype (fun R => (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) x) h

/-- **Monotone convergence over finite subfamilies.** Let `g` be monotone and continuous on
`[0, ∞]` and let `𝒢` be countable. If `∫_{sh ℱ} g(h_ℱ) dμ ≤ K μ(sh ℱ)` for every finite
`ℱ ⊆ 𝒢`, then `∫_{sh 𝒢} g(h_𝒢) dμ ≤ K μ(sh 𝒢)`. -/
theorem setLIntegral_comp_overlap_le_of_finite {μ : Measure (Point d)}
    {G : Set (Rectangle d)} (hG : G.Countable) (g : ℝ≥0∞ → ℝ≥0∞) (hgm : Monotone g)
    (hgc : Continuous g) {K : ℝ≥0∞}
    (h : ∀ F : Finset (Rectangle d), (F : Set (Rectangle d)) ⊆ G →
      ∫⁻ x in shadow (F : Set (Rectangle d)), g (overlap (F : Set (Rectangle d)) x) ∂μ ≤
        K * μ (shadow (F : Set (Rectangle d)))) :
    ∫⁻ x in shadow G, g (overlap G x) ∂μ ≤ K * μ (shadow G) := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | hne
  · have h0 : shadow (∅ : Set (Rectangle d)) = ∅ := by
      ext x
      simp [mem_shadow_iff]
    simp [h0]
  obtain ⟨e, rfl⟩ := hG.exists_eq_range hne
  -- The finite subfamilies `𝒢_N = {e k : k < N}`.
  set F : ℕ → Finset (Rectangle d) := fun N => (Finset.range N).image e with hFdef
  have hFG : ∀ N, (F N : Set (Rectangle d)) ⊆ Set.range e := by
    intro N R hR
    simp only [hFdef, Finset.coe_image] at hR
    obtain ⟨k, -, rfl⟩ := hR
    exact ⟨k, rfl⟩
  have hFmono : Monotone fun N => (F N : Set (Rectangle d)) := fun N N' hNN' =>
    Finset.coe_subset.2 (Finset.image_subset_image (Finset.range_mono hNN'))
  -- `h_𝒢 = sup_N h_{𝒢_N}`.
  have hsup : ∀ x, overlap (Set.range e) x ≤ ⨆ N, overlap (F N : Set (Rectangle d)) x := by
    intro x
    rw [overlap, tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    choose k hk using fun R : Set.range e => Set.mem_range.1 R.2
    refine le_iSup_of_le (s.sup k + 1) ?_
    rw [overlap, Finset.tsum_subtype' (F (s.sup k + 1))
      fun R => (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) x]
    refine le_trans (le_of_eq (Finset.sum_map s (Function.Embedding.subtype _)
      (fun R => (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) x)).symm) ?_
    refine Finset.sum_le_sum_of_subset fun R hR => ?_
    obtain ⟨R', hR', rfl⟩ := Finset.mem_map.1 hR
    simp only [hFdef, Finset.mem_image, Finset.mem_range]
    exact ⟨k R', Nat.lt_succ_of_le (Finset.le_sup hR'), hk R'⟩
  -- The increasing integrands `1_{sh 𝒢_N} g(h_{𝒢_N})`.
  set φ : ℕ → Point d → ℝ≥0∞ := fun N =>
    (shadow (F N : Set (Rectangle d))).indicator
      (fun x => g (overlap (F N : Set (Rectangle d)) x)) with hφ
  have hφmeas : ∀ N, Measurable (φ N) := fun N =>
    (hgc.measurable.comp (measurable_overlap (F N).countable_toSet)).indicator
      (measurableSet_shadow (F N).countable_toSet)
  have hφmono : Monotone φ := by
    intro N N' hNN' x
    simp only [hφ]
    by_cases hx : x ∈ shadow (F N : Set (Rectangle d))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (shadow_mono (hFmono hNN') hx)]
      exact hgm (overlap_le_overlap_of_subset (hFmono hNN') x)
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  -- Pointwise, `1_{sh 𝒢} g(h_𝒢) ≤ sup_N 1_{sh 𝒢_N} g(h_{𝒢_N})`.
  have hpt : ∀ x, (shadow (Set.range e)).indicator (fun x => g (overlap (Set.range e) x)) x ≤
      ⨆ N, φ N x := by
    intro x
    by_cases hx : x ∈ shadow (Set.range e)
    · rw [Set.indicator_of_mem hx]
      obtain ⟨R, ⟨k, rfl⟩, hxR⟩ := mem_shadow_iff.1 hx
      have hxN : ∀ N, k < N → x ∈ shadow (F N : Set (Rectangle d)) := fun N hN =>
        mem_shadow_iff.2 ⟨e k, by
          simp only [hFdef, Finset.coe_image, Finset.coe_range]
          exact ⟨k, Set.mem_Iio.2 hN, rfl⟩, hxR⟩
      have hamono : Monotone fun N => overlap (F N : Set (Rectangle d)) x := fun N N' hNN' =>
        overlap_le_overlap_of_subset (hFmono hNN') x
      have heq : overlap (Set.range e) x = ⨆ N, overlap (F N : Set (Rectangle d)) x :=
        le_antisymm (hsup x) (iSup_le fun N => overlap_le_overlap_of_subset (hFG N) x)
      have htend : Tendsto (fun N => g (overlap (F N : Set (Rectangle d)) x)) atTop
          (𝓝 (g (overlap (Set.range e) x))) := by
        rw [heq]
        exact (hgc.tendsto _).comp (tendsto_atTop_iSup hamono)
      refine le_of_tendsto htend (eventually_atTop.2 ⟨k + 1, fun N hN => ?_⟩)
      refine le_iSup_of_le N (le_of_eq ?_)
      simp only [hφ]
      rw [Set.indicator_of_mem (hxN N (by omega))]
    · rw [Set.indicator_of_notMem hx]
      exact zero_le
  rw [← lintegral_indicator (measurableSet_shadow hG)]
  calc ∫⁻ x, (shadow (Set.range e)).indicator (fun x => g (overlap (Set.range e) x)) x ∂μ
      ≤ ∫⁻ x, ⨆ N, φ N x ∂μ := lintegral_mono hpt
    _ = ⨆ N, ∫⁻ x, φ N x ∂μ := lintegral_iSup hφmeas hφmono
    _ ≤ K * μ (shadow (Set.range e)) := by
        refine iSup_le fun N => ?_
        simp only [hφ]
        rw [lintegral_indicator (measurableSet_shadow (F N).countable_toSet)]
        exact (h (F N) (hFG N)).trans
          (mul_le_mul_of_nonneg_left (measure_mono (shadow_mono (hFG N))) zero_le)

end Exhaustion

/-- `t ↦ exp(c (η t)^{1/β})` is monotone and continuous on `[0, ∞]`. -/
theorem monotone_exp_rpow (c eta β : ℝ) (hβ : 0 < β) :
    Monotone fun t : ℝ≥0∞ => exp (ENNReal.ofReal c * (ENNReal.ofReal eta * t) ^ (1 / β)) :=
  fun _ _ hab => exp_monotone_ennreal
    (mul_le_mul_of_nonneg_left
      (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hab zero_le) (one_div_pos.2 hβ).le)
      zero_le)

theorem continuous_exp_rpow (c eta β : ℝ) :
    Continuous fun t : ℝ≥0∞ => exp (ENNReal.ofReal c * (ENNReal.ofReal eta * t) ^ (1 / β)) := by
  unfold Zygmund.RectangleGeometry.exp
  refine ENNReal.continuous_exp.comp (continuous_coe_ennreal_ereal.comp ?_)
  exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
    ((ENNReal.continuous_rpow_const).comp (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top))

/-! ## The hypotheses of the passage from sparse overlap to strong L^p for `dμ = w dx`

A weighted measure is finite on rectangles, hence locally finite. An `L²(μ)` bound `L` for
`M_{ℰ,μ}` gives the halo condition the fixed-family halo bound with `K = 4 L²` by Chebyshev's inequality:
`μ({M_{ℰ,μ} 1_U ≥ 1/2}) ≤ 2² ‖M_{ℰ,μ} 1_U‖²_{L²(μ)} ≤ 4 L² ‖1_U‖²_{L²(μ)} = 4 L² μ(U)`. -/

section FixedHalo

variable {m : ℕ} {d : Fin m → ℕ}

/-- `dμ = w dx` is locally finite: every point lies in the interior of a rectangle, which
has finite `μ`-measure. -/
theorem isLocallyFiniteMeasure_weightedMeasure {w : Point d → ℝ} (hw : IsWeight w) :
    IsLocallyFiniteMeasure (weightedMeasure w) :=
  ⟨fun x => ⟨rectangle (centredCube x), rectangle_centredCube_mem_nhds x,
    (weightedMeasure_rectangle_ne_top hw.2 _).lt_top⟩⟩

/-- **The halo condition from an `L²(μ)` bound** (the fixed-family halo bound, Chebyshev's inequality).
If `‖M_{ℰ,μ} f‖_{L²(μ)} ≤ L ‖f‖_{L²(μ)}` with `L ≥ 0`, then every measurable `U` satisfies
`μ({M_{ℰ,μ} 1_U ≥ 1/2}) ≤ 4 L² μ(U)`. -/
theorem measure_halo_le_of_maximalBound_two {μ : Measure (Point d)} {E : Set (Rectangle d)}
    {L : ℝ} (hL0 : 0 ≤ L) (h2 : MaximalBound μ E 2 L) {U : Set (Point d)}
    (hU : MeasurableSet U) :
    μ {x | (1 / 2 : ℝ≥0∞) ≤ measureMaximal μ E (U.indicator fun _ => (1 : ℝ)) x} ≤
      ENNReal.ofReal (4 * L ^ 2) * μ U := by
  set g : Point d → ℝ := U.indicator fun _ => (1 : ℝ) with hg
  have hgm : AEMeasurable g μ := (measurable_const.indicator hU).aemeasurable
  have h2ne : ENNReal.ofReal 2 ≠ 0 := by norm_num
  have h2t : (ENNReal.ofReal 2).toReal = 2 := ENNReal.toReal_ofReal (by norm_num)
  -- Chebyshev's inequality at the level `1/2`.
  have hcheb := meas_ge_le_mul_pow_eLpNorm_eNorm (μ := μ) h2ne ENNReal.ofReal_ne_top
    (f := measureMaximal μ E g) (ε := 1 / 2) (by norm_num) (by norm_num)
  simp only [eNorm_eq_self, h2t] at hcheb
  -- `‖1_U‖_{L²(μ)} = μ(U)^{1/2}`.
  have hgU : eLpNorm g (ENNReal.ofReal 2) μ = μ U ^ (1 / 2 : ℝ) := by
    rw [hg, eLpNorm_indicator_const hU.nullMeasurableSet h2ne ENNReal.ofReal_ne_top, h2t]
    simp
  have hM := h2 g hgm
  rw [hgU] at hM
  have e1 : ((1 : ℝ≥0∞) / 2)⁻¹ ^ (2 : ℝ) = 4 := by
    rw [one_div, inv_inv, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    norm_num
  have e2 : (ENNReal.ofReal L * μ U ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = ENNReal.ofReal (L ^ 2) * μ U := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg hL0 (by norm_num : (0 : ℝ) ≤ 2),
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, Real.rpow_two]
  calc μ {x | (1 / 2 : ℝ≥0∞) ≤ measureMaximal μ E g x}
      ≤ ((1 : ℝ≥0∞) / 2)⁻¹ ^ (2 : ℝ) *
          eLpNorm (measureMaximal μ E g) (ENNReal.ofReal 2) μ ^ (2 : ℝ) := hcheb
    _ ≤ ((1 : ℝ≥0∞) / 2)⁻¹ ^ (2 : ℝ) * (ENNReal.ofReal L * μ U ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
        gcongr
    _ = ENNReal.ofReal (4 * L ^ 2) * μ U := by
        rw [e1, e2, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]

end FixedHalo

/-! ## The strong part for every exponent -/

section Strong

variable {m : ℕ} {d : Fin m → ℕ}

open LabelCounting LabelCounting.Endpoint LabelCounting.Strong in
/-- **Dyadic label counts and strong bounds for every `1 < p < ∞`.**
The local overlap estimate and sparse-to-strong duality
give the maximal estimate.

For `β = 0`, rank labels and Jensen's inequality give the constant `max(⌊B⌋, 1)`. For
`β > 0`, every finite `1/2`-sparse `𝒢 ⊆ ℰ` satisfies the distinct-label case of
the local overlap bound with power `β`; the passage from local overlap to L^q gives
`∫_{sh 𝒢} exp(c h_𝒢^{1/β}) dμ ≤ C_t μ(sh 𝒢)`, and the moments and exponential integrability gives
`‖h_𝒢‖_{L^q(μ)} ≤ B_m q^β μ(sh 𝒢)^{1/q}` with `B_m = (β/(ec))^β max(C_t, 1)`. The full-grid
bound `‖M_{𝒟,μ}‖_{L²(μ)} ≤ L` gives the fixed-family halo bound with `K = 4 max(L, 0)²`, and
the passage from sparse overlap to strong L^p gives the constant `C_f B_m`. -/
theorem labelCountStrongAllExponents_of (hLO : LocalOverlap d)
    (hFOS : FixedOverlapStrongAllExponents) : LabelCountStrongAllExponents d := by
  intro hm hd s hs A B β hβ
  rcases hβ.eq_or_lt with hβ0 | hβpos
  · -- `β = 0`: rank labels, Jensen's inequality and exhaustion.
    subst hβ0
    refine ⟨max (⌊B⌋₊ : ℝ) 1, fun w hw _ D E hE hN p hp => ?_⟩
    have hB : ∀ T : ℕ, (distinctCount E T : ℝ) ≤ B := fun T => by
      simpa only [Real.rpow_zero, mul_one] using hN T
    simpa only [Real.rpow_zero, mul_one] using
      maximalBound_of_distinctCount_le_const (weightedMeasure_rectangle_ne_top hw.2) hE hB hp
  -- `β > 0`: the constants of the local overlap bound, the passage from local overlap to L^q and the full-grid bound.
  obtain ⟨ρ, hρ0, hρ12, Cμ, C, hloc⟩ := hLO hm hd s hs A
  set B₁ := max C 0 * max B 0 * (|Cμ| + 1) ^ β with hB₁
  obtain ⟨a, c, Ct, -, hc, htail⟩ := labelTail d hm hd s hs A ρ B₁ β hρ0 (by linarith) hβ
  obtain ⟨L, hL⟩ := densityMeasureFullGridL2Bound d hm hd s hs A
  set L' := max L 0 with hL'
  set Bm := (β / (Real.exp 1 * c)) ^ β * max Ct 1 with hBm
  have hBm0 : 0 < Bm := by
    have : 0 < max Ct 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity
  obtain ⟨Cf, hCf⟩ := hFOS β (4 * L' ^ 2) hβpos
  refine ⟨Cf * Bm, fun w hw hchar D E hE hN p hp => ?_⟩
  set μ := weightedMeasure w with hμ
  -- Moments of the overlap of finite `1/2`-sparse subfamilies (the moments and exponential integrability).
  have hmom : ∀ G : Finset (Rectangle d), (G : Set (Rectangle d)) ⊆ E →
      MeasureSparse μ (1 / 2) (G : Set (Rectangle d)) → ∀ q : ℝ, 2 ≤ q →
        eLpNorm (overlap (G : Set (Rectangle d))) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (Bm * q ^ β) * μ (shadow (G : Set (Rectangle d))) ^ (1 / q) := by
    intro G hGE hsp q hq
    have hlocG : ∀ S : Set (Point d), MeasurableSet S → μ S < ⊤ → ∀ K : ℝ, 0 ≤ K →
        ∑ I ∈ densityFamily μ S K G, μ (S ∩ rectangle I) ≤
          ENNReal.ofReal (B₁ * (K + 1) ^ β) * μ S := by
      intro S hS hSf K hK
      refine ((hloc w hw hchar D E hE G hGE S hS hSf K hK).2 hsp).trans ?_
      have h := count_local_le (distinctCount E) (C := C) (Cμ := Cμ) hβ hK hN (μ S)
      rwa [hB₁]
    have ht := htail w hw hchar D G (hGE.trans hE) (Or.inr hsp) hlocG
    have hexp := ((ht.1 hβpos).2).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left Ct 1)) le_rfl)
    exact eLpNorm_overlap_le_of_exp G hβpos hc (le_max_right Ct 1) hexp
      (show (1 : ℝ) ≤ q by linarith)
  -- The halo condition the fixed-family halo bound with `K = 4 L'²`.
  have h2E : MaximalBound μ E 2 L' :=
    maximalBound_const_mono (le_max_left _ _)
      (MaximalBound.mono hE ((gridRectangles_countable D).mono hE) (hL w hw hchar D))
  have hhalo : ∀ U : Finset (Rectangle d), (U : Set (Rectangle d)) ⊆ E →
      μ {x | (1 / 2 : ℝ≥0∞) ≤
          measureMaximal μ E ((shadow (U : Set (Rectangle d))).indicator fun _ => (1 : ℝ)) x} ≤
        ENNReal.ofReal (4 * L' ^ 2) * μ (shadow (U : Set (Rectangle d))) := fun U _ =>
    measure_halo_le_of_maximalBound_two (le_max_right _ _) h2E
      (measurableSet_shadow U.countable_toSet)
  exact hCf m d μ D E hE (isLocallyFiniteMeasure_weightedMeasure hw) hhalo Bm hBm0 hmom p hp

end Strong

/-! ## The exponential overlap estimate for every sparse subfamily -/

open LabelCounting in
/-- **Dyadic label counts, exponential overlap, for every sparse subfamily**
(the counting principle for geometric maximal operators (2), second part), from the strong estimate for every `1 < p < ∞` by
the passage from strong L^p to sparse overlap (`Zygmund.Weighted.overlap_bounds_of_maximalBound`). Each
finite `ℱ ⊆ 𝒢` is `η`-sparse and `M_{ℱ,μ} ≤ M_{ℰ,μ}`, which gives the estimate for `ℱ`; an
arbitrary `𝒢 ⊆ ℰ` is countable, and monotone convergence
(`setLIntegral_comp_overlap_le_of_finite`) gives it for `𝒢` with the same constants. -/
theorem labelCountExponentialCountable_of {m : ℕ} {d : Fin m → ℕ} (hLO : LocalOverlap d)
    (hFOS : FixedOverlapStrongAllExponents) : LabelCountExponentialCountable d := by
  intro hm hd s hs A B β hβ
  obtain ⟨C, hC⟩ := labelCountStrongAllExponents_of hLO hFOS hm hd s hs A B β hβ.le
  set B' := max C 1 with hB'
  have hB'0 : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨overlapExpConst B' β, expBound, overlapExpConst_pos _ _, ?_⟩
  intro w hw hchar D E hE hN eta G hGE heta _ hsp
  set μ := weightedMeasure w with hμ
  have hmaxE : ∀ p : ℝ, 1 < p → MaximalBound μ E p (B' * (p / (p - 1)) ^ β) := fun p hp =>
    maximalBound_const_mono (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _)) (hC w hw hchar D E hE hN p hp)
  exact setLIntegral_comp_overlap_le_of_finite ((gridRectangles_countable D).mono (hGE.trans hE))
    _ (monotone_exp_rpow _ eta β hβ) (continuous_exp_rpow _ eta β) fun F hF =>
      (overlap_bounds_of_maximalBound F.countable_toSet hB'0 hβ heta (measureSparse_mono hsp hF)
        fun p hp => MaximalBound.mono (hF.trans hGE) F.countable_toSet (hmaxE p hp)).2

/-! ## The counting principle -/

/-- **Dyadic label counts** (the counting principle for geometric maximal operators, the counting principle), from the local overlap estimate and the passage from sparse overlap to strong L^p: the endpoint part from the width
count (`LabelCounting.labelCountEndpoint`), and the strong estimate for every `1 < p < ∞` with
the exponential overlap estimate for every sparse subfamily from the distinct-label count. -/
theorem labelCounts_of {m : ℕ} {d : Fin m → ℕ} (hLO : LabelCounting.LocalOverlap d)
    (hFOS : FixedOverlapStrongAllExponents) : LabelCounts d :=
  ⟨LabelCounting.labelCountEndpoint d, labelCountStrongAllExponents_of hLO hFOS,
    labelCountExponentialCountable_of hLO hFOS⟩

/-! ## The counting principle: the Lebesgue case

Lebesgue measure is `dμ = w dx` with the constant density `w = 1`, and
`[1]_{A_s} ≤ 1` for every `s > 1`: every average of `1` is at most `1`. Apply
the counting principle (`labelCounts_of`) to this weight with `s = 2`,
`A = 1`, so its constants depend only on `m, d, B` and the exponent. -/

section Lebesgue

variable {m : ℕ} {d : Fin m → ℕ}

/-- The constant density `1` is a weight. -/
theorem isWeight_one : IsWeight (fun _ : Point d => (1 : ℝ)) :=
  ⟨fun _ => one_pos, locallyIntegrable_const 1⟩

/-- `dμ = 1 dx` is Lebesgue measure. -/
theorem weightedMeasure_one : weightedMeasure (fun _ : Point d => (1 : ℝ)) = volume := by
  simp [weightedMeasure]

/-- An average of the constant `1` is at most `1`. -/
theorem measureAverage_one_le (μ : Measure (Point d)) (R : Rectangle d) :
    measureAverage μ R (fun _ => 1) ≤ 1 := by
  rw [measureAverage, setLIntegral_one]
  exact ENNReal.div_self_le_one

/-- `[1]_{A_s} ≤ 1` for `s > 1`. -/
theorem rectangularCharacteristic_one_le {s : ℝ} (hs : 1 < s) :
    rectangularCharacteristic s (fun _ : Point d => (1 : ℝ)) ≤ 1 := by
  refine iSup₂_le fun R _ => ?_
  have h1 : measureAverage volume R (fun _ => ENNReal.ofReal (1 : ℝ)) ≤ 1 := by
    simpa using measureAverage_one_le volume R
  have h2 : measureAverage volume R
      (fun _ => ENNReal.ofReal ((1 : ℝ) ^ (-(s - 1)⁻¹))) ≤ 1 := by
    simpa using measureAverage_one_le volume R
  calc measureAverage volume R (fun _ => ENNReal.ofReal (1 : ℝ)) *
        measureAverage volume R (fun _ => ENNReal.ofReal ((1 : ℝ) ^ (-(s - 1)⁻¹))) ^ (s - 1)
      ≤ 1 * 1 := mul_le_mul' h1 (ENNReal.rpow_le_one h2 (by linarith))
    _ = 1 := one_mul 1

/-- **Maximal estimates from dyadic label counts** (the counting principle for geometric maximal operators, the counting principle):
the counting principle for Lebesgue measure, from the local overlap estimate and
the passage from sparse overlap to strong L^p. -/
theorem lebesgueCountGrowthMaximalEstimates_of_localOverlap (hLO : LabelCounting.LocalOverlap d)
    (hFOS : FixedOverlapStrongAllExponents) : LebesgueCountGrowthMaximalEstimates d := by
  intro hm hd B _
  obtain ⟨hEnd, hStr, hExp⟩ := labelCounts_of hLO hFOS
  have hs : (1 : ℝ) < 2 := by norm_num
  have hw := isWeight_one (d := d)
  have hchar : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]; exact rectangularCharacteristic_one_le hs
  refine ⟨fun α hα => ?_, fun β hβ => ?_, fun β hβ => ?_⟩
  · obtain ⟨C, hC⟩ := hEnd hm hd 2 hs 1 B α hα
    refine ⟨C, fun D E hE hW f hf lam hlam => ?_⟩
    have h := hC _ hw hchar D E hE hW f (by rwa [weightedMeasure_one]) lam hlam
    rwa [weightedMeasure_one] at h
  · obtain ⟨C, hC⟩ := hStr hm hd 2 hs 1 B β hβ
    refine ⟨C, fun D E hE hN p hp => ?_⟩
    have h := hC _ hw hchar D E hE hN p hp
    rwa [weightedMeasure_one] at h
  · obtain ⟨c, C, hc, hC⟩ := hExp hm hd 2 hs 1 B β hβ
    refine ⟨c, C, hc, fun D E hE hN eta G hGE heta heta1 hsp => ?_⟩
    have h := hC _ hw hchar D E hE hN eta G hGE heta heta1 (by rwa [weightedMeasure_one])
    rwa [weightedMeasure_one] at h

end Lebesgue

/-! ## The upper bounds of the estimates for the dyadic classes

Every upper bound in the table holds
for `dμ = w dx` with `w` rectangular `A_∞`. Lebesgue measure is the case `w = 1`.

* **Endpoint.** The label proof treats the endpoints directly for `μ`: the width part of
  the counting principle for geometric maximal operators (`LabelCounting.labelCountEndpoint`) applies to the width count of each
  class, `W_ℰ(T) ≲ (T + 1)^α`.
* **Strong estimate.** A Lebesgue bound `‖M_ℰ‖_{L^p} ≲ (p')^β` for `1 < p ≤ 2` passes to `μ`
  with the same power of `p'` and every `1 < p < ∞` by the change of measure.
* **Sparse overlap.** The strong estimate for `μ` gives, by duality (the passage from strong L^p to sparse overlap),
  the exponential estimate with power `1/β` for every `1/2`-sparse subfamily.

The width counts are: `(T + 1)^{m-1}` for all rectangles, since two label vectors agreeing
off the last coordinate are comparable; `∑_{j<m} C(m,j) T^j` for weakly incomparable families
(the label count under exclusions on every set of k + 1 coordinates with `k = m - 1`); `(2T + 1)^{m-2}` with mixed signs
(the weak incomparability with mixed signs); `2T + 1 + T √(2T + 1)` with at most one sign change in some order of four
coordinates (the incomparable vectors with two distinguished coordinates, after relabelling the coordinates); and `∑_{j ≤ k} C(m,j) T^j`
when no `k + 1` coordinates are shattered (the label count under exclusions on every set of k + 1 coordinates). The Lebesgue strong
bounds are the product of one-parameter dyadic maximal bounds, the maximal estimate for all signs, the maximal and sparse overlap estimates for signed families and
the label count under exclusions on every set of k + 1 coordinates; at most one sign change in some order rules out shattering three
coordinates, so the fourth row has the strong bound of the last row with `k = 2`. -/

section DyadicClassesUpper

open LabelCounting

variable {m : ℕ} {d : Fin m → ℕ}

/-! ### Three passages for one class -/

/-- **Strong bounds from Lebesgue measure** (the change of measure). A Lebesgue
bound `‖M_ℰ f‖_p ≤ C₀ (p')^β ‖f‖_p` for `1 < p ≤ 2`, uniform over the families of a class,
gives `‖M_{ℰ,μ} f‖_{L^p(μ)} ≤ C (p')^β ‖f‖_{L^p(μ)}` for every `1 < p < ∞`, uniformly over
the weights with `[w]_{A_s} ≤ A`. -/
theorem strongBoundAllExponents_of_lebesgue (hm : 2 ≤ m) (hd : ∀ i, 0 < d i)
    {𝒞 : Set (Rectangle d) → Prop} {β C₀ : ℝ} (hβ : 0 ≤ β)
    (hL : ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D → 𝒞 E →
      ∀ p : ℝ, 1 < p → p ≤ 2 → MaximalBound volume E p (C₀ * (p / (p - 1)) ^ β))
    (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D → 𝒞 E →
        StrongBoundAllExponents (weightedMeasure w) E β C := by
  obtain ⟨C, hC⟩ := weightedMaximalTransfer hm d hd s hs A C₀ β hβ
  exact ⟨C, fun w hw hchar D E hE hE𝒞 p hp => hC D E hE (hL D E hE hE𝒞) w hw hchar p hp⟩

/-- **Sparse overlap by duality** (the passage from strong L^p to sparse overlap). For `ℰ ⊆ 𝒟` and `dμ = w dx`,
the strong estimate with power `β > 0` and constant `C` for every `1 < p < ∞` gives
`∫_{sh 𝒢} exp(c h_𝒢^{1/β}) dμ ≤ C' μ(sh 𝒢)` for every `1/2`-sparse `𝒢 ⊆ ℰ`, with `c, C'`
depending only on `C, β`. Each finite `ℱ ⊆ 𝒢` satisfies
`∫_{sh ℱ} exp(c₀ (h_ℱ / 2)^{1/β}) dμ ≤ C' μ(sh ℱ)`, and monotone convergence passes this to
`𝒢`; finally `c₀ (h/2)^{1/β} = c h^{1/β}` with `c = c₀ 2^{-1/β}`. -/
theorem sparseExponentialBound_of_strongBound {β C : ℝ} (hβ : 0 < β) :
    ∃ c C' : ℝ, 0 < c ∧ ∀ (w : Point d → ℝ) (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)),
      E ⊆ gridRectangles D → StrongBoundAllExponents (weightedMeasure w) E β C →
        SparseExponentialBound (weightedMeasure w) E β c C' := by
  set B := max C 1 with hB
  have hB0 : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c₀ := overlapExpConst B β with hc₀
  have hβ' : (0 : ℝ) ≤ 1 / β := (one_div_pos.2 hβ).le
  refine ⟨c₀ * (1 / 2 : ℝ) ^ (1 / β), expBound,
    mul_pos (overlapExpConst_pos _ _) (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro w D E hE hS G hGE hsp
  set μ := weightedMeasure w with hμ
  have hmaxE : ∀ p : ℝ, 1 < p → MaximalBound μ E p (B * (p / (p - 1)) ^ β) := fun p hp =>
    maximalBound_const_mono (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _)) (hS p hp)
  -- `exp(c₀ (h/2)^{1/β}) = exp(c h^{1/β})`.
  have hfun : ∀ t : ℝ≥0∞, exp (ENNReal.ofReal c₀ * (ENNReal.ofReal (1 / 2) * t) ^ (1 / β)) =
      exp (ENNReal.ofReal (c₀ * (1 / 2 : ℝ) ^ (1 / β)) * t ^ (1 / β)) := by
    intro t
    rw [ENNReal.mul_rpow_of_nonneg _ _ hβ', ← mul_assoc,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) hβ',
      ← ENNReal.ofReal_mul (overlapExpConst_pos _ _).le]
  calc ∫⁻ x in shadow G, exp (ENNReal.ofReal (c₀ * (1 / 2 : ℝ) ^ (1 / β)) *
        overlap G x ^ (1 / β)) ∂μ
      = ∫⁻ x in shadow G, exp (ENNReal.ofReal c₀ *
          (ENNReal.ofReal (1 / 2) * overlap G x) ^ (1 / β)) ∂μ :=
        lintegral_congr fun x => (hfun _).symm
    _ ≤ ENNReal.ofReal expBound * μ (shadow G) :=
        setLIntegral_comp_overlap_le_of_finite ((gridRectangles_countable D).mono (hGE.trans hE))
          _ (monotone_exp_rpow _ (1 / 2) β hβ) (continuous_exp_rpow _ (1 / 2) β) fun F hF =>
          (overlap_bounds_of_maximalBound F.countable_toSet hB0 hβ (by norm_num)
            (measureSparse_mono hsp hF)
            fun p hp => MaximalBound.mono (hF.trans hGE) F.countable_toSet (hmaxE p hp)).2

/-- **One row of the table for `dμ = w dx`** (the estimates for the dyadic classes, *Measures*). Suppose every
family of the class `𝒞` satisfies `W_ℰ(T) ≤ B (T + 1)^α` and the Lebesgue bound
`‖M_ℰ‖_{L^p} ≤ C₀ (p')^β` for `1 < p ≤ 2`, with `α ≥ 0`, `β > 0`. Then the endpoint power
`α`, the strong power `β` and the exponential power `1/β` are admissible for rectangular
`A_∞` densities: the endpoint by the width part of the counting principle for geometric maximal operators, the strong estimate by
the change of measure and the exponential estimate by duality. -/
theorem weightedTableRow_of_counts (hm : 2 ≤ m) (hd : ∀ i, 0 < d i)
    {𝒞 : Set (Rectangle d) → Prop} {α β B C₀ : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hW : ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D → 𝒞 E →
      ∀ T : ℕ, (widthCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ α)
    (hL : ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D → 𝒞 E →
      ∀ p : ℝ, 1 < p → p ≤ 2 → MaximalBound volume E p (C₀ * (p / (p - 1)) ^ β)) :
    WeightedTableRow d 𝒞 α β β := by
  intro s hs A
  obtain ⟨Ce, hCe⟩ := labelCountEndpoint d hm hd s hs A B α hα
  obtain ⟨Cs, hCs⟩ := strongBoundAllExponents_of_lebesgue hm hd hβ.le hL s hs A
  obtain ⟨c, Cx, hc, hCx⟩ := sparseExponentialBound_of_strongBound (d := d) (C := Cs) hβ
  refine ⟨c, max Ce (max Cs Cx), hc, fun w hw hchar D E hE hE𝒞 => ⟨?_, ?_, ?_⟩⟩
  · intro f hf lam hlam
    exact (hCe w hw hchar D E hE (hW D E hE hE𝒞) f hf lam hlam).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  · intro p hp
    exact maximalBound_const_mono (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _))
      (hCs w hw hchar D E hE hE𝒞 p hp)
  · intro G hGE hsp
    exact (hCx w D E hE (hCs w hw hchar D E hE hE𝒞) G hGE hsp).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))
        le_rfl)

/-- Lebesgue measure is `dμ = 1 dx` with `[1]_{A_2} ≤ 1`: a row for rectangular `A_∞`
densities gives the row for Lebesgue measure, with constants depending only on `m, d`. -/
theorem lebesgueTableRow_of_weightedTableRow {𝒞 : Set (Rectangle d) → Prop} {α β γ : ℝ}
    (h : WeightedTableRow d 𝒞 α β γ) : LebesgueTableRow d 𝒞 α β γ := by
  have hs : (1 : ℝ) < 2 := by norm_num
  obtain ⟨c, C, hc, hC⟩ := h 2 hs 1
  have hchar : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]; exact Zygmund.Weighted.rectangularCharacteristic_one_le 2
  have hrow : ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D → 𝒞 E →
      EndpointBound volume E α C ∧ StrongBoundAllExponents volume E β C ∧
        SparseExponentialBound volume E γ c C := fun D E hE h𝒞 => by
    have h1 := hC _ (Zygmund.Weighted.isWeight_one (d := d)) hchar D E hE h𝒞
    rw [Zygmund.Weighted.weightedMeasure_one] at h1
    exact h1
  exact ⟨⟨C, fun D E hE h𝒞 => (hrow D E hE h𝒞).1⟩, ⟨C, fun D E hE h𝒞 => (hrow D E hE h𝒞).2.1⟩,
    ⟨c, C, hc, fun D E hE h𝒞 => (hrow D E hE h𝒞).2.2⟩⟩

/-! ### Width counts -/

/-- In `{0, …, T}^{n+1}` two vectors agreeing in the first `n` coordinates are comparable, so a
coordinatewise antichain injects into `{0, …, T}^n` and has at most `(T + 1)^n` members. -/
theorem card_le_pow_of_isAntichain {n T : ℕ} (V : Finset (Fin (n + 1) → Fin (T + 1)))
    (hV : IsAntichain (· ≤ ·) (V : Set (Fin (n + 1) → Fin (T + 1)))) :
    V.card ≤ (T + 1) ^ n := by
  classical
  have hinj : Set.InjOn (fun v : Fin (n + 1) → Fin (T + 1) => Fin.init v) (V : Set _) := by
    intro u hu v hv huv
    have huv' : Fin.init u = Fin.init v := huv
    by_contra hne
    rcases le_total (u (Fin.last n)) (v (Fin.last n)) with h | h
    · refine hV hu hv hne fun i => ?_
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact (congrFun huv' j).le
      · exact h
    · refine hV hv hu (Ne.symm hne) fun i => ?_
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact (congrFun huv' j).ge
      · exact h
  calc V.card = (V.image fun v => Fin.init v).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin n → Fin (T + 1)) := Finset.card_le_univ _
    _ = (T + 1) ^ n := by simp

/-- **The width count of all dyadic rectangles**: `W_ℰ(T) ≤ (T + 1)^{m-1}` for every family. -/
theorem widthCount_le_pow (hm : 1 ≤ m) (E : Set (Rectangle d)) (T : ℕ) :
    widthCount E T ≤ (T + 1) ^ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine widthCount_le fun H r _ => ?_
  classical
  unfold _root_.Zygmund.IncomparableLabelVectors.width
  exact Finset.sup_le fun V hV => card_le_pow_of_isAntichain V (Finset.mem_filter.1 hV).2

/-- At most one sign change in the order `(1, 3, 4, 2)` up to a coordinate permutation `σ`
excludes a strict pattern on every three coordinates: in the order `coupledOrder.map σ` the
comparison signs of an intersecting pair change at most once (`alternatingExclusion`). -/
theorem excludesOnSubsets_two_of_excludesAlternatingTriples {d : Fin 4 → ℕ}
    {E : Set (Rectangle d)} (σ : Equiv.Perm (Fin 4))
    (hE : ExcludesAlternatingTriples E (coupledOrder.map σ)) : _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E 2 := by
  have ho : (coupledOrder.map σ).Nodup := coupledOrder_nodup.map σ.injective
  have hall : ∀ i, i ∈ coupledOrder.map σ := fun i =>
    List.mem_map.2 ⟨σ.symm i, mem_coupledOrder _, σ.apply_symm_apply i⟩
  refine (alternatingExclusion 4 d E (coupledOrder.map σ) 2 ho hall (by norm_num)
    fun I hI J hJ hIJ => ?_).2
  simp only [coupledOrder, List.map_cons, List.map_nil]
  apply signVariations_le_one_of_no_triple <;> rintro ⟨hs, h2, h3⟩
  · exact not_alternating_triple hE ho (a := 0) (b := 1) (c := 2)
      (by norm_num) (by norm_num) (by simp [coupledOrder]) hI hJ hIJ hs rfl h2 h3
  · exact not_alternating_triple hE ho (a := 0) (b := 1) (c := 3)
      (by norm_num) (by norm_num) (by simp [coupledOrder]) hI hJ hIJ hs rfl h2 h3
  · exact not_alternating_triple hE ho (a := 0) (b := 2) (c := 3)
      (by norm_num) (by norm_num) (by simp [coupledOrder]) hI hJ hIJ hs rfl h2 h3
  · exact not_alternating_triple hE ho (a := 1) (b := 2) (c := 3)
      (by norm_num) (by norm_num) (by simp [coupledOrder]) hI hJ hIJ hs rfl h2 h3

/-- **The incomparable vectors with two distinguished coordinates in a permuted order of the coordinates.** If `ℰ ⊆ 𝒟` has at most one
sign change in the order `(1, 3, 4, 2)` up to a permutation `σ`, then
`W_ℰ(T) ≤ 2T + 1 + T √(2T + 1)`. For an antichain `V` of label vectors, the relabelled vectors
`u ∘ σ` form an antichain of the same size satisfying the coupled exclusion in the order
`(1, 3, 4, 2)`, and the finite core of the incomparable vectors with two distinguished coordinates applies. -/
theorem widthCount_le_of_excludesAlternatingTriples {d : Fin 4 → ℕ} {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) (σ : Equiv.Perm (Fin 4))
    (hσ : ExcludesAlternatingTriples E (coupledOrder.map σ)) (T : ℕ) :
    (widthCount E T : ℝ) ≤ 2 * T + 1 + T * Real.sqrt (2 * T + 1) := by
  have hb0 : (0 : ℝ) ≤ 2 * T + 1 + T * Real.sqrt (2 * T + 1) := by positivity
  suffices h : widthCount E T ≤ ⌊(2 * T + 1 + T * Real.sqrt (2 * T + 1) : ℝ)⌋₊ from
    (Nat.cast_le.2 h).trans (Nat.floor_le hb0)
  refine widthCount_le fun H r hadm => ?_
  classical
  unfold _root_.Zygmund.IncomparableLabelVectors.width
  refine Finset.sup_le fun V hV => ?_
  obtain ⟨hVH, hanti⟩ := Finset.mem_filter.1 hV
  -- The position `x` of the order `coupledOrder.map σ` carries the coordinate `σ (x-th of (1,3,4,2))`.
  have hget : ∀ (x : Fin 4) (h : x.val < (coupledOrder.map σ).length),
      (coupledOrder.map σ)[x.val]'h = σ (Soria.coupledOrder x) := by
    intro x h
    fin_cases x <;> rfl
  have hinj : Function.Injective fun u : Fin 4 → Fin (T + 1) => u ∘ σ := fun u v h => by
    funext i
    simpa using congrFun h (σ.symm i)
  have hle : ∀ u v : Fin 4 → Fin (T + 1), u ∘ σ ≤ v ∘ σ → u ≤ v := fun u v h i => by
    simpa using h (σ.symm i)
  have hcard : (V.image fun u : Fin 4 → Fin (T + 1) => u ∘ σ).card = V.card :=
    Finset.card_image_of_injective _ hinj
  have hanti' : IsAntichain (· ≤ ·)
      ((V.image fun u : Fin 4 → Fin (T + 1) => u ∘ σ : Finset _) : Set (Fin 4 → Fin (T + 1))) := by
    intro u' hu' v' hv' hne hle'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu')
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv')
    exact hanti hu hv (fun h => hne (by rw [h])) (hle u v hle')
  have hcV' : Soria.CoupledExcludes
      ((V.image fun u : Fin 4 → Fin (T + 1) => u ∘ σ : Finset _) : Set (Fin 4 → Fin (T + 1))) := by
    intro u' hu' v' hv' a b c hab hbc hreal
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu')
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv')
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hVH hu)
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 (Finset.mem_powerset.1 hVH hv)
    obtain ⟨h1, h2, h3⟩ := hreal
    obtain ⟨x, hx⟩ := hadm.2.1
    have hc' : c.val < (coupledOrder.map σ).length := by simp [coupledOrder]
    have hna : σ (Soria.coupledOrder a) ≠ σ (Soria.coupledOrder b) :=
      σ.injective.ne (Soria.coupledOrder_injective.ne hab.ne)
    have hnc : σ (Soria.coupledOrder c) ≠ σ (Soria.coupledOrder b) :=
      σ.injective.ne (Soria.coupledOrder_injective.ne hbc.ne')
    refine hσ a.val b.val c.val hab hbc hc' I (hadm.1 hI) J (hadm.1 hJ)
      (rectanglesIntersect_of_mem (hx I hI) (hx J hJ)) fun i hi => ?_
    simp only [alternatingPattern, hget] at hi ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · simpa [hna] using
        factorSign_eq_one_of_label_lt (i := σ (Soria.coupledOrder a)) hE hadm hI hJ h1
    · simpa using
        factorSign_eq_neg_one_of_label_lt (i := σ (Soria.coupledOrder b)) hE hadm hI hJ h2
    · simpa [hnc] using
        factorSign_eq_one_of_label_lt (i := σ (Soria.coupledOrder c)) hE hadm hI hJ h3
  rw [← hcard]
  exact Nat.le_floor (Soria.card_le_of_coupledExcludes _ hanti' hcV')

/-! ### The rows -/

/-- **All dyadic rectangles**: endpoint power `m - 1` (width count `(T + 1)^{m-1}`), strong
power `m` (the product of one-parameter dyadic maximal bounds) and exponential power `1/m`. -/
theorem weightedTableRow_allRectangles (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) :
    WeightedTableRow d (fun _ => True) ((m : ℝ) - 1) m m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine weightedTableRow_of_counts hm hd (B := 1) (C₀ := 1) (by linarith) (by linarith) ?_ ?_
  · intro D E _ _ T
    have hcast : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [one_mul, hcast, Real.rpow_natCast]
    exact_mod_cast widthCount_le_pow (by omega) E T
  · intro D E hE _ p hp _
    rw [one_mul, Real.rpow_natCast]
    exact MaximalBound.mono hE ((gridRectangles_countable D).mono hE)
      (maximalBound_volume_gridRectangles (by omega) hd D hp)

/-- **Weakly incomparable families**: endpoint power `m - 1` (weak incomparability excludes a
strict pattern on all `m` coordinates, and the label count under exclusions on every set of k + 1 coordinates with `k = m - 1` bounds
`N_ℰ(T) ≤ ∑_{j<m} C(m,j) T^j`), strong power `m - 1` (the Lebesgue strong estimate of
the label count under exclusions on every set of k + 1 coordinates with `k = m - 1`, `LabelCounting.labelProjectionsStrong`) and
exponential power `1/(m - 1)`. -/
theorem weightedTableRow_weaklyIncomparable (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) :
    WeightedTableRow d (fun E => WeaklyIncomparable E)
      ((m : ℝ) - 1) ((m : ℝ) - 1) ((m : ℝ) - 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hchar : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]; exact Zygmund.Weighted.rectangularCharacteristic_one_le 2
  obtain ⟨C, hC⟩ := labelProjectionsStrong d hm hd 2 (by norm_num) 1 (m - 1) (by omega) (by omega)
  refine weightedTableRow_of_counts hm hd
    (B := ∑ j ∈ Finset.range (m - 1 + 1), (m.choose j : ℝ)) (C₀ := C)
    (by linarith) (by linarith) ?_ ?_
  · intro D E hE hWI T
    have hk := (fullExclusionsOnSubsets m d E (by omega)).1 hWI
    have hN := labelProjections d D E hE (m - 1) (by omega) (by omega) hk T
    have h : (widthCount E T : ℝ) ≤ (∑ j ∈ Finset.range (m - 1 + 1), (m.choose j : ℝ)) *
        ((T : ℝ) + 1) ^ ((m - 1 : ℕ) : ℝ) :=
      (Nat.cast_le.2 (widthCount_le_distinctCount.trans hN)).trans
        (projectionCount_le_mul_pow m (m - 1) T)
    rwa [hcast] at h
  · intro D E hE hWI p hp hp2
    have hk := (fullExclusionsOnSubsets m d E (by omega)).1 hWI
    have h := hC _ (Zygmund.Weighted.isWeight_one (d := d)) hchar D E hE hk p hp hp2
    rwa [Zygmund.Weighted.weightedMeasure_one, hcast] at h

/-- **Weakly incomparable families with mixed signs**: endpoint power `m - 2` (the weak incomparability with mixed signs,
`W_ℰ(T) ≤ (2T + 1)^{m-2}`), strong power `m - 1` (the maximal and sparse overlap estimates for signed families for Lebesgue
measure) and exponential power `1/(m - 1)`. -/
theorem weightedTableRow_mixedSigns (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) :
    WeightedTableRow d (fun E => MixedSignsWeaklyIncomparable E)
      ((m : ℝ) - 2) ((m : ℝ) - 1) ((m : ℝ) - 1) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : (1 : ℝ) < 2 := by norm_num
  have hchar : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]; exact Zygmund.Weighted.rectangularCharacteristic_one_le 2
  obtain ⟨_, C, -, hC⟩ := Signed.signedMaximalOverlap d hm hd 2 hs 1
  refine weightedTableRow_of_counts hm hd (B := (2 : ℝ) ^ (m - 2)) (C₀ := C)
    (by linarith) (by linarith) ?_ ?_
  · rintro D E hE ⟨P, hP⟩ T
    have hcast : (m : ℝ) - 2 = ((m - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm]
      norm_num
    rw [hcast, Real.rpow_natCast]
    calc (widthCount E T : ℝ) ≤ (((2 * T + 1) ^ (m - 2) : ℕ) : ℝ) := by
          exact_mod_cast Signed.signedWidthCount d D E P hE hP T
      _ = (2 * (T : ℝ) + 1) ^ (m - 2) := by push_cast; ring
      _ ≤ (2 * ((T : ℝ) + 1)) ^ (m - 2) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2 ^ (m - 2) * ((T : ℝ) + 1) ^ (m - 2) := mul_pow _ _ _
  · rintro D E hE ⟨P, hP⟩ p hp _
    have h := (hC _ (Zygmund.Weighted.isWeight_one (d := d)) hchar D E P hE hP).1 p hp
    rwa [Zygmund.Weighted.weightedMeasure_one] at h

/-- **No `k + 1` coordinates shattered**, `1 ≤ k < m`: endpoint, strong and exponential powers
`k`, `k`, `1/k` from the label count under exclusions on every set of k + 1 coordinates. -/
theorem weightedTableRow_excludesOnSubsets (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (k : ℕ)
    (hk : 1 ≤ k) (hkm : k < m) :
    WeightedTableRow d (fun E => _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k) k k k := by
  have hs : (1 : ℝ) < 2 := by norm_num
  have hchar : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]; exact Zygmund.Weighted.rectangularCharacteristic_one_le 2
  obtain ⟨C, hC⟩ := labelProjectionsStrong d hm hd 2 hs 1 k hk hkm.le
  refine weightedTableRow_of_counts hm hd
    (B := ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) (C₀ := C)
    (Nat.cast_nonneg k) (by exact_mod_cast hk) ?_ ?_
  · intro D E hE hex T
    exact (Nat.cast_le.2 (widthCount_le_distinctCount.trans
      (labelProjections d D E hE k hk hkm.le hex T))).trans (projectionCount_le_mul_pow m k T)
  · intro D E hE hex p hp hp2
    have h := hC _ (Zygmund.Weighted.isWeight_one (d := d)) hchar D E hE hex p hp hp2
    rwa [Zygmund.Weighted.weightedMeasure_one] at h

/-- **At most one sign change in some order of four coordinates**: endpoint power `3/2`
(the incomparable vectors with two distinguished coordinates after relabelling, `W_ℰ(T) ≤ 4 (T + 1)^{3/2}`), strong power `2` and
exponential power `1/2` (no three coordinates are shattered: the last row with `k = 2`). -/
theorem weightedTableRow_oneSignChange {d : Fin 4 → ℕ} (hd : ∀ i, 0 < d i) :
    WeightedTableRow d (fun E => OneSignChangeSomeOrder E) (3 / 2) 2 2 := by
  have hs : (1 : ℝ) < 2 := by norm_num
  have hchar : rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]; exact Zygmund.Weighted.rectangularCharacteristic_one_le 2
  obtain ⟨C, hC⟩ := labelProjectionsStrong d (by norm_num) hd 2 hs 1 2 (by norm_num) (by norm_num)
  refine weightedTableRow_of_counts (by norm_num) hd (B := 4) (C₀ := C)
    (by norm_num) (by norm_num) ?_ ?_
  · rintro D E hE ⟨σ, hσ⟩ T
    exact (widthCount_le_of_excludesAlternatingTriples hE σ hσ T).trans (Soria.soria_width_le T)
  · rintro D E hE ⟨σ, hσ⟩ p hp hp2
    have h := hC _ (Zygmund.Weighted.isWeight_one (d := d)) hchar D E hE
      (excludesOnSubsets_two_of_excludesAlternatingTriples σ hσ) p hp hp2
    rw [Zygmund.Weighted.weightedMeasure_one] at h
    simpa only [Nat.cast_ofNat] using h

/-! ### The theorem -/

/-- **The upper bounds for rectangular `A_∞` densities** (the estimates for the dyadic classes, paragraph
*Measures*): every upper bound of the table holds for `dμ = w dx`. -/
theorem dyadicClassesWeightedUpperBounds : DyadicClassesWeightedUpperBounds :=
  ⟨fun _ _ hm hd => ⟨weightedTableRow_allRectangles hm hd,
    weightedTableRow_weaklyIncomparable hm hd, weightedTableRow_mixedSigns hm hd,
    fun k hk hkm => weightedTableRow_excludesOnSubsets hm hd k hk hkm⟩,
   fun _ hd => weightedTableRow_oneSignChange hd⟩

/-- **Estimates for the dyadic classes**, the upper bounds for Lebesgue
measure: the case `w = 1` of `dyadicClassesWeightedUpperBounds`, with `s = 2` and `A = 1`, so
that the constants depend only on `m, d`. -/
theorem dyadicClassesUniformEstimates : DyadicClassesUniformEstimates :=
  ⟨fun _ _ hm hd => ⟨lebesgueTableRow_of_weightedTableRow (weightedTableRow_allRectangles hm hd),
    lebesgueTableRow_of_weightedTableRow (weightedTableRow_weaklyIncomparable hm hd),
    lebesgueTableRow_of_weightedTableRow (weightedTableRow_mixedSigns hm hd),
    fun k hk hkm =>
      lebesgueTableRow_of_weightedTableRow (weightedTableRow_excludesOnSubsets hm hd k hk hkm)⟩,
   fun _ hd => lebesgueTableRow_of_weightedTableRow (weightedTableRow_oneSignChange hd)⟩

end DyadicClassesUpper

/-! ## Sharpness of the estimates for the dyadic classes

For Lebesgue measure the estimates `EndpointBound`, `StrongBoundAllExponents` and
`SparseExponentialBound` of a family `ℰ` are the fixed-family estimates for the
sets `rectangle R` (`FixedFamily.EndpointEstimate`, `FixedFamily.StrongEstimate` for
`1 < p ≤ 2`, `FixedFamily.HalfSparseExponential` for finite `𝒢`): the maximal function,
shadow, overlap and sparseness are the same expressions. The lower bounds below test one
family `𝒲` of the standard grid in the class.

* **A norm lower bound.** If `‖M_𝒲‖_{Lᵖ → Lᵖ} ≥ c (p')^k` for `1 < p ≤ 2`, then no strong power
  `β < k`, no endpoint power `α ≥ 0` with `α + 1 < k` (the passage from the endpoint to strong L^p) and no
  exponential power `1/γ` with `0 < γ < k` is admissible. For the last, the `L²` bound of all
  dyadic rectangles (the product of one-parameter dyadic maximal bounds) gives the fixed-family halo bound, and the passage from strong L^p to sparse overlap
  with the passage from sparse overlap to strong L^p turns the exponential estimate into the strong estimate with
  power `γ`.
* **Fixed factors.** With the cube factors fixed in the
  coordinates `i ≥ k`, the maximal operator is the `k`-parameter strong maximal operator, with
  norm at least `c (p')^k` (`Continuous.fixedFactorLower`). Such families are weakly
  incomparable with mixed signs (`k = m - 1`), have at most one sign change in the order
  `(1, 3, 4, 2)` (`m = 4`, `k = 2`, fixing the coordinates `3, 4`) and shatter no `k + 1`
  coordinates.
* **Incomparable families.** The sparse examples (`m ≥ 3`) and Rey’s examples (`m = 2`)
  exclude the exponential powers `1/γ` with `γ < m - 1`; by the passage from strong L^p to sparse overlap they
  also exclude the strong powers below `m - 1`. The volume-one family
  is incomparable and excludes the endpoint powers below `m - 1`. -/

section DyadicClassesSharpness

open LabelCounting

variable {m : ℕ} {d : Fin m → ℕ}

/-! ### Families of a grid as fixed families -/

/-- The members of a family of grid rectangles are measurable sets of finite measure, and,
the family being countable, its maximal function is exhausted by finite subfamilies. -/
theorem rectangle_familyData {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)}
    (hE : E ⊆ gridRectangles D) :
    (∀ R ∈ E, MeasurableSet (rectangle R) ∧ volume (rectangle R) ≠ ⊤) ∧
      FixedFamily.FiniteExhaustion volume rectangle E :=
  ⟨fun R _ => ⟨Weighted.measurableSet_rectangle R, Weighted.volume_rectangle_ne_top R⟩,
    FixedFamily.finiteExhaustion_of_countable ((gridRectangles_countable D).mono hE)⟩

/-! ### A witness family with a norm lower bound -/

/-- **Lower bounds from one family with a norm lower bound.** Let `𝒲` be a family of the
standard grid in the class `𝒞`, with `‖M_𝒲‖_{Lᵖ → Lᵖ} ≥ c (p')^k` for every `1 < p ≤ 2`,
`c > 0`. Then, for the families of `𝒞` in the standard grid, no endpoint power `α ≥ 0` with
`α + 1 < k`, no strong power `β < k` and no exponential power `1/γ` with `0 < γ < k` holds with
one constant. -/
theorem lowerBounds_of_normLowerBound (hm : 1 ≤ m) (hd : ∀ i, 0 < d i)
    {𝒞 : Set (Rectangle d) → Prop} {W : Set (Rectangle d)}
    (hW : W ⊆ gridRectangles (standardGrid d)) (h𝒞 : 𝒞 W) {c k : ℝ} (hc : 0 < c)
    (hlow : ∀ p : ℝ, 1 < p → p ≤ 2 →
      Continuous.NormLowerBound volume rectangle W p (c * (p / (p - 1)) ^ k)) :
    (∀ α : ℝ, 0 ≤ α → α + 1 < k → ¬ ∃ C : ℝ, ∀ E : Set (Rectangle d),
      E ⊆ gridRectangles (standardGrid d) → 𝒞 E → EndpointBound volume E α C) ∧
    (∀ β : ℝ, β < k → ¬ ∃ C : ℝ, ∀ E : Set (Rectangle d),
      E ⊆ gridRectangles (standardGrid d) → 𝒞 E → StrongBoundAllExponents volume E β C) ∧
    (∀ γ : ℝ, 0 < γ → γ < k → ¬ ∃ c' C : ℝ, 0 < c' ∧ ∀ E : Set (Rectangle d),
      E ⊆ gridRectangles (standardGrid d) → 𝒞 E → SparseExponentialBound volume E γ c' C) := by
  obtain ⟨hdata, hX⟩ := rectangle_familyData hW
  refine ⟨fun α hα hαk ⟨C, hC⟩ => ?_, fun β hβk ⟨C, hC⟩ => ?_,
    fun γ hγ hγk ⟨c', C, hc', hC⟩ => ?_⟩
  · -- The passage from the endpoint to strong L^p: endpoint power `α` gives strong power `α + 1 < k`.
    obtain ⟨C', hC'⟩ := FixedFamily.fixedEndpointStrong α C hα
    exact _root_.Zygmund.DyadicFamilies.EstimateImplications.false_of_normLowerBound_of_strongEstimate hc hαk hlow
      (hC' m d volume rectangle W inferInstance hdata hX (hC W hW h𝒞))
  · exact _root_.Zygmund.DyadicFamilies.EstimateImplications.false_of_normLowerBound_of_strongEstimate hc hβk hlow
      (fun p hp _ => hC W hW h𝒞 p hp)
  · -- The `L²` bound of all dyadic rectangles, and the passage from sparse overlap to strong L^p.
    have hA : FixedFamily.StrongBound volume rectangle W 2 (((2 : ℝ) / (2 - 1)) ^ m) :=
      MaximalBound.mono hW ((gridRectangles_countable _).mono hW)
        (maximalBound_volume_gridRectangles hm hd (standardGrid d) (by norm_num))
    obtain ⟨C', hC'⟩ := strongEstimate_of_halfSparseExponential (K := C)
      (A := ((2 : ℝ) / (2 - 1)) ^ m) hγ hc'
    exact _root_.Zygmund.DyadicFamilies.EstimateImplications.false_of_normLowerBound_of_strongEstimate hc hγk hlow
      (hC' m d volume rectangle W inferInstance hdata hX hA
        fun G hG _ hs => hC W hW h𝒞 G hG hs)

/-- **Lower bounds by fixed factors** (the lower bound from the free sides). Let `1 ≤ k ≤ m`. If the class
`𝒞` contains, for every choice of the cubes `Q i` (`i ≥ k`), the family of rectangles of the
standard grid with these factors in the coordinates `i ≥ k`, then the conclusions of
`lowerBounds_of_normLowerBound` hold with the power `k`. -/
theorem lowerBounds_of_fixedFactors (hd : ∀ i, 0 < d i) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    {𝒞 : Set (Rectangle d) → Prop}
    (h𝒞 : ∀ Q : Rectangle d, 𝒞 {R | R ∈ gridRectangles (standardGrid d) ∧
      ∀ i : Fin m, k ≤ (i : ℕ) → R i = Q i}) :
    (∀ α : ℝ, 0 ≤ α → α + 1 < k → ¬ ∃ C : ℝ, ∀ E : Set (Rectangle d),
      E ⊆ gridRectangles (standardGrid d) → 𝒞 E → EndpointBound volume E α C) ∧
    (∀ β : ℝ, β < k → ¬ ∃ C : ℝ, ∀ E : Set (Rectangle d),
      E ⊆ gridRectangles (standardGrid d) → 𝒞 E → StrongBoundAllExponents volume E β C) ∧
    (∀ γ : ℝ, 0 < γ → γ < k → ¬ ∃ c' C : ℝ, 0 < c' ∧ ∀ E : Set (Rectangle d),
      E ⊆ gridRectangles (standardGrid d) → 𝒞 E → SparseExponentialBound volume E γ c' C) := by
  obtain ⟨c, hc, hlow⟩ := Continuous.fixedFactorLower m d hd k hk1 hkm
  have hQ : ∀ i, ∃ Q : BoxIntegral.Box (Fin (d i)), ∃ l : ℤ, Q ∈ (standardGrid d i).cubes l :=
    fun i => by
      obtain ⟨Q, hQ, -⟩ := (standardGrid d i).covers 0 0
      exact ⟨Q, 0, hQ⟩
  choose Q l hQ using hQ
  refine lowerBounds_of_normLowerBound (by omega) hd ?_ (h𝒞 Q) hc fun p hp1 hp2 => ?_
  · intro R hR
    exact hR.1
  have h := hlow (standardGrid d) Q (fun i _ => ⟨l i, hQ i⟩) p hp1 hp2
  rwa [Real.rpow_natCast]

/-! ### Strong lower bounds from exponential lower bounds -/

/-- **Strong lower bounds from sparse lower bounds** (the passage from strong L^p to sparse overlap). If no
exponential power `1/γ` with `0 < γ < γ₀` holds with one constant for the families of `𝒞` in
the standard grid, then neither does a strong power `0 ≤ β < γ₀`: a strong power `β` gives
every strong power `β'' ∈ (β, γ₀)`, since `p' ≥ 1`, and by duality the exponential power
`1/β''` (`sparseExponentialBound_of_strongBound` for `w = 1`). -/
theorem strongLower_of_exponentialLower {𝒞 : Set (Rectangle d) → Prop} {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀)
    (h : ∀ γ : ℝ, 0 < γ → γ < γ₀ → ¬ ∃ c C : ℝ, 0 < c ∧ ∀ E : Set (Rectangle d),
      E ⊆ gridRectangles (standardGrid d) → 𝒞 E → SparseExponentialBound volume E γ c C) :
    ∀ β : ℝ, 0 ≤ β → β < γ₀ → ¬ ∃ C : ℝ, ∀ E : Set (Rectangle d),
      E ⊆ gridRectangles (standardGrid d) → 𝒞 E → StrongBoundAllExponents volume E β C := by
  rintro β hβ0 hβ ⟨C, hC⟩
  set β'' := (β + γ₀) / 2 with hβ''
  have hβ''0 : 0 < β'' := by rw [hβ'']; linarith
  have hβ''γ : β'' < γ₀ := by rw [hβ'']; linarith
  obtain ⟨c, C', hc, hX⟩ := sparseExponentialBound_of_strongBound (d := d) (C := max C 0) hβ''0
  refine h β'' hβ''0 hβ''γ ⟨c, C', hc, fun E hE h𝒞 => ?_⟩
  have hS : StrongBoundAllExponents (weightedMeasure fun _ : Point d => (1 : ℝ)) E β''
      (max C 0) := by
    rw [Zygmund.Weighted.weightedMeasure_one]
    intro p hp
    have hp' : 1 ≤ p / (p - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    refine maximalBound_const_mono ?_ (hC E hE h𝒞 p hp)
    calc C * (p / (p - 1)) ^ β ≤ max C 0 * (p / (p - 1)) ^ β :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ max C 0 * (p / (p - 1)) ^ β'' :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp' (by linarith))
            (le_max_right _ _)
  have h1 := hX _ (standardGrid d) E hE hS
  rwa [Zygmund.Weighted.weightedMeasure_one] at h1

/-! ### The sparse examples -/

/-- The overlap of a finite family is the real sum of the indicators of its members. -/
theorem overlap_finset_eq (s : Finset (Rectangle d)) (x : Point d) :
    overlap (s : Set (Rectangle d)) x =
      ENNReal.ofReal (∑ R ∈ s, (rectangle R).indicator (fun _ => (1 : ℝ)) x) := by
  rw [overlap, Finset.tsum_subtype' s fun R => (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) x,
    ENNReal.ofReal_sum_of_nonneg fun R _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases h : x ∈ rectangle R
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ENNReal.ofReal_one]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]

/-- **The sparse examples** (sharpness of sparse overlap under weak incomparability), `m ≥ 3`:
for incomparable families of the standard grid no exponential power `1/γ` with
`0 < γ < m - 1` holds with one pair of constants. The finite incomparable `1/2`-sparse families
`𝒢_N` of the standard grid have shadows of measure `1` and
`∫_{sh 𝒢_N} [exp(c h_{𝒢_N}^{1/γ}) - 1] → ∞`, since `1/γ > 1/(m - 1)`; the estimate
`∫_{sh 𝒢_N} exp(c h_{𝒢_N}^{1/γ}) ≤ C |sh 𝒢_N| = C` fails for large `N`. -/
theorem incomparable_exponentialLower (hm : 3 ≤ m) (hd : ∀ i, 0 < d i) :
    ∀ γ : ℝ, 0 < γ → γ < (m : ℝ) - 1 → ¬ ∃ c C : ℝ, 0 < c ∧ ∀ E : Set (Rectangle d),
      E ⊆ gridRectangles (standardGrid d) → Incomparable E →
        SparseExponentialBound volume E γ c C := by
  rintro γ hγ0 hγ ⟨c, K, hc, hK⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hγn : γ < n := by
    push_cast at hγ
    linarith
  obtain ⟨F, hF, hlim⟩ := _root_.Zygmund.DyadicFamilies.SparseOverlapSharpness.phiSparseSharpness n (by omega) d hd (standardGrid d)
    (1 / 2) (by norm_num) (by norm_num)
  have hβ : 1 / (n : ℝ) < 1 / γ := one_div_lt_one_div_of_lt hγ0 hγn
  obtain ⟨N, hN2, hNK⟩ := ((eventually_ge_atTop 2).and
    ((hlim c (1 / γ) hc hβ).eventually_gt_atTop (max K 0))).exists
  obtain ⟨hFZ, hFinc, hFsp, hFvol⟩ := hF N hN2
  have hNK' : max K 0 < ∫ x in shadow (F N : Set (Rectangle d)),
      (Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ))
        - 1) := hNK
  have hEG : (F N : Set (Rectangle d)) ⊆ gridRectangles (standardGrid d) := by
    intro R hR i
    obtain ⟨k, hk⟩ := hFZ hR
    exact ⟨_, hk i⟩
  have hest := hK _ hEG hFinc _ subset_rfl hFsp
  rw [hFvol, mul_one] at hest
  -- The real overlap and its exponential integrand.
  have hh0 : ∀ x, 0 ≤ ∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x := fun x =>
    Finset.sum_nonneg fun R _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hpos : ∀ x, 0 ≤ c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ) :=
    fun x => mul_nonneg hc.le (Real.rpow_nonneg (hh0 x) _)
  have hint : ∫⁻ x in shadow (F N : Set (Rectangle d)),
      exp (ENNReal.ofReal c * overlap (F N : Set (Rectangle d)) x ^ (1 / γ)) =
      ∫⁻ x in shadow (F N : Set (Rectangle d)), ENNReal.ofReal
        (Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ))) := by
    refine lintegral_congr fun x => ?_
    rw [overlap_finset_eq, ENNReal.ofReal_rpow_of_nonneg (hh0 x) (by positivity),
      ← ENNReal.ofReal_mul hc.le, Zygmund.RectangleGeometry.exp, EReal.coe_ennreal_ofReal,
      max_eq_left (hpos x), EReal.exp_coe]
  have hmeas : Measurable fun x : Point d =>
      Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ)) - 1 := by
    have hsum : Measurable fun x : Point d =>
        ∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x :=
      Finset.measurable_sum _ fun R _ =>
        measurable_const.indicator (Weighted.measurableSet_rectangle R)
    exact (Real.measurable_exp.comp (measurable_const.mul (hsum.pow_const _))).sub_const 1
  have hnn : ∀ x : Point d, 0 ≤
      Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ)) - 1 :=
    fun x => by
      have h1 := Real.add_one_le_exp (c * (∑ R ∈ F N, (rectangle R).indicator
        (fun _ => (1 : ℝ)) x) ^ (1 / γ))
      linarith [hpos x]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
    hmeas.aestronglyMeasurable] at hNK'
  have hle : ∫⁻ x in shadow (F N : Set (Rectangle d)), ENNReal.ofReal
      (Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ))
        - 1) ≤ ENNReal.ofReal K :=
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by linarith)).trans (hint ▸ hest)
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal'] at h2
  linarith

/-! ### The volume-one family -/

/-- **Strict containment increases volume** (the volume-one rectangle example, first sentence of the
proof). The dyadic rectangles of volume one in a product grid are incomparable: if
`R ⊆ S`, each side of `R` is at most the corresponding side of `S`, and equal products of the
sides force equal sides, hence `R = S`. -/
theorem incomparable_volumeOneRectangles (D : ∀ i, CubeGrid (d i)) :
    Incomparable (volumeOneRectangles D) := by
  intro R hR S hS hRS
  have hb := Signed.bounds_of_rectangle_subset hRS
  have hpos : ∀ (T : Rectangle d) i j, 0 < (T i).upper j - (T i).lower j := fun T i j =>
    sub_pos.2 ((T i).lower_lt_upper j)
  have hlen : ∀ i j, (R i).upper j - (R i).lower j ≤ (S i).upper j - (S i).lower j :=
    fun i j => by linarith [(hb i j).1, (hb i j).2]
  -- The product of the sides of a volume-one rectangle is `1`.
  have hone : ∀ T ∈ volumeOneRectangles D, ∏ i, ∏ j, ((T i).upper j - (T i).lower j) = 1 := by
    intro T hT
    have h := congrArg ENNReal.toReal hT.2
    rw [Continuous.volume_rectangle_eq] at h
    simp only [ENNReal.toReal_prod, ENNReal.toReal_one] at h
    rw [← h]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_ofReal (hpos T i j).le]
  -- Taking logarithms: the sum of the logarithms of the sides vanishes.
  have hlog : ∀ T ∈ volumeOneRectangles D,
      ∑ i, ∑ j, Real.log ((T i).upper j - (T i).lower j) = 0 := by
    intro T hT
    have h := congrArg Real.log (hone T hT)
    rw [Real.log_one, Real.log_prod fun i _ => (Finset.prod_pos fun j _ => hpos T i j).ne'] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => (Real.log_prod fun j _ => (hpos T i j).ne').symm
  have heq : ∀ i j, (R i).upper j - (R i).lower j = (S i).upper j - (S i).lower j := by
    by_contra hne
    push Not at hne
    obtain ⟨i, j, hij⟩ := hne
    have hle : ∀ i j, Real.log ((R i).upper j - (R i).lower j) ≤
        Real.log ((S i).upper j - (S i).lower j) := fun i j =>
      Real.log_le_log (hpos R i j) (hlen i j)
    have hlt : ∑ i, ∑ j, Real.log ((R i).upper j - (R i).lower j) <
        ∑ i, ∑ j, Real.log ((S i).upper j - (S i).lower j) :=
      Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => hle i j)
        ⟨i, Finset.mem_univ _, Finset.sum_lt_sum (fun j _ => hle i j)
          ⟨j, Finset.mem_univ _, Real.log_lt_log (hpos R i j) (lt_of_le_of_ne (hlen i j) hij)⟩⟩
    rw [hlog R hR, hlog S hS] at hlt
    exact lt_irrefl _ hlt
  funext i
  refine Signed.box_eq_of_corners (funext fun j => ?_) (funext fun j => ?_)
  · linarith [(hb i j).1, (hb i j).2, heq i j]
  · linarith [(hb i j).1, (hb i j).2, heq i j]

end DyadicClassesSharpness

/-! ### The witnesses taken as hypotheses -/

/-- **The volume-one lower bound** (the volume-one rectangle example). In the standard
grid, if the family of dyadic rectangles of volume one satisfies the Lebesgue endpoint estimate
the logarithmic endpoint inequality with power `α ≥ 0`, then `α ≥ m - 1`. -/
def VolumeOneEndpointLowerStd : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) → ∀ α C : ℝ, 0 ≤ α →
    FixedFamily.EndpointEstimate volume rectangle (volumeOneRectangles (standardGrid d)) α C →
    (m : ℝ) - 1 ≤ α

/-- **The two-parameter sparse examples of Rey** (see `[Rey, §3.2.2]`). For
`m = 2` and incomparable families of the standard grid, no exponential power `1/γ` with
`0 < γ < 1` holds with one pair of constants. -/
def ReyTwoParameterExponentialLowerStd : Prop :=
  ∀ d : Fin 2 → ℕ, (∀ i, 0 < d i) → ∀ γ : ℝ, 0 < γ → γ < 1 →
    ¬ ∃ c C : ℝ, 0 < c ∧ ∀ E : Set (Rectangle d), E ⊆ gridRectangles (standardGrid d) →
      Incomparable E → SparseExponentialBound volume E γ c C

/-- **The volume-one family in `k + 1` coordinates with the other cubes fixed**. For `1 ≤ k < m` and the families of the standard grid shattering no `k + 1`
coordinates, no endpoint power `0 ≤ α < k` holds with one constant.
-/
def SubsetExclusionEndpointLowerStd : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (k : ℕ), 1 ≤ k → k < m → (∀ i, 0 < d i) → ∀ α : ℝ, 0 ≤ α →
    α < k → ¬ ∃ C : ℝ, ∀ E : Set (Rectangle d), E ⊆ gridRectangles (standardGrid d) →
      _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k → EndpointBound volume E α C

section DyadicClassesSharpnessRows

open LabelCounting

variable {m : ℕ} {d : Fin m → ℕ}

/-! ### The rows -/

/-- **All dyadic rectangles**: fixing no factor (`k = m`), the strong maximal
operator has norm at least `c (p')^m`. -/
theorem lebesgueLowerBounds_allRectangles (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) :
    LebesgueLowerBounds d (fun _ => True) ((m : ℝ) - 1) m m := by
  obtain ⟨hE, hS, hX⟩ := lowerBounds_of_fixedFactors (𝒞 := fun _ => True) hd (k := m)
    (by omega) le_rfl fun _ => trivial
  exact ⟨fun α hα hαm => hE α hα (by linarith), fun β _ hβ => hS β hβ,
    fun γ hγ hγm => hX γ hγ hγm⟩

/-- **Weakly incomparable with mixed signs**: fixing one cube factor leaves the
full `(m - 1)`-parameter maximal operator; the family is weakly incomparable with the signs
`({1}, {2, …, m})`. -/
theorem lebesgueLowerBounds_mixedSigns (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) :
    LebesgueLowerBounds d (fun E => MixedSignsWeaklyIncomparable E)
      ((m : ℝ) - 2) ((m : ℝ) - 1) ((m : ℝ) - 1) := by
  have hk : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hmem : ∀ Q : Rectangle d, MixedSignsWeaklyIncomparable
      {R | R ∈ gridRectangles (standardGrid d) ∧ ∀ i : Fin m, m - 1 ≤ (i : ℕ) → R i = Q i} := by
    intro Q
    refine ⟨{⟨0, by omega⟩}, _root_.Zygmund.DyadicFamilies.EstimateImplications.signedWeaklyIncomparable_of_fixedFactor
      (F := {i : Fin m | m - 1 ≤ (i : ℕ)}) (Q := Q) ?_
      ⟨⟨m - 1, by omega⟩, show m - 1 ≤ m - 1 from le_rfl⟩ (Finset.singleton_nonempty _)
      ⟨⟨m - 1, by omega⟩, ?_⟩⟩
    · intro R hR i hi
      exact hR.2 i hi
    · simp only [Finset.mem_compl, Finset.mem_singleton, Fin.ext_iff]
      omega
  obtain ⟨hE, hS, hX⟩ := lowerBounds_of_fixedFactors
    (𝒞 := fun E => MixedSignsWeaklyIncomparable E) hd (k := m - 1) (by omega) (by omega) hmem
  rw [hk] at hE hS hX
  exact ⟨fun α hα hαm => hE α hα (by linarith), fun β _ hβ => hS β hβ,
    fun γ hγ hγm => hX γ hγ hγm⟩

/-- **At most one sign change in the order `(1, 3, 4, 2)`**: fixing the cube
factors in the coordinates `3, 4` leaves two free factors, with norm at least `c (p')^2`.
This excludes strong powers below `2`, exponential powers `1/γ` with `γ < 2`, and endpoint
powers below `1` (the passage from the endpoint to strong L^p). -/
theorem lebesgueLowerBounds_coupled {d : Fin 4 → ℕ} (hd : ∀ i, 0 < d i) :
    LebesgueLowerBounds d (fun E => ExcludesAlternatingTriples E coupledOrder) 1 2 2 := by
  have hmem : ∀ Q : Rectangle d, ExcludesAlternatingTriples
      {R | R ∈ gridRectangles (standardGrid d) ∧ ∀ i : Fin 4, 2 ≤ (i : ℕ) → R i = Q i}
      coupledOrder := fun Q =>
    _root_.Zygmund.DyadicFamilies.EstimateImplications.coupledWeaklyIncomparable_of_fixedFactor (Q := Q) fun R hR i hi => hR.2 i hi
  obtain ⟨hE, hS, hX⟩ := lowerBounds_of_fixedFactors
    (𝒞 := fun E => ExcludesAlternatingTriples E coupledOrder) hd (k := 2) (by norm_num)
    (by norm_num) hmem
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2] at hE hS hX
  exact ⟨fun α hα hα1 => hE α hα (by linarith), fun β _ hβ => hS β hβ,
    fun γ hγ hγ2 => hX γ hγ hγ2⟩

/-- **No `k + 1` coordinates shattered**, strong and exponential powers:
fixing the cube factors in the last `m - k` coordinates leaves the full `k`-parameter maximal
operator. -/
theorem lowerBounds_excludesOnSubsets (hd : ∀ i, 0 < d i) {k : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    (∀ β : ℝ, β < k → ¬ ∃ C : ℝ, ∀ E : Set (Rectangle d),
      E ⊆ gridRectangles (standardGrid d) → _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k →
        StrongBoundAllExponents volume E β C) ∧
    (∀ γ : ℝ, 0 < γ → γ < k → ¬ ∃ c C : ℝ, 0 < c ∧ ∀ E : Set (Rectangle d),
      E ⊆ gridRectangles (standardGrid d) → _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k →
        SparseExponentialBound volume E γ c C) := by
  obtain ⟨-, hS, hX⟩ := lowerBounds_of_fixedFactors hd hk hkm.le
    (𝒞 := fun E => _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k) fun Q =>
      _root_.Zygmund.DyadicFamilies.EstimateImplications.excludesOnSubsets_of_fixedFactor (Q := Q) fun R hR i hi => hR.2 i hi
  exact ⟨hS, hX⟩

/-- **Incomparable families**. The exponential lower bound is the sparse-overlap sharpness argument for
`m ≥ 3` and the cited examples of Rey for `m = 2`; it gives the strong lower bound by
`strongLower_of_exponentialLower`. The volume-one family is incomparable, so its endpoint
lower bound is an endpoint lower bound for the class. -/
theorem lebesgueLowerBounds_incomparable (hV : VolumeOneEndpointLowerStd)
    (hRey : ReyTwoParameterExponentialLowerStd) (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) :
    LebesgueLowerBounds d (fun E => Incomparable E)
      ((m : ℝ) - 1) ((m : ℝ) - 1) ((m : ℝ) - 1) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hX : ∀ γ : ℝ, 0 < γ → γ < (m : ℝ) - 1 → ¬ ∃ c C : ℝ, 0 < c ∧ ∀ E : Set (Rectangle d),
      E ⊆ gridRectangles (standardGrid d) → Incomparable E →
        SparseExponentialBound volume E γ c C := by
    rcases (show 3 ≤ m ∨ m = 2 by omega) with hm3 | rfl
    · exact incomparable_exponentialLower hm3 hd
    · intro γ hγ hγ1
      exact hRey d hd γ hγ (by norm_num at hγ1; exact hγ1)
  refine ⟨fun α hα hαm ⟨C, hC⟩ => ?_, strongLower_of_exponentialLower hm1 hX, hX⟩
  have hest := hC (volumeOneRectangles (standardGrid d)) (fun R hR => hR.1)
    (incomparable_volumeOneRectangles _)
  have := hV m d hm hd α C hα hest
  linarith

/-- **No `k + 1` coordinates shattered**. The strong and exponential lower
bounds come from fixed factors; the endpoint lower bound is the volume-one family in `k + 1`
coordinates with the other cubes fixed. -/
theorem lebesgueLowerBounds_excludesOnSubsets (hSub : SubsetExclusionEndpointLowerStd)
    (hd : ∀ i, 0 < d i) {k : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    LebesgueLowerBounds d (fun E => _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k) k k k := by
  obtain ⟨hS, hX⟩ := lowerBounds_excludesOnSubsets hd hk hkm
  exact ⟨fun α hα hαk => hSub m d k hk hkm hd α hα hαk, fun β _ hβ => hS β hβ, hX⟩

end DyadicClassesSharpnessRows

/-! ### The volume-one family in `k + 1` coordinates with the other cubes fixed

For the endpoint lower bound of the last row write `m = (k + 1) + n`. The family
consists of the rectangles `R' × Q''`, with `R'` a dyadic rectangle of volume one of the
standard grid in the first `k + 1` coordinates and `Q''` a fixed product of grid cubes in the
last `n`. For `f` on `ℝ^{d'}`, test `F = f ⊗ 1_{Q''}`: the average of `F` over `R' × Q''` is the
average of `f` over `R'`, so `|{M f > λ}| |Q''| ≤ |{M F > λ}|`, and the logarithmic integral of
`F` is that of `f` times `|Q''|`. An endpoint estimate for the family therefore gives the same
estimate for the volume-one family in `k + 1` coordinates, and the volume-one rectangle example forces
power `≥ k`. -/

section VolumeOneSlab

variable {k n : ℕ}

/-- Tonelli's theorem over `A' × A''` in the splitting `x = (x', y)`:
`∫_{A' × A''} G(x') H(y) dx = (∫_{A'} G)(∫_{A''} H)`. -/
theorem setLIntegral_splitPoint_mul {d : Fin (k + n) → ℕ}
    {A' : Set (Point (Continuous.firstDims d))} {A'' : Set (Point (Continuous.lastDims d))}
    {G : Point (Continuous.firstDims d) → ℝ≥0∞} {H : Point (Continuous.lastDims d) → ℝ≥0∞}
    (hG : AEMeasurable G (volume.restrict A')) (hH : AEMeasurable H (volume.restrict A'')) :
    ∫⁻ x in Continuous.splitPoint d ⁻¹' (A' ×ˢ A''),
        G (Continuous.splitPoint d x).1 * H (Continuous.splitPoint d x).2 =
      (∫⁻ y in A', G y) * ∫⁻ z in A'', H z := by
  rw [(Continuous.measurePreserving_splitPoint d).setLIntegral_comp_preimage_emb
      (Continuous.splitPoint d).measurableEmbedding
      (fun w : Point (Continuous.firstDims d) × Point (Continuous.lastDims d) => G w.1 * H w.2),
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact lintegral_prod_mul hG hH

/-- `f ⊗ 1_B` is locally integrable when `f` is and `|B| < ∞`. A compact set lies in
`{x : ‖x'‖ ≤ r}` for some `r`, and `f ⊗ 1_B` is integrable there, since `f` is integrable on the
ball `‖x'‖ ≤ r` and `1_B` is integrable. -/
theorem locallyIntegrable_tensor_indicator {d : Fin (k + n) → ℕ}
    {g : Point (Continuous.firstDims d) → ℝ} (hg : LocallyIntegrable g volume)
    {B : Set (Point (Continuous.lastDims d))} (hB : MeasurableSet B) (hBf : volume B ≠ ⊤) :
    LocallyIntegrable (fun x => g (Continuous.splitPoint d x).1 *
      B.indicator (fun _ => (1 : ℝ)) (Continuous.splitPoint d x).2) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have hsub : K ⊆ Continuous.splitPoint d ⁻¹'
      (Metric.closedBall (0 : Point (Continuous.firstDims d)) r ×ˢ Set.univ) := by
    intro x hx
    refine ⟨?_, Set.mem_univ _⟩
    have hxr : ‖x‖ ≤ r := by simpa using hr hx
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hxr
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr0]
    intro q
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective q
    rw [Continuous.splitPoint_fst]
    exact (norm_le_pi_norm x _).trans hxr
  refine IntegrableOn.mono_set ?_ hsub
  have hG : IntegrableOn (fun w : Point (Continuous.firstDims d) × Point (Continuous.lastDims d) =>
      g w.1 * B.indicator (fun _ => (1 : ℝ)) w.2)
      (Metric.closedBall 0 r ×ˢ Set.univ) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    exact (hg.integrableOn_isCompact (isCompact_closedBall 0 r)).mul_prod
      ((integrable_indicator_iff hB).2 (integrableOn_const hBf))
  exact ((Continuous.measurePreserving_splitPoint d).integrableOn_comp_preimage
    (Continuous.splitPoint d).measurableEmbedding).2 hG

/-- **Transfer to `k` coordinates.** If the rectangles `R' × Q''`, `R' ∈ 𝒱'`, satisfy the
endpoint estimate with power `α` and constant `K`, then so does `𝒱'`. -/
theorem endpointEstimate_of_slab {d : Fin (k + n) → ℕ} {V' : Set (Rectangle (Continuous.firstDims d))}
    {Q'' : Rectangle (Continuous.lastDims d)} {α K : ℝ}
    (hK : EndpointBound volume ((fun R' => Continuous.joinRect d R' Q'') '' V') α K) :
    FixedFamily.EndpointEstimate volume rectangle V' α K := by
  intro f hf lam hlam
  set B := rectangle Q'' with hBdef
  have hB : MeasurableSet B := Weighted.measurableSet_rectangle Q''
  have hB0 : volume B ≠ 0 := Weighted.volume_rectangle_ne_zero Q''
  have hBt : volume B ≠ ⊤ := Weighted.volume_rectangle_ne_top Q''
  have hfm : AEMeasurable f volume := hf.aestronglyMeasurable.aemeasurable
  set F : Point d → ℝ := fun x => f (Continuous.splitPoint d x).1 *
    B.indicator (fun _ => (1 : ℝ)) (Continuous.splitPoint d x).2 with hFdef
  have hF : LocallyIntegrable F volume := locallyIntegrable_tensor_indicator hf hB hBt
  -- `|F(x)| = |f(x')| 1_B(y)`, and the same for any function of `|F|` vanishing at `0`.
  have habs : ∀ (φ : ℝ → ℝ≥0∞), φ 0 = 0 → ∀ x, φ (|F x|) =
      φ (|f (Continuous.splitPoint d x).1|) *
        B.indicator (fun _ => (1 : ℝ≥0∞)) (Continuous.splitPoint d x).2 := by
    intro φ hφ x
    by_cases hx : (Continuous.splitPoint d x).2 ∈ B <;> simp [hFdef, hx, hφ]
  have hfa : ∀ A' : Set (Point (Continuous.firstDims d)),
      AEMeasurable (fun y => ENNReal.ofReal |f y|) (volume.restrict A') := fun A' =>
    (continuous_abs.measurable.comp_aemeasurable hfm).ennreal_ofReal.restrict
  -- The level set of `M f`, times `Q''`, lies in the level set of `M F`: the average of `F`
  -- over `R' × Q''` is the average of `f` over `R'`.
  have hlevel : Continuous.splitPoint d ⁻¹'
      ({x | ENNReal.ofReal lam < Endpoint.Specification.setAverageMaximal volume rectangle V' f x}
        ×ˢ B) ⊆
      {x | ENNReal.ofReal lam < measureMaximal volume
        ((fun R' => Continuous.joinRect d R' Q'') '' V') F x} := by
    rintro x ⟨hx1, hx2⟩
    simp only [Set.mem_ofPred_eq, Endpoint.Specification.setAverageMaximal] at hx1
    simp only [Set.mem_ofPred_eq, measureMaximal, measureAverage]
    obtain ⟨R', hR'⟩ := lt_iSup_iff.1 hx1
    obtain ⟨hR'V, hR'2⟩ := lt_iSup_iff.1 hR'
    obtain ⟨hxR', hlt⟩ := lt_iSup_iff.1 hR'2
    refine hlt.trans_le (le_iSup₂_of_le (Continuous.joinRect d R' Q'') ⟨R', hR'V, rfl⟩
      (le_iSup_of_le ?_ (le_of_eq ?_)))
    · rw [Continuous.rectangle_joinRect]
      exact ⟨hxR', hx2⟩
    · rw [Continuous.rectangle_joinRect, ← hBdef, Continuous.volume_splitPoint_preimage,
        lintegral_congr (habs (fun t => ENNReal.ofReal t) ENNReal.ofReal_zero),
        setLIntegral_splitPoint_mul (hfa _) (measurable_const.indicator hB).aemeasurable,
        lintegral_indicator_const hB, one_mul, Measure.restrict_apply hB, Set.inter_self,
        ENNReal.mul_div_mul_right _ _ hB0 hBt]
  -- The logarithmic integral of `F` is that of `f` times `|Q''|`.
  have hmeasΦ : Measurable fun u : ℝ =>
      ENNReal.ofReal (FixedFamily.logPowerOrlicz α (|u| / lam)) := by
    unfold FixedFamily.logPowerOrlicz
    fun_prop
  have hint : ∫⁻ x, ENNReal.ofReal (|F x| / lam * Real.log (Real.exp 1 + |F x| / lam) ^ α) =
      (∫⁻ y, ENNReal.ofReal (FixedFamily.logPowerOrlicz α (|f y| / lam))) * volume B := by
    have h0 : (fun t : ℝ => ENNReal.ofReal (FixedFamily.logPowerOrlicz α (t / lam))) 0 = 0 := by
      simp [FixedFamily.logPowerOrlicz]
    have h := setLIntegral_splitPoint_mul (d := d) (A' := Set.univ) (A'' := Set.univ)
      (G := fun y => ENNReal.ofReal (FixedFamily.logPowerOrlicz α (|f y| / lam)))
      (H := B.indicator fun _ => (1 : ℝ≥0∞))
      (hmeasΦ.comp_aemeasurable hfm).restrict (measurable_const.indicator hB).aemeasurable
    rw [Set.univ_prod_univ, Set.preimage_univ, Measure.restrict_univ, Measure.restrict_univ,
      Measure.restrict_univ, lintegral_indicator_const hB, one_mul] at h
    rw [← h]
    exact lintegral_congr
      (habs (fun t => ENNReal.ofReal (FixedFamily.logPowerOrlicz α (t / lam))) h0)
  have h := (measure_mono hlevel).trans (hK F hF lam hlam)
  rw [Continuous.volume_splitPoint_preimage, hint] at h
  have h' : volume B * volume {x | ENNReal.ofReal lam <
        Endpoint.Specification.setAverageMaximal volume rectangle V' f x} ≤
      volume B * (ENNReal.ofReal K *
        ∫⁻ y, ENNReal.ofReal (FixedFamily.logPowerOrlicz α (|f y| / lam))) := by
    calc volume B * volume {x | ENNReal.ofReal lam <
          Endpoint.Specification.setAverageMaximal volume rectangle V' f x}
        = volume {x | ENNReal.ofReal lam <
            Endpoint.Specification.setAverageMaximal volume rectangle V' f x} *
            volume B := mul_comm _ _
      _ ≤ ENNReal.ofReal K *
          ((∫⁻ y, ENNReal.ofReal (FixedFamily.logPowerOrlicz α (|f y| / lam))) * volume B) := h
      _ = volume B * (ENNReal.ofReal K *
          ∫⁻ y, ENNReal.ofReal (FixedFamily.logPowerOrlicz α (|f y| / lam))) := by ring
  exact (ENNReal.mul_le_mul_iff_right hB0 hBt).1 h'

/-- The rectangles `R' × Q''` lie in the standard grid when the factors of `Q''` are grid
cubes. -/
theorem slab_subset {d : Fin (k + n) → ℕ} (Q'' : Rectangle (Continuous.lastDims d))
    (hQ : ∀ j, ∃ l : ℤ, Q'' j ∈ (standardGrid d (Fin.natAdd k j)).cubes l) :
    (fun R' => Continuous.joinRect d R' Q'') ''
        volumeOneRectangles (standardGrid (Continuous.firstDims d)) ⊆
      gridRectangles (standardGrid d) := by
  rintro _ ⟨R', hR', rfl⟩ i
  induction i using Fin.addCases with
  | left i =>
    simp only [Continuous.joinRect_castAdd]
    exact hR'.1 i
  | right j =>
    simp only [Continuous.joinRect_natAdd]
    exact hQ j

/-- The rectangles `R' × Q''` shatter no `k + 1` coordinates. A set of `k + 1` coordinates
meeting one of the last `n` coordinates excludes the all-plus pattern there, since the factor
`Q''` is fixed. The only other set is that of the first `k + 1` coordinates; strict containment
in all of them would contain one rectangle of volume one in another, distinct one, but these
are incomparable. -/
theorem excludesOnSubsets_slab {d : Fin (k + 1 + n) → ℕ} (Q'' : Rectangle (Continuous.lastDims d)) :
    _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets ((fun R' => Continuous.joinRect d R' Q'') ''
      volumeOneRectangles (standardGrid (Continuous.firstDims d))) k := by
  intro A hA
  have h10 : (1 : SignType) ≠ 0 := by decide
  refine ⟨fun _ => 1, fun _ _ => h10, ?_⟩
  by_cases hfix : ∃ i ∈ A, k + 1 ≤ (i : ℕ)
  · obtain ⟨i, hiA, hik⟩ := hfix
    refine _root_.Zygmund.DyadicFamilies.EstimateImplications.excludesPattern_of_fixedFactor (F := {i | k + 1 ≤ (i : ℕ)})
      (Q := Continuous.joinRect d (fun _ => default) Q'') ?_ ⟨i, hiA, hik, h10⟩
    rintro _ ⟨R', -, rfl⟩ i hi
    induction i using Fin.addCases with
    | left i =>
      have := i.2
      simp only [Set.mem_ofPred_eq, Fin.val_castAdd] at hi
      omega
    | right j => simp only [Continuous.joinRect_natAdd]
  · push Not at hfix
    -- Every one of the first `k + 1` coordinates lies in `A`.
    have hall : ∀ i : Fin (k + 1), Fin.castAdd n i ∈ A := by
      intro i
      by_contra hi
      have hsub : A.image (fun i : Fin (k + 1 + n) => (i : ℕ)) ⊆
          (Finset.range (k + 1)).erase i := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        refine Finset.mem_erase.2 ⟨fun h => hi ?_, Finset.mem_range.2 (hfix j hj)⟩
        have hj' : j = Fin.castAdd n i := Fin.ext h
        exact hj' ▸ hj
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective,
        Finset.card_erase_of_mem (Finset.mem_range.2 i.2), Finset.card_range, hA] at hcard
      omega
    rintro _ ⟨R', hR', rfl⟩ _ ⟨S', hS', rfl⟩ - h
    have hplus : ∀ i : Fin (k + 1), cubeIco (R' i) ⊂ cubeIco (S' i) := by
      intro i
      have h1 := h _ (hall i)
      simp only [factorSign] at h1
      split_ifs at h1 with h2 h3
      · unfold FactorSSubset at h2
        rwa [Continuous.joinRect_castAdd, Continuous.joinRect_castAdd] at h2
    have hRS : R' = S' := incomparable_volumeOneRectangles _ R' hR' S' hS'
      (_root_.Zygmund.DyadicFamilies.rectangle_subset_iff.2 fun i => _root_.Zygmund.DyadicFamilies.cubeIco_subset_iff.1 (hplus i).subset)
    subst hRS
    exact ssubset_irrefl _ (hplus 0)

end VolumeOneSlab

/-- **The volume-one family in `k + 1` coordinates with the other cubes fixed**, from the volume-one lower bound: write `m = (k + 1) + n`, fix unit grid cubes in the
last `n` coordinates, and transfer an endpoint estimate for the rectangles `R' × Q''` to the
volume-one family in `k + 1` coordinates (`endpointEstimate_of_slab`).
-/
theorem subsetExclusionEndpointLowerStd_of (hV : VolumeOneEndpointLowerStd) :
    SubsetExclusionEndpointLowerStd := by
  intro m d k hk1 hkm hd α hα hαk ⟨C, hC⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = k + 1 + n := ⟨m - (k + 1), by omega⟩
  have hQ : ∀ j : Fin n, ∃ Q : BoxIntegral.Box (Fin (Continuous.lastDims d j)), ∃ l : ℤ,
      Q ∈ (standardGrid d (Fin.natAdd (k + 1) j)).cubes l := fun j => by
    obtain ⟨Q, hQ, -⟩ := (standardGrid d (Fin.natAdd (k + 1) j)).covers 0 0
    exact ⟨Q, 0, hQ⟩
  choose Q'' l hQ'' using hQ
  have hest := hC _ (slab_subset Q'' fun j => ⟨l j, hQ'' j⟩) (excludesOnSubsets_slab Q'')
  have h := hV (k + 1) (Continuous.firstDims d) (by omega) (fun i => hd _) α C hα
    (endpointEstimate_of_slab hest)
  push_cast at h
  linarith

/-- **Sharpness of the table** (the estimates for the dyadic classes), from the
volume-one lower bound, the cited two-parameter examples of Rey and the
volume-one family in `k + 1` coordinates with the other cubes fixed. All other lower bounds
are proved: the fixed-factor families of the lower bound from the free sides and the sparse examples of
the sparse-overlap sharpness argument. -/
theorem dyadicClassesSharpness_of (hV : VolumeOneEndpointLowerStd)
    (hRey : ReyTwoParameterExponentialLowerStd) (hSub : SubsetExclusionEndpointLowerStd) :
    _root_.Zygmund.DyadicFamilies.HalfOpen.DyadicClassesSharpness :=
  ⟨fun _ _ hm hd => ⟨lebesgueLowerBounds_allRectangles hm hd,
    lebesgueLowerBounds_incomparable hV hRey hm hd, lebesgueLowerBounds_mixedSigns hm hd,
    fun _ hk hkm => lebesgueLowerBounds_excludesOnSubsets hSub hd hk hkm⟩,
   fun _ hd => lebesgueLowerBounds_coupled hd⟩

/-- **Sharpness of the table** (the estimates for the dyadic classes), from the
volume-one lower bound and the cited two-parameter examples of Rey;
the endpoint lower bound of the last row is the volume-one family in `k + 1` coordinates with
the other cubes fixed (`subsetExclusionEndpointLowerStd_of`). -/
theorem dyadicClassesSharpness_of_volumeOne (hV : VolumeOneEndpointLowerStd)
    (hRey : ReyTwoParameterExponentialLowerStd) : _root_.Zygmund.DyadicFamilies.HalfOpen.DyadicClassesSharpness :=
  dyadicClassesSharpness_of hV hRey (subsetExclusionEndpointLowerStd_of hV)

end

end Zygmund.DyadicFamilies.HalfOpen
