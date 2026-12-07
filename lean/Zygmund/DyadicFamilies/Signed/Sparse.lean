module

public import Zygmund.DyadicFamilies.Signed.Upper
public import Zygmund.DyadicFamilies.SignedEstimates.RectangleEstimates
public import Zygmund.Weights.ExponentialIntegral

/-!
# Maximal estimates, sparse overlap and small mutual overlap under mixed signs

This module specifies the consequences of the signed label-count route (the maximal and sparse overlap estimates for signed families
and the sparse overlap for mixed signs):

* from the endpoint estimate (the dyadic endpoint under weak incomparability with mixed signs) via the passage from the endpoint to strong L^p,
  the strong estimate with power growth in p′ and the passage from strong L^p to sparse overlap: the strong `L^p(μ)` bound for all `1 < p < ∞`,
  and for every `0 < η ≤ 1` and every `η`-sparse subfamily `𝒢 ⊆ ℰ`, the `L^q(μ)` overlap bounds for `1 ≤ q < ∞` and exponential integrability of
  `(η h_𝒢)^{1/(m-1)}` on `sh(𝒢)`.
* Under the small mutual overlap condition for `m ≥ 3`: the local overlap
  estimate `∑_{I ∈ 𝒢_K(E)} μ(E ∩ I) ≲_μ (K + 1)^{m-2} μ(E)` from the weak incomparability with mixed signs and
  the local overlap bound, followed by the passage from local overlap to L^q with `σ = m - 2` and monotone exhaustion from
  finite subfamilies to arbitrary (countable) `𝒢 ⊆ 𝒟`.

The conditional forms assume `LabelCounting.LabelCountEndpoint`,
`LabelCounting.LocalOverlapWidth` and `LabelCounting.LabelTail` explicitly so that any updated
label-counting estimate can be substituted directly.
-/

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted
open scoped ENNReal

namespace Zygmund.DyadicFamilies.HalfOpen.Signed.Sparse

/-! ## Fixed-family passage from endpoint to strong `L^p` and sparse overlap -/

/-- Strong and sparse overlap bounds from an endpoint estimate.
An endpoint estimate with power `α ≥ 0` and constant `C₀` for a
countable family `E` of finite-`μ`-measure rectangles yields, with constants `c > 0`, `C > 0`
depending only on `α, C₀`:

1. the strong `L^p(μ)` bound `‖M_{E,μ} f‖_{L^p(μ)} ≤ C (p')^{α + 1} ‖f‖_{L^p(μ)}` for all
   `1 < p < ∞`;
2. for every `0 < η ≤ 1` and every `η`-sparse subfamily `G ⊆ E`, the overlap bounds
   `‖h_G‖_{L^q(μ)} ≤ C η⁻¹ q^{α + 1} μ(sh G)^{1/q}` for `1 ≤ q < ∞` and
   `∫_{sh G} exp(c (η h_G)^{1/(α + 1)}) dμ ≤ C μ(sh G)`. -/
public theorem strongAndSparse_of_endpoint (α C₀ : ℝ) (hα : 0 ≤ α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)), IsLocallyFiniteMeasure μ →
        ∀ E : Set (Rectangle d), E.Countable → (∀ R ∈ E, μ (rectangle R) ≠ ⊤) →
          _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate μ rectangle E α C₀ →
          (∀ p : ℝ, 1 < p →
            MaximalBound μ E p (C * (p / (p - 1)) ^ (α + 1))) ∧
          ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
            ∀ G ⊆ E, MeasureSparse μ eta G →
              (∀ q : ℝ, 1 ≤ q →
                eLpNorm (overlap G) (ENNReal.ofReal q) μ ≤
                  ENNReal.ofReal (C * eta⁻¹ * q ^ (α + 1)) * μ (shadow G) ^ (1 / q)) ∧
              ∫⁻ x in shadow G,
                  exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ (1 / (α + 1))) ∂μ ≤
                ENNReal.ofReal C * μ (shadow G) := by
  set β : ℝ := α + 1 with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  obtain ⟨C₁, hC₁⟩ := _root_.Zygmund.DyadicFamilies.FixedFamily.fixedEndpointStrong α C₀ hα
  set B : ℝ := max C₁ 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  obtain ⟨c, hc, Ce, hCe⟩ := _root_.Zygmund.DyadicFamilies.FixedFamily.exists_lintegral_exp_le_of_eLpNorm_le hβ B
  set C : ℝ := max (B * 2 ^ β) (max Ce 1) with hCdef
  have h2β : 1 ≤ (2 : ℝ) ^ β := Real.one_le_rpow (by norm_num) hβ.le
  have hBC : B * 2 ^ β ≤ C := le_max_left _ _
  have hC1 : 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCeC : Ce ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC' : B ≤ C := le_trans (le_mul_of_one_le_right (by linarith) h2β) hBC
  refine ⟨c, C, hc, lt_of_lt_of_le zero_lt_one hC1, ?_⟩
  intro m d μ hloc E hEc hEfin hend
  have hE : ∀ R ∈ E, MeasurableSet (rectangle R) ∧ μ (rectangle R) ≠ ⊤ :=
    fun R hR => ⟨Zygmund.Endpoint.measurableSet_rectangle R, hEfin R hR⟩
  have hexh : _root_.Zygmund.DyadicFamilies.FixedFamily.FiniteExhaustion μ rectangle E :=
    _root_.Zygmund.DyadicFamilies.FixedFamily.finiteExhaustion_of_countable hEc
  have hstrong₁ := hC₁ m d μ rectangle E hloc hE hexh hend
  have hstrong : _root_.Zygmund.DyadicFamilies.FixedFamily.StrongEstimate μ rectangle E β B :=
    fun p hp1 hp2 => _root_.Zygmund.DyadicFamilies.Signed.strongBound_mono (hstrong₁ p hp1 hp2)
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _))
  refine ⟨fun p hp => ?_, fun eta heta heta1 G hGE hsp => ?_⟩
  · show _root_.Zygmund.DyadicFamilies.FixedFamily.StrongBound μ rectangle E p (C * (p / (p - 1)) ^ β)
    have hp' : 1 ≤ p / (p - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hpβ : 1 ≤ (p / (p - 1)) ^ β := Real.one_le_rpow hp' hβ.le
    rcases le_or_gt p 2 with hp2 | hp2
    · exact _root_.Zygmund.DyadicFamilies.Signed.strongBound_mono (hstrong p hp hp2)
        (mul_le_mul_of_nonneg_right hBC' (by linarith))
    · have h2 := hstrong 2 one_lt_two le_rfl
      have h22 : (2 : ℝ) / (2 - 1) = 2 := by norm_num
      rw [h22] at h2
      have hA1 : 1 ≤ B * 2 ^ β := one_le_mul_of_one_le_of_one_le hB1 h2β
      have hpow := (_root_.Zygmund.DyadicFamilies.FixedFamily.fixedPower m d μ rectangle E p (B * 2 ^ β)
        hp2 (by linarith)).2 h2
      refine _root_.Zygmund.DyadicFamilies.Signed.strongBound_mono hpow ?_
      calc (B * 2 ^ β) ^ (2 / p) ≤ (B * 2 ^ β) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hA1 (by rw [div_le_one (by linarith)]; linarith)
        _ = B * 2 ^ β := Real.rpow_one _
        _ ≤ C := hBC
        _ ≤ C * (p / (p - 1)) ^ β := le_mul_of_one_le_right (by linarith) hpβ
  · have hGc : G.Countable := hEc.mono hGE
    have hmom := _root_.Zygmund.DyadicFamilies.FixedFamily.fixedStrongOverlap β B hβ m d μ rectangle E hloc
      hE hexh hstrong eta heta heta1
    have hG2 : ∀ q : ℝ, 2 ≤ q →
        eLpNorm (fun x => ENNReal.ofReal eta * overlap G x) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (B * q ^ β) * μ (shadow G) ^ (1 / q) := by
      intro q hq
      refine _root_.Zygmund.DyadicFamilies.Signed.eLpNorm_mul_overlap_le_of_finite hGc (by linarith) _ _ fun F hF => ?_
      obtain ⟨E', hE', hdisj⟩ := hsp
      exact hmom (↑F) (hF.trans hGE) F.finite_toSet
        ⟨E', fun R hR => hE' R (hF hR), hdisj.mono hF⟩ q hq
    have hηc0 : ENNReal.ofReal eta ≠ 0 := by simpa using heta
    have hmeas : Measurable (overlap G) := Zygmund.Endpoint.measurable_overlap hGc
    have hH : ∀ q : ℝ, 2 ≤ q → eLpNorm (overlap G) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (eta⁻¹ * (B * q ^ β)) * μ (shadow G) ^ (1 / q) := by
      intro q hq
      have h := _root_.Zygmund.DyadicFamilies.Signed.eLpNorm_le_of_const_mul hmeas.aemeasurable (by linarith) hηc0
        ENNReal.ofReal_ne_top (hG2 q hq)
      rwa [← ENNReal.ofReal_inv_of_pos heta, ← ENNReal.ofReal_mul (inv_nonneg.2 heta.le)] at h
    refine ⟨fun q hq1 => ?_, ?_⟩
    · have hqβ : 1 ≤ q ^ β := Real.one_le_rpow hq1 hβ.le
      rcases le_or_gt 2 q with hq2 | hq2
      · refine (hH q hq2).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        rw [show eta⁻¹ * (B * q ^ β) = B * (eta⁻¹ * q ^ β) by ring,
          show C * eta⁻¹ * q ^ β = C * (eta⁻¹ * q ^ β) by ring]
        exact mul_le_mul_of_nonneg_right hBC' (by positivity)
      · have h2 := hH 2 le_rfl
        rw [show ENNReal.ofReal 2 = 2 by norm_num] at h2
        refine (_root_.Zygmund.DyadicFamilies.Signed.eLpNorm_le_of_eLpNorm_two_le hmeas.aemeasurable
          (fun x hx => _root_.Zygmund.DyadicFamilies.FixedFamily.setOverlap_eq_zero_of_notMem hx)
          hq1 hq2.le h2).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        calc eta⁻¹ * (B * 2 ^ β) = (B * 2 ^ β) * eta⁻¹ := by ring
          _ ≤ C * eta⁻¹ := mul_le_mul_of_nonneg_right hBC (by positivity)
          _ ≤ C * eta⁻¹ * q ^ β := le_mul_of_one_le_right (by positivity) hqβ
    · by_cases htop : μ (shadow G) = ⊤
      · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne']
        exact le_top
      · have huniv : (μ.restrict (shadow G)) Set.univ = μ (shadow G) :=
            Measure.restrict_apply_univ _
        have h := hCe (μ.restrict (shadow G))
          (fun x => ENNReal.ofReal eta * overlap G x) (by rw [huniv]; exact htop)
          (hmeas.const_mul _).aemeasurable (fun q hq => by
            rw [huniv]
            exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hG2 q hq))
        rw [huniv] at h
        exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCeC) le_rfl)

/-! ## Maximal estimates and sparse overlap (the maximal and sparse overlap estimates for signed families) -/

/-- **Maximal estimates and sparse overlap** (the maximal and sparse overlap estimates for signed families), parameterized by
`LabelCountEndpoint`: for `m ≥ 2`, `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`, and `E ⊆ 𝒟` weakly
incomparable with mixed signs, `M_{E,μ}` has strong power `m - 1` for all `1 < p < ∞`, and every
`η`-sparse subfamily `G ⊆ E` (`0 < η ≤ 1`) satisfies the `L^q(μ)` (`1 ≤ q < ∞`) and exponential
overlap bounds with constants `c > 0`, `C > 0` depending only on `m, d, s, A`. -/
public theorem signedMaximalOverlap_of_countTheorem {m : ℕ} (d : Fin m → ℕ)
    (hcount : _root_.Zygmund.DyadicFamilies.LabelCounting.LabelCountEndpoint d)
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ w : Point d → ℝ, IsWeight w →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m)),
          E ⊆ gridRectangles D → _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P →
          (∀ p : ℝ, 1 < p →
            MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ ((m : ℝ) - 1))) ∧
          ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
            ∀ G ⊆ E, MeasureSparse (weightedMeasure w) eta G →
              (∀ q : ℝ, 1 ≤ q →
                eLpNorm (overlap G) (ENNReal.ofReal q) (weightedMeasure w) ≤
                  ENNReal.ofReal (C * eta⁻¹ * q ^ ((m : ℝ) - 1)) *
                    weightedMeasure w (shadow G) ^ (1 / q)) ∧
              ∫⁻ x in shadow G,
                  exp (ENNReal.ofReal c *
                    (ENNReal.ofReal eta * overlap G x) ^ (1 / ((m : ℝ) - 1)))
                  ∂(weightedMeasure w) ≤
                ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  have hα : (0 : ℝ) ≤ (m : ℝ) - 2 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨C₀, hC₀⟩ := Upper.signedDyadic_of_countTheorem d hcount hm hd s hs A
  obtain ⟨c, C, hc, hC, hmain⟩ := strongAndSparse_of_endpoint ((m : ℝ) - 2) C₀ hα
  have hα1 : (m : ℝ) - 2 + 1 = (m : ℝ) - 1 := by ring
  rw [hα1] at hmain
  refine ⟨c, C, hc, hC, fun w hw hchar D E P hE hP => ?_⟩
  exact hmain (weightedMeasure w) (_root_.Zygmund.DyadicFamilies.Signed.isLocallyFiniteMeasure_weightedMeasure_of hw.2) E
    ((gridRectangles_countable D).mono hE)
    (fun R _ => _root_.Zygmund.DyadicFamilies.Signed.weightedMeasure_rectangle_ne_top_of hw.2 R)
    (hC₀ w hw hchar D E P hE hP)

/-- **Maximal estimates and sparse overlap** (the maximal and sparse overlap estimates for signed families), unconditional for
all `m ≥ 2` via the dyadic endpoint under weak incomparability with mixed signs, the passage from the endpoint to strong L^p and the passage from strong L^p to sparse overlap,
with the exact sparse quantifiers over `0 < η ≤ 1` and `η`-sparse `G ⊆ E`. -/
public theorem signedMaximalOverlap {m : ℕ} (d : Fin m → ℕ)
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ w : Point d → ℝ, IsWeight w →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m)),
          E ⊆ gridRectangles D → _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P →
          (∀ p : ℝ, 1 < p →
            MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ ((m : ℝ) - 1))) ∧
          ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
            ∀ G ⊆ E, MeasureSparse (weightedMeasure w) eta G →
              (∀ q : ℝ, 1 ≤ q →
                eLpNorm (overlap G) (ENNReal.ofReal q) (weightedMeasure w) ≤
                  ENNReal.ofReal (C * eta⁻¹ * q ^ ((m : ℝ) - 1)) *
                    weightedMeasure w (shadow G) ^ (1 / q)) ∧
              ∫⁻ x in shadow G,
                  exp (ENNReal.ofReal c *
                    (ENNReal.ofReal eta * overlap G x) ^ (1 / ((m : ℝ) - 1)))
                  ∂(weightedMeasure w) ≤
                ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  exact signedMaximalOverlap_of_countTheorem d (_root_.Zygmund.DyadicFamilies.LabelCounting.labelCountEndpoint d)
    hm hd s hs A

/-- **Maximal estimates and sparse overlap** (the maximal and sparse overlap estimates for signed families), with single
constants `c > 0`, `C > 0` depending only on `m`, the total dimension `∑ i, d i`, `s` and `A`. -/
public theorem signedMaximalOverlap_uniform (m : ℕ) (hm : 2 ≤ m) (totalDim : ℕ)
    (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
        ∀ w : Point d → ℝ, IsWeight w →
          rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m)),
            E ⊆ gridRectangles D → _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P →
            (∀ p : ℝ, 1 < p →
              MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ ((m : ℝ) - 1))) ∧
            ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
              ∀ G ⊆ E, MeasureSparse (weightedMeasure w) eta G →
                (∀ q : ℝ, 1 ≤ q →
                  eLpNorm (overlap G) (ENNReal.ofReal q) (weightedMeasure w) ≤
                    ENNReal.ofReal (C * eta⁻¹ * q ^ ((m : ℝ) - 1)) *
                      weightedMeasure w (shadow G) ^ (1 / q)) ∧
                ∫⁻ x in shadow G,
                    exp (ENNReal.ofReal c *
                      (ENNReal.ofReal eta * overlap G x) ^ (1 / ((m : ℝ) - 1)))
                    ∂(weightedMeasure w) ≤
                  ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  classical
  let posDims : Finset (Fin m → ℕ) :=
    (_root_.Zygmund.DyadicFamilies.Slicing.boundedDims m totalDim).filter fun d => ∀ i, 0 < d i
  by_cases hne : posDims.Nonempty
  · have hex : ∀ d : Fin m → ℕ, ∃ p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
        ((∀ i, 0 < d i) →
          ∀ w : Point d → ℝ, IsWeight w →
            rectangularCharacteristic s w ≤ ENNReal.ofReal A →
            ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m)),
              E ⊆ gridRectangles D → _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P →
              (∀ r : ℝ, 1 < r →
                MaximalBound (weightedMeasure w) E r (p.2 * (r / (r - 1)) ^ ((m : ℝ) - 1))) ∧
              ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
                ∀ G ⊆ E, MeasureSparse (weightedMeasure w) eta G →
                  (∀ q : ℝ, 1 ≤ q →
                    eLpNorm (overlap G) (ENNReal.ofReal q) (weightedMeasure w) ≤
                      ENNReal.ofReal (p.2 * eta⁻¹ * q ^ ((m : ℝ) - 1)) *
                        weightedMeasure w (shadow G) ^ (1 / q)) ∧
                  ∫⁻ x in shadow G,
                      exp (ENNReal.ofReal p.1 *
                        (ENNReal.ofReal eta * overlap G x) ^ (1 / ((m : ℝ) - 1)))
                      ∂(weightedMeasure w) ≤
                    ENNReal.ofReal p.2 * weightedMeasure w (shadow G)) := by
      intro d
      by_cases hd : ∀ i, 0 < d i
      · obtain ⟨c, C, hc, hC, h⟩ := signedMaximalOverlap d hm hd s hs A
        exact ⟨(c, C), hc, hC, fun _ => h⟩
      · exact ⟨(1, 1), one_pos, one_pos, fun h => absurd h hd⟩
    choose f hf1 hf2 hf using hex
    set c : ℝ := posDims.inf' hne fun d => (f d).1
    set C : ℝ := posDims.sup' hne fun d => (f d).2
    have hc : 0 < c := (Finset.lt_inf'_iff hne).2 fun d _ => hf1 d
    have hC : 0 < C := by
      obtain ⟨d₀, hd₀⟩ := hne
      exact lt_of_lt_of_le (hf2 d₀) (Finset.le_sup' (fun d => (f d).2) hd₀)
    refine ⟨c, C, hc, hC, fun d hd hsum w hw hchar D E P hE hP => ?_⟩
    have hdmem : d ∈ posDims :=
      Finset.mem_filter.2 ⟨_root_.Zygmund.DyadicFamilies.Slicing.mem_boundedDims_of_sum hsum, hd⟩
    have hcle : c ≤ (f d).1 := Finset.inf'_le (fun d => (f d).1) hdmem
    have hCle : (f d).2 ≤ C := Finset.le_sup' (fun d => (f d).2) hdmem
    have hspec := hf d hd w hw hchar D E P hE hP
    refine ⟨fun r hr => ?_, fun eta heta heta1 G hGE hsp => ?_⟩
    · refine _root_.Zygmund.DyadicFamilies.Signed.strongBound_mono (hspec.1 r hr) ?_
      exact mul_le_mul_of_nonneg_right hCle
        (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
    · obtain ⟨hmom, hexp⟩ := hspec.2 eta heta heta1 G hGE hsp
      refine ⟨fun q hq => (hmom q hq).trans
          (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl), ?_⟩
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCle (inv_nonneg.2 heta.le))
          (Real.rpow_nonneg (by linarith) _)
      · refine le_trans (lintegral_mono fun x =>
            exp_monotone_ennreal (mul_le_mul' (ENNReal.ofReal_le_ofReal hcle) le_rfl))
          (hexp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCle) le_rfl))
  · refine ⟨1, 1, one_pos, one_pos, fun d hd hsum => ?_⟩
    exact absurd ⟨d, Finset.mem_filter.2 ⟨_root_.Zygmund.DyadicFamilies.Slicing.mem_boundedDims_of_sum hsum, hd⟩⟩ hne

/-! ## Small mutual overlap (the sparse overlap for mixed signs) -/

/-- Small mutual overlap (the small mutual overlap condition) passes to subfamilies. -/
public theorem smallOverlap_mono {m : ℕ} {d : Fin m → ℕ} {ρ : ℝ}
    {F G : Set (Rectangle d)} (hG : _root_.Zygmund.DyadicFamilies.LabelCounting.SmallOverlap ρ G) (hFG : F ⊆ G) :
    _root_.Zygmund.DyadicFamilies.LabelCounting.SmallOverlap ρ F := by
  intro I hI
  refine (measure_mono (Set.inter_subset_inter_right _ ?_)).trans (hG I (hFG hI))
  exact Zygmund.Endpoint.shadow_mono (Set.sdiff_subset_sdiff_left hFG)

/-- The local overlap step in the proof of the sparse overlap for mixed signs: combining the weak incomparability with mixed signs
with the local overlap bound (`LocalOverlapWidth`) gives
`∑_{I ∈ 𝒢_K(E)} μ(E ∩ I) ≤ B₁ (K + 1)^{m - 2} μ(E)` for every `K ≥ 0` and measurable `E` of
finite `μ`-measure. -/
public theorem signedLocalOverlap_of_localOverlapWidth {m : ℕ} (d : Fin m → ℕ)
    (hloc : _root_.Zygmund.DyadicFamilies.LabelCounting.LocalOverlapWidth d)
    (hm : 3 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ B₁ : ℝ, 0 ≤ B₁ ∧
      ∀ w : Point d → ℝ, IsWeight w →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ (D : ∀ i, CubeGrid (d i)) (G : Finset (Rectangle d)) (P : Finset (Fin m)),
          (G : Set (Rectangle d)) ⊆ gridRectangles D →
          _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable (G : Set (Rectangle d)) P →
          _root_.Zygmund.DyadicFamilies.LabelCounting.SmallOverlap ρ (G : Set (Rectangle d)) →
          ∀ E : Set (Point d), MeasurableSet E → weightedMeasure w E < ⊤ →
          ∀ K : ℝ, 0 ≤ K →
            ∑ I ∈ _root_.Zygmund.DyadicFamilies.LabelCounting.densityFamily (weightedMeasure w) E K G,
              weightedMeasure w (E ∩ rectangle I) ≤
              ENNReal.ofReal (B₁ * (K + 1) ^ ((m : ℝ) - 2)) * weightedMeasure w E := by
  obtain ⟨ρ, hρ0, hρ12, Cμ, C₁, hloc'⟩ := hloc (by omega) hd s hs A
  have hcast : (m : ℝ) - 2 = ((m - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]
    norm_num
  set B₁ : ℝ := max C₁ 0 * (2 * max Cμ 0 + 1) ^ (m - 2) with hB₁
  have hB₁0 : 0 ≤ B₁ := mul_nonneg (le_max_right _ _) (by positivity)
  refine ⟨ρ, hρ0, hρ12, B₁, hB₁0, fun w hw hchar D G P hGD hP hov E hE hEf K hK => ?_⟩
  refine (hloc' w hw hchar D (G : Set (Rectangle d)) hGD G subset_rfl E hE hEf K hK hov).trans
    (mul_le_mul' ?_ le_rfl)
  have hW := _root_.Zygmund.DyadicFamilies.Signed.signedWidthCount d D (G : Set (Rectangle d)) P hGD hP ⌊Cμ * (K + 1)⌋₊
  have hWr : (_root_.Zygmund.DyadicFamilies.LabelCounting.widthCount (G : Set (Rectangle d)) ⌊Cμ * (K + 1)⌋₊ : ℝ) ≤
      (2 * max Cμ 0 + 1) ^ (m - 2) * (K + 1) ^ (m - 2) := by
    calc (_root_.Zygmund.DyadicFamilies.LabelCounting.widthCount (G : Set (Rectangle d)) ⌊Cμ * (K + 1)⌋₊ : ℝ)
        ≤ (((2 * ⌊Cμ * (K + 1)⌋₊ + 1) ^ (m - 2) : ℕ) : ℝ) := by exact_mod_cast hW
      _ = ((2 * ⌊Cμ * (K + 1)⌋₊ + 1 : ℕ) : ℝ) ^ (m - 2) := Nat.cast_pow _ _
      _ ≤ _ := _root_.Zygmund.DyadicFamilies.Signed.floor_two_mul_add_one_pow_le hK (m - 2)
  calc ENNReal.ofReal C₁ *
        (_root_.Zygmund.DyadicFamilies.LabelCounting.widthCount (G : Set (Rectangle d)) ⌊Cμ * (K + 1)⌋₊ : ℝ≥0∞)
      ≤ ENNReal.ofReal (max C₁ 0) *
          ENNReal.ofReal
            (_root_.Zygmund.DyadicFamilies.LabelCounting.widthCount (G : Set (Rectangle d)) ⌊Cμ * (K + 1)⌋₊ : ℝ) := by
        rw [ENNReal.ofReal_natCast]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
    _ = ENNReal.ofReal (max C₁ 0 *
          (_root_.Zygmund.DyadicFamilies.LabelCounting.widthCount (G : Set (Rectangle d)) ⌊Cμ * (K + 1)⌋₊ : ℝ)) :=
        (ENNReal.ofReal_mul (le_max_right _ _)).symm
    _ ≤ ENNReal.ofReal (B₁ * (K + 1) ^ ((m : ℝ) - 2)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hB₁, hcast, Real.rpow_natCast, mul_assoc]
        exact mul_le_mul_of_nonneg_left hWr (le_max_right _ _)

/-- **Small mutual overlap** (the sparse overlap for mixed signs) for finite families, parameterized by
`LocalOverlapWidth` (the local overlap bound) and `LabelTail` (the passage from local overlap to L^q). -/
public theorem signedOverlap_finset_of_localWidth_labelTail {m : ℕ} (d : Fin m → ℕ)
    (hloc : _root_.Zygmund.DyadicFamilies.LabelCounting.LocalOverlapWidth d)
    (htail : _root_.Zygmund.DyadicFamilies.LabelCounting.LabelTail d)
    (hm : 3 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
      ∀ w : Point d → ℝ, IsWeight w →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ (D : ∀ i, CubeGrid (d i)) (G : Finset (Rectangle d)) (P : Finset (Fin m)),
          (G : Set (Rectangle d)) ⊆ gridRectangles D →
          _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable (G : Set (Rectangle d)) P →
          _root_.Zygmund.DyadicFamilies.LabelCounting.SmallOverlap ρ (G : Set (Rectangle d)) →
          (∀ t : ℝ, 0 < t →
            weightedMeasure w {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} ≤
              ENNReal.ofReal (C * Real.exp (-a * t ^ (1 / ((m : ℝ) - 2)))) *
                weightedMeasure w (shadow (G : Set (Rectangle d)))) ∧
          ∫⁻ x in shadow (G : Set (Rectangle d)),
              exp (ENNReal.ofReal c * overlap (G : Set (Rectangle d)) x ^ (1 / ((m : ℝ) - 2)))
              ∂(weightedMeasure w) ≤
            ENNReal.ofReal C * weightedMeasure w (shadow (G : Set (Rectangle d))) := by
  obtain ⟨ρ, hρ0, hρ12, B₁, _, hlocal⟩ :=
    signedLocalOverlap_of_localOverlapWidth d hloc hm hd s hs A
  have hσ0 : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨a, c, C, ha, hc, hT⟩ :=
    htail (by omega) hd s hs A ρ B₁ ((m : ℝ) - 2) hρ0 (by linarith) hσ0.le
  set C' : ℝ := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCC' : C ≤ C' := le_max_left _ _
  refine ⟨ρ, hρ0, hρ12, a, c, C', ha, hc, hC'pos, fun w hw hchar D G P hGD hP hov => ?_⟩
  obtain ⟨htailG, hexpG⟩ :=
    (hT w hw hchar D G hGD (Or.inl hov)
      (fun S hS hSf K hK => hlocal w hw hchar D G P hGD hP hov S hS hSf K hK)).1 hσ0
  refine ⟨fun t ht => (htailG t ht).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl),
    hexpG.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCC') le_rfl)⟩
  exact mul_le_mul_of_nonneg_right hCC' (Real.exp_pos _).le

/-- Monotone exhaustion of the exponential tail and exponential integral bounds from all finite
subfamilies `F ⊆ G` to a countable family `G`. -/
public theorem tailAndExp_of_finset {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) {G : Set (Rectangle d)} (hG : G.Countable)
    {σ a c C : ℝ} (hσ : 0 < σ) (hc : 0 < c)
    (h : ∀ F : Finset (Rectangle d), (F : Set (Rectangle d)) ⊆ G →
      (∀ t : ℝ, 0 < t →
        μ {x | ENNReal.ofReal t < overlap (F : Set (Rectangle d)) x} ≤
          ENNReal.ofReal (C * Real.exp (-a * t ^ (1 / σ))) *
            μ (shadow (F : Set (Rectangle d)))) ∧
      ∫⁻ x in shadow (F : Set (Rectangle d)),
          exp (ENNReal.ofReal c * overlap (F : Set (Rectangle d)) x ^ (1 / σ)) ∂μ ≤
        ENNReal.ofReal C * μ (shadow (F : Set (Rectangle d)))) :
    (∀ t : ℝ, 0 < t →
      μ {x | ENNReal.ofReal t < overlap G x} ≤
        ENNReal.ofReal (C * Real.exp (-a * t ^ (1 / σ))) * μ (shadow G)) ∧
    ∫⁻ x in shadow G, exp (ENNReal.ofReal c * overlap G x ^ (1 / σ)) ∂μ ≤
      ENNReal.ofReal C * μ (shadow G) := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | hGne
  · simpa using h ∅ (by simp)
  obtain ⟨e, rfl⟩ := hG.exists_eq_range hGne
  let Fn : ℕ → Finset (Rectangle d) := fun N => (Finset.range (N + 1)).image e
  have hFsub : ∀ N, (Fn N : Set (Rectangle d)) ⊆ Set.range e := by
    intro N R hR
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hR
    exact ⟨k, rfl⟩
  have hFmono : Monotone Fn := by
    intro N N' hNN' R hR
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hR
    exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hk)
      (Nat.add_le_add_right hNN' 1)), rfl⟩
  have hshMono : Monotone fun N => shadow (Fn N : Set (Rectangle d)) :=
    fun _ _ hNN' => Zygmund.Endpoint.shadow_mono (Finset.coe_subset.2 (hFmono hNN'))
  have hshUnion : shadow (Set.range e) = ⋃ N, shadow (Fn N : Set (Rectangle d)) := by
    ext x
    simp only [shadow, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨R, ⟨k, rfl⟩, hx⟩
      exact ⟨k, e k, Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), rfl⟩, hx⟩
    · rintro ⟨N, R, hR, hx⟩
      exact ⟨R, hFsub N hR, hx⟩
  have hovMono : Monotone fun N x => overlap (Fn N : Set (Rectangle d)) x := by
    intro N N' hNN' x
    dsimp only
    rw [Zygmund.Endpoint.overlap_finset, Zygmund.Endpoint.overlap_finset]
    exact Finset.sum_le_sum_of_subset (hFmono hNN')
  have hovEq : ∀ x, overlap (Set.range e) x = ⨆ N, overlap (Fn N : Set (Rectangle d)) x := by
    intro x
    rw [Zygmund.Endpoint.overlap_eq_iSup]
    refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun N => ?_)
    · have hpre : ∀ a : Set.range e, ∃ k : ℕ, e k = a.1 := fun a => a.2
      choose idx hidx using hpre
      let N := s.sup idx
      refine le_iSup_of_le N ?_
      rw [Zygmund.Endpoint.overlap_finset, Zygmund.Endpoint.overlap_finset]
      refine Finset.sum_le_sum_of_subset fun R hR => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hR
      exact Finset.mem_image.2 ⟨idx a,
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := idx) ha)), hidx a⟩
    · let s : Finset (Set.range e) := (Finset.range (N + 1)).image fun k => ⟨e k, k, rfl⟩
      refine le_iSup_of_le s ?_
      have hmap : s.map (Function.Embedding.subtype (· ∈ Set.range e)) = Fn N := by
        ext R
        constructor
        · intro hR
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hR
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
          exact Finset.mem_image.2 ⟨k, hk, rfl⟩
        · intro hR
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hR
          exact Finset.mem_map.2 ⟨⟨e k, k, rfl⟩, Finset.mem_image.2 ⟨k, hk, rfl⟩, rfl⟩
      rw [hmap]
  constructor
  · intro t ht
    have hlevMono : Monotone fun N =>
        {x | ENNReal.ofReal t < overlap (Fn N : Set (Rectangle d)) x} :=
      fun _ _ hNN' _ hx => lt_of_lt_of_le hx (hovMono hNN' _)
    have hlevUnion : {x | ENNReal.ofReal t < overlap (Set.range e) x} =
        ⋃ N, {x | ENNReal.ofReal t < overlap (Fn N : Set (Rectangle d)) x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hovEq x, lt_iSup_iff]
    rw [hlevUnion, hlevMono.measure_iUnion]
    exact iSup_le fun N => ((h (Fn N) (hFsub N)).1 t ht).trans
      (mul_le_mul' le_rfl (measure_mono (Zygmund.Endpoint.shadow_mono (hFsub N))))
  · have hadd : ∀ f : ℕ → ℝ≥0∞, (1 : ℝ≥0∞) + ⨆ N, f N = ⨆ N, (1 + f N) := fun f => by
      set M : ℝ≥0∞ := ⨆ N, ((1 : ℝ≥0∞) + f N)
      have h1M : (1 : ℝ≥0∞) ≤ M := le_trans le_self_add (le_iSup (fun k => (1 : ℝ≥0∞) + f k) 0)
      refine le_antisymm ?_ (iSup_le fun N => add_le_add le_rfl (le_iSup f N))
      have hle : ⨆ N, f N ≤ M - 1 := iSup_le fun N => by
        have hN : (1 : ℝ≥0∞) + f N ≤ 1 + (M - 1) := by
          rw [add_tsub_cancel_of_le h1M]
          exact le_iSup (fun k => (1 : ℝ≥0∞) + f k) N
        exact (ENNReal.add_le_add_iff_left (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).1 hN
      calc (1 : ℝ≥0∞) + ⨆ N, f N ≤ 1 + (M - 1) := add_le_add le_rfl hle
        _ = M := add_tsub_cancel_of_le h1M
    have hexp_iSup : ∀ b : ℕ → ℝ≥0∞, Monotone b →
        exp (ENNReal.ofReal c * ⨆ N, b N) = ⨆ N, exp (ENNReal.ofReal c * b N) := by
      intro b hb
      simp_rw [exp_ofReal_mul_eq hc]
      rw [← hadd]
      congr 1
      set φ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (c * Real.exp (c * s))
      have hφm : Measurable φ := by
        have hcont : Continuous fun s : ℝ => c * Real.exp (c * s) := by fun_prop
        exact hcont.measurable.ennreal_ofReal
      have hindMono : Monotone fun N s => {s : ℝ | ENNReal.ofReal s < b N}.indicator φ s := by
        intro N N' hNN' s
        dsimp only
        by_cases hs : s ∈ {t : ℝ | ENNReal.ofReal t < b N}
        · have hs' : s ∈ {t : ℝ | ENNReal.ofReal t < b N'} := lt_of_lt_of_le hs (hb hNN')
          rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
        · rw [Set.indicator_of_notMem hs]
          exact bot_le
      have hindEq : ∀ s : ℝ, {s : ℝ | ENNReal.ofReal s < ⨆ N, b N}.indicator φ s =
          ⨆ N, {s : ℝ | ENNReal.ofReal s < b N}.indicator φ s := by
        intro s
        by_cases hs : s ∈ {t : ℝ | ENNReal.ofReal t < ⨆ N, b N}
        · rw [Set.indicator_of_mem hs]
          obtain ⟨N₀, hN₀⟩ := lt_iSup_iff.1 (Set.mem_ofPred.1 hs)
          have hN₀' : s ∈ {t : ℝ | ENNReal.ofReal t < b N₀} := hN₀
          refine le_antisymm (le_iSup_of_le N₀ (by rw [Set.indicator_of_mem hN₀']))
            (iSup_le fun N => ?_)
          by_cases hN : s ∈ {t : ℝ | ENNReal.ofReal t < b N}
          · rw [Set.indicator_of_mem hN]
          · rw [Set.indicator_of_notMem hN]; exact bot_le
        · rw [Set.indicator_of_notMem hs]
          refine le_antisymm bot_le (iSup_le fun N => ?_)
          have hN : s ∉ {t : ℝ | ENNReal.ofReal t < b N} :=
            fun hlt => hs (lt_of_lt_of_le hlt (le_iSup b N))
          rw [Set.indicator_of_notMem hN]
      rw [lintegral_congr hindEq]
      exact lintegral_iSup
        (fun N => hφm.indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const))
        hindMono
    have hσ' : 0 < 1 / σ := one_div_pos.2 hσ
    let g : ℕ → Point d → ℝ≥0∞ := fun N =>
      (shadow (Fn N : Set (Rectangle d))).indicator fun x =>
        exp (ENNReal.ofReal c * overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ))
    have hgMeas : ∀ N, Measurable (g N) := fun N => by
      have hrewrite : (fun x => exp (ENNReal.ofReal c *
            overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ))) =
          fun x => ENNReal.ofReal (Real.exp (c *
            (overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ)).toReal)) := by
        funext x
        have hfin : overlap (Fn N : Set (Rectangle d)) x ≠ ⊤ := by
          rw [Zygmund.Endpoint.overlap_finset, ENNReal.sum_ne_top]
          intro R _
          by_cases hxR : x ∈ rectangle R
          · simp [Set.indicator_of_mem hxR]
          · simp [Set.indicator_of_notMem hxR]
        have hfin' : overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg hσ'.le hfin
        set r : ℝ := (overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ)).toReal
        have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
        calc exp (ENNReal.ofReal c * overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ))
            = exp (ENNReal.ofReal c * ENNReal.ofReal r) := by
              rw [ENNReal.ofReal_toReal hfin']
          _ = exp (ENNReal.ofReal (c * r)) := by
              rw [← ENNReal.ofReal_mul hc.le]
          _ = ENNReal.ofReal (Real.exp (c * r)) :=
              exp_ofReal (mul_nonneg hc.le hr0)
      change Measurable ((shadow (Fn N : Set (Rectangle d))).indicator _)
      rw [hrewrite]
      exact (Real.continuous_exp.measurable.comp (measurable_const.mul
        (((Zygmund.Endpoint.measurable_overlap_finset (Fn N)).pow_const _).ennreal_toReal))).ennreal_ofReal.indicator
        (Zygmund.Endpoint.measurableSet_shadow (Fn N).countable_toSet)
    have hgMono : Monotone g := by
      intro N N' hNN' x
      dsimp only [g]
      by_cases hx : x ∈ shadow (Fn N : Set (Rectangle d))
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hshMono hNN' hx)]
        exact exp_monotone_ennreal
          (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hovMono hNN' x) hσ'.le))
      · rw [Set.indicator_of_notMem hx]
        exact bot_le
    have hgEq : ∀ x, (shadow (Set.range e)).indicator
        (fun y => exp (ENNReal.ofReal c * overlap (Set.range e) y ^ (1 / σ))) x =
        ⨆ N, g N x := by
      intro x
      by_cases hx : x ∈ shadow (Set.range e)
      · rw [Set.indicator_of_mem hx]
        have hx' : x ∈ ⋃ N, shadow (Fn N : Set (Rectangle d)) := hshUnion ▸ hx
        obtain ⟨N₀, hN₀⟩ := Set.mem_iUnion.1 hx'
        have hrpow : overlap (Set.range e) x ^ (1 / σ) =
            ⨆ N, overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ) := by
          rw [hovEq x]
          refine le_antisymm ?_ (iSup_le fun N =>
            ENNReal.rpow_le_rpow (le_iSup (fun k => overlap (Fn k : Set (Rectangle d)) x) N) hσ'.le)
          have hle : ⨆ N, overlap (Fn N : Set (Rectangle d)) x ≤
              (⨆ N, overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ)) ^ σ := iSup_le fun N => by
            calc overlap (Fn N : Set (Rectangle d)) x
                = (overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ)) ^ σ := by
                  rw [← ENNReal.rpow_mul, one_div_mul_cancel hσ.ne', ENNReal.rpow_one]
              _ ≤ (⨆ k, overlap (Fn k : Set (Rectangle d)) x ^ (1 / σ)) ^ σ :=
                  ENNReal.rpow_le_rpow
                    (le_iSup (fun k => overlap (Fn k : Set (Rectangle d)) x ^ (1 / σ)) N) hσ.le
          calc (⨆ N, overlap (Fn N : Set (Rectangle d)) x) ^ (1 / σ)
              ≤ ((⨆ N, overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ)) ^ σ) ^ (1 / σ) :=
                ENNReal.rpow_le_rpow hle hσ'.le
            _ = ⨆ N, overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ) := by
                rw [← ENNReal.rpow_mul, mul_one_div_cancel hσ.ne', ENNReal.rpow_one]
        have hrpowMono : Monotone fun N => overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ) :=
          fun _ _ hNN' => ENNReal.rpow_le_rpow (hovMono hNN' x) hσ'.le
        rw [hrpow, hexp_iSup _ hrpowMono]
        refine le_antisymm (iSup_le fun N => ?_) (iSup_le fun N => ?_)
        · refine le_iSup_of_le (max N N₀) ?_
          have hmem : x ∈ shadow (Fn (max N N₀) : Set (Rectangle d)) :=
            hshMono (le_max_right N N₀) hN₀
          rw [show g (max N N₀) x = exp (ENNReal.ofReal c *
              overlap (Fn (max N N₀) : Set (Rectangle d)) x ^ (1 / σ)) from
            Set.indicator_of_mem hmem _]
          exact exp_monotone_ennreal (mul_le_mul' le_rfl (hrpowMono (le_max_left N N₀)))
        · refine le_iSup_of_le N ?_
          by_cases hN : x ∈ shadow (Fn N : Set (Rectangle d))
          · rw [show g N x = exp (ENNReal.ofReal c *
                overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ)) from Set.indicator_of_mem hN _]
          · rw [show g N x = 0 from Set.indicator_of_notMem hN _]
            exact bot_le
      · rw [Set.indicator_of_notMem hx]
        refine le_antisymm bot_le (iSup_le fun N => ?_)
        have hN : x ∉ shadow (Fn N : Set (Rectangle d)) :=
          fun hmem => hx (Zygmund.Endpoint.shadow_mono (hFsub N) hmem)
        rw [show g N x = 0 from Set.indicator_of_notMem hN _]
    calc ∫⁻ x in shadow (Set.range e),
          exp (ENNReal.ofReal c * overlap (Set.range e) x ^ (1 / σ)) ∂μ
        = ∫⁻ x, (shadow (Set.range e)).indicator
            (fun y => exp (ENNReal.ofReal c * overlap (Set.range e) y ^ (1 / σ))) x ∂μ :=
          (lintegral_indicator (Zygmund.Endpoint.measurableSet_shadow hG) _).symm
      _ = ∫⁻ x, ⨆ N, g N x ∂μ := lintegral_congr hgEq
      _ = ⨆ N, ∫⁻ x, g N x ∂μ := lintegral_iSup hgMeas hgMono
      _ = ⨆ N, ∫⁻ x in shadow (Fn N : Set (Rectangle d)),
            exp (ENNReal.ofReal c * overlap (Fn N : Set (Rectangle d)) x ^ (1 / σ)) ∂μ :=
          iSup_congr fun N =>
            lintegral_indicator (Zygmund.Endpoint.measurableSet_shadow (Fn N).countable_toSet) _
      _ ≤ ENNReal.ofReal C * μ (shadow (Set.range e)) := iSup_le fun N =>
          (h (Fn N) (hFsub N)).2.trans
            (mul_le_mul' le_rfl (measure_mono (Zygmund.Endpoint.shadow_mono (hFsub N))))

/-- **Small mutual overlap** (the sparse overlap for mixed signs) for arbitrary (countable) grid families
`G ⊆ 𝒟`, parameterized by `LocalOverlapWidth` and `LabelTail`. -/
public theorem signedOverlap_of_localWidth_labelTail {m : ℕ} (d : Fin m → ℕ)
    (hloc : _root_.Zygmund.DyadicFamilies.LabelCounting.LocalOverlapWidth d)
    (htail : _root_.Zygmund.DyadicFamilies.LabelCounting.LabelTail d)
    (hm : 3 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
      ∀ w : Point d → ℝ, IsWeight w →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)) (P : Finset (Fin m)),
          G ⊆ gridRectangles D →
          _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable G P →
          _root_.Zygmund.DyadicFamilies.LabelCounting.SmallOverlap ρ G →
          (∀ t : ℝ, 0 < t →
            weightedMeasure w {x | ENNReal.ofReal t < overlap G x} ≤
              ENNReal.ofReal (C * Real.exp (-a * t ^ (1 / ((m : ℝ) - 2)))) *
                weightedMeasure w (shadow G)) ∧
          ∫⁻ x in shadow G,
              exp (ENNReal.ofReal c * overlap G x ^ (1 / ((m : ℝ) - 2)))
              ∂(weightedMeasure w) ≤
            ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  obtain ⟨ρ, hρ0, hρ12, a, c, C, ha, hc, hC, hfin⟩ :=
    signedOverlap_finset_of_localWidth_labelTail d hloc htail hm hd s hs A
  have hσ0 : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨ρ, hρ0, hρ12, a, c, C, ha, hc, hC, fun w hw hchar D G P hGD hP hov => ?_⟩
  exact tailAndExp_of_finset (weightedMeasure w) ((gridRectangles_countable D).mono hGD) hσ0 hc
    fun F hFG => hfin w hw hchar D F P (hFG.trans hGD)
      (_root_.Zygmund.DyadicFamilies.Signed.signedWeaklyIncomparable_mono hP hFG) (smallOverlap_mono hov hFG)

/-- **Small mutual overlap** (the sparse overlap for mixed signs), unconditional for `m ≥ 3` and arbitrary
grid families `G ⊆ 𝒟` weakly incomparable with mixed signs. -/
public theorem signedOverlap {m : ℕ} (d : Fin m → ℕ)
    (hm : 3 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
      ∀ w : Point d → ℝ, IsWeight w →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)) (P : Finset (Fin m)),
          G ⊆ gridRectangles D →
          _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable G P →
          _root_.Zygmund.DyadicFamilies.LabelCounting.SmallOverlap ρ G →
          (∀ t : ℝ, 0 < t →
            weightedMeasure w {x | ENNReal.ofReal t < overlap G x} ≤
              ENNReal.ofReal (C * Real.exp (-a * t ^ (1 / ((m : ℝ) - 2)))) *
                weightedMeasure w (shadow G)) ∧
          ∫⁻ x in shadow G,
              exp (ENNReal.ofReal c * overlap G x ^ (1 / ((m : ℝ) - 2)))
              ∂(weightedMeasure w) ≤
            ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  exact signedOverlap_of_localWidth_labelTail d (_root_.Zygmund.DyadicFamilies.LabelCounting.localOverlapWidth d)
    (_root_.Zygmund.DyadicFamilies.LabelCounting.labelTail d) hm hd s hs A

/-- **Small mutual overlap** (the sparse overlap for mixed signs), with single threshold `0 < ρ < 1/2` and
constants `a, c, C > 0` depending only on `m`, the total dimension `∑ i, d i`, `s` and `A`. -/
public theorem signedOverlap_uniform (m : ℕ) (hm : 3 ≤ m) (totalDim : ℕ)
    (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
      ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
        ∀ w : Point d → ℝ, IsWeight w →
          rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)) (P : Finset (Fin m)),
            G ⊆ gridRectangles D →
            _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable G P →
            _root_.Zygmund.DyadicFamilies.LabelCounting.SmallOverlap ρ G →
            (∀ t : ℝ, 0 < t →
              weightedMeasure w {x | ENNReal.ofReal t < overlap G x} ≤
                ENNReal.ofReal (C * Real.exp (-a * t ^ (1 / ((m : ℝ) - 2)))) *
                  weightedMeasure w (shadow G)) ∧
            ∫⁻ x in shadow G,
                exp (ENNReal.ofReal c * overlap G x ^ (1 / ((m : ℝ) - 2)))
                ∂(weightedMeasure w) ≤
              ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  classical
  let posDims : Finset (Fin m → ℕ) :=
    (_root_.Zygmund.DyadicFamilies.Slicing.boundedDims m totalDim).filter fun d => ∀ i, 0 < d i
  by_cases hne : posDims.Nonempty
  · have hex : ∀ d : Fin m → ℕ, ∃ p : ℝ × ℝ × ℝ × ℝ,
        0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2 ∧
        ((∀ i, 0 < d i) →
          ∀ w : Point d → ℝ, IsWeight w →
            rectangularCharacteristic s w ≤ ENNReal.ofReal A →
            ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)) (P : Finset (Fin m)),
              G ⊆ gridRectangles D →
              _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable G P →
              _root_.Zygmund.DyadicFamilies.LabelCounting.SmallOverlap p.1 G →
              (∀ t : ℝ, 0 < t →
                weightedMeasure w {x | ENNReal.ofReal t < overlap G x} ≤
                  ENNReal.ofReal (p.2.2.2 * Real.exp (-p.2.1 * t ^ (1 / ((m : ℝ) - 2)))) *
                    weightedMeasure w (shadow G)) ∧
              ∫⁻ x in shadow G,
                  exp (ENNReal.ofReal p.2.2.1 * overlap G x ^ (1 / ((m : ℝ) - 2)))
                  ∂(weightedMeasure w) ≤
                ENNReal.ofReal p.2.2.2 * weightedMeasure w (shadow G)) := by
      intro d
      by_cases hd : ∀ i, 0 < d i
      · obtain ⟨ρ, hρ0, hρ12, a, c, C, ha, hc, hC, h⟩ := signedOverlap d hm hd s hs A
        exact ⟨(ρ, a, c, C), hρ0, hρ12, ha, hc, hC, fun _ => h⟩
      · exact ⟨(1 / 4, 1, 1, 1), by norm_num, by norm_num, one_pos, one_pos, one_pos,
          fun h => absurd h hd⟩
    choose f hfρ0 hfρ12 hfa hfc hfC hf using hex
    set ρ : ℝ := posDims.inf' hne fun d => (f d).1
    set a : ℝ := posDims.inf' hne fun d => (f d).2.1
    set c : ℝ := posDims.inf' hne fun d => (f d).2.2.1
    set C : ℝ := posDims.sup' hne fun d => (f d).2.2.2
    have hρ0 : 0 < ρ := (Finset.lt_inf'_iff hne).2 fun d _ => hfρ0 d
    have hρ12 : ρ < 1 / 2 := by
      obtain ⟨d₀, hd₀⟩ := hne
      exact lt_of_le_of_lt (Finset.inf'_le (fun d => (f d).1) hd₀) (hfρ12 d₀)
    have ha : 0 < a := (Finset.lt_inf'_iff hne).2 fun d _ => hfa d
    have hc : 0 < c := (Finset.lt_inf'_iff hne).2 fun d _ => hfc d
    have hC : 0 < C := by
      obtain ⟨d₀, hd₀⟩ := hne
      exact lt_of_lt_of_le (hfC d₀) (Finset.le_sup' (fun d => (f d).2.2.2) hd₀)
    refine ⟨ρ, hρ0, hρ12, a, c, C, ha, hc, hC, fun d hd hsum w hw hchar D G P hGD hP hov => ?_⟩
    have hdmem : d ∈ posDims :=
      Finset.mem_filter.2 ⟨_root_.Zygmund.DyadicFamilies.Slicing.mem_boundedDims_of_sum hsum, hd⟩
    have hρle : ρ ≤ (f d).1 := Finset.inf'_le (fun d => (f d).1) hdmem
    have hale : a ≤ (f d).2.1 := Finset.inf'_le (fun d => (f d).2.1) hdmem
    have hcle : c ≤ (f d).2.2.1 := Finset.inf'_le (fun d => (f d).2.2.1) hdmem
    have hCle : (f d).2.2.2 ≤ C := Finset.le_sup' (fun d => (f d).2.2.2) hdmem
    have hovd : _root_.Zygmund.DyadicFamilies.LabelCounting.SmallOverlap (f d).1 G := fun I hI =>
      (hov I hI).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hρle) le_rfl)
    have hspec := hf d hd w hw hchar D G P hGD hP hovd
    refine ⟨fun t ht => (hspec.1 t ht).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl), ?_⟩
    · refine mul_le_mul hCle ?_ (Real.exp_pos _).le hC.le
      refine Real.exp_le_exp.2 ?_
      have ht0 : 0 ≤ t ^ (1 / ((m : ℝ) - 2)) := Real.rpow_nonneg ht.le _
      nlinarith
    · refine le_trans (lintegral_mono fun x =>
          exp_monotone_ennreal (mul_le_mul' (ENNReal.ofReal_le_ofReal hcle) le_rfl))
        (hspec.2.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCle) le_rfl))
  · refine ⟨1 / 4, by norm_num, by norm_num, 1, 1, 1, one_pos, one_pos, one_pos,
      fun d hd hsum => ?_⟩
    exact absurd ⟨d, Finset.mem_filter.2 ⟨_root_.Zygmund.DyadicFamilies.Slicing.mem_boundedDims_of_sum hsum, hd⟩⟩ hne

end Zygmund.DyadicFamilies.HalfOpen.Signed.Sparse
