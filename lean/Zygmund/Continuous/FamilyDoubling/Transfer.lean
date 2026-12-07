module

public import Zygmund.Continuous.FamilyDoubling.Dilation
public import Zygmund.Continuous.Slicing.ExactTransfer

/-!
# Transfer of dyadic maximal estimates

Proofs of `ComparisonConstantOneLe`, `ContinuousDomination`, `OrliczEndpointTransfer`,
`LogPowerEndpointTransfer` and `StrongTransfer` (`TransferStatements`), following the proof
of the transfer of dyadic maximal estimates.

1. Given `R ∈ 𝓡(S)`, the dyadic covering at a prescribed scale gives `I ∈ 𝓔^τ(S)` with `R ⊆ I ⊆ 16R`.
   The dilate `16R` is covered by the `33^d` translates `R + v`,
   `vⁱ ∈ ½ ℓ(Rⁱ) {-16, …, 16}^{dᵢ}`. Each translate is reached from `R` in sixteen equal
   steps, each inside the double of the previous translate, and every translate has the
   side lengths of `R`, so the family doubling condition gives `μ(R + v) ≤ D^16 μ(R)`. Hence
   `μ(I) ≤ μ(16R) ≤ 33^d max(D, 1)^16 μ(R)` and `⟨|f|⟩_R^μ ≤ K ⟨|f|⟩_I^μ`, which is
   domination by the shifted-grid maximal operators. These geometric steps are the existing lemmas
   `measure_concentricDilate_le_of_translate_mem` and
   `setAverageMaximal_scale_le_of_dilate`.
2. For the endpoint estimate, the level set `{M_{𝓡(S),μ} f > λ}` lies in the union over
   the `3^d` grids of `{M_{𝓔^τ(S),μ} f > λ/K}`. The rounded estimate at `λ/K` and the
   pointwise dilation `Θ(K|f|/λ) ≤ C_K Θ(|f|/λ)` give the constant `3^d C₀ C_K`.
3. For `Θ(t) = t [log(e + t)]^α`, the dilation constant is `C_K = K (1 + log K)^α`.
4. For the strong estimate, integrating the `p`th power of the domination gives
   `‖M_{𝓡(S),μ} f‖_p^p ≤ K^p ∑_τ ‖M_{𝓔^τ(S),μ} f‖_p^p`, hence the factor `3^{d/p} K`.
-/

open MeasureTheory
open scoped ENNReal

namespace Zygmund.FamilyDoubling

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
  Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.HalfOpen.Continuous.ExactTransfer

/-! ## The comparison constant and the domination -/

/-- The number of translates `R + v`, `v ∈ ∏ᵢ ½ ℓ(Rⁱ) {-N, …, N}^{dᵢ}`, is
`(2N + 1)^{d₁ + ⋯ + d_m}`. -/
private theorem card_translateIndex {m : ℕ} (d : Fin m → ℕ) (n : ℕ) :
    Fintype.card (∀ i, Fin (d i) → Fin n) = n ^ ∑ i, d i := by
  classical
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Finset.prod_pow_eq_pow_sum _ _ _

/-- `K = 33^d max(D, 1)^16 ≥ 1`. -/
public theorem comparisonConstantOneLe : ComparisonConstantOneLe := fun _ _ _ =>
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (le_max_right _ _))

/-- `μ(16R) ≤ 33^d max(D, 1)^16 μ(R)` for `R ∈ 𝓡(S)`: the `33^d` translates covering `16R`
each have measure at most `D^16 μ(R)` by sixteen doubling steps. -/
public theorem measure_concentricDilate_sixteen_le {m : ℕ} {d : Fin m → ℕ} {D : ℝ}
    {S : Set (Fin m → ℝ)} {μ : Measure (Point d)} (hD : FamilyDoubling μ D (scaleRectangles S))
    {R : Rectangle d} (hR : R ∈ scaleRectangles S) :
    μ (concentricDilate 16 R) ≤
      ENNReal.ofReal (comparisonConstant d D) * μ (interior (rectangle R)) := by
  have h := measure_concentricDilate_le_of_translate_mem
    (μ := μ) (Dc := D) (G := scaleRectangles S)
    (fun R hR h => translateRectangle_mem_scaleRectangles hR h)
    (familyDoubling_iff.1 hD) hR (N := 16) (by norm_num)
  have hcard : (Fintype.card (∀ i, Fin (d i) → Fin (2 * 16 + 1)) : ℝ) =
      (33 : ℝ) ^ ∑ i, d i := by
    rw [card_translateIndex, Nat.cast_pow]
    norm_num
  simpa only [comparisonConstant, hcard, Nat.cast_ofNat] using h

/-- Domination by the shifted-grid maximal operators with `K = 33^d max(D, 1)^16`: since `R ⊆ I ⊆ 16R` for the
rounded cover `I` of `R`, `μ(I) ≤ K μ(R)` and so `⟨|f|⟩_R^μ ≤ K ⟨|f|⟩_I^μ`. -/
public theorem continuousDomination : ContinuousDomination := by
  intro m d D S hS μ hD f x
  exact setAverageMaximal_scale_le_of_dilate μ hS
    (fun R hR => measure_concentricDilate_sixteen_le hD hR) f x

/-! ## The endpoint transfer for a general growth function -/

/-- `n · a · b ≤ n a b` for real `a, b` after `ENNReal.ofReal`; both sides agree when
`a, b ≥ 0`, and the left side vanishes otherwise. -/
private theorem natCast_mul_ofReal_mul_ofReal_le (n : ℕ) (a b : ℝ) :
    (n : ℝ≥0∞) * ENNReal.ofReal a * ENNReal.ofReal b ≤ ENNReal.ofReal ((n : ℝ) * a * b) := by
  rcases le_or_gt 0 a with ha | ha
  · rcases le_or_gt 0 b with hb | hb
    · rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) ha),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    · simp [ENNReal.ofReal_of_nonpos hb.le]
  · simp [ENNReal.ofReal_of_nonpos ha.le]

/-- The pointwise dilation inequality in `[0, ∞]`: `Θ(Kt) ≤ C Θ(t)` for `t ≥ 0` and
`Θ ≥ 0` give `ofReal Θ(Kt) ≤ ofReal C · ofReal Θ(t)`. For `C < 0` the hypothesis forces
`Θ(Kt) ≤ 0`. -/
private theorem ofReal_dilation_le {Θ : ℝ → ℝ} {K C : ℝ} (hΘ : ∀ t : ℝ, 0 ≤ t → 0 ≤ Θ t)
    (hdil : DilationBound Θ K C) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (Θ (K * t)) ≤ ENNReal.ofReal C * ENNReal.ofReal (Θ t) := by
  have h1 := hdil t ht
  rcases le_or_gt 0 C with hC | hC
  · rw [← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal h1
  · have h2 : Θ (K * t) ≤ 0 := by
      nlinarith [mul_nonneg (neg_nonneg.2 hC.le) (hΘ t ht)]
    rw [ENNReal.ofReal_of_nonpos h2]
    exact zero_le

/-- The endpoint transfer under domination by finitely many maximal operators: if
`M_{G,μ} f ≤ K max_τ M_{F_τ,μ} f` with `K > 0`, each `F_τ` satisfies the `Θ` endpoint
estimate with constant `C₀`, and `Θ(Kt) ≤ C_K Θ(t)`, then `G` satisfies it with constant
`#τ · C₀ · C_K`. The level set at `λ` lies in the union of the level sets at `λ/K`. -/
public theorem orliczEndpointBound_of_domination {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S S' : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {ι : Type*} [Fintype ι] {F : ι → Set (Rectangle d)} {Θ : ℝ → ℝ} {K C₀ CK : ℝ}
    (hK : 0 < K) (hΘ : ∀ t : ℝ, 0 ≤ t → 0 ≤ Θ t) (hdil : DilationBound Θ K CK)
    (hdom : ∀ (f : Point d → ℝ) (x : Point d), setAverageMaximal μ S G f x ≤
      ENNReal.ofReal K * ⨆ τ : ι, setAverageMaximal μ S' (F τ) f x)
    (hF : ∀ τ : ι, OrliczEndpointBound μ S' (F τ) Θ C₀) :
    OrliczEndpointBound μ S G Θ ((Fintype.card ι : ℝ) * C₀ * CK) := by
  intro f hf lam hlam
  have hpt : ∀ x, ENNReal.ofReal (Θ (|f x| / (lam / K))) ≤
      ENNReal.ofReal CK * ENNReal.ofReal (Θ (|f x| / lam)) := by
    intro x
    have e : |f x| / (lam / K) = K * (|f x| / lam) := by
      field_simp
    rw [e]
    exact ofReal_dilation_le hΘ hdil (div_nonneg (abs_nonneg _) hlam.le)
  have hint : ∫⁻ x, ENNReal.ofReal (Θ (|f x| / (lam / K))) ∂μ ≤
      ENNReal.ofReal CK * ∫⁻ x, ENNReal.ofReal (Θ (|f x| / lam)) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hpt
  have hsub : {x | ENNReal.ofReal lam < setAverageMaximal μ S G f x} ⊆
      ⋃ τ, {x | ENNReal.ofReal (lam / K) < setAverageMaximal μ S' (F τ) f x} := by
    intro x hx
    have h1 := (show ENNReal.ofReal lam < setAverageMaximal μ S G f x from hx).trans_le
      (hdom f x)
    have h2 : ENNReal.ofReal (lam / K) < ⨆ τ, setAverageMaximal μ S' (F τ) f x := by
      rw [ENNReal.ofReal_div_of_pos hK, ENNReal.div_lt_iff
        (Or.inl (ENNReal.ofReal_pos.2 hK).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      exact h1
    obtain ⟨τ, hτ⟩ := lt_iSup_iff.1 h2
    exact Set.mem_iUnion.2 ⟨τ, hτ⟩
  calc μ {x | ENNReal.ofReal lam < setAverageMaximal μ S G f x}
      ≤ μ (⋃ τ, {x | ENNReal.ofReal (lam / K) < setAverageMaximal μ S' (F τ) f x}) :=
        measure_mono hsub
    _ ≤ ∑ τ, μ {x | ENNReal.ofReal (lam / K) < setAverageMaximal μ S' (F τ) f x} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _τ : ι, ENNReal.ofReal C₀ *
          (ENNReal.ofReal CK * ∫⁻ x, ENNReal.ofReal (Θ (|f x| / lam)) ∂μ) :=
        Finset.sum_le_sum fun τ _ =>
          (hF τ f hf (lam / K) (div_pos hlam hK)).trans (mul_le_mul' le_rfl hint)
    _ = (Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal C₀ * ENNReal.ofReal CK *
          ∫⁻ x, ENNReal.ofReal (Θ (|f x| / lam)) ∂μ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
    _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * C₀ * CK) *
          ∫⁻ x, ENNReal.ofReal (Θ (|f x| / lam)) ∂μ :=
        mul_le_mul' (natCast_mul_ofReal_mul_ofReal_le _ _ _) le_rfl

/-- The dyadic-to-continuous endpoint estimate with the constant `3^d C₀ C_K`. -/
public theorem orliczEndpointTransfer : OrliczEndpointTransfer := by
  intro m d D S hS μ hD Θ C₀ CK hΘ _ hdil hF
  have hK : 0 < comparisonConstant d D :=
    lt_of_lt_of_le one_pos (comparisonConstantOneLe m d D)
  have h := orliczEndpointBound_of_domination hK hΘ hdil
    (continuousDomination m d D S hS μ hD) hF
  rwa [card_shiftIndex, Nat.cast_pow, Nat.cast_ofNat] at h

/-- The log-power case through the general transfer: `Θ(t) = t [log(e + t)]^α` with
`C_K = K (1 + log K)^α`. -/
public theorem logPowerEndpointTransfer : LogPowerEndpointTransfer := by
  intro m d D S hS μ hD α C₀ hα hF
  obtain ⟨hnonneg, hmono, -, hdil⟩ := logPowerGrowth α hα
  exact orliczEndpointTransfer m d D S hS μ hD (logOrliczReal α) C₀ _ hnonneg hmono
    (hdil _ (comparisonConstantOneLe m d D)) hF

/-! ## The strong transfer -/

/-- The dyadic-to-continuous strong estimate: `‖M_{𝓡(S),μ} f‖_p ≤
3^{d/p} K B ‖f‖_p` whenever every rounded maximal operator has `L^p(μ)` bound `B`. -/
public theorem strongTransfer : StrongTransfer := by
  intro m d D S hS μ hD p hp B hB f hf
  have h := eLpNorm_le_card_rpow_mul_of_ae_domination (ι := ∀ i, Fin (d i) → Fin 3)
    (zero_lt_one.trans hp) (zero_le_one.trans (comparisonConstantOneLe m d D))
    (aestronglyMeasurable_setAverageMaximal_openRectangle μ _ f)
    (ae_of_all _ (continuousDomination m d D S hS μ hD f))
  rw [card_shiftIndex_rpow] at h
  calc eLpNorm (setAverageMaximal μ openRectangle (scaleRectangles S) f) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal ((3 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) / p) * comparisonConstant d D) *
          ⨆ tau : ∀ i, Fin (d i) → Fin 3,
            eLpNorm (setAverageMaximal μ rectangleIco (roundedFamily tau S) f)
              (ENNReal.ofReal p) μ := h
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) / p) * comparisonConstant d D) *
          (B * eLpNorm f (ENNReal.ofReal p) μ) :=
        mul_le_mul' le_rfl (iSup_le fun tau => hB tau f hf)
    _ = ENNReal.ofReal ((3 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) / p) * comparisonConstant d D) * B *
          eLpNorm f (ENNReal.ofReal p) μ := by
        rw [mul_assoc]

end Zygmund.FamilyDoubling
