module

public import Zygmund.Weights.DistributionComparison
public import Zygmund.Weights.LayerCake

/-!
# The same-family comparison

The last steps of the proof of the comparison of weighted and Lebesgue maximal operators, for `dμ = w dx`:

1. For finite `G ⊆ 𝒟`, multiply the weighted distribution inequality by
   `p t^{p-1}` and integrate over `t > 0` (`Zygmund.Weights.LayerCake`); the
   substitution `t = K u` gives `‖M_{G,μ} f‖_{L^p(μ)} ≤ C ‖w⁻¹ M_G(w f)‖_{L^p(μ)}` with
   `C = max(2^s C_s^s (η / 2)⁻¹, 1) K`, independent of `p > 1`.
2. For arbitrary `G ⊆ 𝒟`, write the countable family `G` as the union of increasing finite
   subfamilies `G_N`. Then `M_{G_N,μ} f ↑ M_{G,μ} f` and `M_{G_N}(w f) ≤ M_G(w f)`, and
   monotone convergence gives the bound for `G`.

The weight data are fixed `s > 1` and `A ≥ [w]_{A_s}`: the weighted strong maximal constant
`C_s` on `L^s(μ)`, the reverse Hölder exponent `ε` and constant `C_{RH}`, and
`η = 2^{-s} / max(A, 1)`, `K = (2 max(C_{RH}, 1) / η)^{(1+ε)/ε}`. The weighted strong maximal
estimate and the reverse Hölder inequality enter as the hypotheses
`WeightedFullGridBoundAtWeightExponent` and `RectangularReverseHolderPrinciple`.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

noncomputable section

/-- **Monotone convergence for `L^p` norms.** If `F_N` is an increasing sequence of
measurable functions with values in `[0, ∞]` and `‖F_N‖_{L^p(μ)} ≤ B` for every `N`, then
`‖sup_N F_N‖_{L^p(μ)} ≤ B`. -/
theorem eLpNorm_iSup_le_of_monotone {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : ℕ → X → ℝ≥0∞} (hF : ∀ N, Measurable (F N)) (hmono : Monotone F) {p : ℝ} (hp : 0 < p)
    {B : ℝ≥0∞} (h : ∀ N, eLpNorm (F N) (ENNReal.ofReal p) μ ≤ B) :
    eLpNorm (fun x => ⨆ N, F N x) (ENNReal.ofReal p) μ ≤ B := by
  have hpne : ENNReal.ofReal p ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hp
  have hnorm : ∀ g : X → ℝ≥0∞, AEMeasurable g μ →
      eLpNorm g (ENNReal.ofReal p) μ = (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) := by
    intro g hg
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    simp only [eNorm_eq_self]
  rw [hnorm _ (Measurable.iSup hF).aemeasurable]
  simp_rw [iSup_rpow_eq _ hp]
  rw [lintegral_iSup (fun N => (hF N).pow_const p)
      (fun N M hNM x => ENNReal.rpow_le_rpow (hmono hNM x) hp.le),
    iSup_rpow_eq _ (one_div_pos.2 hp)]
  refine iSup_le fun N => ?_
  rw [← hnorm _ (hF N).aemeasurable]
  exact h N

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- The function `w⁻¹ M_G(w f)` is measurable with respect to `w dx` for countable `G`. -/
theorem aemeasurable_inv_mul_maximal {w : Point d → ℝ} (hw : IsWeight w)
    {G : Set (Rectangle d)} (hG : G.Countable) (f : Point d → ℝ) :
    AEMeasurable (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x)
      (weightedMeasure w) :=
  ((hw.2.aestronglyMeasurable.aemeasurable.ennreal_ofReal.inv).mul
    (measurable_maximal hG _).aemeasurable).mono_ac (withDensity_absolutelyContinuous _ _)

/-- **The comparison for finite families.** Under the hypotheses of the distribution
inequality `weightedMeasure_lt_measureMaximal_le`, for finite `G ⊆ 𝒟` and `p > 1`,
`‖M_{G,μ} f‖_{L^p(μ)} ≤ max(2^s C^s (η / 2)⁻¹, 1) K ‖w⁻¹ M_G(w f)‖_{L^p(μ)}`. -/
theorem eLpNorm_measureMaximal_le_of_finite (hn : 1 ≤ n) (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {w : Point d → ℝ} (hw : IsWeight w)
    {s C η K : ℝ} (hs : 1 < s) (hC : 0 ≤ C) (hη : 0 < η) (hK : 0 < K)
    (hSM : ∀ g : Point d → ℝ, AEMeasurable g volume →
      eLpNorm (maximal (gridRectangles D) g) (ENNReal.ofReal s) (weightedMeasure w) ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal s) (weightedMeasure w))
    (hpieces : ∀ R ∈ gridRectangles D, ∀ E : Set (Point d), MeasurableSet E →
      E ⊆ rectangle R → ENNReal.ofReal (1 / 2) * volume (rectangle R) ≤ volume E →
        ENNReal.ofReal η * weightedMeasure w (rectangle R) ≤ weightedMeasure w E)
    (hbad : ∀ R ∈ gridRectangles D, ∀ B : Set (Point d), MeasurableSet B → B ⊆ rectangle R →
      ENNReal.ofReal K * volume B ≤ volume (rectangle R) →
        weightedMeasure w B ≤ ENNReal.ofReal (η / 2) * weightedMeasure w (rectangle R))
    {G : Set (Rectangle d)} (hGD : G ⊆ gridRectangles D) (hG : G.Finite)
    {p : ℝ} (hp : 1 < p) (f : Point d → ℝ) :
    eLpNorm (measureMaximal (weightedMeasure w) G f) (ENNReal.ofReal p) (weightedMeasure w) ≤
      ENNReal.ofReal (max (2 ^ s * C ^ s * (η / 2)⁻¹) 1 * K) *
        eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x)
          (ENNReal.ofReal p) (weightedMeasure w) :=
  eLpNorm_le_of_meas_lt_le
    (measurable_measureMaximal _ hG.countable f).aemeasurable
    (aemeasurable_inv_mul_maximal hw hG.countable f) (by positivity) hK hp.le
    fun t _ => weightedMeasure_lt_measureMaximal_le hn hd D hw hs hC hη hK hSM hpieces hbad
      hGD hG f t

/-- **The comparison for arbitrary subfamilies of `𝒟`**, by increasing finite subfamilies and
monotone convergence: under the same hypotheses, for every `G ⊆ 𝒟` and `p > 1`,
`‖M_{G,μ} f‖_{L^p(μ)} ≤ max(2^s C^s (η / 2)⁻¹, 1) K ‖w⁻¹ M_G(w f)‖_{L^p(μ)}`. -/
theorem eLpNorm_measureMaximal_le_of_subset (hn : 1 ≤ n) (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {w : Point d → ℝ} (hw : IsWeight w)
    {s C η K : ℝ} (hs : 1 < s) (hC : 0 ≤ C) (hη : 0 < η) (hK : 0 < K)
    (hSM : ∀ g : Point d → ℝ, AEMeasurable g volume →
      eLpNorm (maximal (gridRectangles D) g) (ENNReal.ofReal s) (weightedMeasure w) ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal s) (weightedMeasure w))
    (hpieces : ∀ R ∈ gridRectangles D, ∀ E : Set (Point d), MeasurableSet E →
      E ⊆ rectangle R → ENNReal.ofReal (1 / 2) * volume (rectangle R) ≤ volume E →
        ENNReal.ofReal η * weightedMeasure w (rectangle R) ≤ weightedMeasure w E)
    (hbad : ∀ R ∈ gridRectangles D, ∀ B : Set (Point d), MeasurableSet B → B ⊆ rectangle R →
      ENNReal.ofReal K * volume B ≤ volume (rectangle R) →
        weightedMeasure w B ≤ ENNReal.ofReal (η / 2) * weightedMeasure w (rectangle R))
    {G : Set (Rectangle d)} (hGD : G ⊆ gridRectangles D)
    {p : ℝ} (hp : 1 < p) (f : Point d → ℝ) :
    eLpNorm (measureMaximal (weightedMeasure w) G f) (ENNReal.ofReal p) (weightedMeasure w) ≤
      ENNReal.ofReal (max (2 ^ s * C ^ s * (η / 2)⁻¹) 1 * K) *
        eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x)
          (ENNReal.ofReal p) (weightedMeasure w) := by
  have hGc : G.Countable := (gridRectangles_countable D).mono hGD
  rcases G.eq_empty_or_nonempty with rfl | hne
  · have h0 : measureMaximal (weightedMeasure w) ∅ f = 0 := by
      funext x
      simp [measureMaximal]
    rw [h0, eLpNorm_zero]
    exact zero_le
  -- Increasing finite subfamilies `G_N = {e 0, …, e (N - 1)}` exhausting `G`.
  obtain ⟨e, he⟩ := hGc.exists_eq_range hne
  set GN : ℕ → Set (Rectangle d) := fun N => e '' Set.Iio N with hGN
  have hGN_fin : ∀ N, (GN N).Finite := fun N => (Set.finite_Iio N).image e
  have hGN_sub : ∀ N, GN N ⊆ G := by
    rintro N _ ⟨i, -, rfl⟩
    rw [he]
    exact Set.mem_range_self i
  have hGN_mono : Monotone GN := fun N M h => Set.image_mono (Set.Iio_subset_Iio h)
  -- `M_{G,μ} f = sup_N M_{G_N,μ} f`.
  have hsup : measureMaximal (weightedMeasure w) G f =
      fun x => ⨆ N, measureMaximal (weightedMeasure w) (GN N) f x := by
    funext x
    refine le_antisymm ?_ (iSup_le fun N => measureMaximal_mono (hGN_sub N) f x)
    refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
    rw [he] at hR
    obtain ⟨i, rfl⟩ := hR
    exact le_iSup_of_le (i + 1)
      (measureAverage_le_measureMaximal (G := GN (i + 1))
        (Set.mem_image_of_mem e (Set.mem_Iio.2 (Nat.lt_succ_self i))) hxR f)
  rw [hsup]
  refine eLpNorm_iSup_le_of_monotone
    (fun N => measurable_measureMaximal _ (hGN_fin N).countable f)
    (fun N M h x => measureMaximal_mono (hGN_mono h) f x) (by linarith) fun N => ?_
  calc eLpNorm (measureMaximal (weightedMeasure w) (GN N) f) (ENNReal.ofReal p)
        (weightedMeasure w)
      ≤ ENNReal.ofReal (max (2 ^ s * C ^ s * (η / 2)⁻¹) 1 * K) *
          eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal (GN N) (fun y => w y * f y) x)
            (ENNReal.ofReal p) (weightedMeasure w) :=
        eLpNorm_measureMaximal_le_of_finite hn hd D hw hs hC hη hK hSM hpieces hbad
          ((hGN_sub N).trans hGD) (hGN_fin N) hp f
    _ ≤ ENNReal.ofReal (max (2 ^ s * C ^ s * (η / 2)⁻¹) 1 * K) *
          eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x)
            (ENNReal.ofReal p) (weightedMeasure w) := by
        gcongr 1
        refine eLpNorm_mono_eNorm
          (aemeasurable_inv_mul_maximal hw (hGN_fin N).countable f).aestronglyMeasurable
          fun x => ?_
        simp only [eNorm_eq_self]
        gcongr
        exact maximal_mono (hGN_sub N) _ x

/-- **Same-family comparison** (the comparison of weighted and Lebesgue maximal operators), for `m ≥ 2` coordinate
blocks, conditional on the weighted strong maximal estimate and the reverse Hölder
inequality. For `s > 1` and `A`, the constant
`C = max(2^s C_s^s (η / 2)⁻¹, 1) K` with `η = 2^{-s} / max(A, 1)` and
`K = (2 max(C_{RH}, 1) / η)^{(1+ε)/ε}` depends only on `d, s, A` through the supplied
constants `C_s = max(C_{SM}, 0)` of `WeightedFullGridBoundAtWeightExponent` and `ε, C_{RH}` of
`RectangularReverseHolderPrinciple`. -/
theorem weightedMaximalComparison_of_fullGrid_reverseHolder {m : ℕ} (hm : 2 ≤ m) (d : Fin m → ℕ)
    (hSM : WeightedFullGridBoundAtWeightExponent d) (hRH : RectangularReverseHolderPrinciple d) :
    WeightedMaximalComparison d := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  intro hd s hs A
  obtain ⟨C₀, hC₀⟩ := hSM hd s hs A
  obtain ⟨ε, Crh, hε, hRH'⟩ := hRH hd s hs A
  -- The weight data.
  set C := max C₀ 0 with hCdef
  set η := (1 / 2 : ℝ) ^ s / max A 1 with hηdef
  set K := (2 * max Crh 1 / η) ^ ((1 + ε) / ε) with hKdef
  have hA1 : 0 < max A 1 := lt_of_lt_of_le one_pos (le_max_right A 1)
  have hη : 0 < η := div_pos (Real.rpow_pos_of_pos (by norm_num) s) hA1
  have hK : 0 < K := Real.rpow_pos_of_pos
    (div_pos (mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_right Crh 1))) hη) _
  refine ⟨max (2 ^ s * C ^ s * (η / 2)⁻¹) 1 * K, fun w hw hA D G hGD p hp f _ => ?_⟩
  exact eLpNorm_measureMaximal_le_of_subset hn hd D hw hs (le_max_right C₀ 0) hη hK
    (fun g hg => (hC₀ w hw hA D g hg).trans
      (by gcongr; exact le_max_left C₀ 0))
    (fun R hR E hE hER hhalf => ofReal_mul_weightedMeasure_le_of_half hw hs hA
      (gridRectangles_subset_cubeRectangles D hR) hE hER hhalf)
    (fun R hR B hB hBR hKB => weightedMeasure_le_of_reverseHolder hw hε hη
      (hRH' w hw hA R (gridRectangles_subset_cubeRectangles D hR)) hB hBR hKB)
    hGD hp f

end

end Zygmund.Weighted
