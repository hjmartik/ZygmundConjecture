module

public import Zygmund.Counting.Comparable.LocalWidth
public import Zygmund.Counting.Moments.Rectangles
public import Zygmund.DyadicFamilies.Containment
import Zygmund.Counting.Comparable.Lebesgue
import Zygmund.Counting.Fibre.DensitySupply
import Zygmund.Counting.Fibre.LeastBudget
import Zygmund.Counting.Moments.Series
import Zygmund.Continuous.Comparison
import Zygmund.Counting.SignedCounts.Polynomial
import Zygmund.FixedFamily.Exhaustion.Measurability
import Zygmund.FixedFamily.Exhaustion.SparseLimits
import Zygmund.DyadicFamilies.Estimates.Tail
import Zygmund.DyadicFamilies.Signed.Upper
import Zygmund.Weights.ExponentialIntegral

/-! The small-overlap hypothesis in the sparse overlap for mixed signs bounds the local sums
along finite subfamilies and makes the private pieces into sparse witnesses. -/

open MeasureTheory Set
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.LabelCounting
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Measurability (measurable_setOverlap_of_countable)
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.SparseLimits (setShadow_mono)

noncomputable section

variable {m : ℕ} {d : Fin (m + 1) → ℕ}

/-- The overlap bound with the other rectangles is inherited by any subfamily. -/
theorem smallOverlapIco_mono {ρ : ℝ} {F G : Set (Rectangle d)}
    (hG : SmallOverlapIco ρ G) (hFG : F ⊆ G) : SmallOverlapIco ρ F :=
  fun I hI => (measure_mono (inter_subset_inter_right _
    (setShadow_mono (sdiff_subset_sdiff_left hFG)))).trans (hG I (hFG hI))

/-- The local bound passes from finite families to the sum over the density
subfamily. Every finite partial sum uses the same width constant. -/
theorem tsum_density_le_of_finset {μ : Measure (Point d)} {G : Set (Rectangle d)}
    {ρ K : ℝ} {E : Set (Point d)} {B : ℝ≥0∞} (hG : SmallOverlapIco ρ G)
    (hFin : ∀ F : Finset (Rectangle d), (F : Set (Rectangle d)) ⊆ G →
      SmallOverlapIco ρ (F : Set (Rectangle d)) →
      ∑ I ∈ endpointDensityFamily μ rectangleIco E K F, μ (E ∩ rectangleIco I) ≤ B) :
    ∑' I : {I : Rectangle d // I ∈ G ∧
      ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco I) ≤ μ (E ∩ rectangleIco I)},
      μ (E ∩ rectangleIco I.1) ≤ B := by
  refine Zygmund.DyadicFamilies.HalfOpen.tsum_subtype_le_of_finset
    {I | I ∈ G ∧ ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco I) ≤ μ (E ∩ rectangleIco I)}
    (fun I => μ (E ∩ rectangleIco I)) ?_
  intro F hF
  have hFG : (F : Set (Rectangle d)) ⊆ G := fun I hI => (hF hI).1
  have hEq : endpointDensityFamily μ rectangleIco E K F = F :=
    Finset.filter_eq_self.2 fun I hI => (hF hI).2
  simpa only [hEq] using hFin F hFG (smallOverlapIco_mono hG hFG)

/-- The part of a rectangle outside the shadow of the other rectangles. -/
def privatePiece (G : Set (Rectangle d)) (I : Rectangle d) : Set (Point d) :=
  rectangleIco I \ setShadow rectangleIco (G \ {I})

/-- The private pieces are disjoint and retain at least the fraction
`A⁻¹ (1 - ρ)^s` of each rectangle's weighted mass. -/
theorem privatePieces_sparse {w : Point d → ℝ} (hw : IsWeight w) {s A ρ : ℝ}
    (hs : 1 < s) (hA : 0 < A) (hchar : rectangularCharacteristic s w ≤ ENNReal.ofReal A)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {D : ∀ i, HalfOpenGrid (d i)}
    {G : Set (Rectangle d)} (hG : G ⊆ halfOpenGridRectangles D) (hsmall : SmallOverlapIco ρ G) :
    (∀ I ∈ G, ENNReal.ofReal (A⁻¹ * (1 - ρ) ^ s) * weightedMeasure w (rectangleIco I) ≤
      weightedMeasure w (privatePiece G I)) ∧
    SetSparse (weightedMeasure w) rectangleIco (A⁻¹ * (1 - ρ) ^ s) G := by
  let μ := weightedMeasure w
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hgrid : G ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hG
  have hct := (Weighted.gridRectangles_countable (fun i => (D i).toCubeGrid)).mono hgrid
  have hShadow (I : Rectangle d) : MeasurableSet (setShadow rectangleIco (G \ {I})) :=
    measurableSet_setShadow (hct.mono sdiff_subset) fun J _ => measurableSet_rectangleIco J
  have hMeas (I : Rectangle d) : MeasurableSet (privatePiece G I) :=
    (measurableSet_rectangleIco I).diff (hShadow I)
  have hmass (I : Rectangle d) (hIG : I ∈ G) :
      ENNReal.ofReal (A⁻¹ * (1 - ρ) ^ s) * μ (rectangleIco I) ≤ μ (privatePiece G I) := by
    let P := privatePiece G I
    let S := setShadow rectangleIco (G \ {I})
    have hRect := Zygmund.DyadicFamilies.Continuous.rectangleIco_ae_eq_rectangle I
    have hVol : volume (rectangleIco I) = volume (rectangle I) := measure_congr hRect
    have htop : volume (rectangleIco I) ≠ ⊤ := hVol.symm ▸ volume_rectangle_ne_top I
    have hpos : volume (rectangleIco I) ≠ 0 := hVol.symm ▸ volume_rectangle_ne_zero I
    have hsplit := measure_inter_add_sdiff (μ := volume) (rectangleIco I) (hShadow I)
    have hparts := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add (measure_ne_top_of_subset inter_subset_left htop)
      (measure_ne_top_of_subset sdiff_subset htop)] at hparts
    have hle : (volume (rectangleIco I ∩ S)).toReal ≤ ρ * (volume (rectangleIco I)).toReal := by
      apply ENNReal.toReal_le_of_le_ofReal (by positivity)
      rw [ENNReal.ofReal_mul hρ0, ENNReal.ofReal_toReal htop]
      exact hsmall I hIG
    have hPfin : volume P ≠ ⊤ := measure_ne_top_of_subset sdiff_subset htop
    have hVolP : ENNReal.ofReal (1 - ρ) * volume (rectangleIco I) ≤ volume P := by
      rw [← ENNReal.ofReal_toReal hPfin, ← ENNReal.ofReal_toReal htop,
        ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - ρ)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [P, privatePiece]
      linarith
    have hratio : ENNReal.ofReal (1 - ρ) ≤ volume P / volume (rectangleIco I) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl htop)).2 hVolP
    have hpower : ENNReal.ofReal ((1 - ρ) ^ s) ≤ (volume P / volume (rectangleIco I)) ^ s := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by linarith : 0 ≤ 1 - ρ) (by linarith : 0 ≤ s)]
      exact ENNReal.rpow_le_rpow hratio (by linarith)
    have hae : P ∩ rectangle I =ᵐ[volume] P := by
      have heq : P ∩ rectangleIco I = P := inter_eq_left.mpr sdiff_subset
      have h := ae_eq_set_inter (ae_of_all volume fun x => (Iff.rfl : x ∈ P ↔ x ∈ P)) hRect.symm
      rwa [heq] at h
    have hbound := signedLowerDensity d s hs A hA w hw hchar I
      (gridRectangles_subset_cubeRectangles _ (hgrid hIG)) (P ∩ rectangle I)
      ((hMeas I).inter (measurableSet_rectangle I)) inter_subset_right
    rw [measure_congr hae, measure_congr (hae.filter_mono hμ.ae_le), ← hVol,
      ← measure_congr (hRect.filter_mono hμ.ae_le)] at hbound
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hA.le)]
    exact (mul_le_mul' (mul_le_mul' le_rfl hpower) le_rfl).trans hbound
  refine ⟨hmass, privatePiece G, fun I hI => ⟨(hMeas I).nullMeasurableSet, sdiff_subset, hmass I hI⟩, ?_⟩
  intro I _ J hJ hIJ
  rw [Set.disjoint_left]
  rintro x ⟨_, hx⟩ ⟨hxJ, _⟩
  exact hx (mem_iUnion.2 ⟨⟨J, hJ, fun he => hIJ (mem_singleton_iff.1 he).symm⟩, hxJ⟩)

/-- The private-piece fraction with the weight's rectangular characteristic. -/
theorem privatePieces_sparse_at_characteristic {w : Point d → ℝ} (hw : IsWeight w) {s ρ : ℝ}
    (hs : 1 < s) (hA : rectangularCharacteristic s w ≠ ⊤)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {D : ∀ i, HalfOpenGrid (d i)}
    {G : Set (Rectangle d)} (hG : G ⊆ halfOpenGridRectangles D) (hsmall : SmallOverlapIco ρ G) :
    let η := (rectangularCharacteristic s w).toReal⁻¹ * (1 - ρ) ^ s
    (∀ I ∈ G, ENNReal.ofReal η * weightedMeasure w (rectangleIco I) ≤
      weightedMeasure w (privatePiece G I)) ∧ SetSparse (weightedMeasure w) rectangleIco η G := by
  have hchar := _root_.Zygmund.DyadicFamilies.Continuous.one_le_rectangularCharacteristic hs hw.1
    hw.2.aestronglyMeasurable.aemeasurable
  have hpos := ENNReal.toReal_pos (one_pos.trans_le hchar).ne' hA
  exact privatePieces_sparse hw hs hpos (ENNReal.ofReal_toReal hA).ge hρ0 hρ1 hG hsmall

/-- The local width bound with Lebesgue measure and the overlap threshold
`(16(m+1))⁻⁽ᵐ⁺¹⁾` for `m+1` coordinates. -/
theorem localWidth_volume (d : Fin (m + 1) → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)),
      𝓔 ⊆ halfOpenGridRectangles D →
    ∀ (G : Finset (Rectangle d)), (G : Set (Rectangle d)) ⊆ 𝓔 →
      SmallOverlapIco (((16 * (↑(m + 1) : ℝ)) ^ (m + 1))⁻¹) (G : Set (Rectangle d)) →
    ∀ (E : Set (Point d)), NullMeasurableSet E volume → ∀ K : ℝ, 0 ≤ K →
      ∑ I ∈ endpointDensityFamily volume rectangleIco E K G, volume (E ∩ rectangleIco I) ≤
        4 * (pairwiseWidthCount 𝓔 ⌊C * (K + 1)⌋₊ : ℝ≥0∞) * volume E := by
  obtain ⟨C, hC, hT⟩ := Fibre.leastRectangleBudget_for_nullMeasurableSets halfOpenStoppingTail m
  refine ⟨C, hC, fun D 𝓔 h𝓔 G hG hsmall E hE K hK => ?_⟩
  obtain ⟨T, _, _, hhi, hlin, hbudget⟩ := hT K hK
  let F := endpointDensityFamily volume rectangleIco E K G
  have hFG : F ⊆ G := Finset.filter_subset _ _
  have hFE : (F : Set (Rectangle d)) ⊆ 𝓔 := fun I hI => hG (hFG hI)
  have hFD := hFE.trans h𝓔
  let w : Point d → ℝ := fun _ => 1
  have hweight : IsWeight w := isWeight_one
  have hμ : weightedMeasure w = volume := weightedMeasure_one
  have hden : ∀ I ∈ F, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * weightedMeasure w (rectangleIco I) ≤
      weightedMeasure w (E ∩ rectangleIco I) := by
    rw [hμ]
    exact fun I hI => (Finset.mem_filter.mp hI).2
  have hbudgetF := hbudget d w hweight.2 (ae_of_all _ hweight.1) E hE D F hFD hden
  have hquarter : ∀ I ∈ F, weightedMeasure w (comparableLabelSet w E F (F.erase I) I 1) ≤
      ENNReal.ofReal (1 / 4) * weightedMeasure w (E ∩ rectangleIco I) := by
    intro I hI
    have hforest : ∀ᵐ x ∂volume, x ∈ rectangleIco I → ∀ i : Fin (m + 1),
        StoppingForest ((F.image fun P => P i).image cubeIco) (setDensity volume (fibreSet E i x)) := by
      apply ae_of_all
      intro x _ i
      have hf := Fibre.rectangleStoppingForest hFD w E x i
      have hν : fibreMeasure w i x = volume := by simp [w, fibreMeasure]
      rwa [hν] at hf
    rw [hμ]
    apply labelDomination_volume_quarter (by omega) hd D F (F.erase I) I E 1 (by omega)
      hE hFD hI (fun _ h => h) hforest
    have hsub : (F.erase I : Set (Rectangle d)) ⊆ G \ {I} := by
      intro J hJ
      obtain ⟨hne, hJF⟩ := Finset.mem_erase.1 hJ
      exact ⟨hFG hJF, fun he => hne (mem_singleton_iff.1 he)⟩
    refine (measure_mono (inter_subset_inter_right _ ?_)).trans (hsmall I (hFG hI))
    intro x hx
    apply setShadow_mono hsub
    by_contra hn
    have hz := setOverlap_eq_zero_of_notMem hn
    have hc : (1 : ℝ≥0∞) ≤ setOverlap rectangleIco (F.erase I : Set (Rectangle d)) x := by
      simpa only [mem_ofPred_eq, Nat.cast_one] using hx
    exact (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0) (hz ▸ hc)
  have hFin := sum_density_le_width_of_losses hweight.2 E hE F hFE T hbudgetF hquarter
  rw [hμ] at hFin
  have hright : 𝓔 ⊆ gridRectangles (fun i => (D i).toCubeGrid) := h𝓔
  have hwidth : widthCount 𝓔 T ≤ pairwiseWidthCount 𝓔 ⌊C * (K + 1)⌋₊ := by
    rw [← pairwiseWidthCount_eq_widthCount hright]
    exact pairwiseWidthCount_budget_mono 𝓔 (Nat.le_floor (hhi.le.trans hlin))
  exact hFin.trans (mul_le_mul' (mul_le_mul' le_rfl (by exact_mod_cast hwidth)) le_rfl)

/-- Polynomial growth of the density sums gives the same power in the
moments of the overlap of a sparse family. -/
theorem moments_of_polynomial_density {β B η : ℝ} (hβ : 0 < β) (hB : 1 ≤ B)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (μ : Measure (Point d)) (G : Set (Rectangle d)),
      G.Countable → SetSparse μ rectangleIco η G →
      (∀ (E : Set (Point d)), NullMeasurableSet E μ → μ E < ⊤ → ∀ K : ℝ, 0 ≤ K →
        ∑' I : {I : Rectangle d // I ∈ G ∧
          ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco I) ≤ μ (E ∩ rectangleIco I)},
          μ (E ∩ rectangleIco I.1) ≤ ENNReal.ofReal (B * (K + 1) ^ β) * μ E) →
      ∀ q : ℝ, 1 ≤ q → eLpNorm (setOverlap rectangleIco G) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (M * q ^ β) * (μ (setShadow rectangleIco G)) ^ (1 / q) := by
  let N : ℝ → ℝ := fun u => (1 + u) ^ β
  let A : ℝ → ℝ := fun K => B * N (1 * (K + 1))
  have hN (u : ℝ) (hu : 0 ≤ u) : 0 ≤ N u := Real.rpow_nonneg (by linarith) _
  have hscale (t u : ℝ) (ht : 0 ≤ t) (htu : t ≤ u) :
      N u ≤ (1 : ℝ) * ((1 + u) / (1 + t)) ^ ⌈β⌉₊ * N t := by
    have hu := ht.trans htu
    have hquot : 1 ≤ (1 + u) / (1 + t) := (le_div_iff₀ (by positivity)).2 (by linarith)
    rw [one_mul]
    calc N u = ((1 + u) / (1 + t)) ^ β * N t := by
          dsimp [N]
          rw [Real.div_rpow (by positivity) (by positivity)]
          exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) _).ne').symm
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hquot (Nat.le_ceil _)) (hN t ht)
  obtain ⟨S, hS, hSeries⟩ :=
    momentSeries_le_of_count_rescaling ⌈β⌉₊ (c := 1) (R := 1) le_rfl zero_le_one
  let M := 4 * η⁻¹ * S * B * (2 : ℝ) ^ β
  refine ⟨M, by dsimp [M]; positivity, fun μ G hG hSparse hLocal q hq1 => ?_⟩
  let U := setShadow rectangleIco G
  let H := setOverlap rectangleIco G
  have hA (K : ℝ) (hK : 0 ≤ K) : 1 ≤ A K := by
    dsimp [A, N]
    calc 1 ≤ B := hB
      _ ≤ _ := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow (by linarith) hβ.le)
  have hAm : MonotoneOn A (Ici 0) := by
    intro t ht u hu htu
    dsimp [A, N]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [mem_Ici.1 ht]) (by linarith) hβ.le)
      (by linarith)
  have hloc (E : Set (Point d)) (hE : NullMeasurableSet E μ) (hEf : μ E < ⊤)
      (K : ℝ) (hK : 0 ≤ K) :=
    (hLocal E hE hEf K hK).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (show
      B * (K + 1) ^ β ≤ A K by
        dsimp [A, N]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hβ.le)
          (by linarith))) le_rfl)
  have hM := localOverlapMoment_rectangles μ G hG hη hη1 hSparse hA hAm hloc hq1
  have hηq : (ENNReal.ofReal η) ^ (-(1 / q)) ≤ ENNReal.ofReal η⁻¹ := by
    rw [ENNReal.ofReal_rpow_of_pos hη, ← Real.rpow_neg_one η]
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_exponent_ge hη hη1 (by
      have hdiv : 1 / q ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
      linarith)
  have hNq : N q ≤ (2 : ℝ) ^ β * q ^ β := by
    rw [← Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (by linarith : 0 ≤ q)]
    exact Real.rpow_le_rpow (by linarith : 0 ≤ 1 + q) (by linarith) hβ.le
  have hSq := (hSeries N hN hscale B (by linarith) q hq1).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hNq (mul_nonneg hS (by linarith))))
  calc eLpNorm H (ENNReal.ofReal q) μ ≤ _ := hM
    _ ≤ 4 * ENNReal.ofReal η⁻¹ * (μ U) ^ (1 / q) *
        ENNReal.ofReal (S * B * ((2 : ℝ) ^ β * q ^ β)) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hηq) le_rfl) hSq
    _ = ENNReal.ofReal (M * q ^ β) * (μ U) ^ (1 / q) := by
      have heq : M * q ^ β = 4 * η⁻¹ * (S * B * ((2 : ℝ) ^ β * q ^ β)) := by
        dsimp [M]
        ring
      rw [heq, ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * η⁻¹),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
      norm_num only [ENNReal.ofReal_ofNat]
      ring

/-- Polynomial growth of the density sums gives the exponential integral
on the shadow of a sparse family by the corresponding moment bound. -/
theorem exponential_of_polynomial_density {β B η : ℝ} (hβ : 0 < β) (hB : 1 ≤ B)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (μ : Measure (Point d)) (G : Set (Rectangle d)),
      G.Countable → SetSparse μ rectangleIco η G →
      (∀ (E : Set (Point d)), NullMeasurableSet E μ → μ E < ⊤ → ∀ K : ℝ, 0 ≤ K →
        ∑' I : {I : Rectangle d // I ∈ G ∧
          ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco I) ≤ μ (E ∩ rectangleIco I)},
          μ (E ∩ rectangleIco I.1) ≤ ENNReal.ofReal (B * (K + 1) ^ β) * μ E) →
      ∫⁻ x in setShadow rectangleIco G, exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (1 / β)) ∂μ ≤
        ENNReal.ofReal C * μ (setShadow rectangleIco G) := by
  obtain ⟨M, _, hmom⟩ := moments_of_polynomial_density (d := d) hβ hB hη hη1
  obtain ⟨c, hc, C, hExp⟩ := exists_lintegral_exp_le_of_eLpNorm_le.{0} hβ M
  have hC : 0 < max 1 C := one_pos.trans_le (le_max_left _ _)
  refine ⟨c, max 1 C, hc, hC, fun μ G hG hSparse hLocal => ?_⟩
  let U := setShadow rectangleIco G
  let H := setOverlap rectangleIco G
  by_cases hU : μ U = ⊤
  · exact le_top.trans_eq (by rw [hU, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne'])
  have hH : Measurable H := measurable_setOverlap_of_countable hG fun I _ => measurableSet_rectangleIco I
  have hR : (μ.restrict U) univ = μ U := Measure.restrict_apply_univ _
  refine (hExp (μ.restrict U) H (hR.symm ▸ hU) hH.aemeasurable (fun q hq => ?_)).trans ?_
  · rw [hR]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (hmom μ G hG hSparse hLocal q (by linarith))
  · rw [hR]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl

private theorem width_budget_le {C K β B : ℝ} (hC : 0 < C) (hK : 0 ≤ K)
    (hβ : 0 ≤ β) (hB : 0 ≤ B) {G : Set (Rectangle d)}
    (hWidth : ∀ T : ℕ, (pairwiseWidthCount G T : ℝ) ≤ B * ((T : ℝ) + 1) ^ β) :
    4 * (pairwiseWidthCount G ⌊C * (K + 1)⌋₊ : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 * B * (C + 1) ^ β) * (K + 1) ^ β) := by
  let T := ⌊C * (K + 1)⌋₊
  have hT : (T : ℝ) + 1 ≤ (C + 1) * (K + 1) := by
    have hfloor : (T : ℝ) ≤ C * (K + 1) := Nat.floor_le (by positivity)
    nlinarith only [hfloor, hK]
  have hW' := (hWidth T).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity : 0 ≤ (T : ℝ) + 1) hT hβ) hB)
  rw [Real.mul_rpow (by positivity : 0 ≤ C + 1) (by positivity : 0 ≤ K + 1)] at hW'
  have hleft : 4 * (pairwiseWidthCount G T : ℝ≥0∞) =
      ENNReal.ofReal (4 * (pairwiseWidthCount G T : ℝ)) := by
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), ENNReal.ofReal_natCast]
    norm_num
  change 4 * (pairwiseWidthCount G T : ℝ≥0∞) ≤ _
  rw [hleft]
  exact ENNReal.ofReal_le_ofReal (by
    rw [mul_assoc (4 : ℝ), mul_assoc (4 : ℝ), mul_assoc B]
    exact mul_le_mul_of_nonneg_left hW' (by norm_num))

private theorem signed_budget_width_le {C K : ℝ} (hC : 0 < C) (hK : 0 ≤ K) (hm : 3 ≤ m + 1)
    {D : ∀ i, HalfOpenGrid (d i)} {G : Set (Rectangle d)} (hG : G ⊆ halfOpenGridRectangles D)
    {P : Finset (Fin (m + 1))} (hP : _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable G P) :
    4 * (pairwiseWidthCount G ⌊C * (K + 1)⌋₊ : ℝ≥0∞) ≤
      ENNReal.ofReal ((4 * (2 : ℝ) ^ (m + 1 - 2) * (C + 1) ^ ((↑(m + 1) : ℝ) - 2)) *
        (K + 1) ^ ((↑(m + 1) : ℝ) - 2)) := by
  have hβ : 0 ≤ (↑(m + 1) : ℝ) - 2 := by
    have := (show (3 : ℝ) ≤ (m + 1 : ℕ) by exact_mod_cast hm)
    linarith
  have hgrid : G ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hG
  apply width_budget_le hC hK hβ (by positivity)
  intro T
  rw [pairwiseWidthCount_eq_widthCount hgrid]
  exact _root_.Zygmund.DyadicFamilies.HalfOpen.Signed.Upper.signedWidthCount_rpow d (by omega) _ G P hgrid hP T

private theorem sparse_fraction_pos_le_one {s A ρ : ℝ}
    (hs : 1 < s) (hA : 1 ≤ A) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    let η := A⁻¹ * (1 - ρ) ^ s
    0 < η ∧ η ≤ 1 := by
  have hA0 : 0 < A := one_pos.trans_le hA
  have hpow : 0 < (1 - ρ) ^ s := Real.rpow_pos_of_pos (by linarith) _
  have hpow1 : (1 - ρ) ^ s ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  exact ⟨mul_pos (inv_pos.2 hA0) hpow, by
    simpa only [one_mul] using mul_le_mul (inv_le_one_of_one_le₀ hA) hpow1 hpow.le zero_le_one⟩

/-- The weighted exponential integral in the sparse overlap for mixed signs, with the threshold
of the local width bound and the mixed-sign count. -/
theorem smallOverlap_signedExponential (d : Fin (m + 1) → ℕ) (hm : 3 ≤ m + 1) (hd : ∀ i, 0 < d i)
    {s A : ℝ} (hs : 1 < s) :
    ∃ ρ c C : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)) (P : Finset (Fin (m + 1))),
        G ⊆ halfOpenGridRectangles D → _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable G P → SmallOverlapIco ρ G →
        ∫⁻ x in setShadow rectangleIco G,
          exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (1 / ((↑(m + 1) : ℝ) - 2)))
          ∂(weightedMeasure w) ≤ ENNReal.ofReal C * weightedMeasure w (setShadow rectangleIco G) := by
  let A' := max 1 A
  obtain ⟨C₀, hC₀, ρ, hρ, hρhalf, hwidth⟩ := localWidth d hd (A := A') hs
  let β := (↑(m + 1) : ℝ) - 2
  have hβ : 0 < β := by
    have := (show (3 : ℝ) ≤ (m + 1 : ℕ) by exact_mod_cast hm)
    dsimp [β]
    linarith
  let η := A'⁻¹ * (1 - ρ) ^ s
  have hA' : 1 ≤ A' := le_max_left _ _
  have ⟨hη, hη1⟩ := sparse_fraction_pos_le_one hs hA' hρ.le (by linarith)
  let B₀ := 4 * (2 : ℝ) ^ (m + 1 - 2) * (C₀ + 1) ^ β
  let B := max 1 B₀
  obtain ⟨c, C, hc, hC, hexp⟩ :=
    exponential_of_polynomial_density (d := d) hβ (show 1 ≤ B from le_max_left _ _) hη hη1
  refine ⟨ρ, c, C, hρ, hρhalf, hc, hC, fun w hw hA D G P hG hP hsmall => ?_⟩
  let μ := weightedMeasure w
  have hchar := hA.trans (ENNReal.ofReal_le_ofReal (show A ≤ A' from le_max_right _ _))
  have hgrid : G ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hG
  have hcount := (Weighted.gridRectangles_countable (fun i => (D i).toCubeGrid)).mono hgrid
  have hSparse : SetSparse μ rectangleIco η G :=
    (privatePieces_sparse hw hs (one_pos.trans_le hA') hchar hρ.le (by linarith) hG hsmall).2
  apply hexp μ G hcount hSparse
  intro E hE _ K hK
  have hEvol := hE.mono_ac (volume_absolutelyContinuous_weightedMeasure hw)
  have hsum := tsum_density_le_of_finset hsmall
    (fun F hFG hsmallF => hwidth w hw hchar D G hG F hFG hsmallF E hEvol K hK)
  exact hsum.trans
    (mul_le_mul' ((signed_budget_width_le hC₀ hK hm hG hP).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (show B₀ ≤ B from le_max_right _ _) (by positivity)))) le_rfl)

/-- The sparse overlap for mixed signs for Lebesgue measure with overlap threshold
`(16(m+1))⁻⁽ᵐ⁺¹⁾` for `m+1` coordinates. -/
theorem smallOverlap_signedExponential_volume (d : Fin (m + 1) → ℕ)
    (hm : 3 ≤ m + 1) (hd : ∀ i, 0 < d i) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)) (P : Finset (Fin (m + 1))),
        G ⊆ halfOpenGridRectangles D → _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable G P →
        SmallOverlapIco (((16 * (↑(m + 1) : ℝ)) ^ (m + 1))⁻¹) G →
        ∫⁻ x in setShadow rectangleIco G,
          exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (1 / ((↑(m + 1) : ℝ) - 2))) ≤
          ENNReal.ofReal C * volume (setShadow rectangleIco G) := by
  obtain ⟨C₀, hC₀, hwidth⟩ := localWidth_volume d hd
  let ρ := ((16 * (↑(m + 1) : ℝ)) ^ (m + 1))⁻¹
  have ⟨hρ, hρhalf, _⟩ := lebesgueOverlapThreshold_spec (m + 1) (by omega)
  let β := (↑(m + 1) : ℝ) - 2
  have hβ : 0 < β := by
    have := (show (3 : ℝ) ≤ (m + 1 : ℕ) by exact_mod_cast hm)
    dsimp [β]
    linarith
  let η := (1 : ℝ)⁻¹ * (1 - ρ) ^ (2 : ℝ)
  have ⟨hη, hη1⟩ := sparse_fraction_pos_le_one (s := 2) (A := 1) (ρ := ρ)
    (by norm_num) le_rfl hρ.le (by linarith)
  let B₀ := 4 * (2 : ℝ) ^ (m + 1 - 2) * (C₀ + 1) ^ β
  let B := max 1 B₀
  obtain ⟨c, C, hc, hC, hexp⟩ :=
    exponential_of_polynomial_density (d := d) hβ (show 1 ≤ B from le_max_left _ _) hη hη1
  refine ⟨c, C, hc, hC, fun D G P hG hP hsmall => ?_⟩
  have hgrid : G ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hG
  have hcount := (Weighted.gridRectangles_countable (fun i => (D i).toCubeGrid)).mono hgrid
  have hSparse : SetSparse volume rectangleIco η G := by
    have hprivate := (privatePieces_sparse isWeight_one (s := 2) (A := 1)
      (by norm_num) one_pos (by simpa only [ENNReal.ofReal_one] using rectangularCharacteristic_one_le (d := d) 2)
      hρ.le (by linarith) hG hsmall).2
    rwa [weightedMeasure_one] at hprivate
  apply hexp volume G hcount hSparse
  intro E hE _ K hK
  have hsum := tsum_density_le_of_finset hsmall
    (fun F hFG hsmallF => hwidth D G hG F hFG hsmallF E hE K hK)
  exact hsum.trans
    (mul_le_mul' ((signed_budget_width_le hC₀ hK hm hG hP).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (show B₀ ≤ B from le_max_right _ _) (by positivity)))) le_rfl)

/-- For four-coordinate families with small mutual overlap, the width bound gives
the local density estimate with power `3/2`. -/
theorem smallOverlap_soriaExponential (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i)
    {s A : ℝ} (hs : 1 < s) :
    ∃ ρ c C : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 G : Set (Rectangle d)),
        𝓔 ⊆ halfOpenGridRectangles D → _root_.Zygmund.DyadicFamilies.CoupledWeaklyIncomparable 𝓔 →
        G ⊆ 𝓔 → SmallOverlapIco ρ G →
        ∫⁻ x in setShadow rectangleIco G, exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (2 / 3 : ℝ))
          ∂(weightedMeasure w) ≤ ENNReal.ofReal C * weightedMeasure w (setShadow rectangleIco G) := by
  let A' := max 1 A
  obtain ⟨C₀, hC₀, ρ, hρ, hρhalf, hwidth⟩ := localWidth (m := 3) d hd (A := A') hs
  let η := A'⁻¹ * (1 - ρ) ^ s
  have hA' : 1 ≤ A' := le_max_left _ _
  have ⟨hη, hη1⟩ := sparse_fraction_pos_le_one hs hA' hρ.le (by linarith)
  let β : ℝ := 3 / 2
  have hβ : 0 < β := by norm_num [β]
  let B₀ := 4 * 4 * (C₀ + 1) ^ β
  let B := max 1 B₀
  obtain ⟨c, C, hc, hC, hexp⟩ :=
    exponential_of_polynomial_density (d := d) hβ (show 1 ≤ B from le_max_left _ _) hη hη1
  refine ⟨ρ, c, C, hρ, hρhalf, hc, hC, fun w hw hA D 𝓔 G h𝓔 hcoupled hG hsmall => ?_⟩
  let μ := weightedMeasure w
  have hchar := hA.trans (ENNReal.ofReal_le_ofReal (show A ≤ A' from le_max_right _ _))
  have hgrid : 𝓔 ⊆ gridRectangles (fun i => (D i).toCubeGrid) := h𝓔
  have hcount := (Weighted.gridRectangles_countable (fun i => (D i).toCubeGrid)).mono (hG.trans hgrid)
  have hSparse : SetSparse μ rectangleIco η G :=
    (privatePieces_sparse hw hs (one_pos.trans_le hA') hchar hρ.le (by linarith) (hG.trans h𝓔) hsmall).2
  have hEq : 1 / β = (2 / 3 : ℝ) := by norm_num [β]
  rw [← hEq]
  apply hexp μ G hcount hSparse
  intro E hE _ K hK
  have hEvol := hE.mono_ac (volume_absolutelyContinuous_weightedMeasure hw)
  have hsum := tsum_density_le_of_finset hsmall
    (fun F hFG hsmallF => hwidth w hw hchar D 𝓔 h𝓔 F (hFG.trans hG) hsmallF E hEvol K hK)
  have hW (T : ℕ) : (pairwiseWidthCount 𝓔 T : ℝ) ≤ 4 * ((T : ℝ) + 1) ^ β :=
    (_root_.Zygmund.DyadicFamilies.HalfOpen.Counts.Polynomial.soria_upper_counts_real_growth hgrid hcoupled T).1
  exact hsum.trans (mul_le_mul' ((width_budget_le hC₀ hK hβ.le (by norm_num) hW).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (show B₀ ≤ B from le_max_right _ _) (by positivity)))) le_rfl)

/-- Chebyshev's inequality applied to the exponential integral on the shadow. -/
theorem overlap_tail_of_exponential (μ : Measure (Point d)) (G : Set (Rectangle d))
    (hG : G.Countable) {β c C : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hExp : ∫⁻ x in setShadow rectangleIco G,
      exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (1 / β)) ∂μ ≤
      ENNReal.ofReal C * μ (setShadow rectangleIco G)) {t : ℝ} (ht : 0 ≤ t) :
    μ {x | ENNReal.ofReal t < setOverlap rectangleIco G x} ≤
      ENNReal.ofReal (C * Real.exp (-(c * t ^ (1 / β)))) * μ (setShadow rectangleIco G) := by
  let U := setShadow rectangleIco G
  let H := setOverlap rectangleIco G
  let L := {x | ENNReal.ofReal t < H x}
  let v := c * t ^ (1 / β)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hH : Measurable H := measurable_setOverlap_of_countable hG fun I _ => measurableSet_rectangleIco I
  have hL : MeasurableSet L := measurableSet_lt measurable_const hH
  have hLU : L ⊆ U := by
    intro x hx
    by_contra hn
    have hz : H x = 0 := setOverlap_eq_zero_of_notMem hn
    change ENNReal.ofReal t < H x at hx
    rw [hz] at hx
    exact (not_lt_of_ge zero_le) hx
  have hmarkov : ENNReal.ofReal (Real.exp v) * μ L ≤ ENNReal.ofReal C * μ U := by
    calc ENNReal.ofReal (Real.exp v) * μ L = ∫⁻ _ in L, ENNReal.ofReal (Real.exp v) ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in L, exp (ENNReal.ofReal c * H x ^ (1 / β)) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hL] with x hx
        have hx' : ENNReal.ofReal t < H x := hx
        rw [← Weighted.exp_ofReal hv, show v = c * t ^ (1 / β) from rfl,
          ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_rpow_of_nonneg ht (by positivity)]
        exact Weighted.exp_monotone_ennreal (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hx'.le (by positivity)))
      _ ≤ ∫⁻ x in U, exp (ENNReal.ofReal c * H x ^ (1 / β)) ∂μ := lintegral_mono_set hLU
      _ ≤ _ := hExp
  have hone : ENNReal.ofReal (Real.exp (-v)) * ENNReal.ofReal (Real.exp v) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  calc μ L = ENNReal.ofReal (Real.exp (-v)) * (ENNReal.ofReal (Real.exp v) * μ L) := by
        rw [← mul_assoc, hone, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-v)) * (ENNReal.ofReal C * μ U) := mul_le_mul' le_rfl hmarkov
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp (-v)) C]

/-- The mixed-sign overlap has the tail corresponding to its exponential integral. -/
theorem smallOverlap_signedTail (d : Fin (m + 1) → ℕ) (hm : 3 ≤ m + 1) (hd : ∀ i, 0 < d i)
    {s A : ℝ} (hs : 1 < s) :
    ∃ ρ c C : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)) (P : Finset (Fin (m + 1))),
        G ⊆ halfOpenGridRectangles D → _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable G P → SmallOverlapIco ρ G →
        ∀ t : ℝ, 0 ≤ t → weightedMeasure w {x | ENNReal.ofReal t < setOverlap rectangleIco G x} ≤
          ENNReal.ofReal (C * Real.exp (-(c * t ^ (1 / ((↑(m + 1) : ℝ) - 2))))) *
          weightedMeasure w (setShadow rectangleIco G) := by
  obtain ⟨ρ, c, C, hρ, hρhalf, hc, hC, hexp⟩ := smallOverlap_signedExponential d hm hd (A := A) hs
  refine ⟨ρ, c, C, hρ, hρhalf, hc, hC, fun w hw hA D G P hG hP hsmall t ht => ?_⟩
  have hβ : 0 < (↑(m + 1) : ℝ) - 2 := by
    have := (show (3 : ℝ) ≤ (m + 1 : ℕ) by exact_mod_cast hm)
    linarith
  have hgrid : G ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hG
  have hcount := (Weighted.gridRectangles_countable (fun i => (D i).toCubeGrid)).mono hgrid
  exact overlap_tail_of_exponential _ G hcount hβ hc (hexp w hw hA D G P hG hP hsmall) ht

end
end Zygmund.HalfOpen.Density
