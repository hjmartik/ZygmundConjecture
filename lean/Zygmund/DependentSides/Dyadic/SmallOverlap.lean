module

public import Zygmund.DependentSides.Dyadic.Width
public import Zygmund.Counting.Comparable.LocalWidth
import Zygmund.Counting.Comparable.SmallOverlapMoments
import Zygmund.Counting.Comparable.Lebesgue

/-! The small mutual overlap estimate in the bounds for families with two distinguished coordinates. -/

open MeasureTheory Set
open scoped Classical ENNReal

namespace Zygmund.WeightedFamilies.Dyadic

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.HalfOpen
open Zygmund.HalfOpen.Density

variable {d : Fin 4 → ℕ}

private theorem widthAtBudget_le {D : ∀ i, HalfOpenGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ halfOpenGridRectangles D)
    (horder : _root_.Zygmund.DyadicFamilies.HalfOpen.OneSignChangeSomeOrder E) {L K : ℝ} (hL : 0 < L) (hK : 0 ≤ K) :
    4 * (pairwiseWidthCount E ⌊L * (K + 1)⌋₊ : ℝ≥0∞) ≤
      ENNReal.ofReal ((16 * (L + 1) ^ (3 / 2 : ℝ)) * (K + 1) ^ (3 / 2 : ℝ)) := by
  let T := ⌊L * (K + 1)⌋₊
  have hT : (T : ℝ) + 1 ≤ (L + 1) * (K + 1) := by
    have hfloor : (T : ℝ) ≤ L * (K + 1) := Nat.floor_le (by positivity)
    nlinarith only [hfloor, hK]
  have hwidth := oneSignChangeWidth_growth hE horder T
  have hgrowth := Real.rpow_le_rpow (by positivity : 0 ≤ (T : ℝ) + 1) hT
    (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [Real.mul_rpow (by positivity : 0 ≤ L + 1) (by positivity : 0 ≤ K + 1)] at hgrowth
  change 4 * (pairwiseWidthCount E T : ℝ≥0∞) ≤ _
  have hleft : 4 * (pairwiseWidthCount E T : ℝ≥0∞) =
      ENNReal.ofReal (4 * (pairwiseWidthCount E T : ℝ)) := by
    rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), ENNReal.ofReal_natCast]
    norm_num
  rw [hleft]
  apply ENNReal.ofReal_le_ofReal
  have hscaled := mul_le_mul_of_nonneg_left hgrowth (by norm_num : (0 : ℝ) ≤ 16)
  linarith

private theorem privateFraction_pos_le_one {s A ρ : ℝ}
    (hs : 1 < s) (hA : 1 ≤ A) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 < A⁻¹ * (1 - ρ) ^ s ∧ A⁻¹ * (1 - ρ) ^ s ≤ 1 := by
  have hpow : 0 < (1 - ρ) ^ s := Real.rpow_pos_of_pos (by linarith) _
  have hpow1 : (1 - ρ) ^ s ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  exact ⟨mul_pos (inv_pos.2 (zero_lt_one.trans_le hA)) hpow, by
    simpa only [one_mul] using mul_le_mul (inv_le_one_of_one_le₀ hA) hpow1 hpow.le zero_le_one⟩

/-- The finite local width estimate passes to the full family, and its
growth of order `3/2` gives the exponential integral of power `2/3`. -/
private theorem smallOverlapExponential_of_localWidth {L ρ η : ℝ}
    (hL : 0 < L) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (μ : Measure (Point d)) (D : ∀ i, HalfOpenGrid (d i)) (E G : Set (Rectangle d)),
      E ⊆ halfOpenGridRectangles D → _root_.Zygmund.DyadicFamilies.HalfOpen.OneSignChangeSomeOrder E → G ⊆ E →
      SmallOverlapIco ρ G → SetSparse μ rectangleIco η G →
      (∀ H : Finset (Rectangle d), (H : Set (Rectangle d)) ⊆ G →
        SmallOverlapIco ρ (H : Set (Rectangle d)) →
        ∀ (U : Set (Point d)), NullMeasurableSet U μ → ∀ K : ℝ, 0 ≤ K →
          ∑ I ∈ endpointDensityFamily μ rectangleIco U K H, μ (U ∩ rectangleIco I) ≤
            4 * (pairwiseWidthCount E ⌊L * (K + 1)⌋₊ : ℝ≥0∞) * μ U) →
      ∫⁻ x in setShadow rectangleIco G,
        exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (2 / 3 : ℝ)) ∂μ ≤
          ENNReal.ofReal C * μ (setShadow rectangleIco G) := by
  let B := max 1 (16 * (L + 1) ^ (3 / 2 : ℝ))
  obtain ⟨c, C, hc, hC, hexp⟩ :=
    exponential_of_polynomial_density (d := d) (β := 3 / 2) (by norm_num)
      (show 1 ≤ B from le_max_left _ _) hη hη1
  refine ⟨c, C, hc, hC, fun μ D E G hE horder hGE hsmall hsp hlocal => ?_⟩
  have hgrid : E ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hE
  have hcount := (Weighted.gridRectangles_countable (fun i => (D i).toCubeGrid)).mono
    (hGE.trans hgrid)
  rw [show (2 / 3 : ℝ) = 1 / (3 / 2) by norm_num]
  apply hexp μ G hcount hsp
  intro U hU _ K hK
  have hsum := tsum_density_le_of_finset hsmall
    (fun H hHG hsmallH => hlocal H hHG hsmallH U hU K hK)
  exact hsum.trans (mul_le_mul' ((widthAtBudget_le hE horder hL hK).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (show 16 * (L + 1) ^ (3 / 2 : ℝ) ≤ B from le_max_right _ _) (by positivity)))) le_rfl)

/-- The weighted small mutual overlap conclusion. The same threshold serves
the local density estimate and the exponential integral. -/
public theorem oneSignChange_smallOverlapExponential (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i)
    {s A : ℝ} (hs : 1 < s) :
    ∃ L ρ c C : ℝ, 0 < L ∧ 0 < ρ ∧ ρ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      (∀ H : Finset (Rectangle d), (H : Set (Rectangle d)) ⊆ E →
        SmallOverlapIco ρ (H : Set (Rectangle d)) →
        ∀ (U : Set (Point d)), NullMeasurableSet U volume → ∀ K : ℝ, 0 ≤ K →
          let μ := weightedMeasure w
          ∑ I ∈ endpointDensityFamily μ rectangleIco U K H, μ (U ∩ rectangleIco I) ≤
            4 * (pairwiseWidthCount E ⌊L * (K + 1)⌋₊ : ℝ≥0∞) * μ U) ∧
      (_root_.Zygmund.DyadicFamilies.HalfOpen.OneSignChangeSomeOrder E →
        ∀ G ⊆ E, SmallOverlapIco ρ G →
          ∫⁻ x in setShadow rectangleIco G,
            exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (2 / 3 : ℝ)) ∂(weightedMeasure w) ≤
              ENNReal.ofReal C * weightedMeasure w (setShadow rectangleIco G)) := by
  obtain ⟨L, hL, ρ, hρ, hρhalf, hwidth⟩ := localWidth (m := 3) d hd (A := A) hs
  let A' := max 1 A
  let η := A'⁻¹ * (1 - ρ) ^ s
  have hA' : 1 ≤ A' := le_max_left _ _
  have ⟨hη, hη1⟩ := privateFraction_pos_le_one hs hA' hρ.le (by linarith)
  obtain ⟨c, C, hc, hC, hexp⟩ :=
    smallOverlapExponential_of_localWidth (d := d) (ρ := ρ) (η := η) hL hη hη1
  refine ⟨L, ρ, c, C, hL, hρ, hρhalf, hc, hC, fun w hw hA D E hE => ⟨?_, ?_⟩⟩
  · exact hwidth w hw hA D E hE
  · intro horder G hGE hsmall
    let μ := weightedMeasure w
    have hchar := hA.trans (ENNReal.ofReal_le_ofReal (show A ≤ A' from le_max_right _ _))
    have hsp : SetSparse μ rectangleIco η G :=
      (privatePieces_sparse hw hs (zero_lt_one.trans_le hA') hchar hρ.le (by linarith)
        (hGE.trans hE) hsmall).2
    exact hexp μ D E G hE horder hGE hsmall hsp fun H hHG hsmallH U hU K hK =>
      hwidth w hw hA D E hE H (hHG.trans hGE) hsmallH U
        (hU.mono_ac (volume_absolutelyContinuous_weightedMeasure hw)) K hK

/-- For Lebesgue measure the small mutual overlap threshold is `64⁻⁴`. -/
public theorem oneSignChange_smallOverlapExponential_volume (d : Fin 4 → ℕ)
    (hd : ∀ i, 0 < d i) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E G : Set (Rectangle d)),
      E ⊆ halfOpenGridRectangles D → _root_.Zygmund.DyadicFamilies.HalfOpen.OneSignChangeSomeOrder E → G ⊆ E →
      SmallOverlapIco ((64 : ℝ) ^ (4 : ℕ))⁻¹ G →
      ∫⁻ x in setShadow rectangleIco G,
        exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (2 / 3 : ℝ)) ≤
          ENNReal.ofReal C * volume (setShadow rectangleIco G) := by
  obtain ⟨L, hL, hwidth⟩ := localWidth_volume (m := 3) d hd
  let ρ : ℝ := ((64 : ℝ) ^ (4 : ℕ))⁻¹
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hρ1 : ρ < 1 := by norm_num [ρ]
  let η := (1 : ℝ)⁻¹ * (1 - ρ) ^ (2 : ℝ)
  have ⟨hη, hη1⟩ := privateFraction_pos_le_one (s := 2) (A := 1) (ρ := ρ)
    (by norm_num) le_rfl hρ hρ1
  obtain ⟨c, C, hc, hC, hexp⟩ :=
    smallOverlapExponential_of_localWidth (d := d) (ρ := ρ) (η := η) hL hη hη1
  refine ⟨c, C, hc, hC, fun D E G hE horder hGE hsmall => ?_⟩
  have hsp : SetSparse volume rectangleIco η G := by
    have hprivate := (privatePieces_sparse (w := fun _ : Point d => 1) isWeight_one
      (s := 2) (A := 1) (by norm_num) one_pos
      (by simpa only [ENNReal.ofReal_one] using rectangularCharacteristic_one_le (d := d) 2)
      hρ hρ1 (hGE.trans hE) hsmall).2
    rwa [weightedMeasure_one] at hprivate
  refine hexp volume D E G hE horder hGE hsmall hsp fun H hHG hsmallH U hU K hK =>
    hwidth D E hE H (hHG.trans hGE) ?_ U hU K hK
  norm_num at *
  exact hsmallH

end Zygmund.WeightedFamilies.Dyadic
