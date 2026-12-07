module

public import Zygmund.MaximalEstimates.WeakIncomparability.CountingAndMartingale
public import Zygmund.MartingaleProjection.HalfOpen.WeightedTransfer
public import Zygmund.Measures.Constants
public import Zygmund.FixedFamily.Exhaustion.FixedFamily
import Zygmund.Continuous.Comparison
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-! # Weighted maximal estimate and sparse overlap on a half-open grid -/

open MeasureTheory
open scoped ENNReal BigOperators

namespace Zygmund.WeightedFamilies

open Zygmund.RectangleGeometry Zygmund.Weighted
open _root_.Zygmund.DyadicFamilies _root_.Zygmund.DyadicFamilies.FixedFamily
open _root_.Zygmund.DyadicFamilies.HalfOpen.Measures (WeaklyIncomparableIco)

/-- The uniform weighted bounds from the Lebesgue maximal estimate, applying change of measure to the martingale maximal estimate
on the same half-open family. The constant is uniform at fixed total dimension. -/
public theorem weightedWeaklyIncomparableMaximal_uniform {n : ℕ} (hn : 2 ≤ n + 1)
    (totalDim : ℕ) {s : ℝ} (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      WeaklyIncomparableIco G → ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) →
      LocallyIntegrable w volume → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ p : ℝ, 1 < p →
        StrongBound (weightedMeasure w) rectangleIco G p (C * (p / (p - 1)) ^ (n : ℝ)) := by
  obtain ⟨C₀, _, hLeb⟩ := _root_.Zygmund.HalfOpen.weaklyIncomparableLebesgueStrong_martingale hn totalDim
  obtain ⟨C, hC, htransfer⟩ :=
    _root_.Zygmund.HalfOpen.uniformWeightedTransferIco (n + 1) totalDim hn hs A C₀ (n : ℝ) (by positivity)
  refine ⟨C, hC, fun d hd hsum D G hG hweak w hw hloc hA p hp => ?_⟩
  have hweak' : WeaklyIncomparable G := fun R hR S hS hRS =>
    hweak R hR S hS fun i => Continuous.cubeIco_ssubset_iff_coe.2 (hRS i)
  have hw' := positiveRepresentative_ae_eq hw
  rw [← weightedMeasure_congr_ae hw']
  apply htransfer d hd hsum D G hG _ _ (isWeight_positiveRepresentative hw hloc) _ p hp
  · intro q hq _
    simpa only [Real.rpow_natCast] using hLeb d hd hsum D G hG hweak' q hq
  · rwa [rectangularCharacteristic_congr_ae s hw']

/-- The sparse overlap, applying the finite-family moment and exponential estimates of
the passage from strong L^p to sparse overlap and their countable exhaustion to the weighted maximal bound. -/
public theorem weightedSparseOverlap_uniform {n : ℕ} (hn : 2 ≤ n + 1)
    (totalDim : ℕ) {s : ℝ} (hs : 1 < s) (A : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      WeaklyIncomparableIco G → ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) →
      LocallyIntegrable w volume → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ η : ℝ, 0 < η → η ≤ 1 → SetSparse (weightedMeasure w) rectangleIco η G →
      let μ := weightedMeasure w
      (∀ q : ℝ, 1 ≤ q →
        eLpNorm (setOverlap rectangleIco G) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (C * η⁻¹ * q ^ (n : ℝ)) * μ (setShadow rectangleIco G) ^ (1 / q)) ∧
      (∫⁻ x in setShadow rectangleIco G,
        exp (ENNReal.ofReal c *
          (ENNReal.ofReal η * setOverlap rectangleIco G x) ^ (1 / (n : ℝ))) ∂μ) ≤
        ENNReal.ofReal C * μ (setShadow rectangleIco G) := by
  obtain ⟨B, hB, hstrong⟩ := weightedWeaklyIncomparableMaximal_uniform hn totalDim hs A
  let c : ℝ := 1 / 2 * (Real.exp 1 * B) ^ (-1 / (n : ℝ))
  let C : ℝ := max B (Real.exp 1 + 1)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨c, C, by dsimp [c]; positivity, hB.trans_le (le_max_left _ _), ?_⟩
  intro d hd hsum D G hG hweak w hw hloc hA η hη _ hsp μ
  let : IsLocallyFiniteMeasure (weightedMeasure w) :=
    Continuous.isLocallyFiniteMeasure_weightedMeasure hloc
  have hsrc := dyadicOrOpenFamily_of_halfOpenGrid D hG
  obtain ⟨hmom, hexp⟩ := _root_.Zygmund.DyadicFamilies.HalfOpen.Exhaustion.FixedFamily.fixedStrongOverlap_dyadicOrOpenFamily
    hsrc hnpos hB (hstrong d hd hsum D G hG hweak w hw hloc hA) Set.Subset.rfl hη hsp
  refine ⟨fun q hq => ?_, hexp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)⟩
  have hqpos : 0 < q := by linarith
  have hpull : setOverlap rectangleIco G =
      fun x => ENNReal.ofReal η⁻¹ * (ENNReal.ofReal η * setOverlap rectangleIco G x) := by
    funext x
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le),
      inv_mul_cancel₀ hη.ne', ENNReal.ofReal_one, one_mul]
  have hnorm := Continuous.eLpNorm_const_mul_le_ennreal (μ := μ)
    (c := ENNReal.ofReal η⁻¹) ENNReal.ofReal_ne_top
    (fun x => ENNReal.ofReal η * setOverlap rectangleIco G x) hqpos
  rw [← hpull] at hnorm
  refine (hnorm.trans (mul_le_mul' le_rfl (hmom q hq))).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hη.le)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  calc
    η⁻¹ * (B * q ^ (n : ℝ)) = B * η⁻¹ * q ^ (n : ℝ) := by ring
    _ ≤ C * η⁻¹ * q ^ (n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hη.le))
        (Real.rpow_nonneg hqpos.le _)

end Zygmund.WeightedFamilies
