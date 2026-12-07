module

public import Zygmund.Measures.Uniform.Transfer
public import Zygmund.Measures.Uniform.Comparison
public import Zygmund.Continuous.GridTransport
public import Zygmund.DyadicFamilies.EstimateImplications
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-! Weighted maximal and sparse overlap estimates for half-open dyadic rectangles. -/

open MeasureTheory
open scoped ENNReal

namespace Zygmund.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.FixedFamily (StrongBound)
open Zygmund.DyadicFamilies.HalfOpen.Measures
open Zygmund.Endpoint.Specification (setAverageMaximal)

/-- The change of measure, with the same half-open family in the starting estimate and
its weighted conclusion. -/
public theorem uniformWeightedTransferIco (m totalDim : ℕ) (hm : 2 ≤ m)
    {s : ℝ} (hs : 1 < s) (A C₀ β : ℝ) (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      (∀ p : ℝ, 1 < p → p ≤ 2 → StrongBound volume rectangleIco G p (C₀ * (p / (p - 1)) ^ β)) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) rectangleIco G p (C * (p / (p - 1)) ^ β) := by
  obtain ⟨C, hC, h⟩ := uniformWeightedTransfer m totalDim hm s hs A C₀ β hβ
  refine ⟨C, hC, fun d hd hsum D G hG hunw w hw hA p hp f hf => ?_⟩
  let D' := fun i => (D i).toCubeGrid
  have hG' : G ⊆ gridRectangles D' := hG
  have hcnt := (Weighted.gridRectangles_countable D').mono hG'
  have hLeb : ∀ q : ℝ, 1 < q → q ≤ 2 → MaximalBound volume G q (C₀ * (q / (q - 1)) ^ β) := by
    intro q hq hq2 g hg
    have hnorm := eLpNorm_congr_ae (_root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq_measureMaximal
      Measure.AbsolutelyContinuous.rfl hcnt g) (p := ENNReal.ofReal q)
    rw [← hnorm]
    exact hunw q hq hq2 g hg
  have hμ : weightedMeasure w ≪ volume := withDensity_absolutelyContinuous _ _
  rw [eLpNorm_congr_ae (_root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq_measureMaximal hμ hcnt f)]
  exact h d hd hsum D' G hG' hLeb w hw hA p hp f hf

/-- The comparison of weighted and Lebesgue maximal operators, comparison against the ordinary maximal operator on exactly
the same half-open family, with the constant independent of `p`. -/
public theorem uniformWeightedComparisonIco (m totalDim : ℕ) (hm : 2 ≤ m)
    {s : ℝ} (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      ∀ p : ℝ, 1 < p → ∀ f : Point d → ℝ, AEMeasurable f (weightedMeasure w) →
        let μ := weightedMeasure w
        eLpNorm (setAverageMaximal μ rectangleIco G f) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal C * eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ *
            setAverageMaximal volume rectangleIco G (fun y => w y * f y) x) (ENNReal.ofReal p) μ := by
  obtain ⟨C, hC, h⟩ := uniformWeightedComparison m totalDim hm s hs A
  refine ⟨C, hC, ?_⟩
  intro d hd hsum w hw hA D G hG p hp f hf μ
  let D' := fun i => (D i).toCubeGrid
  have hG' : G ⊆ gridRectangles D' := hG
  have hcnt := (Weighted.gridRectangles_countable D').mono hG'
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hL := _root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq_measureMaximal hμ hcnt f
  have hR := (_root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq_measureMaximal
    Measure.AbsolutelyContinuous.rfl hcnt (fun y => w y * f y)).filter_mono hμ.ae_le
  have hprod : (fun x => (ENNReal.ofReal (w x))⁻¹ *
      setAverageMaximal volume rectangleIco G (fun y => w y * f y) x) =ᵐ[μ]
      (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x) :=
    hR.mono fun x hx => congrArg ((ENNReal.ofReal (w x))⁻¹ * ·) hx
  rw [eLpNorm_congr_ae hL, eLpNorm_congr_ae hprod]
  exact h d hd hsum w hw hA D' G hG' p hp f hf

end Zygmund.HalfOpen
