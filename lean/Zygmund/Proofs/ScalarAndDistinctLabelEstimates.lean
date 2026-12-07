module

public import Zygmund.Proofs.ReverseCount
public import Zygmund.Statements.StrongGrowth
public import Zygmund.Specification.Projection
import Zygmund.WeightedSquareFunctions.Scalar

/-! # Scalar square-function and distinct-label estimates -/

open MeasureTheory
open scoped ENNReal

namespace Zygmund.Proofs

open Zygmund.Specification

/-- The scalar inequality used in the weighted square-function estimate. -/
public theorem scalarEstimate : Martingale.ScalarEstimate :=
  Zygmund.Dyadic.scalar_estimate

/-- Coordinate ranks preserve the attained label vectors and compress the label range. -/
public theorem compressDyadicLabels : _root_.Zygmund.Statements.CompressDyadicLabels := by
  intro m d E T H r hH hR
  exact _root_.Zygmund.Statements.compressDyadicLabels E T H r hH hR

/-- The product test yields the disjoint layers and their lower average bounds. -/
public theorem dyadicProductTest : _root_.Zygmund.Statements.DyadicProductTest := by
  intro m d hd D Γ T H r family hH hr hc
  obtain ⟨base, hb, _, hpos, hfin, F, hdis, hF⟩ := _root_.Zygmund.Statements.dyadicProductTest hd D Γ T H r hH hr hc
  exact ⟨base, hb, hpos, hfin, F, hdis, hF⟩

/-- The first lower norm estimate raises the distinct-label count to `1/p`. -/
public theorem dyadicLabelRootBound : _root_.Zygmund.Statements.DyadicLabelRootBound := by
  intro m _
  refine ⟨(2 : ℝ) ^ (-(2 * m : ℝ)), by positivity, ?_⟩
  intro d hd D Γ p hp E
  have heq : ENNReal.ofReal ((2 : ℝ) ^ (-(2 * m : ℝ))) =
      (2 : ℝ≥0∞) ^ (-(2 * m : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [heq]
  exact _root_.Zygmund.Statements.dyadicLabelRootBound hd D Γ hp

end Zygmund.Proofs
