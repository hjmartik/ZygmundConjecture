module

public import Zygmund.Lacunary.RoundedFamily
import Zygmund.Continuous.FamilyDoubling.Dilation
import Zygmund.Continuous.FamilyDoubling.Transfer
import Zygmund.Continuous.WeightedTransfer
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-! The weighted continuous upper bound in the sharp endpoint for a lacunary ratio. -/

open MeasureTheory
open scoped BigOperators ENNReal

namespace Zygmund.Lacunary

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies.Continuous Zygmund.FamilyDoubling

/-- For a rectangular `A_∞` weight the uniform bounds in the adjacent grids
transfer to the full translated lacunary family. -/
public theorem lacunaryContinuousEndpoint {w : Point (fun _ : Fin 3 => 1) → ℝ}
    (hw : RectangularAInfty w) :
    ∃ C > (0 : ℝ), LacunaryEndpointBound (weightedMeasure w) iteratedLogGrowth C := by
  obtain ⟨C₀, hC₀, hdyadic⟩ := lacunaryRoundedEndpoint hw
  obtain ⟨s, hws⟩ := hw
  let d : Fin 3 → ℕ := fun _ => 1
  let D : ℝ := (8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) *
    (rectangularCharacteristic s w).toReal
  have hpos : ∀ t ∈ lacunarySides, ∀ i, 0 < t i := by
    rw [← rpow_image_lacunaryLogScales]
    rintro _ ⟨g, _, rfl⟩ i
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hD : FamilyDoubling (weightedMeasure w) D (scaleRectangles lacunarySides) :=
    _root_.Zygmund.WeightedFamilies.Continuous.familyDoubling_scaleRectangles_of_ap hpos hws.1 hws.2.1
      (characteristic_le_ofReal_toReal hws)
  let K : ℝ := comparisonConstant d D
  have hK : 1 ≤ K := comparisonConstantOneLe 3 d D
  refine ⟨(3 : ℝ) ^ (∑ i, d i) * C₀ * iteratedLogDilationConstant K, ?_, ?_⟩
  · have hΨ := one_le_iteratedLogDilationConstant hK
    positivity
  · exact orliczEndpointTransfer 3 d D lacunarySides hpos (weightedMeasure w) hD
      iteratedLogGrowth C₀ (iteratedLogDilationConstant K)
      (fun _ ht => iteratedLogOrlicz_nonneg ht) iteratedLogOrlicz_monotoneOn
      (fun _ ht => iteratedLogOrlicz_mul_le hK ht) hdyadic

end Zygmund.Lacunary
