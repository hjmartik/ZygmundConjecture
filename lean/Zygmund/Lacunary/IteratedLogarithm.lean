module

public import Zygmund.Lacunary.Specification
public import Zygmund.Lacunary.GrowthFunction
import Zygmund.Lacunary.MarkedCells.Endpoint
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

open MeasureTheory
open Zygmund.Lacunary

namespace Zygmund.Sharpness

/-- The Lebesgue endpoint for the translated lacunary family and the
necessary growth of a Young function supplying an endpoint bound. -/
public theorem lacunaryIteratedLog :
    (∃ C > (0 : ℝ), LacunaryEndpointBound volume iteratedLogGrowth C) ∧
    ∀ Θ : ℝ → ℝ, Θ 0 = 0 → MonotoneOn Θ (Set.Ici 0) →
      (∃ C > (0 : ℝ), LacunaryEndpointBound volume Θ C) →
      ∃ c > (0 : ℝ), ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → c * iteratedLogGrowth t ≤ Θ t := by
  obtain ⟨hUpper, hSharp⟩ := _root_.Zygmund.Lacunary.MarkedCells.lacunaryEndpointAndSharpness
  refine ⟨?_, hSharp⟩
  -- Lebesgue measure is the weighted measure of the constant weight `1`, whose
  -- rectangular `A_2` characteristic is at most one.
  obtain ⟨C, hC, hC'⟩ := hUpper 2 1 one_lt_two
  have h := hC' (fun _ => (1 : ℝ)) Weighted.isWeight_one
    (by rw [ENNReal.ofReal_one]; exact Weighted.rectangularCharacteristic_one_le 2)
  rw [Weighted.weightedMeasure_one] at h
  exact ⟨C, hC, h⟩

end Zygmund.Sharpness
