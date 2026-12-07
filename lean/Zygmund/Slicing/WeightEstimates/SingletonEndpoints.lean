module

public import Zygmund.ChangeOfMeasure.MeasuresHalfOpen
import Zygmund.Slicing.WeightEstimates.CountOverlap
import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds

namespace Zygmund.HalfOpen.Slicing

open Zygmund.DyadicFamilies.HalfOpen.MeasureComparison

private theorem halfOpenEndpoint_of_slicingEndpoint (h : _root_.Zygmund.DyadicFamilies.Slicing.SlicingEndpoint) :
    MeasuresSlicingDyadicHalfOpen := by
  intro n hn d hd s A hs
  obtain ⟨C, hC⟩ := h n hn (∑ i, d i) s A hs
  refine ⟨C, fun w hw j hslice D E hE hj => ?_⟩
  exact (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_rectangleIco_iff_of_grid
    (D := fun i => (D i).toCubeGrid) hE w).2
    (_root_.Zygmund.DyadicFamilies.HalfOpen.endpointEstimate_of_logEndpointBound (by omega)
      (hC d hd rfl j (fun i => (D i).toCubeGrid) w hw
        (_root_.Zygmund.DyadicFamilies.Continuous.sliceCoordinateWeight_of_sliceApBoundAt hslice) E hE
        (_root_.Zygmund.DyadicFamilies.HalfOpen.slicing_signed_of_singleton hj)))

/-- The label counts give the overlap bound for the singleton-sign endpoint on half-open grids. -/
public theorem singletonEndpoint_counting : MeasuresSlicingDyadicHalfOpen :=
  halfOpenEndpoint_of_slicingEndpoint slicingEndpointByCounts

/-- The same estimate, with the overlap bound supplied by the martingale
strong maximal estimate on the slices. -/
public theorem singletonEndpoint_martingale : MeasuresSlicingDyadicHalfOpen :=
  halfOpenEndpoint_of_slicingEndpoint _root_.Zygmund.DyadicFamilies.Slicing.slicingEndpoint

end Zygmund.HalfOpen.Slicing
