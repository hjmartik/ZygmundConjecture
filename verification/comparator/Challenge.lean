module
public import Zygmund.Statements
import Lean

open Lean Elab Term in
elab "field_statement% " fld:ident : term => do
  let name ← resolveGlobalConstNoOverload fld
  let field ← getConstInfo name
  let .forallE _ dom body _ := field.type | throwError "Expected a projection"
  unless dom.isConstOf name.getPrefix && !body.hasLooseBVar 0 do
    throwError "Expected a proof-independent field of an unparameterized proposition"
  pure (body.lowerLooseBVars 1 1)

universe u
public def ZygmundDefinitionReference {α : Sort u} (_ : α) : Prop := True
public theorem ZygmundChecked.AdditiveGraphSparseSharpness : Zygmund.Specification.AdditiveGraphSparseSharpness :=
  by sorry
public theorem ZygmundChecked.ClassicalSparseOverlap : Zygmund.Specification.ClassicalSparseOverlap :=
  by sorry
public theorem ZygmundChecked.ClassicalStrongMaximalBounds : Zygmund.Specification.ClassicalStrongMaximalBounds :=
  by sorry
public theorem ZygmundChecked.CommonPatternLabelCount : Zygmund.Specification.CommonPatternLabelCount :=
  by sorry
public theorem ZygmundChecked.ContainmentClassRelations : Zygmund.Specification.ContainmentClassRelations :=
  by sorry
public theorem ZygmundChecked.ContinuousFixedSideProjectionSharpness : Zygmund.Specification.ContinuousFixedSideProjectionSharpness :=
  by sorry
public theorem ZygmundChecked.ContinuousIndependentSideCountingEndpoint : Zygmund.Specification.ContinuousIndependentSideCountingEndpoint :=
  by sorry
public theorem ZygmundChecked.ContinuousIndependentSideEndpoint : Zygmund.Specification.ContinuousIndependentSideEndpoint :=
  by sorry
public theorem ZygmundChecked.ContinuousProjectionStrong : Zygmund.Specification.ContinuousProjectionStrong :=
  by sorry
public theorem ZygmundChecked.ContinuousSliceWeightBounds : Zygmund.Specification.ContinuousSliceWeightBounds :=
  by sorry
public theorem ZygmundChecked.ContinuousSoriaExamples : Zygmund.Specification.ContinuousSoriaExamples :=
  by sorry
public theorem ZygmundChecked.ContinuousSoriaIndependentExamples : Zygmund.Specification.ContinuousSoriaIndependentExamples :=
  by sorry
public theorem ZygmundChecked.ContinuousTransfer : Zygmund.Specification.ContinuousTransfer :=
  by sorry
public theorem ZygmundChecked.ContinuousTransfer.strong : field_statement% Zygmund.Specification.ContinuousTransfer.strong :=
  by sorry
public theorem ZygmundChecked.ContinuousTwoCoordinateEndpoint : Zygmund.Specification.ContinuousTwoCoordinateEndpoint :=
  by sorry
public theorem ZygmundChecked.CoordinateAntitone : ZygmundDefinitionReference @Zygmund.Specification.CoordinateAntitone :=
  by sorry
public theorem ZygmundChecked.CoordinateMonotone : ZygmundDefinitionReference @Zygmund.Specification.CoordinateMonotone :=
  by sorry
public theorem ZygmundChecked.CountingLevelDecomposition : Zygmund.Specification.CountingLevelDecomposition :=
  by sorry
public theorem ZygmundChecked.Density.ComparableLabelLoss : Zygmund.Specification.Density.ComparableLabelLoss :=
  by sorry
public theorem ZygmundChecked.Density.FibreLabelsAndParents : Zygmund.Specification.Density.FibreLabelsAndParents :=
  by sorry
public theorem ZygmundChecked.Density.FibreLabelsMeasurable : Zygmund.Specification.Density.FibreLabelsMeasurable :=
  by sorry
public theorem ZygmundChecked.Density.FibreUpperComparison : ZygmundDefinitionReference @Zygmund.Specification.Density.FibreUpperComparison :=
  by sorry
public theorem ZygmundChecked.Density.IntegratedFibreLabelTail : Zygmund.Specification.Density.IntegratedFibreLabelTail :=
  by sorry
public theorem ZygmundChecked.Density.RectangularShadowFibreBound : Zygmund.Specification.Density.RectangularShadowFibreBound :=
  by sorry
public theorem ZygmundChecked.Density.RectangularWeightOnEachFibre : Zygmund.Specification.Density.RectangularWeightOnEachFibre :=
  by sorry
public theorem ZygmundChecked.Density.StoppingForestProperties : Zygmund.Specification.Density.StoppingForestProperties :=
  by sorry
public theorem ZygmundChecked.Density.StoppingOverlapTail : Zygmund.Specification.Density.StoppingOverlapTail :=
  by sorry
public theorem ZygmundChecked.Density.competitorIntersections : ZygmundDefinitionReference @Zygmund.Specification.Density.competitorIntersections :=
  by sorry
public theorem ZygmundChecked.Density.fibreDensityGoodSet : ZygmundDefinitionReference @Zygmund.Specification.Density.fibreDensityGoodSet :=
  by sorry
public theorem ZygmundChecked.Density.fibreMeasure : ZygmundDefinitionReference @Zygmund.Specification.Density.fibreMeasure :=
  by sorry
public theorem ZygmundChecked.Density.fibreSet : ZygmundDefinitionReference @Zygmund.Specification.Density.fibreSet :=
  by sorry
public theorem ZygmundChecked.Density.generation : ZygmundDefinitionReference @Zygmund.Specification.Density.generation :=
  by sorry
public theorem ZygmundChecked.Density.manyComparableLabels : ZygmundDefinitionReference @Zygmund.Specification.Density.manyComparableLabels :=
  by sorry
public theorem ZygmundChecked.Density.rectangleLabel : ZygmundDefinitionReference @Zygmund.Specification.Density.rectangleLabel :=
  by sorry
public theorem ZygmundChecked.Density.rectangleStoppingParent : ZygmundDefinitionReference @Zygmund.Specification.Density.rectangleStoppingParent :=
  by sorry
public theorem ZygmundChecked.Density.stoppingChildren : ZygmundDefinitionReference @Zygmund.Specification.Density.stoppingChildren :=
  by sorry
public theorem ZygmundChecked.Density.stoppingOverlap : ZygmundDefinitionReference @Zygmund.Specification.Density.stoppingOverlap :=
  by sorry
public theorem ZygmundChecked.Density.stoppingParent : ZygmundDefinitionReference @Zygmund.Specification.Density.stoppingParent :=
  by sorry
public theorem ZygmundChecked.Density.stops : ZygmundDefinitionReference @Zygmund.Specification.Density.stops :=
  by sorry
public theorem ZygmundChecked.DyadicFullGridSliceL2 : Zygmund.Specification.DyadicFullGridSliceL2 :=
  by sorry
public theorem ZygmundChecked.DyadicGraphSlicingEndpoint : Zygmund.Specification.DyadicGraphSlicingEndpoint :=
  by sorry
public theorem ZygmundChecked.DyadicProjectionStrong : Zygmund.Specification.DyadicProjectionStrong :=
  by sorry
public theorem ZygmundChecked.DyadicTwoCoordinateEndpoint : Zygmund.Specification.DyadicTwoCoordinateEndpoint :=
  by sorry
public theorem ZygmundChecked.EndpointEstimate : ZygmundDefinitionReference @Zygmund.Specification.EndpointEstimate :=
  by sorry
public theorem ZygmundChecked.EndpointToStrong : Zygmund.Specification.EndpointToStrong :=
  by sorry
public theorem ZygmundChecked.ExcludesContainmentPattern : ZygmundDefinitionReference @Zygmund.Specification.ExcludesContainmentPattern :=
  by sorry
public theorem ZygmundChecked.ExclusionReverses : Zygmund.Specification.ExclusionReverses :=
  by sorry
public theorem ZygmundChecked.FamilyDoubling : ZygmundDefinitionReference @Zygmund.Specification.FamilyDoubling :=
  by sorry
public theorem ZygmundChecked.FamilyRealizes : ZygmundDefinitionReference @Zygmund.Specification.FamilyRealizes :=
  by sorry
public theorem ZygmundChecked.FiniteCoordinateSeparators : Zygmund.Specification.FiniteCoordinateSeparators :=
  by sorry
public theorem ZygmundChecked.FiniteRectanglesCommonPoint : Zygmund.Specification.FiniteRectanglesCommonPoint :=
  by sorry
public theorem ZygmundChecked.FiveSideEndpointExamples : Zygmund.Specification.FiveSideEndpointExamples :=
  by sorry
public theorem ZygmundChecked.FixedFamilyFiniteReduction : Zygmund.Specification.FixedFamilyFiniteReduction :=
  by sorry
public theorem ZygmundChecked.FixedFamilyOptimalPowers : Zygmund.Specification.FixedFamilyOptimalPowers :=
  by sorry
public theorem ZygmundChecked.FixedRectangleFamily : ZygmundDefinitionReference @Zygmund.Specification.FixedRectangleFamily :=
  by sorry
public theorem ZygmundChecked.FixedSideProjectionSharpness : Zygmund.Specification.FixedSideProjectionSharpness :=
  by sorry
public theorem ZygmundChecked.FreeSideLowerBounds.continuous : field_statement% Zygmund.Specification.FreeSideLowerBounds.continuous :=
  by sorry
public theorem ZygmundChecked.FullVolumeOneBenchmark : Zygmund.Specification.FullVolumeOneBenchmark :=
  by sorry
public theorem ZygmundChecked.GraphSideLengthExclusion : Zygmund.Specification.GraphSideLengthExclusion :=
  by sorry
public theorem ZygmundChecked.GreedySliceSelection : Zygmund.Specification.GreedySliceSelection :=
  by sorry
public theorem ZygmundChecked.HalfOpenGrid : ZygmundDefinitionReference @Zygmund.Specification.HalfOpenGrid :=
  by sorry
public theorem ZygmundChecked.HalfSparseExponential : ZygmundDefinitionReference @Zygmund.Specification.HalfSparseExponential :=
  by sorry
public theorem ZygmundChecked.HaloBound : ZygmundDefinitionReference @Zygmund.Specification.HaloBound :=
  by sorry
public theorem ZygmundChecked.HaloFromL2 : Zygmund.Specification.HaloFromL2 :=
  by sorry
public theorem ZygmundChecked.Incomparable : ZygmundDefinitionReference @Zygmund.Specification.Incomparable :=
  by sorry
public theorem ZygmundChecked.IndependentFactorEndpoint : Zygmund.Specification.IndependentFactorEndpoint :=
  by sorry
public theorem ZygmundChecked.IndependentSideWidthCount : Zygmund.Specification.IndependentSideWidthCount :=
  by sorry
public theorem ZygmundChecked.IntersectionsDetermineScaleSigns : Zygmund.Specification.IntersectionsDetermineScaleSigns :=
  by sorry
public theorem ZygmundChecked.IsMixedPattern : ZygmundDefinitionReference @Zygmund.Specification.IsMixedPattern :=
  by sorry
public theorem ZygmundChecked.IsPatternOn : ZygmundDefinitionReference @Zygmund.Specification.IsPatternOn :=
  by sorry
public theorem ZygmundChecked.IteratedLogDoubling : Zygmund.Specification.IteratedLogDoubling :=
  by sorry
public theorem ZygmundChecked.LabelCountComparison : Zygmund.Specification.LabelCountComparison :=
  by sorry
public theorem ZygmundChecked.LabelCountRescaling : Zygmund.Specification.LabelCountRescaling :=
  by sorry
public theorem ZygmundChecked.LabelCounts.AdmissiblePairwiseLabels : ZygmundDefinitionReference @Zygmund.Specification.LabelCounts.AdmissiblePairwiseLabels :=
  by sorry
public theorem ZygmundChecked.LabelCounts.labelImage : ZygmundDefinitionReference @Zygmund.Specification.LabelCounts.labelImage :=
  by sorry
public theorem ZygmundChecked.LabelCounts.labelVector : ZygmundDefinitionReference @Zygmund.Specification.LabelCounts.labelVector :=
  by sorry
public theorem ZygmundChecked.LabelVectorsInheritExclusions : Zygmund.Specification.LabelVectorsInheritExclusions :=
  by sorry
public theorem ZygmundChecked.LacunaryCellCount : Zygmund.Specification.LacunaryCellCount :=
  by sorry
public theorem ZygmundChecked.LacunaryCornerTest : Zygmund.Specification.LacunaryCornerTest :=
  by sorry
public theorem ZygmundChecked.LacunaryDistanceCases : Zygmund.Specification.LacunaryDistanceCases :=
  by sorry
public theorem ZygmundChecked.LacunaryDistanceCrossings : Zygmund.Specification.LacunaryDistanceCrossings :=
  by sorry
public theorem ZygmundChecked.LacunaryDyadicEndpoint : Zygmund.Specification.LacunaryDyadicEndpoint :=
  by sorry
public theorem ZygmundChecked.LacunaryLocalCellCount : Zygmund.Specification.LacunaryLocalCellCount :=
  by sorry
public theorem ZygmundChecked.LacunaryRoundedWidth : Zygmund.Specification.LacunaryRoundedWidth :=
  by sorry
public theorem ZygmundChecked.LacunarySharpnessExtended : Zygmund.Specification.LacunarySharpnessExtended :=
  by sorry
public theorem ZygmundChecked.LacunarySideLengthGeometry : Zygmund.Specification.LacunarySideLengthGeometry :=
  by sorry
public theorem ZygmundChecked.LacunaryWindowSelection : Zygmund.Specification.LacunaryWindowSelection :=
  by sorry
public theorem ZygmundChecked.LebesgueLocalWidthOverlap : Zygmund.Specification.LebesgueLocalWidthOverlap :=
  by sorry
public theorem ZygmundChecked.LocalOverlapToMoments : Zygmund.Specification.LocalOverlapToMoments :=
  by sorry
public theorem ZygmundChecked.LocalSparseOverlap : Zygmund.Specification.LocalSparseOverlap :=
  by sorry
public theorem ZygmundChecked.LocalWidthOverlap : Zygmund.Specification.LocalWidthOverlap :=
  by sorry
public theorem ZygmundChecked.Martingale.AverageOfDifference : Zygmund.Specification.Martingale.AverageOfDifference :=
  by sorry
public theorem ZygmundChecked.Martingale.AveragingFamilyGeometry : Zygmund.Specification.Martingale.AveragingFamilyGeometry :=
  by sorry
public theorem ZygmundChecked.Martingale.AveragingRectangleContainment : Zygmund.Specification.Martingale.AveragingRectangleContainment :=
  by sorry
public theorem ZygmundChecked.Martingale.AveragingRectanglesDescription : Zygmund.Specification.Martingale.AveragingRectanglesDescription :=
  by sorry
public theorem ZygmundChecked.Martingale.ConstantOnBottomRectangles : ZygmundDefinitionReference @Zygmund.Specification.Martingale.ConstantOnBottomRectangles :=
  by sorry
public theorem ZygmundChecked.Martingale.CrossAverageDenominator : Zygmund.Specification.Martingale.CrossAverageDenominator :=
  by sorry
public theorem ZygmundChecked.Martingale.CrossPartitionCovers : Zygmund.Specification.Martingale.CrossPartitionCovers :=
  by sorry
public theorem ZygmundChecked.Martingale.FiniteMaximalEstimate : Zygmund.Specification.Martingale.FiniteMaximalEstimate :=
  by sorry
public theorem ZygmundChecked.Martingale.FiniteTestFunction : ZygmundDefinitionReference @Zygmund.Specification.Martingale.FiniteTestFunction :=
  by sorry
public theorem ZygmundChecked.Martingale.IsFiniteTop : ZygmundDefinitionReference @Zygmund.Specification.Martingale.IsFiniteTop :=
  by sorry
public theorem ZygmundChecked.Martingale.MaximalSquareFunctionEstimate : Zygmund.Specification.Martingale.MaximalSquareFunctionEstimate :=
  by sorry
public theorem ZygmundChecked.Martingale.MaximalSquareFunctionReduction : Zygmund.Specification.Martingale.MaximalSquareFunctionReduction :=
  by sorry
public theorem ZygmundChecked.Martingale.OrdinaryProductMaximalEstimate : Zygmund.Specification.Martingale.OrdinaryProductMaximalEstimate :=
  by sorry
public theorem ZygmundChecked.Martingale.OrthogonalDifferences : Zygmund.Specification.Martingale.OrthogonalDifferences :=
  by sorry
public theorem ZygmundChecked.Martingale.ProductWeightedSquareFunctionEstimate : Zygmund.Specification.Martingale.ProductWeightedSquareFunctionEstimate :=
  by sorry
public theorem ZygmundChecked.Martingale.ProjectedMaximalEstimate : Zygmund.Specification.Martingale.ProjectedMaximalEstimate :=
  by sorry
public theorem ZygmundChecked.Martingale.ProjectedSquareFunctionEstimate : Zygmund.Specification.Martingale.ProjectedSquareFunctionEstimate :=
  by sorry
public theorem ZygmundChecked.Martingale.ProjectionDifferences : Zygmund.Specification.Martingale.ProjectionDifferences :=
  by sorry
public theorem ZygmundChecked.Martingale.ProjectionFullSum : Zygmund.Specification.Martingale.ProjectionFullSum :=
  by sorry
public theorem ZygmundChecked.Martingale.ProjectionPartialAverages : Zygmund.Specification.Martingale.ProjectionPartialAverages :=
  by sorry
public theorem ZygmundChecked.Martingale.ProjectionPreservesAverages : Zygmund.Specification.Martingale.ProjectionPreservesAverages :=
  by sorry
public theorem ZygmundChecked.Martingale.ProjectionProperties : Zygmund.Specification.Martingale.ProjectionProperties :=
  by sorry
public theorem ZygmundChecked.Martingale.RepresentationOfAverages : Zygmund.Specification.Martingale.RepresentationOfAverages :=
  by sorry
public theorem ZygmundChecked.Martingale.ScalarEstimate : Zygmund.Specification.Martingale.ScalarEstimate :=
  by sorry
public theorem ZygmundChecked.Martingale.WeightedSquareFunctionEstimate : Zygmund.Specification.Martingale.WeightedSquareFunctionEstimate :=
  by sorry
public theorem ZygmundChecked.Martingale.averagingRectangles : ZygmundDefinitionReference @Zygmund.Specification.Martingale.averagingRectangles :=
  by sorry
public theorem ZygmundChecked.Martingale.combinedSquareFunction : ZygmundDefinitionReference @Zygmund.Specification.Martingale.combinedSquareFunction :=
  by sorry
public theorem ZygmundChecked.Martingale.coordinateAverage : ZygmundDefinitionReference @Zygmund.Specification.Martingale.coordinateAverage :=
  by sorry
public theorem ZygmundChecked.Martingale.coordinateDifference : ZygmundDefinitionReference @Zygmund.Specification.Martingale.coordinateDifference :=
  by sorry
public theorem ZygmundChecked.Martingale.crossAverage : ZygmundDefinitionReference @Zygmund.Specification.Martingale.crossAverage :=
  by sorry
public theorem ZygmundChecked.Martingale.crossCandidates : ZygmundDefinitionReference @Zygmund.Specification.Martingale.crossCandidates :=
  by sorry
public theorem ZygmundChecked.Martingale.crossPartition : ZygmundDefinitionReference @Zygmund.Specification.Martingale.crossPartition :=
  by sorry
public theorem ZygmundChecked.Martingale.finiteRectangles : ZygmundDefinitionReference @Zygmund.Specification.Martingale.finiteRectangles :=
  by sorry
public theorem ZygmundChecked.Martingale.fullAverage : ZygmundDefinitionReference @Zygmund.Specification.Martingale.fullAverage :=
  by sorry
public theorem ZygmundChecked.Martingale.fullDifference : ZygmundDefinitionReference @Zygmund.Specification.Martingale.fullDifference :=
  by sorry
public theorem ZygmundChecked.Martingale.partialSquareFunction : ZygmundDefinitionReference @Zygmund.Specification.Martingale.partialSquareFunction :=
  by sorry
public theorem ZygmundChecked.Martingale.squareFunction : ZygmundDefinitionReference @Zygmund.Specification.Martingale.squareFunction :=
  by sorry
public theorem ZygmundChecked.MixedSignSmallOverlap : Zygmund.Specification.MixedSignSmallOverlap :=
  by sorry
public theorem ZygmundChecked.MixedSignWidthLabelBound : Zygmund.Specification.MixedSignWidthLabelBound :=
  by sorry
public theorem ZygmundChecked.MomentsAndExponentialIntegrability : Zygmund.Specification.MomentsAndExponentialIntegrability :=
  by sorry
public theorem ZygmundChecked.MonomialExclusions : Zygmund.Specification.MonomialExclusions :=
  by sorry
public theorem ZygmundChecked.MonomialMaximalBounds : Zygmund.Specification.MonomialMaximalBounds :=
  by sorry
public theorem ZygmundChecked.MonomialSideSharpness : Zygmund.Specification.MonomialSideSharpness :=
  by sorry
public theorem ZygmundChecked.MonotoneGraphExcludesPattern : Zygmund.Specification.MonotoneGraphExcludesPattern :=
  by sorry
public theorem ZygmundChecked.MonotoneLabelsToIntervalCells : Zygmund.Specification.MonotoneLabelsToIntervalCells :=
  by sorry
public theorem ZygmundChecked.OpenClosedMaximalAgreement : Zygmund.Specification.OpenClosedMaximalAgreement :=
  by sorry
public theorem ZygmundChecked.OrderedCoordinatePairBounds : Zygmund.Specification.OrderedCoordinatePairBounds :=
  by sorry
public theorem ZygmundChecked.OrderedSliceSelection : Zygmund.Specification.OrderedSliceSelection :=
  by sorry
public theorem ZygmundChecked.OrderedSparseSelection : Zygmund.Specification.OrderedSparseSelection :=
  by sorry
public theorem ZygmundChecked.OrdinaryDyadicEndpoint : Zygmund.Specification.OrdinaryDyadicEndpoint :=
  by sorry
public theorem ZygmundChecked.OrdinarySmallOverlapSharpPower : Zygmund.Specification.OrdinarySmallOverlapSharpPower :=
  by sorry
public theorem ZygmundChecked.OriginalSoriaSideLengths : Zygmund.Specification.OriginalSoriaSideLengths :=
  by sorry
public theorem ZygmundChecked.Point : ZygmundDefinitionReference @Zygmund.Specification.Point :=
  by sorry
public theorem ZygmundChecked.PositiveMonomialOrder : Zygmund.Specification.PositiveMonomialOrder :=
  by sorry
public theorem ZygmundChecked.PrescribedDyadicCover : Zygmund.Specification.PrescribedDyadicCover :=
  by sorry
public theorem ZygmundChecked.ProjectionLabelCount : Zygmund.Specification.ProjectionLabelCount :=
  by sorry
public theorem ZygmundChecked.ReciprocalPairEndpoint : Zygmund.Specification.ReciprocalPairEndpoint :=
  by sorry
public theorem ZygmundChecked.Rectangle : ZygmundDefinitionReference @Zygmund.Specification.Rectangle :=
  by sorry
public theorem ZygmundChecked.RectangularAInfty : ZygmundDefinitionReference @Zygmund.Specification.RectangularAInfty :=
  by sorry
public theorem ZygmundChecked.RectangularAp : ZygmundDefinitionReference @Zygmund.Specification.RectangularAp :=
  by sorry
public theorem ZygmundChecked.RectangularDensityComparison : Zygmund.Specification.RectangularDensityComparison :=
  by sorry
public theorem ZygmundChecked.RectangularWeightFamilyDoubling : Zygmund.Specification.RectangularWeightFamilyDoubling :=
  by sorry
public theorem ZygmundChecked.RetainedPiecesIntegral : Zygmund.Specification.RetainedPiecesIntegral :=
  by sorry
public theorem ZygmundChecked.RoundedFamilyExcludesPatterns : Zygmund.Specification.RoundedFamilyExcludesPatterns :=
  by sorry
public theorem ZygmundChecked.RoundedIndependentSideCount : Zygmund.Specification.RoundedIndependentSideCount :=
  by sorry
public theorem ZygmundChecked.RoundedOrderedPairLabelBound : Zygmund.Specification.RoundedOrderedPairLabelBound :=
  by sorry
public theorem ZygmundChecked.RoundedScaleBounds : Zygmund.Specification.RoundedScaleBounds :=
  by sorry
public theorem ZygmundChecked.SelectedOverlapPairing : Zygmund.Specification.SelectedOverlapPairing :=
  by sorry
public theorem ZygmundChecked.SelectedSliceEndpoint : Zygmund.Specification.SelectedSliceEndpoint :=
  by sorry
public theorem ZygmundChecked.SelectedSliceSparse : Zygmund.Specification.SelectedSliceSparse :=
  by sorry
public theorem ZygmundChecked.SetSparse : ZygmundDefinitionReference @Zygmund.Specification.SetSparse :=
  by sorry
public theorem ZygmundChecked.SideLengthMap : ZygmundDefinitionReference @Zygmund.Specification.SideLengthMap :=
  by sorry
public theorem ZygmundChecked.SignedClassSharpPowers : Zygmund.Specification.SignedClassSharpPowers :=
  by sorry
public theorem ZygmundChecked.SignedDistinctLabelBound : Zygmund.Specification.SignedDistinctLabelBound :=
  by sorry
public theorem ZygmundChecked.SignedWeaklyIncomparable : ZygmundDefinitionReference @Zygmund.Specification.SignedWeaklyIncomparable :=
  by sorry
public theorem ZygmundChecked.SingletonSignedEndpoint : Zygmund.Specification.SingletonSignedEndpoint :=
  by sorry
public theorem ZygmundChecked.SingletonSignedSparseOverlap : Zygmund.Specification.SingletonSignedSparseOverlap :=
  by sorry
public theorem ZygmundChecked.SliceApBoundAt : ZygmundDefinitionReference @Zygmund.Specification.SliceApBoundAt :=
  by sorry
public theorem ZygmundChecked.SmallMutualOverlap : ZygmundDefinitionReference @Zygmund.Specification.SmallMutualOverlap :=
  by sorry
public theorem ZygmundChecked.SmallMutualOverlapSelection : Zygmund.Specification.SmallMutualOverlapSelection :=
  by sorry
public theorem ZygmundChecked.SoriaCountLowerBound : Zygmund.Specification.SoriaCountLowerBound :=
  by sorry
public theorem ZygmundChecked.SoriaCounterexampleUpper : Zygmund.Specification.SoriaCounterexampleUpper :=
  by sorry
public theorem ZygmundChecked.SoriaSuccessiveRealizations : Zygmund.Specification.SoriaSuccessiveRealizations :=
  by sorry
public theorem ZygmundChecked.SparseOverlapToEndpoint : Zygmund.Specification.SparseOverlapToEndpoint :=
  by sorry
public theorem ZygmundChecked.SparseOverlapToStrong : Zygmund.Specification.SparseOverlapToStrong :=
  by sorry
public theorem ZygmundChecked.StrictLabelsGiveContainment : Zygmund.Specification.StrictLabelsGiveContainment :=
  by sorry
public theorem ZygmundChecked.StrongEstimate : ZygmundDefinitionReference @Zygmund.Specification.StrongEstimate :=
  by sorry
public theorem ZygmundChecked.StrongToSparseOverlap : Zygmund.Specification.StrongToSparseOverlap :=
  by sorry
public theorem ZygmundChecked.SuccessiveSideExclusions : Zygmund.Specification.SuccessiveSideExclusions :=
  by sorry
public theorem ZygmundChecked.SuccessiveSideMaximalBounds : Zygmund.Specification.SuccessiveSideMaximalBounds :=
  by sorry
public theorem ZygmundChecked.SuccessiveSideSharpness : Zygmund.Specification.SuccessiveSideSharpness :=
  by sorry
public theorem ZygmundChecked.LebesgueReyMaximalAndSparseOverlap.overlapSharp : field_statement% Zygmund.Specification.LebesgueReyMaximalAndSparseOverlap.overlapSharp :=
  by sorry
public theorem ZygmundChecked.LebesgueReyMaximalAndSparseOverlap.strongSharp : field_statement% Zygmund.Specification.LebesgueReyMaximalAndSparseOverlap.strongSharp :=
  by sorry
public theorem ZygmundChecked.ThreeFreeMonomialPatterns : Zygmund.Specification.ThreeFreeMonomialPatterns :=
  by sorry
public theorem ZygmundChecked.ThreeFreeMonomialStrongBound : Zygmund.Specification.ThreeFreeMonomialStrongBound :=
  by sorry
public theorem ZygmundChecked.TuplesExclude : ZygmundDefinitionReference @Zygmund.Specification.TuplesExclude :=
  by sorry
public theorem ZygmundChecked.TwoCoordinateDyadicProjection : Zygmund.Specification.TwoCoordinateDyadicProjection :=
  by sorry
public theorem ZygmundChecked.TwoCoordinateLabelCount : Zygmund.Specification.TwoCoordinateLabelCount :=
  by sorry
public theorem ZygmundChecked.Statements.CompressDyadicLabels : Zygmund.Statements.CompressDyadicLabels :=
  by sorry
public theorem ZygmundChecked.Statements.CoordinateHalfRetention : Zygmund.Statements.CoordinateHalfRetention :=
  by sorry
public theorem ZygmundChecked.Statements.SuccessiveAndMonomialSideMaximalBounds : Zygmund.Statements.SuccessiveAndMonomialSideMaximalBounds :=
  by sorry
public theorem ZygmundChecked.Statements.DyadicFreeSideLowerBounds : Zygmund.Statements.DyadicFreeSideLowerBounds :=
  by sorry
public theorem ZygmundChecked.Statements.DyadicLabelRootBound : Zygmund.Statements.DyadicLabelRootBound :=
  by sorry
public theorem ZygmundChecked.Statements.DyadicProductTest : Zygmund.Statements.DyadicProductTest :=
  by sorry
public theorem ZygmundChecked.Statements.DyadicSoriaExample : Zygmund.Statements.DyadicSoriaExample :=
  by sorry
public theorem ZygmundChecked.Statements.LastNegativeSignDyadicEndpoint : Zygmund.Statements.LastNegativeSignDyadicEndpoint :=
  by sorry
public theorem ZygmundChecked.Statements.IntegerPowers.MissingLabelBound : Zygmund.Statements.IntegerPowers.MissingLabelBound :=
  by sorry
public theorem ZygmundChecked.Statements.IntegerPowers.SideLengthPowerTheorem : Zygmund.Statements.IntegerPowers.SideLengthPowerTheorem :=
  by sorry
public theorem ZygmundChecked.Statements.IntegerStrongGrowth : Zygmund.Statements.IntegerStrongGrowth :=
  by sorry
public theorem ZygmundChecked.Statements.LabelCountGrowth : Zygmund.Statements.LabelCountGrowth :=
  by sorry
public theorem ZygmundChecked.Statements.LacunaryLabelConstruction : Zygmund.Statements.LacunaryLabelConstruction :=
  by sorry
public theorem ZygmundChecked.Statements.LacunaryQuadraticLabelCount : Zygmund.Statements.LacunaryQuadraticLabelCount :=
  by sorry
public theorem ZygmundChecked.Statements.LacunaryIteratedLogarithmAndStrongBounds : Zygmund.Statements.LacunaryIteratedLogarithmAndStrongBounds :=
  by sorry
public theorem ZygmundChecked.Statements.MaximalBoundsFromLabelCounts : Zygmund.Statements.MaximalBoundsFromLabelCounts :=
  by sorry
public theorem ZygmundChecked.Statements.MinimumCoordinateLabelBound : Zygmund.Statements.MinimumCoordinateLabelBound :=
  by sorry
public theorem ZygmundChecked.Statements.WeaklyIncomparableMaximalAndSparseOverlap : Zygmund.Statements.WeaklyIncomparableMaximalAndSparseOverlap :=
  by sorry
public theorem ZygmundChecked.Statements.ContinuousSeparatelyMonotoneMaximalBounds : Zygmund.Statements.ContinuousSeparatelyMonotoneMaximalBounds :=
  by sorry
public theorem ZygmundChecked.Statements.SignedWeaklyIncomparableMaximalBounds : Zygmund.Statements.SignedWeaklyIncomparableMaximalBounds :=
  by sorry
public theorem ZygmundChecked.Statements.DyadicEndpointBySlicing : Zygmund.Statements.DyadicEndpointBySlicing :=
  by sorry
public theorem ZygmundChecked.Statements.ZygmundConjecture : Zygmund.Statements.ZygmundConjecture :=
  by sorry
public theorem ZygmundChecked.Statements.ZygmundConjecture.endpoint : field_statement% Zygmund.Statements.ZygmundConjecture.endpoint :=
  by sorry
public theorem ZygmundChecked.Statements.ZygmundConjecture.sharpness : field_statement% Zygmund.Statements.ZygmundConjecture.sharpness :=
  by sorry
public theorem ZygmundChecked.Statements.SingletonSignDyadicEndpoint : Zygmund.Statements.SingletonSignDyadicEndpoint :=
  by sorry
public theorem ZygmundChecked.Statements.DyadicZygmundEndpoint : Zygmund.Statements.DyadicZygmundEndpoint :=
  by sorry
public theorem ZygmundChecked.Statements.ReyMaximalAndSparseOverlap : Zygmund.Statements.ReyMaximalAndSparseOverlap :=
  by sorry
public theorem ZygmundChecked.Statements.SeparatelyMonotoneMaximalBounds : Zygmund.Statements.SeparatelyMonotoneMaximalBounds :=
  by sorry
public theorem ZygmundChecked.Statements.SeparatelyMonotoneMaximalBounds.endpointSharp : field_statement% Zygmund.Statements.SeparatelyMonotoneMaximalBounds.endpointSharp :=
  by sorry
public theorem ZygmundChecked.Statements.SignedDyadicMaximalBounds : Zygmund.Statements.SignedDyadicMaximalBounds :=
  by sorry
public theorem ZygmundChecked.Statements.SignedDyadicMaximalBounds.ordinaryObstruction : field_statement% Zygmund.Statements.SignedDyadicMaximalBounds.ordinaryObstruction :=
  by sorry
public theorem ZygmundChecked.Statements.MaximalCountingPrinciple : Zygmund.Statements.MaximalCountingPrinciple :=
  by sorry
public theorem ZygmundChecked.Statements.MaximalCountingPrinciple.lower : field_statement% Zygmund.Statements.MaximalCountingPrinciple.lower :=
  by sorry
public theorem ZygmundChecked.Statements.MaximalCountingPrinciple.upper : field_statement% Zygmund.Statements.MaximalCountingPrinciple.upper :=
  by sorry
public theorem ZygmundChecked.Statements.DependentSideMaximalBounds : Zygmund.Statements.DependentSideMaximalBounds :=
  by sorry
public theorem ZygmundChecked.Statements.DependentSideMaximalBounds.successive : field_statement% Zygmund.Statements.DependentSideMaximalBounds.successive :=
  by sorry
public theorem ZygmundChecked.Statements.DependentSideMaximalBounds.successiveSharpness : field_statement% Zygmund.Statements.DependentSideMaximalBounds.successiveSharpness :=
  by sorry
public theorem ZygmundChecked.Statements.LacunaryVolumeOneMaximalBounds : Zygmund.Statements.LacunaryVolumeOneMaximalBounds :=
  by sorry
public theorem ZygmundChecked.Statements.LacunaryVolumeOneMaximalBounds.strongLower : field_statement% Zygmund.Statements.LacunaryVolumeOneMaximalBounds.strongLower :=
  by sorry
public theorem ZygmundChecked.Statements.LacunaryVolumeOneMaximalBounds.upper : field_statement% Zygmund.Statements.LacunaryVolumeOneMaximalBounds.upper :=
  by sorry
public theorem ZygmundChecked.Statements.LacunaryVolumeOneMaximalBounds.youngLower : field_statement% Zygmund.Statements.LacunaryVolumeOneMaximalBounds.youngLower :=
  by sorry
public theorem ZygmundChecked.Statements.UniformExclusionCounts : Zygmund.Statements.UniformExclusionCounts :=
  by sorry
public theorem ZygmundChecked.Statements.WeightedSignedMaximal : Zygmund.Statements.WeightedSignedMaximal :=
  by sorry
public theorem ZygmundChecked.Statements.CoordinatewiseNondecreasingEndpoint : Zygmund.Statements.CoordinatewiseNondecreasingEndpoint :=
  by sorry
public theorem ZygmundChecked.VolumeOneRectangles : Zygmund.Specification.VolumeOneRectangles :=
  by sorry
public theorem ZygmundChecked.WeakIncomparabilityOfSlices : Zygmund.Specification.WeakIncomparabilityOfSlices :=
  by sorry
public theorem ZygmundChecked.WeaklyIncomparable : ZygmundDefinitionReference @Zygmund.Specification.WeaklyIncomparable :=
  by sorry
public theorem ZygmundChecked.WeaklyIncomparableMaximalEstimate : Zygmund.Specification.WeaklyIncomparableMaximalEstimate :=
  by sorry
public theorem ZygmundChecked.WeaklyIncomparableOverlap : Zygmund.Specification.WeaklyIncomparableOverlap :=
  by sorry
public theorem ZygmundChecked.WeaklyIncomparableWithMixedSigns : ZygmundDefinitionReference @Zygmund.Specification.WeaklyIncomparableWithMixedSigns :=
  by sorry
public theorem ZygmundChecked.WeightedFullGridEndpoint : Zygmund.Specification.WeightedFullGridEndpoint :=
  by sorry
public theorem ZygmundChecked.WeightedMaximalComparison : Zygmund.Specification.WeightedMaximalComparison :=
  by sorry
public theorem ZygmundChecked.WeightedMaximalTransfer : Zygmund.Specification.WeightedMaximalTransfer :=
  by sorry
public theorem ZygmundChecked.WeightedMixedSignDyadicEndpoint : Zygmund.Specification.WeightedMixedSignDyadicEndpoint :=
  by sorry
public theorem ZygmundChecked.WeightedMonotoneBounds : Zygmund.Specification.WeightedMonotoneBounds :=
  by sorry
public theorem ZygmundChecked.WeightedMonotoneDyadicCountingEndpoint : Zygmund.Specification.WeightedMonotoneDyadicCountingEndpoint :=
  by sorry
public theorem ZygmundChecked.WeightedNonincreasingEndpoint : Zygmund.Specification.WeightedNonincreasingEndpoint :=
  by sorry
public theorem ZygmundChecked.WeightedWeaklyIncomparableMaximal : Zygmund.Specification.WeightedWeaklyIncomparableMaximal :=
  by sorry
public theorem ZygmundChecked.cubeIco : ZygmundDefinitionReference @Zygmund.Specification.cubeIco :=
  by sorry
public theorem ZygmundChecked.cubeRectangles : ZygmundDefinitionReference @Zygmund.Specification.cubeRectangles :=
  by sorry
public theorem ZygmundChecked.densityMassSum : ZygmundDefinitionReference @Zygmund.Specification.densityMassSum :=
  by sorry
public theorem ZygmundChecked.densitySubfamily : ZygmundDefinitionReference @Zygmund.Specification.densitySubfamily :=
  by sorry
public theorem ZygmundChecked.distinctCount : ZygmundDefinitionReference @Zygmund.Specification.distinctCount :=
  by sorry
public theorem ZygmundChecked.dyadicScaleRectangles : ZygmundDefinitionReference @Zygmund.Specification.dyadicScaleRectangles :=
  by sorry
public theorem ZygmundChecked.dyadicZygmundRectangles : ZygmundDefinitionReference @Zygmund.Specification.dyadicZygmundRectangles :=
  by sorry
public theorem ZygmundChecked.graphSideLengths : ZygmundDefinitionReference @Zygmund.Specification.graphSideLengths :=
  by sorry
public theorem ZygmundChecked.gridChildren : ZygmundDefinitionReference @Zygmund.Specification.gridChildren :=
  by sorry
public theorem ZygmundChecked.lacunaryLogLines : ZygmundDefinitionReference @Zygmund.Specification.lacunaryLogLines :=
  by sorry
public theorem ZygmundChecked.lacunaryLogScales : ZygmundDefinitionReference @Zygmund.Specification.lacunaryLogScales :=
  by sorry
public theorem ZygmundChecked.openRectangle : ZygmundDefinitionReference @Zygmund.Specification.openRectangle :=
  by sorry
public theorem ZygmundChecked.rectangleChildren : ZygmundDefinitionReference @Zygmund.Specification.rectangleChildren :=
  by sorry
public theorem ZygmundChecked.rectangleIco : ZygmundDefinitionReference @Zygmund.Specification.rectangleIco :=
  by sorry
public theorem ZygmundChecked.roundedRectangles : ZygmundDefinitionReference @Zygmund.Specification.roundedRectangles :=
  by sorry
public theorem ZygmundChecked.rounding : ZygmundDefinitionReference @Zygmund.Specification.rounding :=
  by sorry
public theorem ZygmundChecked.scaleRectangles : ZygmundDefinitionReference @Zygmund.Specification.scaleRectangles :=
  by sorry
public theorem ZygmundChecked.setAverage : ZygmundDefinitionReference @Zygmund.Specification.setAverage :=
  by sorry
public theorem ZygmundChecked.setAverageMaximal : ZygmundDefinitionReference @Zygmund.Specification.setAverageMaximal :=
  by sorry
public theorem ZygmundChecked.setOverlap : ZygmundDefinitionReference @Zygmund.Specification.setOverlap :=
  by sorry
public theorem ZygmundChecked.setShadow : ZygmundDefinitionReference @Zygmund.Specification.setShadow :=
  by sorry
public theorem ZygmundChecked.sliceFamilyIco : ZygmundDefinitionReference @Zygmund.Specification.sliceFamilyIco :=
  by sorry
public theorem ZygmundChecked.sliceMeasure : ZygmundDefinitionReference @Zygmund.Specification.sliceMeasure :=
  by sorry
public theorem ZygmundChecked.standardVolumeOneGraph : ZygmundDefinitionReference @Zygmund.Specification.standardVolumeOneGraph :=
  by sorry
public theorem ZygmundChecked.volumeOneDyadicRectangles : ZygmundDefinitionReference @Zygmund.Specification.volumeOneDyadicRectangles :=
  by sorry
public theorem ZygmundChecked.volumeOneOpenRectangles : ZygmundDefinitionReference @Zygmund.Specification.volumeOneOpenRectangles :=
  by sorry
public theorem ZygmundChecked.volumeOneScaleMap : ZygmundDefinitionReference @Zygmund.Specification.volumeOneScaleMap :=
  by sorry
public theorem ZygmundChecked.widthCount : ZygmundDefinitionReference @Zygmund.Specification.widthCount :=
  by sorry
public theorem ZygmundChecked.zygmundRectangles : ZygmundDefinitionReference @Zygmund.Specification.zygmundRectangles :=
  by sorry
