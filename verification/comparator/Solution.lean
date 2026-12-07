module
public import Zygmund.Statements
public import Zygmund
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
  Zygmund.Proofs.additiveGraphSparseSharpness
public theorem ZygmundChecked.ClassicalSparseOverlap : Zygmund.Specification.ClassicalSparseOverlap :=
  Zygmund.Proofs.classicalSparseOverlap
public theorem ZygmundChecked.ClassicalStrongMaximalBounds : Zygmund.Specification.ClassicalStrongMaximalBounds :=
  Zygmund.Proofs.classicalStrongMaximalBounds
public theorem ZygmundChecked.CommonPatternLabelCount : Zygmund.Specification.CommonPatternLabelCount :=
  Zygmund.Proofs.commonPatternLabelCount
public theorem ZygmundChecked.ContainmentClassRelations : Zygmund.Specification.ContainmentClassRelations :=
  Zygmund.Proofs.containmentClassRelations
public theorem ZygmundChecked.ContinuousFixedSideProjectionSharpness : Zygmund.Specification.ContinuousFixedSideProjectionSharpness :=
  Zygmund.Proofs.continuousFixedSideProjectionSharpness
public theorem ZygmundChecked.ContinuousIndependentSideCountingEndpoint : Zygmund.Specification.ContinuousIndependentSideCountingEndpoint :=
  Zygmund.Proofs.continuousIndependentSideCountingEndpoint
public theorem ZygmundChecked.ContinuousIndependentSideEndpoint : Zygmund.Specification.ContinuousIndependentSideEndpoint :=
  Zygmund.Proofs.continuousIndependentSideEndpoint
public theorem ZygmundChecked.ContinuousProjectionStrong : Zygmund.Specification.ContinuousProjectionStrong :=
  Zygmund.Proofs.continuousProjectionStrong
public theorem ZygmundChecked.ContinuousSliceWeightBounds : Zygmund.Specification.ContinuousSliceWeightBounds :=
  Zygmund.Proofs.continuousSliceWeightBounds
public theorem ZygmundChecked.ContinuousSoriaExamples : Zygmund.Specification.ContinuousSoriaExamples :=
  Zygmund.Proofs.continuousSoriaExamples
public theorem ZygmundChecked.ContinuousSoriaIndependentExamples : Zygmund.Specification.ContinuousSoriaIndependentExamples :=
  Zygmund.Proofs.continuousSoriaIndependentExamples
public theorem ZygmundChecked.ContinuousTransfer : Zygmund.Specification.ContinuousTransfer :=
  Zygmund.Proofs.continuousTransfer
public theorem ZygmundChecked.ContinuousTransfer.strong : field_statement% Zygmund.Specification.ContinuousTransfer.strong :=
  @Zygmund.Specification.ContinuousTransfer.strong Zygmund.Proofs.continuousTransfer
public theorem ZygmundChecked.ContinuousTwoCoordinateEndpoint : Zygmund.Specification.ContinuousTwoCoordinateEndpoint :=
  Zygmund.Proofs.continuousTwoCoordinateEndpoint
public theorem ZygmundChecked.CoordinateAntitone : ZygmundDefinitionReference @Zygmund.Specification.CoordinateAntitone :=
  True.intro
public theorem ZygmundChecked.CoordinateMonotone : ZygmundDefinitionReference @Zygmund.Specification.CoordinateMonotone :=
  True.intro
public theorem ZygmundChecked.CountingLevelDecomposition : Zygmund.Specification.CountingLevelDecomposition :=
  Zygmund.Proofs.Supporting.countingLevelDecomposition
public theorem ZygmundChecked.Density.ComparableLabelLoss : Zygmund.Specification.Density.ComparableLabelLoss :=
  Zygmund.Proofs.Supporting.comparableLabelLoss
public theorem ZygmundChecked.Density.FibreLabelsAndParents : Zygmund.Specification.Density.FibreLabelsAndParents :=
  Zygmund.Proofs.Supporting.fibreLabelsAndParents
public theorem ZygmundChecked.Density.FibreLabelsMeasurable : Zygmund.Specification.Density.FibreLabelsMeasurable :=
  Zygmund.Proofs.Supporting.fibreLabelsMeasurable
public theorem ZygmundChecked.Density.FibreUpperComparison : ZygmundDefinitionReference @Zygmund.Specification.Density.FibreUpperComparison :=
  True.intro
public theorem ZygmundChecked.Density.IntegratedFibreLabelTail : Zygmund.Specification.Density.IntegratedFibreLabelTail :=
  Zygmund.Proofs.Supporting.integratedFibreLabelTail
public theorem ZygmundChecked.Density.RectangularShadowFibreBound : Zygmund.Specification.Density.RectangularShadowFibreBound :=
  Zygmund.Proofs.Supporting.rectangularShadowFibreBound
public theorem ZygmundChecked.Density.RectangularWeightOnEachFibre : Zygmund.Specification.Density.RectangularWeightOnEachFibre :=
  Zygmund.Proofs.Supporting.rectangularWeightOnEachFibre
public theorem ZygmundChecked.Density.StoppingForestProperties : Zygmund.Specification.Density.StoppingForestProperties :=
  Zygmund.Proofs.Supporting.stoppingForestProperties
public theorem ZygmundChecked.Density.StoppingOverlapTail : Zygmund.Specification.Density.StoppingOverlapTail :=
  Zygmund.Proofs.Supporting.stoppingOverlapTail
public theorem ZygmundChecked.Density.competitorIntersections : ZygmundDefinitionReference @Zygmund.Specification.Density.competitorIntersections :=
  True.intro
public theorem ZygmundChecked.Density.fibreDensityGoodSet : ZygmundDefinitionReference @Zygmund.Specification.Density.fibreDensityGoodSet :=
  True.intro
public theorem ZygmundChecked.Density.fibreMeasure : ZygmundDefinitionReference @Zygmund.Specification.Density.fibreMeasure :=
  True.intro
public theorem ZygmundChecked.Density.fibreSet : ZygmundDefinitionReference @Zygmund.Specification.Density.fibreSet :=
  True.intro
public theorem ZygmundChecked.Density.generation : ZygmundDefinitionReference @Zygmund.Specification.Density.generation :=
  True.intro
public theorem ZygmundChecked.Density.manyComparableLabels : ZygmundDefinitionReference @Zygmund.Specification.Density.manyComparableLabels :=
  True.intro
public theorem ZygmundChecked.Density.rectangleLabel : ZygmundDefinitionReference @Zygmund.Specification.Density.rectangleLabel :=
  True.intro
public theorem ZygmundChecked.Density.rectangleStoppingParent : ZygmundDefinitionReference @Zygmund.Specification.Density.rectangleStoppingParent :=
  True.intro
public theorem ZygmundChecked.Density.stoppingChildren : ZygmundDefinitionReference @Zygmund.Specification.Density.stoppingChildren :=
  True.intro
public theorem ZygmundChecked.Density.stoppingOverlap : ZygmundDefinitionReference @Zygmund.Specification.Density.stoppingOverlap :=
  True.intro
public theorem ZygmundChecked.Density.stoppingParent : ZygmundDefinitionReference @Zygmund.Specification.Density.stoppingParent :=
  True.intro
public theorem ZygmundChecked.Density.stops : ZygmundDefinitionReference @Zygmund.Specification.Density.stops :=
  True.intro
public theorem ZygmundChecked.DyadicFullGridSliceL2 : Zygmund.Specification.DyadicFullGridSliceL2 :=
  Zygmund.Proofs.Supporting.dyadicFullGridSliceL2
public theorem ZygmundChecked.DyadicGraphSlicingEndpoint : Zygmund.Specification.DyadicGraphSlicingEndpoint :=
  Zygmund.Proofs.dyadicGraphSlicingEndpoint
public theorem ZygmundChecked.DyadicProjectionStrong : Zygmund.Specification.DyadicProjectionStrong :=
  Zygmund.Proofs.dyadicProjectionStrong
public theorem ZygmundChecked.DyadicTwoCoordinateEndpoint : Zygmund.Specification.DyadicTwoCoordinateEndpoint :=
  Zygmund.Proofs.dyadicTwoCoordinateEndpoint
public theorem ZygmundChecked.EndpointEstimate : ZygmundDefinitionReference @Zygmund.Specification.EndpointEstimate :=
  True.intro
public theorem ZygmundChecked.EndpointToStrong : Zygmund.Specification.EndpointToStrong :=
  Zygmund.Proofs.Supporting.endpointToStrong
public theorem ZygmundChecked.ExcludesContainmentPattern : ZygmundDefinitionReference @Zygmund.Specification.ExcludesContainmentPattern :=
  True.intro
public theorem ZygmundChecked.ExclusionReverses : Zygmund.Specification.ExclusionReverses :=
  Zygmund.Proofs.exclusionReverses
public theorem ZygmundChecked.FamilyDoubling : ZygmundDefinitionReference @Zygmund.Specification.FamilyDoubling :=
  True.intro
public theorem ZygmundChecked.FamilyRealizes : ZygmundDefinitionReference @Zygmund.Specification.FamilyRealizes :=
  True.intro
public theorem ZygmundChecked.FiniteCoordinateSeparators : Zygmund.Specification.FiniteCoordinateSeparators :=
  Zygmund.Proofs.finiteCoordinateSeparators
public theorem ZygmundChecked.FiniteRectanglesCommonPoint : Zygmund.Specification.FiniteRectanglesCommonPoint :=
  Zygmund.Proofs.Supporting.finiteRectanglesCommonPoint
public theorem ZygmundChecked.FiveSideEndpointExamples : Zygmund.Specification.FiveSideEndpointExamples :=
  Zygmund.Proofs.fiveSideEndpointExamples
public theorem ZygmundChecked.FixedFamilyFiniteReduction : Zygmund.Specification.FixedFamilyFiniteReduction :=
  Zygmund.Proofs.Supporting.fixedFamilyFiniteReduction
public theorem ZygmundChecked.FixedFamilyOptimalPowers : Zygmund.Specification.FixedFamilyOptimalPowers :=
  Zygmund.Proofs.Supporting.fixedFamilyOptimalPowers
public theorem ZygmundChecked.FixedRectangleFamily : ZygmundDefinitionReference @Zygmund.Specification.FixedRectangleFamily :=
  True.intro
public theorem ZygmundChecked.FixedSideProjectionSharpness : Zygmund.Specification.FixedSideProjectionSharpness :=
  Zygmund.Proofs.fixedSideProjectionSharpness
public theorem ZygmundChecked.FreeSideLowerBounds.continuous : field_statement% Zygmund.Specification.FreeSideLowerBounds.continuous :=
  @Zygmund.Specification.FreeSideLowerBounds.continuous Zygmund.Proofs.FamilyEstimates.freeSideLower
public theorem ZygmundChecked.FullVolumeOneBenchmark : Zygmund.Specification.FullVolumeOneBenchmark :=
  Zygmund.Proofs.fullVolumeOneBenchmark
public theorem ZygmundChecked.GraphSideLengthExclusion : Zygmund.Specification.GraphSideLengthExclusion :=
  Zygmund.Proofs.graphSideLengthExclusion
public theorem ZygmundChecked.GreedySliceSelection : Zygmund.Specification.GreedySliceSelection :=
  Zygmund.Proofs.greedySliceSelection
public theorem ZygmundChecked.HalfOpenGrid : ZygmundDefinitionReference @Zygmund.Specification.HalfOpenGrid :=
  True.intro
public theorem ZygmundChecked.HalfSparseExponential : ZygmundDefinitionReference @Zygmund.Specification.HalfSparseExponential :=
  True.intro
public theorem ZygmundChecked.HaloBound : ZygmundDefinitionReference @Zygmund.Specification.HaloBound :=
  True.intro
public theorem ZygmundChecked.HaloFromL2 : Zygmund.Specification.HaloFromL2 :=
  Zygmund.Proofs.Supporting.haloFromL2
public theorem ZygmundChecked.Incomparable : ZygmundDefinitionReference @Zygmund.Specification.Incomparable :=
  True.intro
public theorem ZygmundChecked.IndependentFactorEndpoint : Zygmund.Specification.IndependentFactorEndpoint :=
  Zygmund.Proofs.independentFactorEndpoint
public theorem ZygmundChecked.IndependentSideWidthCount : Zygmund.Specification.IndependentSideWidthCount :=
  Zygmund.Proofs.Supporting.independentSideWidthCount
public theorem ZygmundChecked.IntersectionsDetermineScaleSigns : Zygmund.Specification.IntersectionsDetermineScaleSigns :=
  Zygmund.Proofs.intersectionsDetermineScaleSigns
public theorem ZygmundChecked.IsMixedPattern : ZygmundDefinitionReference @Zygmund.Specification.IsMixedPattern :=
  True.intro
public theorem ZygmundChecked.IsPatternOn : ZygmundDefinitionReference @Zygmund.Specification.IsPatternOn :=
  True.intro
public theorem ZygmundChecked.IteratedLogDoubling : Zygmund.Specification.IteratedLogDoubling :=
  Zygmund.Proofs.iteratedLogDoubling
public theorem ZygmundChecked.LabelCountComparison : Zygmund.Specification.LabelCountComparison :=
  fun {_m} {_d} => Zygmund.Proofs.Supporting.labelCountComparison
public theorem ZygmundChecked.LabelCountRescaling : Zygmund.Specification.LabelCountRescaling :=
  Zygmund.Proofs.Supporting.labelCountRescaling
public theorem ZygmundChecked.LabelCounts.AdmissiblePairwiseLabels : ZygmundDefinitionReference @Zygmund.Specification.LabelCounts.AdmissiblePairwiseLabels :=
  True.intro
public theorem ZygmundChecked.LabelCounts.labelImage : ZygmundDefinitionReference @Zygmund.Specification.LabelCounts.labelImage :=
  True.intro
public theorem ZygmundChecked.LabelCounts.labelVector : ZygmundDefinitionReference @Zygmund.Specification.LabelCounts.labelVector :=
  True.intro
public theorem ZygmundChecked.LabelVectorsInheritExclusions : Zygmund.Specification.LabelVectorsInheritExclusions :=
  Zygmund.Proofs.Supporting.labelVectorsInheritExclusions
public theorem ZygmundChecked.LacunaryCellCount : Zygmund.Specification.LacunaryCellCount :=
  Zygmund.Proofs.FamilyEstimates.paddedCellCount
public theorem ZygmundChecked.LacunaryCornerTest : Zygmund.Specification.LacunaryCornerTest :=
  Zygmund.Proofs.lacunaryCornerTest
public theorem ZygmundChecked.LacunaryDistanceCases : Zygmund.Specification.LacunaryDistanceCases :=
  Zygmund.Proofs.lacunaryDistanceCases
public theorem ZygmundChecked.LacunaryDistanceCrossings : Zygmund.Specification.LacunaryDistanceCrossings :=
  Zygmund.Proofs.lacunaryDistanceCrossings
public theorem ZygmundChecked.LacunaryDyadicEndpoint : Zygmund.Specification.LacunaryDyadicEndpoint :=
  Zygmund.Proofs.lacunaryDyadicEndpoint
public theorem ZygmundChecked.LacunaryLocalCellCount : Zygmund.Specification.LacunaryLocalCellCount :=
  Zygmund.Proofs.lacunaryLocalCellCount
public theorem ZygmundChecked.LacunaryRoundedWidth : Zygmund.Specification.LacunaryRoundedWidth :=
  Zygmund.Proofs.lacunaryRoundedWidth
public theorem ZygmundChecked.LacunarySharpnessExtended : Zygmund.Specification.LacunarySharpnessExtended :=
  Zygmund.Proofs.FamilyEstimates.extendedYoungSharpness
public theorem ZygmundChecked.LacunarySideLengthGeometry : Zygmund.Specification.LacunarySideLengthGeometry :=
  Zygmund.Proofs.lacunarySideLengthGeometry
public theorem ZygmundChecked.LacunaryWindowSelection : Zygmund.Specification.LacunaryWindowSelection :=
  Zygmund.Proofs.lacunaryWindowSelection
public theorem ZygmundChecked.LebesgueLocalWidthOverlap : Zygmund.Specification.LebesgueLocalWidthOverlap :=
  Zygmund.Proofs.Supporting.lebesgueLocalWidthOverlap
public theorem ZygmundChecked.LocalOverlapToMoments : Zygmund.Specification.LocalOverlapToMoments :=
  Zygmund.Proofs.Supporting.localOverlapToMoments
public theorem ZygmundChecked.LocalSparseOverlap : Zygmund.Specification.LocalSparseOverlap :=
  Zygmund.Proofs.Supporting.localSparseOverlap
public theorem ZygmundChecked.LocalWidthOverlap : Zygmund.Specification.LocalWidthOverlap :=
  Zygmund.Proofs.Supporting.localWidthOverlap
public theorem ZygmundChecked.Martingale.AverageOfDifference : Zygmund.Specification.Martingale.AverageOfDifference :=
  Zygmund.Proofs.averageOfDifference
public theorem ZygmundChecked.Martingale.AveragingFamilyGeometry : Zygmund.Specification.Martingale.AveragingFamilyGeometry :=
  Zygmund.Proofs.averagingFamilyGeometry
public theorem ZygmundChecked.Martingale.AveragingRectangleContainment : Zygmund.Specification.Martingale.AveragingRectangleContainment :=
  Zygmund.Proofs.averagingRectangleContainment
public theorem ZygmundChecked.Martingale.AveragingRectanglesDescription : Zygmund.Specification.Martingale.AveragingRectanglesDescription :=
  Zygmund.Proofs.averagingRectanglesDescription
public theorem ZygmundChecked.Martingale.ConstantOnBottomRectangles : ZygmundDefinitionReference @Zygmund.Specification.Martingale.ConstantOnBottomRectangles :=
  True.intro
public theorem ZygmundChecked.Martingale.CrossAverageDenominator : Zygmund.Specification.Martingale.CrossAverageDenominator :=
  Zygmund.Proofs.crossAverageDenominator
public theorem ZygmundChecked.Martingale.CrossPartitionCovers : Zygmund.Specification.Martingale.CrossPartitionCovers :=
  Zygmund.Proofs.crossPartitionCovers
public theorem ZygmundChecked.Martingale.FiniteMaximalEstimate : Zygmund.Specification.Martingale.FiniteMaximalEstimate :=
  Zygmund.Proofs.finiteMaximalEstimate
public theorem ZygmundChecked.Martingale.FiniteTestFunction : ZygmundDefinitionReference @Zygmund.Specification.Martingale.FiniteTestFunction :=
  True.intro
public theorem ZygmundChecked.Martingale.IsFiniteTop : ZygmundDefinitionReference @Zygmund.Specification.Martingale.IsFiniteTop :=
  True.intro
public theorem ZygmundChecked.Martingale.MaximalSquareFunctionEstimate : Zygmund.Specification.Martingale.MaximalSquareFunctionEstimate :=
  Zygmund.Proofs.FamilyEstimates.maximalSquareFunctionEstimate
public theorem ZygmundChecked.Martingale.MaximalSquareFunctionReduction : Zygmund.Specification.Martingale.MaximalSquareFunctionReduction :=
  Zygmund.Proofs.maximalSquareFunctionReduction
public theorem ZygmundChecked.Martingale.OrdinaryProductMaximalEstimate : Zygmund.Specification.Martingale.OrdinaryProductMaximalEstimate :=
  Zygmund.Proofs.ordinaryProductMaximalEstimate
public theorem ZygmundChecked.Martingale.OrthogonalDifferences : Zygmund.Specification.Martingale.OrthogonalDifferences :=
  Zygmund.Proofs.orthogonalDifferences
public theorem ZygmundChecked.Martingale.ProductWeightedSquareFunctionEstimate : Zygmund.Specification.Martingale.ProductWeightedSquareFunctionEstimate :=
  Zygmund.Proofs.FamilyEstimates.productWeightedSquareFunctionEstimate
public theorem ZygmundChecked.Martingale.ProjectedMaximalEstimate : Zygmund.Specification.Martingale.ProjectedMaximalEstimate :=
  Zygmund.Proofs.projectedMaximalEstimate
public theorem ZygmundChecked.Martingale.ProjectedSquareFunctionEstimate : Zygmund.Specification.Martingale.ProjectedSquareFunctionEstimate :=
  Zygmund.Proofs.projectedSquareFunctionEstimate
public theorem ZygmundChecked.Martingale.ProjectionDifferences : Zygmund.Specification.Martingale.ProjectionDifferences :=
  Zygmund.Proofs.projectionDifferences
public theorem ZygmundChecked.Martingale.ProjectionFullSum : Zygmund.Specification.Martingale.ProjectionFullSum :=
  Zygmund.Proofs.projectionFullSum
public theorem ZygmundChecked.Martingale.ProjectionPartialAverages : Zygmund.Specification.Martingale.ProjectionPartialAverages :=
  Zygmund.Proofs.projectionPartialAverages
public theorem ZygmundChecked.Martingale.ProjectionPreservesAverages : Zygmund.Specification.Martingale.ProjectionPreservesAverages :=
  Zygmund.Proofs.projectionPreservesAverages
public theorem ZygmundChecked.Martingale.ProjectionProperties : Zygmund.Specification.Martingale.ProjectionProperties :=
  Zygmund.Proofs.projectionProperties
public theorem ZygmundChecked.Martingale.RepresentationOfAverages : Zygmund.Specification.Martingale.RepresentationOfAverages :=
  Zygmund.Proofs.representationOfAverages
public theorem ZygmundChecked.Martingale.ScalarEstimate : Zygmund.Specification.Martingale.ScalarEstimate :=
  Zygmund.Proofs.scalarEstimate
public theorem ZygmundChecked.Martingale.WeightedSquareFunctionEstimate : Zygmund.Specification.Martingale.WeightedSquareFunctionEstimate :=
  Zygmund.Proofs.FamilyEstimates.weightedSquareFunctionEstimate
public theorem ZygmundChecked.Martingale.averagingRectangles : ZygmundDefinitionReference @Zygmund.Specification.Martingale.averagingRectangles :=
  True.intro
public theorem ZygmundChecked.Martingale.combinedSquareFunction : ZygmundDefinitionReference @Zygmund.Specification.Martingale.combinedSquareFunction :=
  True.intro
public theorem ZygmundChecked.Martingale.coordinateAverage : ZygmundDefinitionReference @Zygmund.Specification.Martingale.coordinateAverage :=
  True.intro
public theorem ZygmundChecked.Martingale.coordinateDifference : ZygmundDefinitionReference @Zygmund.Specification.Martingale.coordinateDifference :=
  True.intro
public theorem ZygmundChecked.Martingale.crossAverage : ZygmundDefinitionReference @Zygmund.Specification.Martingale.crossAverage :=
  True.intro
public theorem ZygmundChecked.Martingale.crossCandidates : ZygmundDefinitionReference @Zygmund.Specification.Martingale.crossCandidates :=
  True.intro
public theorem ZygmundChecked.Martingale.crossPartition : ZygmundDefinitionReference @Zygmund.Specification.Martingale.crossPartition :=
  True.intro
public theorem ZygmundChecked.Martingale.finiteRectangles : ZygmundDefinitionReference @Zygmund.Specification.Martingale.finiteRectangles :=
  True.intro
public theorem ZygmundChecked.Martingale.fullAverage : ZygmundDefinitionReference @Zygmund.Specification.Martingale.fullAverage :=
  True.intro
public theorem ZygmundChecked.Martingale.fullDifference : ZygmundDefinitionReference @Zygmund.Specification.Martingale.fullDifference :=
  True.intro
public theorem ZygmundChecked.Martingale.partialSquareFunction : ZygmundDefinitionReference @Zygmund.Specification.Martingale.partialSquareFunction :=
  True.intro
public theorem ZygmundChecked.Martingale.squareFunction : ZygmundDefinitionReference @Zygmund.Specification.Martingale.squareFunction :=
  True.intro
public theorem ZygmundChecked.MixedSignSmallOverlap : Zygmund.Specification.MixedSignSmallOverlap :=
  Zygmund.Proofs.Supporting.mixedSignSmallOverlap
public theorem ZygmundChecked.MixedSignWidthLabelBound : Zygmund.Specification.MixedSignWidthLabelBound :=
  Zygmund.Proofs.mixedSignWidthLabelBound
public theorem ZygmundChecked.MomentsAndExponentialIntegrability : Zygmund.Specification.MomentsAndExponentialIntegrability :=
  Zygmund.Proofs.Supporting.momentsAndExponentialIntegrability
public theorem ZygmundChecked.MonomialExclusions : Zygmund.Specification.MonomialExclusions :=
  Zygmund.Proofs.monomialExclusions
public theorem ZygmundChecked.MonomialMaximalBounds : Zygmund.Specification.MonomialMaximalBounds :=
  Zygmund.Proofs.monomialMaximalBounds
public theorem ZygmundChecked.MonomialSideSharpness : Zygmund.Specification.MonomialSideSharpness :=
  Zygmund.Proofs.monomialSideSharpness
public theorem ZygmundChecked.MonotoneGraphExcludesPattern : Zygmund.Specification.MonotoneGraphExcludesPattern :=
  Zygmund.Proofs.monotoneGraphExcludesPattern
public theorem ZygmundChecked.MonotoneLabelsToIntervalCells : Zygmund.Specification.MonotoneLabelsToIntervalCells :=
  Zygmund.Proofs.monotoneLabelsToIntervalCells
public theorem ZygmundChecked.OpenClosedMaximalAgreement : Zygmund.Specification.OpenClosedMaximalAgreement :=
  Zygmund.Proofs.Supporting.openClosedMaximalAgreement
public theorem ZygmundChecked.OrderedCoordinatePairBounds : Zygmund.Specification.OrderedCoordinatePairBounds :=
  Zygmund.Proofs.orderedCoordinatePairBounds
public theorem ZygmundChecked.OrderedSliceSelection : Zygmund.Specification.OrderedSliceSelection :=
  Zygmund.Proofs.orderedSliceSelection
public theorem ZygmundChecked.OrderedSparseSelection : Zygmund.Specification.OrderedSparseSelection :=
  Zygmund.Proofs.Supporting.orderedSparseSelection
public theorem ZygmundChecked.OrdinaryDyadicEndpoint : Zygmund.Specification.OrdinaryDyadicEndpoint :=
  Zygmund.Proofs.ordinaryDyadicEndpoint
public theorem ZygmundChecked.OrdinarySmallOverlapSharpPower : Zygmund.Specification.OrdinarySmallOverlapSharpPower :=
  Zygmund.Proofs.Supporting.ordinarySmallOverlapSharpPower
public theorem ZygmundChecked.OriginalSoriaSideLengths : Zygmund.Specification.OriginalSoriaSideLengths :=
  Zygmund.Proofs.originalSoriaSideLengths_identity
public theorem ZygmundChecked.Point : ZygmundDefinitionReference @Zygmund.Specification.Point :=
  True.intro
public theorem ZygmundChecked.PositiveMonomialOrder : Zygmund.Specification.PositiveMonomialOrder :=
  Zygmund.Proofs.positiveMonomialOrder
public theorem ZygmundChecked.PrescribedDyadicCover : Zygmund.Specification.PrescribedDyadicCover :=
  Zygmund.Proofs.prescribedDyadicCover
public theorem ZygmundChecked.ProjectionLabelCount : Zygmund.Specification.ProjectionLabelCount :=
  Zygmund.Proofs.projectionLabelCount
public theorem ZygmundChecked.ReciprocalPairEndpoint : Zygmund.Specification.ReciprocalPairEndpoint :=
  Zygmund.Proofs.reciprocalPairEndpoint
public theorem ZygmundChecked.Rectangle : ZygmundDefinitionReference @Zygmund.Specification.Rectangle :=
  True.intro
public theorem ZygmundChecked.RectangularAInfty : ZygmundDefinitionReference @Zygmund.Specification.RectangularAInfty :=
  True.intro
public theorem ZygmundChecked.RectangularAp : ZygmundDefinitionReference @Zygmund.Specification.RectangularAp :=
  True.intro
public theorem ZygmundChecked.RectangularDensityComparison : Zygmund.Specification.RectangularDensityComparison :=
  Zygmund.Proofs.rectangularDensityComparison
public theorem ZygmundChecked.RectangularWeightFamilyDoubling : Zygmund.Specification.RectangularWeightFamilyDoubling :=
  Zygmund.Proofs.rectangularWeightFamilyDoubling
public theorem ZygmundChecked.RetainedPiecesIntegral : Zygmund.Specification.RetainedPiecesIntegral :=
  Zygmund.Proofs.Supporting.retainedPiecesIntegral
public theorem ZygmundChecked.RoundedFamilyExcludesPatterns : Zygmund.Specification.RoundedFamilyExcludesPatterns :=
  Zygmund.Proofs.roundedFamilyExcludesPatterns
public theorem ZygmundChecked.RoundedIndependentSideCount : Zygmund.Specification.RoundedIndependentSideCount :=
  Zygmund.Proofs.roundedIndependentSideCount
public theorem ZygmundChecked.RoundedOrderedPairLabelBound : Zygmund.Specification.RoundedOrderedPairLabelBound :=
  Zygmund.Proofs.roundedOrderedPairLabelBound
public theorem ZygmundChecked.RoundedScaleBounds : Zygmund.Specification.RoundedScaleBounds :=
  Zygmund.Proofs.roundedScaleBounds
public theorem ZygmundChecked.SelectedOverlapPairing : Zygmund.Specification.SelectedOverlapPairing :=
  Zygmund.Proofs.Supporting.selectedOverlapPairing
public theorem ZygmundChecked.SelectedSliceEndpoint : Zygmund.Specification.SelectedSliceEndpoint :=
  Zygmund.Proofs.selectedSliceEndpoint
public theorem ZygmundChecked.SelectedSliceSparse : Zygmund.Specification.SelectedSliceSparse :=
  Zygmund.Proofs.selectedSliceSparse
public theorem ZygmundChecked.SetSparse : ZygmundDefinitionReference @Zygmund.Specification.SetSparse :=
  True.intro
public theorem ZygmundChecked.SideLengthMap : ZygmundDefinitionReference @Zygmund.Specification.SideLengthMap :=
  True.intro
public theorem ZygmundChecked.SignedClassSharpPowers : Zygmund.Specification.SignedClassSharpPowers :=
  Zygmund.Proofs.signedClassSharpPowers
public theorem ZygmundChecked.SignedDistinctLabelBound : Zygmund.Specification.SignedDistinctLabelBound :=
  Zygmund.Proofs.signedDistinctLabelBound
public theorem ZygmundChecked.SignedWeaklyIncomparable : ZygmundDefinitionReference @Zygmund.Specification.SignedWeaklyIncomparable :=
  True.intro
public theorem ZygmundChecked.SingletonSignedEndpoint : Zygmund.Specification.SingletonSignedEndpoint :=
  Zygmund.Proofs.singletonSignDyadicEndpoint
public theorem ZygmundChecked.SingletonSignedSparseOverlap : Zygmund.Specification.SingletonSignedSparseOverlap :=
  Zygmund.Proofs.singletonSignedSparseOverlap
public theorem ZygmundChecked.SliceApBoundAt : ZygmundDefinitionReference @Zygmund.Specification.SliceApBoundAt :=
  True.intro
public theorem ZygmundChecked.SmallMutualOverlap : ZygmundDefinitionReference @Zygmund.Specification.SmallMutualOverlap :=
  True.intro
public theorem ZygmundChecked.SmallMutualOverlapSelection : Zygmund.Specification.SmallMutualOverlapSelection :=
  Zygmund.Proofs.Supporting.smallMutualOverlapSelection
public theorem ZygmundChecked.SoriaCountLowerBound : Zygmund.Specification.SoriaCountLowerBound :=
  Zygmund.Proofs.soriaCountLowerBound
public theorem ZygmundChecked.SoriaCounterexampleUpper : Zygmund.Specification.SoriaCounterexampleUpper :=
  Zygmund.Proofs.soriaCounterexampleUpper
public theorem ZygmundChecked.SoriaSuccessiveRealizations : Zygmund.Specification.SoriaSuccessiveRealizations :=
  Zygmund.Proofs.soriaSuccessiveRealizations
public theorem ZygmundChecked.SparseOverlapToEndpoint : Zygmund.Specification.SparseOverlapToEndpoint :=
  Zygmund.Proofs.Supporting.sparseOverlapToEndpoint
public theorem ZygmundChecked.SparseOverlapToStrong : Zygmund.Specification.SparseOverlapToStrong :=
  Zygmund.Proofs.Supporting.sparseOverlapToStrong
public theorem ZygmundChecked.StrictLabelsGiveContainment : Zygmund.Specification.StrictLabelsGiveContainment :=
  Zygmund.Proofs.Supporting.strictLabelsGiveContainment
public theorem ZygmundChecked.StrongEstimate : ZygmundDefinitionReference @Zygmund.Specification.StrongEstimate :=
  True.intro
public theorem ZygmundChecked.StrongToSparseOverlap : Zygmund.Specification.StrongToSparseOverlap :=
  Zygmund.Proofs.Supporting.strongToSparseOverlap
public theorem ZygmundChecked.SuccessiveSideExclusions : Zygmund.Specification.SuccessiveSideExclusions :=
  Zygmund.Proofs.successiveSideExclusions
public theorem ZygmundChecked.SuccessiveSideMaximalBounds : Zygmund.Specification.SuccessiveSideMaximalBounds :=
  Zygmund.Proofs.successiveAndMonomialMaximalBoundsAndSharpness.successive
public theorem ZygmundChecked.SuccessiveSideSharpness : Zygmund.Specification.SuccessiveSideSharpness :=
  Zygmund.Proofs.successiveAndMonomialMaximalBoundsAndSharpness.successiveSharpness
public theorem ZygmundChecked.LebesgueReyMaximalAndSparseOverlap.overlapSharp : field_statement% Zygmund.Specification.LebesgueReyMaximalAndSparseOverlap.overlapSharp :=
  @Zygmund.Specification.LebesgueReyMaximalAndSparseOverlap.overlapSharp Zygmund.Proofs.FamilyEstimates.reyConjecture
public theorem ZygmundChecked.LebesgueReyMaximalAndSparseOverlap.strongSharp : field_statement% Zygmund.Specification.LebesgueReyMaximalAndSparseOverlap.strongSharp :=
  @Zygmund.Specification.LebesgueReyMaximalAndSparseOverlap.strongSharp Zygmund.Proofs.FamilyEstimates.reyConjecture
public theorem ZygmundChecked.ThreeFreeMonomialPatterns : Zygmund.Specification.ThreeFreeMonomialPatterns :=
  Zygmund.Proofs.threeFreeMonomialPatterns
public theorem ZygmundChecked.ThreeFreeMonomialStrongBound : Zygmund.Specification.ThreeFreeMonomialStrongBound :=
  Zygmund.Proofs.threeFreeMonomialStrongBound
public theorem ZygmundChecked.TuplesExclude : ZygmundDefinitionReference @Zygmund.Specification.TuplesExclude :=
  True.intro
public theorem ZygmundChecked.TwoCoordinateDyadicProjection : Zygmund.Specification.TwoCoordinateDyadicProjection :=
  Zygmund.Proofs.twoCoordinateDyadicProjection
public theorem ZygmundChecked.TwoCoordinateLabelCount : Zygmund.Specification.TwoCoordinateLabelCount :=
  Zygmund.Proofs.twoCoordinateLabelCount
public theorem ZygmundChecked.Statements.CompressDyadicLabels : Zygmund.Statements.CompressDyadicLabels :=
  Zygmund.Proofs.compressDyadicLabels
public theorem ZygmundChecked.Statements.CoordinateHalfRetention : Zygmund.Statements.CoordinateHalfRetention :=
  Zygmund.Statements.coordinateHalfRetention
public theorem ZygmundChecked.Statements.SuccessiveAndMonomialSideMaximalBounds : Zygmund.Statements.SuccessiveAndMonomialSideMaximalBounds :=
  Zygmund.Proofs.dependentSideMaximalBounds
public theorem ZygmundChecked.Statements.DyadicFreeSideLowerBounds : Zygmund.Statements.DyadicFreeSideLowerBounds :=
  Zygmund.Proofs.FamilyEstimates.freeSideLower.dyadic
public theorem ZygmundChecked.Statements.DyadicLabelRootBound : Zygmund.Statements.DyadicLabelRootBound :=
  Zygmund.Proofs.dyadicLabelRootBound
public theorem ZygmundChecked.Statements.DyadicProductTest : Zygmund.Statements.DyadicProductTest :=
  Zygmund.Proofs.dyadicProductTest
public theorem ZygmundChecked.Statements.DyadicSoriaExample : Zygmund.Statements.DyadicSoriaExample :=
  Zygmund.Proofs.dyadicSoriaExample
public theorem ZygmundChecked.Statements.LastNegativeSignDyadicEndpoint : Zygmund.Statements.LastNegativeSignDyadicEndpoint :=
  Zygmund.Proofs.dyadicZygmundEndpoint
public theorem ZygmundChecked.Statements.IntegerPowers.MissingLabelBound : Zygmund.Statements.IntegerPowers.MissingLabelBound :=
  Zygmund.Statements.IntegerPowers.missingLabelBound
public theorem ZygmundChecked.Statements.IntegerPowers.SideLengthPowerTheorem : Zygmund.Statements.IntegerPowers.SideLengthPowerTheorem :=
  Zygmund.Statements.IntegerPowers.sideLengthPowerTheorem
public theorem ZygmundChecked.Statements.IntegerStrongGrowth : Zygmund.Statements.IntegerStrongGrowth :=
  Zygmund.Statements.IntegerPowers.integerStrongGrowth
public theorem ZygmundChecked.Statements.LabelCountGrowth : Zygmund.Statements.LabelCountGrowth :=
  Zygmund.Proofs.labelCountGrowth
public theorem ZygmundChecked.Statements.LacunaryLabelConstruction : Zygmund.Statements.LacunaryLabelConstruction :=
  Zygmund.Statements.lacunaryLabelConstruction
public theorem ZygmundChecked.Statements.LacunaryQuadraticLabelCount : Zygmund.Statements.LacunaryQuadraticLabelCount :=
  Zygmund.Statements.lacunaryQuadraticLabelCount
public theorem ZygmundChecked.Statements.LacunaryIteratedLogarithmAndStrongBounds : Zygmund.Statements.LacunaryIteratedLogarithmAndStrongBounds :=
  Zygmund.Proofs.lacunaryVolumeOneMaximalBounds
public theorem ZygmundChecked.Statements.MaximalBoundsFromLabelCounts : Zygmund.Statements.MaximalBoundsFromLabelCounts :=
  Zygmund.Proofs.maximalCountingPrinciple
public theorem ZygmundChecked.Statements.MinimumCoordinateLabelBound : Zygmund.Statements.MinimumCoordinateLabelBound :=
  Zygmund.Proofs.Supporting.minimumCoordinateLabelBound
public theorem ZygmundChecked.Statements.WeaklyIncomparableMaximalAndSparseOverlap : Zygmund.Statements.WeaklyIncomparableMaximalAndSparseOverlap :=
  Zygmund.Proofs.reyMaximalAndSparseOverlap
public theorem ZygmundChecked.Statements.ContinuousSeparatelyMonotoneMaximalBounds : Zygmund.Statements.ContinuousSeparatelyMonotoneMaximalBounds :=
  Zygmund.Proofs.separatelyMonotoneMaximalBounds
public theorem ZygmundChecked.Statements.SignedWeaklyIncomparableMaximalBounds : Zygmund.Statements.SignedWeaklyIncomparableMaximalBounds :=
  Zygmund.Proofs.signedDyadicMaximalBounds
public theorem ZygmundChecked.Statements.DyadicEndpointBySlicing : Zygmund.Statements.DyadicEndpointBySlicing :=
  Zygmund.Proofs.singletonSignDyadicEndpoint
public theorem ZygmundChecked.Statements.ZygmundConjecture : Zygmund.Statements.ZygmundConjecture :=
  Zygmund.Proofs.zygmundConjectureBySlicing
public theorem ZygmundChecked.Statements.ZygmundConjecture.endpoint : field_statement% Zygmund.Statements.ZygmundConjecture.endpoint :=
  @Zygmund.Statements.ZygmundConjecture.endpoint Zygmund.Proofs.zygmundConjecture
public theorem ZygmundChecked.Statements.ZygmundConjecture.sharpness : field_statement% Zygmund.Statements.ZygmundConjecture.sharpness :=
  @Zygmund.Statements.ZygmundConjecture.sharpness Zygmund.Proofs.zygmundConjecture
public theorem ZygmundChecked.Statements.SingletonSignDyadicEndpoint : Zygmund.Statements.SingletonSignDyadicEndpoint :=
  Zygmund.Proofs.singletonSignDyadicEndpoint
public theorem ZygmundChecked.Statements.DyadicZygmundEndpoint : Zygmund.Statements.DyadicZygmundEndpoint :=
  Zygmund.Proofs.dyadicZygmundEndpoint
public theorem ZygmundChecked.Statements.ReyMaximalAndSparseOverlap : Zygmund.Statements.ReyMaximalAndSparseOverlap :=
  Zygmund.Proofs.reyMaximalAndSparseOverlapByCounting
public theorem ZygmundChecked.Statements.SeparatelyMonotoneMaximalBounds : Zygmund.Statements.SeparatelyMonotoneMaximalBounds :=
  Zygmund.Proofs.separatelyMonotoneMaximalEstimateAndSharpness
public theorem ZygmundChecked.Statements.SeparatelyMonotoneMaximalBounds.endpointSharp : field_statement% Zygmund.Statements.SeparatelyMonotoneMaximalBounds.endpointSharp :=
  @Zygmund.Statements.SeparatelyMonotoneMaximalBounds.endpointSharp Zygmund.Proofs.separatelyMonotoneMaximalEstimateAndSharpness
public theorem ZygmundChecked.Statements.SignedDyadicMaximalBounds : Zygmund.Statements.SignedDyadicMaximalBounds :=
  Zygmund.Proofs.signedDyadicMaximalEstimateAndSharpness
public theorem ZygmundChecked.Statements.SignedDyadicMaximalBounds.ordinaryObstruction : field_statement% Zygmund.Statements.SignedDyadicMaximalBounds.ordinaryObstruction :=
  @Zygmund.Statements.SignedDyadicMaximalBounds.ordinaryObstruction Zygmund.Proofs.signedDyadicMaximalEstimateAndSharpness
public theorem ZygmundChecked.Statements.MaximalCountingPrinciple : Zygmund.Statements.MaximalCountingPrinciple :=
  Zygmund.Proofs.countingPrincipleForDyadicMaximalOperators
public theorem ZygmundChecked.Statements.MaximalCountingPrinciple.lower : field_statement% Zygmund.Statements.MaximalCountingPrinciple.lower :=
  @Zygmund.Statements.MaximalCountingPrinciple.lower Zygmund.Proofs.countingPrincipleForDyadicMaximalOperators
public theorem ZygmundChecked.Statements.MaximalCountingPrinciple.upper : field_statement% Zygmund.Statements.MaximalCountingPrinciple.upper :=
  @Zygmund.Statements.MaximalCountingPrinciple.upper Zygmund.Proofs.countingPrincipleForDyadicMaximalOperators
public theorem ZygmundChecked.Statements.DependentSideMaximalBounds : Zygmund.Statements.DependentSideMaximalBounds :=
  Zygmund.Proofs.successiveAndMonomialMaximalBoundsAndSharpness
public theorem ZygmundChecked.Statements.DependentSideMaximalBounds.successive : field_statement% Zygmund.Statements.DependentSideMaximalBounds.successive :=
  @Zygmund.Statements.DependentSideMaximalBounds.successive Zygmund.Proofs.successiveAndMonomialMaximalBoundsAndSharpness
public theorem ZygmundChecked.Statements.DependentSideMaximalBounds.successiveSharpness : field_statement% Zygmund.Statements.DependentSideMaximalBounds.successiveSharpness :=
  @Zygmund.Statements.DependentSideMaximalBounds.successiveSharpness Zygmund.Proofs.successiveAndMonomialMaximalBoundsAndSharpness
public theorem ZygmundChecked.Statements.LacunaryVolumeOneMaximalBounds : Zygmund.Statements.LacunaryVolumeOneMaximalBounds :=
  Zygmund.Proofs.lacunaryVolumeOneBoundsAndSharpness
public theorem ZygmundChecked.Statements.LacunaryVolumeOneMaximalBounds.strongLower : field_statement% Zygmund.Statements.LacunaryVolumeOneMaximalBounds.strongLower :=
  @Zygmund.Statements.LacunaryVolumeOneMaximalBounds.strongLower Zygmund.Proofs.lacunaryVolumeOneBoundsAndSharpness
public theorem ZygmundChecked.Statements.LacunaryVolumeOneMaximalBounds.upper : field_statement% Zygmund.Statements.LacunaryVolumeOneMaximalBounds.upper :=
  @Zygmund.Statements.LacunaryVolumeOneMaximalBounds.upper Zygmund.Proofs.lacunaryVolumeOneBoundsAndSharpness
public theorem ZygmundChecked.Statements.LacunaryVolumeOneMaximalBounds.youngLower : field_statement% Zygmund.Statements.LacunaryVolumeOneMaximalBounds.youngLower :=
  @Zygmund.Statements.LacunaryVolumeOneMaximalBounds.youngLower Zygmund.Proofs.lacunaryVolumeOneBoundsAndSharpness
public theorem ZygmundChecked.Statements.UniformExclusionCounts : Zygmund.Statements.UniformExclusionCounts :=
  fun {_m} => Zygmund.Proofs.uniformExclusionCounts
public theorem ZygmundChecked.Statements.WeightedSignedMaximal : Zygmund.Statements.WeightedSignedMaximal :=
  Zygmund.Proofs.signedDyadicMaximalEstimateAndSharpness.strong
public theorem ZygmundChecked.Statements.CoordinatewiseNondecreasingEndpoint : Zygmund.Statements.CoordinatewiseNondecreasingEndpoint :=
  Zygmund.Proofs.zygmundConjecture
public theorem ZygmundChecked.VolumeOneRectangles : Zygmund.Specification.VolumeOneRectangles :=
  Zygmund.Proofs.volumeOneRectangles
public theorem ZygmundChecked.WeakIncomparabilityOfSlices : Zygmund.Specification.WeakIncomparabilityOfSlices :=
  Zygmund.Proofs.weakIncomparabilityOfSlices
public theorem ZygmundChecked.WeaklyIncomparable : ZygmundDefinitionReference @Zygmund.Specification.WeaklyIncomparable :=
  True.intro
public theorem ZygmundChecked.WeaklyIncomparableMaximalEstimate : Zygmund.Specification.WeaklyIncomparableMaximalEstimate :=
  Zygmund.Proofs.FamilyEstimates.reyConjecture.strong
public theorem ZygmundChecked.WeaklyIncomparableOverlap : Zygmund.Specification.WeaklyIncomparableOverlap :=
  Zygmund.Proofs.reyMaximalAndSparseOverlap.overlap
public theorem ZygmundChecked.WeaklyIncomparableWithMixedSigns : ZygmundDefinitionReference @Zygmund.Specification.WeaklyIncomparableWithMixedSigns :=
  True.intro
public theorem ZygmundChecked.WeightedFullGridEndpoint : Zygmund.Specification.WeightedFullGridEndpoint :=
  Zygmund.Proofs.Supporting.weightedFullGridEndpoint
public theorem ZygmundChecked.WeightedMaximalComparison : Zygmund.Specification.WeightedMaximalComparison :=
  Zygmund.Proofs.weightedMaximalComparison
public theorem ZygmundChecked.WeightedMaximalTransfer : Zygmund.Specification.WeightedMaximalTransfer :=
  Zygmund.Proofs.Supporting.weightedMaximalTransfer
public theorem ZygmundChecked.WeightedMixedSignDyadicEndpoint : Zygmund.Specification.WeightedMixedSignDyadicEndpoint :=
  Zygmund.Proofs.signedDyadicMaximalEstimateAndSharpness.mixedEndpoint
public theorem ZygmundChecked.WeightedMonotoneBounds : Zygmund.Specification.WeightedMonotoneBounds :=
  Zygmund.Proofs.separatelyMonotoneMaximalEstimateAndSharpness.upper
public theorem ZygmundChecked.WeightedMonotoneDyadicCountingEndpoint : Zygmund.Specification.WeightedMonotoneDyadicCountingEndpoint :=
  Zygmund.Proofs.weightedMonotoneDyadicCountingEndpoint
public theorem ZygmundChecked.WeightedNonincreasingEndpoint : Zygmund.Specification.WeightedNonincreasingEndpoint :=
  Zygmund.Proofs.weightedNonincreasingEndpoint
public theorem ZygmundChecked.WeightedWeaklyIncomparableMaximal : Zygmund.Specification.WeightedWeaklyIncomparableMaximal :=
  Zygmund.Proofs.reyMaximalAndSparseOverlap.maximal
public theorem ZygmundChecked.cubeIco : ZygmundDefinitionReference @Zygmund.Specification.cubeIco :=
  True.intro
public theorem ZygmundChecked.cubeRectangles : ZygmundDefinitionReference @Zygmund.Specification.cubeRectangles :=
  True.intro
public theorem ZygmundChecked.densityMassSum : ZygmundDefinitionReference @Zygmund.Specification.densityMassSum :=
  True.intro
public theorem ZygmundChecked.densitySubfamily : ZygmundDefinitionReference @Zygmund.Specification.densitySubfamily :=
  True.intro
public theorem ZygmundChecked.distinctCount : ZygmundDefinitionReference @Zygmund.Specification.distinctCount :=
  True.intro
public theorem ZygmundChecked.dyadicScaleRectangles : ZygmundDefinitionReference @Zygmund.Specification.dyadicScaleRectangles :=
  True.intro
public theorem ZygmundChecked.dyadicZygmundRectangles : ZygmundDefinitionReference @Zygmund.Specification.dyadicZygmundRectangles :=
  True.intro
public theorem ZygmundChecked.graphSideLengths : ZygmundDefinitionReference @Zygmund.Specification.graphSideLengths :=
  True.intro
public theorem ZygmundChecked.gridChildren : ZygmundDefinitionReference @Zygmund.Specification.gridChildren :=
  True.intro
public theorem ZygmundChecked.lacunaryLogLines : ZygmundDefinitionReference @Zygmund.Specification.lacunaryLogLines :=
  True.intro
public theorem ZygmundChecked.lacunaryLogScales : ZygmundDefinitionReference @Zygmund.Specification.lacunaryLogScales :=
  True.intro
public theorem ZygmundChecked.openRectangle : ZygmundDefinitionReference @Zygmund.Specification.openRectangle :=
  True.intro
public theorem ZygmundChecked.rectangleChildren : ZygmundDefinitionReference @Zygmund.Specification.rectangleChildren :=
  True.intro
public theorem ZygmundChecked.rectangleIco : ZygmundDefinitionReference @Zygmund.Specification.rectangleIco :=
  True.intro
public theorem ZygmundChecked.roundedRectangles : ZygmundDefinitionReference @Zygmund.Specification.roundedRectangles :=
  True.intro
public theorem ZygmundChecked.rounding : ZygmundDefinitionReference @Zygmund.Specification.rounding :=
  True.intro
public theorem ZygmundChecked.scaleRectangles : ZygmundDefinitionReference @Zygmund.Specification.scaleRectangles :=
  True.intro
public theorem ZygmundChecked.setAverage : ZygmundDefinitionReference @Zygmund.Specification.setAverage :=
  True.intro
public theorem ZygmundChecked.setAverageMaximal : ZygmundDefinitionReference @Zygmund.Specification.setAverageMaximal :=
  True.intro
public theorem ZygmundChecked.setOverlap : ZygmundDefinitionReference @Zygmund.Specification.setOverlap :=
  True.intro
public theorem ZygmundChecked.setShadow : ZygmundDefinitionReference @Zygmund.Specification.setShadow :=
  True.intro
public theorem ZygmundChecked.sliceFamilyIco : ZygmundDefinitionReference @Zygmund.Specification.sliceFamilyIco :=
  True.intro
public theorem ZygmundChecked.sliceMeasure : ZygmundDefinitionReference @Zygmund.Specification.sliceMeasure :=
  True.intro
public theorem ZygmundChecked.standardVolumeOneGraph : ZygmundDefinitionReference @Zygmund.Specification.standardVolumeOneGraph :=
  True.intro
public theorem ZygmundChecked.volumeOneDyadicRectangles : ZygmundDefinitionReference @Zygmund.Specification.volumeOneDyadicRectangles :=
  True.intro
public theorem ZygmundChecked.volumeOneOpenRectangles : ZygmundDefinitionReference @Zygmund.Specification.volumeOneOpenRectangles :=
  True.intro
public theorem ZygmundChecked.volumeOneScaleMap : ZygmundDefinitionReference @Zygmund.Specification.volumeOneScaleMap :=
  True.intro
public theorem ZygmundChecked.widthCount : ZygmundDefinitionReference @Zygmund.Specification.widthCount :=
  True.intro
public theorem ZygmundChecked.zygmundRectangles : ZygmundDefinitionReference @Zygmund.Specification.zygmundRectangles :=
  True.intro
#print axioms ZygmundChecked.AdditiveGraphSparseSharpness
#print axioms ZygmundChecked.ClassicalSparseOverlap
#print axioms ZygmundChecked.ClassicalStrongMaximalBounds
#print axioms ZygmundChecked.CommonPatternLabelCount
#print axioms ZygmundChecked.ContainmentClassRelations
#print axioms ZygmundChecked.ContinuousFixedSideProjectionSharpness
#print axioms ZygmundChecked.ContinuousIndependentSideCountingEndpoint
#print axioms ZygmundChecked.ContinuousIndependentSideEndpoint
#print axioms ZygmundChecked.ContinuousProjectionStrong
#print axioms ZygmundChecked.ContinuousSliceWeightBounds
#print axioms ZygmundChecked.ContinuousSoriaExamples
#print axioms ZygmundChecked.ContinuousSoriaIndependentExamples
#print axioms ZygmundChecked.ContinuousTransfer
#print axioms ZygmundChecked.ContinuousTransfer.strong
#print axioms ZygmundChecked.ContinuousTwoCoordinateEndpoint
#print axioms ZygmundChecked.CoordinateAntitone
#print axioms ZygmundChecked.CoordinateMonotone
#print axioms ZygmundChecked.CountingLevelDecomposition
#print axioms ZygmundChecked.Density.ComparableLabelLoss
#print axioms ZygmundChecked.Density.FibreLabelsAndParents
#print axioms ZygmundChecked.Density.FibreLabelsMeasurable
#print axioms ZygmundChecked.Density.FibreUpperComparison
#print axioms ZygmundChecked.Density.IntegratedFibreLabelTail
#print axioms ZygmundChecked.Density.RectangularShadowFibreBound
#print axioms ZygmundChecked.Density.RectangularWeightOnEachFibre
#print axioms ZygmundChecked.Density.StoppingForestProperties
#print axioms ZygmundChecked.Density.StoppingOverlapTail
#print axioms ZygmundChecked.Density.competitorIntersections
#print axioms ZygmundChecked.Density.fibreDensityGoodSet
#print axioms ZygmundChecked.Density.fibreMeasure
#print axioms ZygmundChecked.Density.fibreSet
#print axioms ZygmundChecked.Density.generation
#print axioms ZygmundChecked.Density.manyComparableLabels
#print axioms ZygmundChecked.Density.rectangleLabel
#print axioms ZygmundChecked.Density.rectangleStoppingParent
#print axioms ZygmundChecked.Density.stoppingChildren
#print axioms ZygmundChecked.Density.stoppingOverlap
#print axioms ZygmundChecked.Density.stoppingParent
#print axioms ZygmundChecked.Density.stops
#print axioms ZygmundChecked.DyadicFullGridSliceL2
#print axioms ZygmundChecked.DyadicGraphSlicingEndpoint
#print axioms ZygmundChecked.DyadicProjectionStrong
#print axioms ZygmundChecked.DyadicTwoCoordinateEndpoint
#print axioms ZygmundChecked.EndpointEstimate
#print axioms ZygmundChecked.EndpointToStrong
#print axioms ZygmundChecked.ExcludesContainmentPattern
#print axioms ZygmundChecked.ExclusionReverses
#print axioms ZygmundChecked.FamilyDoubling
#print axioms ZygmundChecked.FamilyRealizes
#print axioms ZygmundChecked.FiniteCoordinateSeparators
#print axioms ZygmundChecked.FiniteRectanglesCommonPoint
#print axioms ZygmundChecked.FiveSideEndpointExamples
#print axioms ZygmundChecked.FixedFamilyFiniteReduction
#print axioms ZygmundChecked.FixedFamilyOptimalPowers
#print axioms ZygmundChecked.FixedRectangleFamily
#print axioms ZygmundChecked.FixedSideProjectionSharpness
#print axioms ZygmundChecked.FreeSideLowerBounds.continuous
#print axioms ZygmundChecked.FullVolumeOneBenchmark
#print axioms ZygmundChecked.GraphSideLengthExclusion
#print axioms ZygmundChecked.GreedySliceSelection
#print axioms ZygmundChecked.HalfOpenGrid
#print axioms ZygmundChecked.HalfSparseExponential
#print axioms ZygmundChecked.HaloBound
#print axioms ZygmundChecked.HaloFromL2
#print axioms ZygmundChecked.Incomparable
#print axioms ZygmundChecked.IndependentFactorEndpoint
#print axioms ZygmundChecked.IndependentSideWidthCount
#print axioms ZygmundChecked.IntersectionsDetermineScaleSigns
#print axioms ZygmundChecked.IsMixedPattern
#print axioms ZygmundChecked.IsPatternOn
#print axioms ZygmundChecked.IteratedLogDoubling
#print axioms ZygmundChecked.LabelCountComparison
#print axioms ZygmundChecked.LabelCountRescaling
#print axioms ZygmundChecked.LabelCounts.AdmissiblePairwiseLabels
#print axioms ZygmundChecked.LabelCounts.labelImage
#print axioms ZygmundChecked.LabelCounts.labelVector
#print axioms ZygmundChecked.LabelVectorsInheritExclusions
#print axioms ZygmundChecked.LacunaryCellCount
#print axioms ZygmundChecked.LacunaryCornerTest
#print axioms ZygmundChecked.LacunaryDistanceCases
#print axioms ZygmundChecked.LacunaryDistanceCrossings
#print axioms ZygmundChecked.LacunaryDyadicEndpoint
#print axioms ZygmundChecked.LacunaryLocalCellCount
#print axioms ZygmundChecked.LacunaryRoundedWidth
#print axioms ZygmundChecked.LacunarySharpnessExtended
#print axioms ZygmundChecked.LacunarySideLengthGeometry
#print axioms ZygmundChecked.LacunaryWindowSelection
#print axioms ZygmundChecked.LebesgueLocalWidthOverlap
#print axioms ZygmundChecked.LocalOverlapToMoments
#print axioms ZygmundChecked.LocalSparseOverlap
#print axioms ZygmundChecked.LocalWidthOverlap
#print axioms ZygmundChecked.Martingale.AverageOfDifference
#print axioms ZygmundChecked.Martingale.AveragingFamilyGeometry
#print axioms ZygmundChecked.Martingale.AveragingRectangleContainment
#print axioms ZygmundChecked.Martingale.AveragingRectanglesDescription
#print axioms ZygmundChecked.Martingale.ConstantOnBottomRectangles
#print axioms ZygmundChecked.Martingale.CrossAverageDenominator
#print axioms ZygmundChecked.Martingale.CrossPartitionCovers
#print axioms ZygmundChecked.Martingale.FiniteMaximalEstimate
#print axioms ZygmundChecked.Martingale.FiniteTestFunction
#print axioms ZygmundChecked.Martingale.IsFiniteTop
#print axioms ZygmundChecked.Martingale.MaximalSquareFunctionEstimate
#print axioms ZygmundChecked.Martingale.MaximalSquareFunctionReduction
#print axioms ZygmundChecked.Martingale.OrdinaryProductMaximalEstimate
#print axioms ZygmundChecked.Martingale.OrthogonalDifferences
#print axioms ZygmundChecked.Martingale.ProductWeightedSquareFunctionEstimate
#print axioms ZygmundChecked.Martingale.ProjectedMaximalEstimate
#print axioms ZygmundChecked.Martingale.ProjectedSquareFunctionEstimate
#print axioms ZygmundChecked.Martingale.ProjectionDifferences
#print axioms ZygmundChecked.Martingale.ProjectionFullSum
#print axioms ZygmundChecked.Martingale.ProjectionPartialAverages
#print axioms ZygmundChecked.Martingale.ProjectionPreservesAverages
#print axioms ZygmundChecked.Martingale.ProjectionProperties
#print axioms ZygmundChecked.Martingale.RepresentationOfAverages
#print axioms ZygmundChecked.Martingale.ScalarEstimate
#print axioms ZygmundChecked.Martingale.WeightedSquareFunctionEstimate
#print axioms ZygmundChecked.Martingale.averagingRectangles
#print axioms ZygmundChecked.Martingale.combinedSquareFunction
#print axioms ZygmundChecked.Martingale.coordinateAverage
#print axioms ZygmundChecked.Martingale.coordinateDifference
#print axioms ZygmundChecked.Martingale.crossAverage
#print axioms ZygmundChecked.Martingale.crossCandidates
#print axioms ZygmundChecked.Martingale.crossPartition
#print axioms ZygmundChecked.Martingale.finiteRectangles
#print axioms ZygmundChecked.Martingale.fullAverage
#print axioms ZygmundChecked.Martingale.fullDifference
#print axioms ZygmundChecked.Martingale.partialSquareFunction
#print axioms ZygmundChecked.Martingale.squareFunction
#print axioms ZygmundChecked.MixedSignSmallOverlap
#print axioms ZygmundChecked.MixedSignWidthLabelBound
#print axioms ZygmundChecked.MomentsAndExponentialIntegrability
#print axioms ZygmundChecked.MonomialExclusions
#print axioms ZygmundChecked.MonomialMaximalBounds
#print axioms ZygmundChecked.MonomialSideSharpness
#print axioms ZygmundChecked.MonotoneGraphExcludesPattern
#print axioms ZygmundChecked.MonotoneLabelsToIntervalCells
#print axioms ZygmundChecked.OpenClosedMaximalAgreement
#print axioms ZygmundChecked.OrderedCoordinatePairBounds
#print axioms ZygmundChecked.OrderedSliceSelection
#print axioms ZygmundChecked.OrderedSparseSelection
#print axioms ZygmundChecked.OrdinaryDyadicEndpoint
#print axioms ZygmundChecked.OrdinarySmallOverlapSharpPower
#print axioms ZygmundChecked.OriginalSoriaSideLengths
#print axioms ZygmundChecked.Point
#print axioms ZygmundChecked.PositiveMonomialOrder
#print axioms ZygmundChecked.PrescribedDyadicCover
#print axioms ZygmundChecked.ProjectionLabelCount
#print axioms ZygmundChecked.ReciprocalPairEndpoint
#print axioms ZygmundChecked.Rectangle
#print axioms ZygmundChecked.RectangularAInfty
#print axioms ZygmundChecked.RectangularAp
#print axioms ZygmundChecked.RectangularDensityComparison
#print axioms ZygmundChecked.RectangularWeightFamilyDoubling
#print axioms ZygmundChecked.RetainedPiecesIntegral
#print axioms ZygmundChecked.RoundedFamilyExcludesPatterns
#print axioms ZygmundChecked.RoundedIndependentSideCount
#print axioms ZygmundChecked.RoundedOrderedPairLabelBound
#print axioms ZygmundChecked.RoundedScaleBounds
#print axioms ZygmundChecked.SelectedOverlapPairing
#print axioms ZygmundChecked.SelectedSliceEndpoint
#print axioms ZygmundChecked.SelectedSliceSparse
#print axioms ZygmundChecked.SetSparse
#print axioms ZygmundChecked.SideLengthMap
#print axioms ZygmundChecked.SignedClassSharpPowers
#print axioms ZygmundChecked.SignedDistinctLabelBound
#print axioms ZygmundChecked.SignedWeaklyIncomparable
#print axioms ZygmundChecked.SingletonSignedEndpoint
#print axioms ZygmundChecked.SingletonSignedSparseOverlap
#print axioms ZygmundChecked.SliceApBoundAt
#print axioms ZygmundChecked.SmallMutualOverlap
#print axioms ZygmundChecked.SmallMutualOverlapSelection
#print axioms ZygmundChecked.SoriaCountLowerBound
#print axioms ZygmundChecked.SoriaCounterexampleUpper
#print axioms ZygmundChecked.SoriaSuccessiveRealizations
#print axioms ZygmundChecked.SparseOverlapToEndpoint
#print axioms ZygmundChecked.SparseOverlapToStrong
#print axioms ZygmundChecked.StrictLabelsGiveContainment
#print axioms ZygmundChecked.StrongEstimate
#print axioms ZygmundChecked.StrongToSparseOverlap
#print axioms ZygmundChecked.SuccessiveSideExclusions
#print axioms ZygmundChecked.SuccessiveSideMaximalBounds
#print axioms ZygmundChecked.SuccessiveSideSharpness
#print axioms ZygmundChecked.LebesgueReyMaximalAndSparseOverlap.overlapSharp
#print axioms ZygmundChecked.LebesgueReyMaximalAndSparseOverlap.strongSharp
#print axioms ZygmundChecked.ThreeFreeMonomialPatterns
#print axioms ZygmundChecked.ThreeFreeMonomialStrongBound
#print axioms ZygmundChecked.TuplesExclude
#print axioms ZygmundChecked.TwoCoordinateDyadicProjection
#print axioms ZygmundChecked.TwoCoordinateLabelCount
#print axioms ZygmundChecked.Statements.CompressDyadicLabels
#print axioms ZygmundChecked.Statements.CoordinateHalfRetention
#print axioms ZygmundChecked.Statements.SuccessiveAndMonomialSideMaximalBounds
#print axioms ZygmundChecked.Statements.DyadicFreeSideLowerBounds
#print axioms ZygmundChecked.Statements.DyadicLabelRootBound
#print axioms ZygmundChecked.Statements.DyadicProductTest
#print axioms ZygmundChecked.Statements.DyadicSoriaExample
#print axioms ZygmundChecked.Statements.LastNegativeSignDyadicEndpoint
#print axioms ZygmundChecked.Statements.IntegerPowers.MissingLabelBound
#print axioms ZygmundChecked.Statements.IntegerPowers.SideLengthPowerTheorem
#print axioms ZygmundChecked.Statements.IntegerStrongGrowth
#print axioms ZygmundChecked.Statements.LabelCountGrowth
#print axioms ZygmundChecked.Statements.LacunaryLabelConstruction
#print axioms ZygmundChecked.Statements.LacunaryQuadraticLabelCount
#print axioms ZygmundChecked.Statements.LacunaryIteratedLogarithmAndStrongBounds
#print axioms ZygmundChecked.Statements.MaximalBoundsFromLabelCounts
#print axioms ZygmundChecked.Statements.MinimumCoordinateLabelBound
#print axioms ZygmundChecked.Statements.WeaklyIncomparableMaximalAndSparseOverlap
#print axioms ZygmundChecked.Statements.ContinuousSeparatelyMonotoneMaximalBounds
#print axioms ZygmundChecked.Statements.SignedWeaklyIncomparableMaximalBounds
#print axioms ZygmundChecked.Statements.DyadicEndpointBySlicing
#print axioms ZygmundChecked.Statements.ZygmundConjecture
#print axioms ZygmundChecked.Statements.ZygmundConjecture.endpoint
#print axioms ZygmundChecked.Statements.ZygmundConjecture.sharpness
#print axioms ZygmundChecked.Statements.SingletonSignDyadicEndpoint
#print axioms ZygmundChecked.Statements.DyadicZygmundEndpoint
#print axioms ZygmundChecked.Statements.ReyMaximalAndSparseOverlap
#print axioms ZygmundChecked.Statements.SeparatelyMonotoneMaximalBounds
#print axioms ZygmundChecked.Statements.SeparatelyMonotoneMaximalBounds.endpointSharp
#print axioms ZygmundChecked.Statements.SignedDyadicMaximalBounds
#print axioms ZygmundChecked.Statements.SignedDyadicMaximalBounds.ordinaryObstruction
#print axioms ZygmundChecked.Statements.MaximalCountingPrinciple
#print axioms ZygmundChecked.Statements.MaximalCountingPrinciple.lower
#print axioms ZygmundChecked.Statements.MaximalCountingPrinciple.upper
#print axioms ZygmundChecked.Statements.DependentSideMaximalBounds
#print axioms ZygmundChecked.Statements.DependentSideMaximalBounds.successive
#print axioms ZygmundChecked.Statements.DependentSideMaximalBounds.successiveSharpness
#print axioms ZygmundChecked.Statements.LacunaryVolumeOneMaximalBounds
#print axioms ZygmundChecked.Statements.LacunaryVolumeOneMaximalBounds.strongLower
#print axioms ZygmundChecked.Statements.LacunaryVolumeOneMaximalBounds.upper
#print axioms ZygmundChecked.Statements.LacunaryVolumeOneMaximalBounds.youngLower
#print axioms ZygmundChecked.Statements.UniformExclusionCounts
#print axioms ZygmundChecked.Statements.WeightedSignedMaximal
#print axioms ZygmundChecked.Statements.CoordinatewiseNondecreasingEndpoint
#print axioms ZygmundChecked.VolumeOneRectangles
#print axioms ZygmundChecked.WeakIncomparabilityOfSlices
#print axioms ZygmundChecked.WeaklyIncomparable
#print axioms ZygmundChecked.WeaklyIncomparableMaximalEstimate
#print axioms ZygmundChecked.WeaklyIncomparableOverlap
#print axioms ZygmundChecked.WeaklyIncomparableWithMixedSigns
#print axioms ZygmundChecked.WeightedFullGridEndpoint
#print axioms ZygmundChecked.WeightedMaximalComparison
#print axioms ZygmundChecked.WeightedMaximalTransfer
#print axioms ZygmundChecked.WeightedMixedSignDyadicEndpoint
#print axioms ZygmundChecked.WeightedMonotoneBounds
#print axioms ZygmundChecked.WeightedMonotoneDyadicCountingEndpoint
#print axioms ZygmundChecked.WeightedNonincreasingEndpoint
#print axioms ZygmundChecked.WeightedWeaklyIncomparableMaximal
#print axioms ZygmundChecked.cubeIco
#print axioms ZygmundChecked.cubeRectangles
#print axioms ZygmundChecked.densityMassSum
#print axioms ZygmundChecked.densitySubfamily
#print axioms ZygmundChecked.distinctCount
#print axioms ZygmundChecked.dyadicScaleRectangles
#print axioms ZygmundChecked.dyadicZygmundRectangles
#print axioms ZygmundChecked.graphSideLengths
#print axioms ZygmundChecked.gridChildren
#print axioms ZygmundChecked.lacunaryLogLines
#print axioms ZygmundChecked.lacunaryLogScales
#print axioms ZygmundChecked.openRectangle
#print axioms ZygmundChecked.rectangleChildren
#print axioms ZygmundChecked.rectangleIco
#print axioms ZygmundChecked.roundedRectangles
#print axioms ZygmundChecked.rounding
#print axioms ZygmundChecked.scaleRectangles
#print axioms ZygmundChecked.setAverage
#print axioms ZygmundChecked.setAverageMaximal
#print axioms ZygmundChecked.setOverlap
#print axioms ZygmundChecked.setShadow
#print axioms ZygmundChecked.sliceFamilyIco
#print axioms ZygmundChecked.sliceMeasure
#print axioms ZygmundChecked.standardVolumeOneGraph
#print axioms ZygmundChecked.volumeOneDyadicRectangles
#print axioms ZygmundChecked.volumeOneOpenRectangles
#print axioms ZygmundChecked.volumeOneScaleMap
#print axioms ZygmundChecked.widthCount
#print axioms ZygmundChecked.zygmundRectangles
