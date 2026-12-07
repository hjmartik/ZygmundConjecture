module

import Zygmund.Proofs.GridConversions
public import Zygmund.Statements.SupportingEstimates
import Zygmund.Counting.SignedCounts.FullGrid
import Zygmund.DyadicFamilies.EstimateImplications

/-! # Finite label counts in the fixed product grid -/

namespace Zygmund.Proofs.Supporting
open _root_.Zygmund.Specification _root_.Zygmund.Statements
open _root_.Zygmund.Specification.LabelCounts
open Zygmund.DyadicFamilies.HalfOpen.Counts

public theorem finiteRectanglesCommonPoint : FiniteRectanglesCommonPoint := by
  intro m d D H _ hH
  exact Intersection.pairwiseIntersecting_iff_hasCommonPointIco (D := fun i => (D i).toProofGrid.toCubeGrid) hH

public theorem strictLabelsGiveContainment : StrictLabelsGiveContainment := by
  intro m d D E hE T H r hr I hI J hJ i hlt
  exact Intersection.factorSSubset_of_pairwiseLabel_lt (D := fun i => (D i).toProofGrid.toCubeGrid)
    hE hr hI hJ hlt

public theorem labelVectorsInheritExclusions : LabelVectorsInheritExclusions := by
  intro m d D E hE T H r hr P N excluded
  rintro ⟨u, hu, v, hv, hp, hn⟩
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  exact excluded ⟨I, hr.1 hI, J, hr.1 hJ, hr.2.1 I hI J hJ,
    fun i hi => strictLabelsGiveContainment D E hE T H r hr I hI J hJ i (hp i hi),
    fun i hi => strictLabelsGiveContainment D E hE T H r hr J hJ I hI i (hn i hi)⟩

public theorem labelCountComparison : LabelCountComparison := by
  intro m d _ D E _ T
  exact ⟨FullGrid.pairwiseWidthCount_le_pairwiseDistinctCount E T,
    FullGrid.pairwiseDistinctCount_le_mul_pairwiseWidthCount E T,
    FullGrid.pairwiseWidthCount_le_pow_pred E T⟩


end Zygmund.Proofs.Supporting
