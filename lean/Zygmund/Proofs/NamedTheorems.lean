module

public import Zygmund.Statements.NamedStatements
public import Zygmund.Proofs.MainTheorems
public import Zygmund.Proofs.ClassicalFromDyadic
public import Zygmund.Proofs.SlicingFromRey

/-!
# The main theorems

Each theorem proves the corresponding proposition in `Zygmund.Statements`.
-/

namespace Zygmund.Proofs

open Zygmund.Statements

/-- The mixed-sign dyadic width bound and adjacent-grid comparison give the
continuous endpoint. The free sides give the Lebesgue lower power. -/
public theorem zygmundConjecture : ZygmundConjecture :=
  zygmundConjectureOfDyadic dyadicZygmundEndpointByCounting

/-- The overlap bound on the complementary slices gives the dyadic endpoint. -/
public theorem dyadicZygmundEndpoint : DyadicZygmundEndpoint :=
  dyadicZygmundEndpointOfOverlap reyMaximalAndSparseOverlap.overlap

/-- Apply the continuous comparison to the dyadic estimate obtained by slicing. -/
public theorem zygmundConjectureBySlicing : ZygmundConjecture :=
  zygmundConjectureOfDyadic
    (dyadicZygmundEndpointForRectangularWeightsOfSliceBound dyadicZygmundEndpoint)

/-- Ordered selection and the sparse overlap estimate on the complementary
slices give the endpoint for either singleton sign. -/
public theorem singletonSignDyadicEndpoint : SingletonSignDyadicEndpoint :=
  singletonSignDyadicEndpointOfLast dyadicZygmundEndpoint

/-- The signed dyadic counts transfer to the continuous graphs. The free
sides and the volume-one family give the corresponding Lebesgue lower powers. -/
public theorem separatelyMonotoneMaximalBounds : SeparatelyMonotoneMaximalBounds :=
  separatelyMonotoneMaximalEstimateAndSharpness

/-- The distinct-label count serves all sign choices. For mixed signs the
width count gives the endpoint. Volume-one rectangles give the obstruction
for ordinary weak incomparability. -/
public theorem signedDyadicMaximalBounds : SignedDyadicMaximalBounds :=
  signedDyadicMaximalEstimateAndSharpness

/-- The width and distinct-label estimates give the weighted upper bounds.
The product-set test gives the Lebesgue reverse bound for scale-defined families. -/
public theorem maximalCountingPrinciple : MaximalCountingPrinciple :=
  countingPrincipleForDyadicMaximalOperators

/-- The dependent-side estimates follow from dyadic label counts and continuous
comparison. The Lebesgue lower powers follow from the free sides. -/
public theorem dependentSideMaximalBounds : DependentSideMaximalBounds :=
  successiveAndMonomialMaximalBoundsAndSharpness

/-- The lacunary width count gives the iterated logarithm. This theorem also
gives the strong estimate and the matching Lebesgue lower bounds. -/
public theorem lacunaryVolumeOneMaximalBounds : LacunaryVolumeOneMaximalBounds :=
  lacunaryVolumeOneBoundsAndSharpness

end Zygmund.Proofs
