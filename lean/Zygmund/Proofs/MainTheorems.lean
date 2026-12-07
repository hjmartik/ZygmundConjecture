module

public import Zygmund.Proofs.MainBounds
public import Zygmund.Proofs.SuccessiveSides
public import Zygmund.Proofs.LacunaryGrowth
public import Zygmund.Proofs.ExclusionCounts
import Zygmund.Proofs.ReverseCount
import Zygmund.Proofs.LacunaryLower

/-!
# Maximal estimates, sparse overlap and sharpness

The reverse label-count estimate gives the lower bound in the counting principle.
For lacunary volume-one rectangles, the corner test gives the endpoint lower bound.
-/

namespace Zygmund.Proofs

open Zygmund.Specification

/-- The counting principle with the Lebesgue reverse bound. -/
public theorem countingPrincipleForDyadicMaximalOperators : _root_.Zygmund.Statements.MaximalCountingPrinciple :=
  ⟨weightedMaximalUpperBoundsFromCounts, _root_.Zygmund.Statements.dyadicLabelReverseBound⟩

/-- The lacunary endpoint and norm estimates with both Lebesgue lower bounds. -/
public theorem lacunaryVolumeOneBoundsAndSharpness : _root_.Zygmund.Statements.LacunaryVolumeOneMaximalBounds :=
  ⟨weightedLacunaryEndpointAndStrongBounds, lacunaryYoungFunctionLowerBound, _root_.Zygmund.Statements.lacunaryStrongLower⟩

end Zygmund.Proofs
