module

public import Zygmund.Statements.MainStatements

/-!
# Alternative names for the main statements

Each abbreviation denotes the corresponding proposition in `Zygmund.Statements.MainStatements`.
-/

namespace Zygmund.Statements
open _root_.Zygmund.Specification
/-- The Zygmund conjecture for a coordinatewise nondecreasing side-length map,
with a weighted endpoint estimate and the Lebesgue lower power for each map. -/
public abbrev CoordinatewiseNondecreasingEndpoint : Prop := ZygmundConjecture

/-- A strengthening of Rey's conjecture for weakly incomparable families. It gives
the weighted strong estimate and overlap bounds for families sparse for the density measure. -/
public abbrev WeaklyIncomparableMaximalAndSparseOverlap : Prop := ReyMaximalAndSparseOverlap

/-- The dyadic Zygmund endpoint for the sign pattern with the last coordinate
as the only minus coordinate, under the weight bound on complementary slices. -/
public abbrev LastNegativeSignDyadicEndpoint : Prop := DyadicZygmundEndpoint

/-- The dyadic endpoint when either sign occurs in a single coordinate. The
weight bound is imposed on the slices complementary to that coordinate. -/
public abbrev DyadicEndpointBySlicing : Prop := SingletonSignDyadicEndpoint

/-- Continuous maximal estimates for separately monotone side-length maps,
with the improved endpoint when at least one free coordinate is nondecreasing and
the Lebesgue lower bounds from the free sides and the volume-one example. -/
public abbrev ContinuousSeparatelyMonotoneMaximalBounds : Prop := SeparatelyMonotoneMaximalBounds

/-- Strong estimates for signed weakly incomparable dyadic families, the
improved endpoint for mixed signs, and the ordinary volume-one obstruction. -/
public abbrev SignedWeaklyIncomparableMaximalBounds : Prop := SignedDyadicMaximalBounds

/-- The counting principle for dyadic maximal operators. Width controls the
endpoint and the distinct-label count controls the strong norm. The reverse
strong inequality applies in Lebesgue measure to families containing every rectangle
at their selected dyadic scales. -/
public abbrev MaximalBoundsFromLabelCounts : Prop := MaximalCountingPrinciple

/-- Rectangular-weight upper estimates and Lebesgue lower bounds for successive
dependent sides and for the family with an independent side adjoined. For real
monomial side relations the lower bound concerns the strong norm. -/
public abbrev SuccessiveAndMonomialSideMaximalBounds : Prop := DependentSideMaximalBounds

/-- The weighted iterated-logarithm endpoint and quadratic strong growth for
the lacunary volume-one family, with both lower bounds in Lebesgue measure. -/
public abbrev LacunaryIteratedLogarithmAndStrongBounds : Prop := LacunaryVolumeOneMaximalBounds

end Zygmund.Statements
