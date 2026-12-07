module

public import Zygmund.MaximalEstimates.GraphFamilies.Upper
public import Zygmund.MaximalEstimates.GraphFamilies.Lower
public import Zygmund.MaximalEstimates.GraphFamilies.GraphSlices

namespace Zygmund.DyadicFamilies.HalfOpen.GraphFamilies

/-- Strong maximal estimates and the geometry of sections through graph families. -/
public theorem continuousJMZAndExactGraphSlices :
    FullOpenMaximalUpper ∧ FullOpenMaximalLower ∧ ExactGraphSliceSelection := by
  exact ⟨continuousJMZUpper, continuousJMZLower, exactGraphSliceSelection⟩

end Zygmund.DyadicFamilies.HalfOpen.GraphFamilies
