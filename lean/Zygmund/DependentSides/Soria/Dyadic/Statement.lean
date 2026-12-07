module

public import Zygmund.DependentSides.Soria.Dyadic.Generations
public import Zygmund.DependentSides.Soria.Dyadic.Intervals
public import Zygmund.DependentSides.Soria.Dyadic.Density

namespace Zygmund.HalfOpen.Soria

/-- The exact table in the sharpness of the incomparable count for (s,t,st,st^2) and the pointwise and measure identities for
the retained intervals in the proof of the local overlap lower-bound construction. -/
public theorem soriaTableAndRetainedDensity :
    TableGenerations ∧ RetainedIntervalNormalization ∧ TableRetainedDensity := by
  exact ⟨tableGenerations, retainedIntervalNormalization tableGenerations,
    tableRetainedDensity tableGenerations (retainedIntervalNormalization tableGenerations)⟩

end Zygmund.HalfOpen.Soria
