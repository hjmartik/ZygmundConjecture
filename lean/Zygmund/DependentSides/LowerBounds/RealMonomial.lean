module

public import Zygmund.DependentSides.LowerBounds.MonomialAndCoupledStatements
import Zygmund.Continuous.FreeSides.Lower
import Zygmund.Continuous.Monomial

public section

namespace Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds

/-- Apply the continuous free-side lower estimate to the real monomials. -/
theorem realMonomialLower :
    RealMonomialLower := by
  intro N
  obtain ⟨c, hc, hlow⟩ := freeScaleLowerAllExponents N
  refine ⟨c, hc, fun m d hd hsum k hk1 hkm a p hp => ?_⟩
  exact (hlow m d hd hsum k hk1 hkm (Continuous.monomialScales k a)
    (Continuous.monomialScales_pos a)).1 (Continuous.monomialScales_completion a) p hp

end Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds
