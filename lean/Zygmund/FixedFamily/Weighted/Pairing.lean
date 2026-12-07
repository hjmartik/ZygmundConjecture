module

public import Zygmund.FixedFamily.Weighted.Levelset
public import Zygmund.FixedFamily.Weighted.Absorption
public import Zygmund.FixedFamily.Weighted.Polynomial

namespace Zygmund.HalfOpen.FixedFamily

/-- The selected-family pairing and the strong estimate from polynomial overlap moments. -/
public theorem fixedFamilyPairingAndPolynomialMoment :
    CountableLevelsetPairing ∧ CountableSelectedPairing ∧ PolynomialMomentStrong := by
  exact ⟨levelsetPairing, selectedPairing_of_levelset levelsetPairing, polynomialMomentStrong⟩

end Zygmund.HalfOpen.FixedFamily
