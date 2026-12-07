module

public import Zygmund.DependentSides.LowerBounds.MonomialAndCoupledStatements
import Zygmund.Continuous.FreeSides.Lower
import Zygmund.DependentSides.LowerBounds.RealMonomial
import Zygmund.DependentSides.LowerBounds.IntegerMonomial
import Zygmund.DependentSides.LowerBounds.IndependentSide
import Zygmund.Continuous.Soria

public section

namespace Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds

/-- The four Lebesgue lower bounds for the dependent-side families. -/
theorem freeScaleLowerApplications :
    RealMonomialLower ∧ IntegerMonomialLower ∧ CoupledLower ∧ CoupledIndependentLower := by
  have hCoupled : CoupledLower := by
    intro N
    obtain ⟨c, hc, hlow⟩ := freeScaleLowerAllExponents N
    refine ⟨c, hc, fun d hd hsum phi chi _ _ p hp => ?_⟩
    have hcomp : ∀ a : Fin 4 → ℤ, ∃ u ∈ Continuous.soriaScales phi chi,
        ∀ i : Fin 4, (i : ℕ) < 2 → u i = (2 : ℝ) ^ a i := by
      intro a
      let st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) :=
        (⟨(2 : ℝ) ^ a 0, zpow_pos two_pos _⟩, ⟨(2 : ℝ) ^ a 1, zpow_pos two_pos _⟩)
      refine ⟨Continuous.soriaTuple phi chi st, ⟨st, rfl⟩, fun i hi => ?_⟩
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => exact absurd hi (by decide)
      | 3 => exact absurd hi (by decide)
    exact (hlow 4 d hd hsum 2 (by decide) (by decide)
      (Continuous.soriaScales phi chi) Continuous.soriaScales_pos).1 hcomp p hp
  exact ⟨realMonomialLower, integerMonomialLower, hCoupled, coupledIndependentLower⟩

end Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds
