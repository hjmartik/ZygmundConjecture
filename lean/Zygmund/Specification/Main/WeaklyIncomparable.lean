module

public import Zygmund.Definitions.Dyadic
public import Zygmund.Definitions.Maximal

/-! # Strong estimate for weak incomparability -/

open MeasureTheory Filter
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Specification

/-- The Lebesgue case of the maximal estimate for weakly incomparable families. At fixed block count and total dimension the same constant works
for all Lebesgue dyadic families satisfying ordinary weak incomparability. -/
def WeaklyIncomparableMaximalEstimate : Prop :=
  ∀ m N : ℕ, 2 ≤ m → ∃ C > (0 : ℝ), ∀ d : Fin m → ℕ,
    (∀ i, 0 < d i) → (∑ i, d i) = N → ∀ (D : ∀ i, HalfOpenGrid (d i)),
    ∀ G ⊆ halfOpenGridRectangles D, WeaklyIncomparable G →
      StrongEstimate volume rectangleIco G (m - 1 : ℕ) C

end Zygmund.Specification
