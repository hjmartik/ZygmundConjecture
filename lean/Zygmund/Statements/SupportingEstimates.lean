module

public import Zygmund.Specification.Counting
public import Zygmund.Specification.DependentSideExamples

/-! # Supporting statements on dyadic grids -/

open MeasureTheory
open scoped BigOperators

@[expose] public section

namespace Zygmund.Statements
open _root_.Zygmund.Specification
open _root_.Zygmund.Specification.LabelCounts

noncomputable section

/-- The weighted strong maximal estimate holds for every choice of signs. -/
def WeightedSignedMaximal : Prop :=
  ∀ m N : ℕ, 2 ≤ m → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ P : Set (Fin m), SignedWeaklyIncomparable E P →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      StrongEstimate (weightedMeasure w) rectangleIco E (m - 1 : ℕ) C

/-- The dyadic family with sides `(s,t,st,st²)` excludes `(+,-,+)` on every
ordered triple in `(s,st,st²,t)`. Its weighted strong and endpoint powers
are bounded by `2` and `3/2`, and its Lebesgue strong norm has power `2`. -/
structure DyadicSoriaExample : Prop where
  exclusion : ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ D : ∀ i, HalfOpenGrid (d i),
    HasCommonContainmentExclusion (dyadicScaleRectangles D soriaOrderedDyadicSideLengths)
      (1 : Fin 3)
  upper : ∀ N : ℕ, ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (w : Point d → ℝ), IsWeight w → ApBound s A w →
      let E := dyadicScaleRectangles D soriaDyadicSideLengths
      StrongEstimate (weightedMeasure w) rectangleIco E 2 C ∧
      EndpointEstimate (weightedMeasure w) rectangleIco E (3 / 2) C
  strongLower : ∀ N : ℕ, ∃ c > (0 : ℝ), ∀ d : Fin 4 → ℕ,
    (∀ i, 0 < d i) → ∑ i, d i = N → ∀ D : ∀ i, HalfOpenGrid (d i),
    StrongGrowthLowerBound volume rectangleIco (dyadicScaleRectangles D soriaDyadicSideLengths) 2 c

/-- All translated dyadic rectangles at each prescribed scale tuple give the
strong and endpoint lower bounds forced by the free sides. -/
def DyadicFreeSideLowerBounds : Prop :=
  ∀ k r N : ℕ, 1 ≤ k → 1 ≤ r → ∃ c > (0 : ℝ),
    ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ σ : (Fin k → ℤ) → (Fin r → ℤ),
      let E := dyadicScaleRectangles D (Set.range fun a => Fin.append a (σ a))
      StrongGrowthLowerBound volume rectangleIco E k c ∧
      EndpointPowerLowerBound volume rectangleIco E ((k : ℝ) - 1)

end

end Zygmund.Statements
