module

public import Zygmund.Definitions.StandardGrid
public import Zygmund.Specification.Main.Monotone
public import Zygmund.Specification.Main.WeaklyIncomparable

/-! # The Zygmund and Rey conjectures -/

open MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Specification

/-- The Zygmund conjecture. The upper constant is uniform over maps. Sharpness is asserted
for each individual nondecreasing map. -/
structure LebesgueZygmundConjecture : Prop where
  endpoint : ∀ n N : ℕ, 2 ≤ n → ∃ C > (0 : ℝ), ∀ d : Fin (n + 1) → ℕ,
    (∀ i, 0 < d i) → (∑ i, d i) = N →
    ∀ φ : SideLengthMap n, (∀ i, CoordinateMonotone φ i) →
      EndpointEstimate volume openRectangle (zygmundRectangles d φ) (n - 1 : ℕ) C
  sharpness : ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ φ : SideLengthMap n, (∀ i, CoordinateMonotone φ i) →
      EndpointPowerLowerBound volume openRectangle (zygmundRectangles d φ) (n - 1 : ℕ)

/-- The mean exponential of the overlap is bounded by C on the shadow. -/
def OverlapExponentialBound {m : ℕ} {d : Fin m → ℕ} (G : Set (Rectangle d))
    (ξ c C : ℝ) : Prop :=
  (∫⁻ x in setShadow rectangleIco G, exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ ξ)) ≤
    ENNReal.ofReal C * volume (setShadow rectangleIco G)

/-- Rey’s conjecture and the associated estimates. The upper estimates concern weakly incomparable families.
Both powers are forced even when testing on incomparable families in one grid. -/
structure LebesgueReyMaximalAndSparseOverlap : Prop where
  strong : WeaklyIncomparableMaximalEstimate
  overlap : ∀ m N : ℕ, 2 ≤ m → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ G ⊆ halfOpenGridRectangles D,
      WeaklyIncomparable G → SetSparse volume rectangleIco (1 / 2) G →
        OverlapExponentialBound G (1 / ((m : ℝ) - 1)) c C
  strongSharp : ∀ m : ℕ, 2 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ β B : ℝ, 0 ≤ β → 0 < B →
      (∀ G ⊆ standardDyadicRectangles d, G.Finite → Incomparable G →
        StrongEstimate volume rectangleIco G β B) → (m : ℝ) - 1 ≤ β
  overlapSharp : ∀ m : ℕ, 2 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ ξ c C : ℝ, 0 < ξ → 0 < c → 0 < C →
      (∀ G ⊆ standardDyadicRectangles d, G.Finite → Incomparable G →
        SetSparse volume rectangleIco (1 / 2) G → OverlapExponentialBound G ξ c C) →
      ξ ≤ 1 / ((m : ℝ) - 1)

end Zygmund.Specification
