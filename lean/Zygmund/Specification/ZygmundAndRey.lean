module
public import Zygmund.Specification.Main.ZygmundAndRey

public import Zygmund.Specification.DyadicContainment
public import Zygmund.Specification.Monotone
public import Zygmund.Specification.WeaklyIncomparable

/-! # The Zygmund and Rey conjectures -/

open MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Specification

/-- The classical strong maximal operator on all products of axis-parallel cubes.
Its endpoint and strong powers are both sharp. -/
structure ClassicalStrongMaximalBounds : Prop where
  upper : ∀ m N : ℕ, 1 ≤ m → ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
      StrongEstimate volume openRectangle (cubeRectangles d) m B ∧
      EndpointEstimate volume openRectangle (cubeRectangles d) (m - 1 : ℕ) C
  normLower : ∀ m N : ℕ, 1 ≤ m → ∃ c > (0 : ℝ), ∀ d : Fin m → ℕ,
    (∀ i, 0 < d i) → (∑ i, d i) = N → ∀ p : ℝ, 1 < p → p ≤ 2 →
      NormLowerBound volume openRectangle (cubeRectangles d) p (c * (p / (p - 1)) ^ m)
  endpointSharp : ∀ m : ℕ, 1 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    EndpointPowerLowerBound volume openRectangle (cubeRectangles d) (m - 1 : ℕ)

/-- For a sparse dyadic family the unrestricted exponential power is 1/m.
A product of dyadic chains gives the obstruction to any larger power. -/
structure ClassicalSparseOverlap : Prop where
  upper : ∀ m N : ℕ, 1 ≤ m → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ G ⊆ halfOpenGridRectangles D,
      SetSparse volume rectangleIco (1 / 2) G → OverlapExponentialBound G (1 / (m : ℝ)) c C
  sharp : ∀ m : ℕ, 1 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ ξ c C : ℝ, 0 < ξ → 0 < c → 0 < C →
      (∀ G ⊆ standardDyadicRectangles d, G.Finite → SetSparse volume rectangleIco (1 / 2) G →
        OverlapExponentialBound G ξ c C) → ξ ≤ 1 / (m : ℝ)

end Zygmund.Specification
