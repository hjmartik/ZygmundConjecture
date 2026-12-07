module

public import Zygmund.Definitions.SideLengths

/-! # Rounding bounds and the prescribed covering scale -/

open BoxIntegral MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- Rounding a positive side length gives a power of two between four and eight times
the original length. -/
def RoundedScaleBounds : Prop :=
  ∀ s : ℝ, 0 < s → 4 * s ≤ (2 : ℝ) ^ rounding s ∧ (2 : ℝ) ^ rounding s < 8 * s

/-- The shifted grids, indexed by one of three choices per coordinate,
cover every cube at its prescribed rounded scale. -/
def PrescribedDyadicCover : Prop :=
  ∀ d : ℕ, 0 < d → ∃ D : (Fin d → Fin 3) → HalfOpenGrid d,
    (∀ τ, (D τ).cubes = shiftedCubes τ) ∧
    ∀ (Q : Box (Fin d)) (s : ℝ), 0 < s →
      (∀ j, Q.upper j - Q.lower j = s) →
      ∃ τ, ∃ P ∈ (D τ).cubes (rounding s), ∀ j, P.lower j < Q.lower j ∧ Q.upper j < P.upper j

/-- Every strict pattern excluded by the side-length tuples is excluded by
the rounded family in every product grid. -/
def RoundedFamilyExcludesPatterns : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ S : Set (Fin m → ℝ), (∀ s ∈ S, ∀ i, 0 < s i) →
    ∀ P N : Set (Fin m), Disjoint P N → TuplesExclude S P N →
      ExcludesContainmentPattern (roundedRectangles D S) P N

end

end Zygmund.Specification
