module

public import Zygmund.Specification.Counting

/-! # Supporting statements for the counting principle -/

open MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Statements
open _root_.Zygmund.Specification
open _root_.Zygmund.Specification.LabelCounts

noncomputable section

/-- The uniform counts under pattern exclusions. In a prescribed product grid, maximizing either count over
families with the given pattern exclusions is a finite lattice problem.
For the width count the admissible vector sets must also be antichains. -/
def UniformExclusionCounts : Prop :=
  ∀ {m : ℕ} (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (T : ℕ)
      (patterns : List (Set (Fin m) × Set (Fin m))),
    (∀ P ∈ patterns, Disjoint P.1 P.2) →
    let families := fun E : Set (Rectangle d) =>
      E ⊆ halfOpenGridRectangles D ∧ ∀ P ∈ patterns, ExcludesContainmentPattern E P.1 P.2
    let vectors := fun V : Finset (Fin m → Fin (T + 1)) =>
      ∀ P ∈ patterns, TuplesExclude (V : Set (Fin m → Fin (T + 1))) P.1 P.2
    sSup {n | ∃ E, families E ∧ pairwiseDistinctCount E T = n} =
      sSup {n | ∃ V, vectors V ∧ V.card = n} ∧
    sSup {n | ∃ E, families E ∧ pairwiseWidthCount E T = n} =
      sSup {n | ∃ V, vectors V ∧ IsAntichain (· ≤ ·) (V : Set (Fin m → Fin (T + 1))) ∧ V.card = n}

/-- The power and logarithmic bounds for the counts. Logarithmic growth of the width gives the indicated iterated
logarithm at the endpoint. Polynomial growth of the total count controls the strong norm. -/
structure LabelCountGrowth : Prop where
  endpoint : ∀ m N : ℕ, 2 ≤ m → ∀ s A α θ : ℝ, 1 < s → 0 ≤ α → 0 ≤ θ → ∃ C > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
    ∀ B : ℝ, 0 < B → CountGrowth (widthCount E) B α θ →
      WeakEndpoint (weightedMeasure w) rectangleIco E
        (fun u => logPowerOrlicz α u * Real.log (Real.log (Real.exp (Real.exp 1) + u)) ^ θ) (C * B)
  strong : ∀ m N : ℕ, 2 ≤ m → ∀ s A β : ℝ, 1 < s → 0 ≤ β → ∃ C > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
    ∀ B : ℝ, 0 < B → (∀ T : ℝ, 0 ≤ T → (distinctCount E T : ℝ) ≤ B * (1 + T) ^ β) →
      StrongEstimate (weightedMeasure w) rectangleIco E β (C * B)

end

end Zygmund.Statements
