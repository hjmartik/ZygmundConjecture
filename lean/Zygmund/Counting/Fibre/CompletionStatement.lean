module

public import Zygmund.Counting.Fibre.RectangleStatement

/-! The common budget for a Lebesgue-measurable set and a locally integrable
density that is positive almost everywhere. -/

open MeasureTheory
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.HalfOpen.Fibre

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)

/-- The common budget on the Lebesgue completion, with the original density and set. -/
def RectangleBudgetForNullMeasurableSets (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K → ∃ T : ℕ,
    (T : ℝ) ≤ C * (K + 1) ∧
    (↑(m + 1) : ℝ) * Density.κ ^ T * (2 : ℝ) ^ (K / 2) ≤ 1 / 2 ∧
    ∀ (d : Fin (m + 1) → ℕ) (w : Point d → ℝ),
      LocallyIntegrable w volume → (∀ᵐ x ∂volume, 0 < w x) →
    ∀ (E : Set (Point d)), NullMeasurableSet E volume →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Finset (Rectangle d)),
      (↑G ⊆ halfOpenGridRectangles D) →
      (∀ I ∈ G, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * weightedMeasure w (rectangleIco I) ≤
        weightedMeasure w (E ∩ rectangleIco I)) →
    ∀ I ∈ G, weightedMeasure w
      (overBudget (fun i => rectangleLabel w E G i (I i)) (E ∩ rectangleIco I) T) ≤
      ENNReal.ofReal (1 / 2) * weightedMeasure w (E ∩ rectangleIco I)

end Zygmund.HalfOpen.Fibre
