module

public import Zygmund.Counting.Fibre.Statement
public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.Counting.FiniteFamilies.Definitions
public import Zygmund.MaximalEstimates.Dyadic.SquareFunctions
public import Zygmund.DyadicGeometry.Flatten

/-! Half-open rectangles, density measures on coordinate fibres and
finite projected families for the tail estimate and the common label budget. -/

open BoxIntegral MeasureTheory
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.HalfOpen.Fibre

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.LabelCounting (block fibreMeasure fibreSet)

noncomputable section

variable {m : ℕ} {d : Fin (m + 1) → ℕ}

/-- The point with coordinate `i` equal to `y` and all other coordinates in `z`. -/
def insertCoordinate (i : Fin (m + 1)) :
    ((∀ k : Fin m, Fin (d (i.succAbove k)) → ℝ) × (Fin (d i) → ℝ)) ≃ᵐ Point d :=
  (Zygmund.DyadicFamilies.Maximal.insertBlock i).trans
    (Zygmund.Dyadic.Geometry.flattenCoordinates d)

/-- The product of the half-open cubes of `I` in the coordinates other than `i`. -/
def otherBlocksIco (I : Rectangle d) (i : Fin (m + 1)) :
    Set (∀ k : Fin m, Fin (d (i.succAbove k)) → ℝ) :=
  Set.univ.pi fun k => cubeIco (I (i.succAbove k))

/-- The stopping label on the fibre through `x`,
computed from the coordinate projections of the finite density subfamily `G`. -/
def rectangleLabel (w : Point d → ℝ) (E : Set (Point d)) (G : Finset (Rectangle d))
    (i : Fin (m + 1)) (P : Box (Fin (d i))) (x : Point d) : ℕ :=
  Density.stoppingOverlap ((G.image fun J => J i).image cubeIco)
    (Density.setDensity (fibreMeasure w i x) (fibreSet E i x)) (cubeIco P) (block x i)

/-- Joint measurability of the stopping overlap in the parameter and the point.
Only its stopping-count conclusion is needed for Fubini. -/
def StoppingOverlapMeasurability : Prop :=
  ∀ {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    (A : Finset (Set Y)) (density : Z → Set Y → ℝ),
    (∀ S ∈ A, MeasurableSet S) → (∀ S ∈ A, Measurable fun z => density z S) →
    ∀ P : Set Y, Measurable fun p : Z × Y => Density.stoppingOverlap A (density p.1) P p.2

/-- A tail bound for the overlap of half-open dyadic stopping cubes. -/
def HalfOpenStoppingTail : Prop :=
  ∀ {k : ℕ} (D : HalfOpenGrid k) (ν : Measure (Fin k → ℝ)) [IsLocallyFiniteMeasure ν]
    (F : Set (Fin k → ℝ)), NullMeasurableSet F ν →
    ∀ (A : Finset (Box (Fin k))), (∀ P ∈ A, ∃ l, P ∈ D.cubes l) →
    (∀ P ∈ A, ν (cubeIco P) ≠ 0) →
    ∀ {P : Box (Fin k)}, P ∈ A → ∀ n : ℕ, 1 ≤ n →
      ν.real {y ∈ F ∩ cubeIco P | n ≤
        Density.stoppingOverlap (A.image cubeIco) (Density.setDensity ν F) (cubeIco P) y} ≤
        Density.κ ^ (n - 1) * Density.geometricMass ν F (cubeIco P)

/-- A common budget for all rectangles in the finite density subfamily.
The choice depends only on the number of coordinates and the real threshold `K`. -/
def RectangleBudget (m : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K → ∃ T : ℕ,
    (T : ℝ) ≤ C * (K + 1) ∧
    (↑(m + 1) : ℝ) * Density.κ ^ T * (2 : ℝ) ^ (K / 2) ≤ 1 / 2 ∧
    ∀ (d : Fin (m + 1) → ℕ) (w : Point d → ℝ), Measurable w → IsWeight w →
    ∀ (E : Set (Point d)), MeasurableSet E →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Finset (Rectangle d)),
      (↑G ⊆ halfOpenGridRectangles D) →
      (∀ I ∈ G, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * weightedMeasure w (rectangleIco I) ≤
        weightedMeasure w (E ∩ rectangleIco I)) →
    ∀ I ∈ G, weightedMeasure w
      (overBudget (fun i => rectangleLabel w E G i (I i)) (E ∩ rectangleIco I) T) ≤
      ENNReal.ofReal (1 / 2) * weightedMeasure w (E ∩ rectangleIco I)

end
end Zygmund.HalfOpen.Fibre
