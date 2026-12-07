module

public import Zygmund.Counting.Density.StoppingCubes
public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.Counting.FiniteFamilies.Definitions

/-! In the comparable-label step of the proof of the counting principle, intersect a fixed rectangle with
exactly `n` distinct competitors, using half-open sets throughout. -/

open MeasureTheory
open scoped Classical

@[expose] public section

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.LabelCounting (block fibreSet)

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The nonempty intersections of `I` with `n` distinct competitors. -/
def competitorIntersections (I : Rectangle d) (H : Finset (Rectangle d)) (n : ℕ) :
    Set (Rectangle d) :=
  { R | (rectangleIco R).Nonempty ∧
    ∃ W ⊆ H, W.card = n ∧ rectangleIco R = rectangleIco I ∩ ⋂ J ∈ W, rectangleIco J }

/-- The shadow of the intersections is the set of points of
`I` belonging to at least `n` competitors. -/
def CompetitorIntersectionShadow : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i))
    (I : Rectangle d) (H : Finset (Rectangle d)) (n : ℕ), 1 ≤ n →
    I ∈ halfOpenGridRectangles D → (↑H : Set (Rectangle d)) ⊆ halfOpenGridRectangles D →
    (⋃ R ∈ competitorIntersections I H n, rectangleIco R) =
      rectangleIco I ∩ {x | n ≤ (H.filter fun J => x ∈ rectangleIco J).card}

/-- When `n` competitors through `x` dominate the label of
`I`, their intersection has the same coordinate stopping parents as `I`.
On every fibre the density in the intersection cube is at most four times the
density in the cube of `I`, including after replacing `E` by `E ∩ I`. -/
def ComparableIntersection : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i))
    (G H : Finset (Rectangle d)) (I : Rectangle d) (x : Point d) (E : Set (Point d))
    (ν : ∀ i, Measure (Fin (d i) → ℝ)),
    (↑G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D →
    I ∈ G → H ⊆ G.erase I → x ∈ E ∩ rectangleIco I →
    let A (i : Fin m) := (G.image fun J => J i).image cubeIco
    let ρ (i : Fin m) := setDensity (ν i) (fibreSet E i x)
    let Hx := H.filter fun J => x ∈ rectangleIco J ∧
      ∀ i, stoppingOverlap (A i) (ρ i) (cubeIco (I i)) (block x i) ≤
        stoppingOverlap (A i) (ρ i) (cubeIco (J i)) (block x i)
    (∀ i, StoppingForest (A i) (ρ i)) → ∀ n : ℕ, 1 ≤ n → n ≤ Hx.card →
    ∃ (W : Finset (Rectangle d)) (R : Rectangle d),
      W ⊆ Hx ∧ W.card = n ∧ R ∈ halfOpenGridRectangles D ∧ x ∈ rectangleIco R ∧
      rectangleIco R = rectangleIco I ∩ (⋂ J ∈ W, rectangleIco J) ∧
      ∀ i,
        cubeIco (R i) ∈ A i ∧
        cubeIco (R i) = cubeIco (I i) ∩ (⋂ J ∈ W, cubeIco (J i)) ∧
        stoppingParent (A i) (ρ i) (cubeIco (R i)) =
          stoppingParent (A i) (ρ i) (cubeIco (I i)) ∩
            (⋂ J ∈ W, stoppingParent (A i) (ρ i) (cubeIco (J i))) ∧
        stoppingParent (A i) (ρ i) (cubeIco (R i)) =
          stoppingParent (A i) (ρ i) (cubeIco (I i)) ∧
        ρ i (cubeIco (R i)) ≤ 4 * ρ i (cubeIco (I i)) ∧
        setDensity (ν i) (fibreSet (E ∩ rectangleIco I) i x) (cubeIco (R i)) =
          ρ i (cubeIco (R i)) ∧
        setDensity (ν i) (fibreSet (E ∩ rectangleIco I) i x) (cubeIco (I i)) =
          ρ i (cubeIco (I i))

end
end Zygmund.HalfOpen.Density
