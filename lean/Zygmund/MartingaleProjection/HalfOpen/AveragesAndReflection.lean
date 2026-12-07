module

public import Zygmund.MartingaleProjection.HalfOpen.Definitions
public import Zygmund.Measures.Reflection

open BoxIntegral MeasureTheory Set
open scoped BigOperators Classical

namespace Zygmund.HalfOpen.Projection

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
open Zygmund.DyadicFamilies.Maximal Zygmund.DyadicFamilies.HalfOpen.Measures

noncomputable section

/-- The coordinate averages for a subset of the blocks, composed in increasing order.
For the empty subset this gives the original function. -/
@[expose] public def partialAverageIco {m : ℕ} {d : Fin m → ℕ} (A : Finset (Fin m))
    (R : Rectangle d) (f : ProductPoint d → ℝ) : ProductPoint d → ℝ :=
  ((Finset.univ : Finset A).sort (· ≤ ·)).foldr
    (fun i g x => cubeAverageIco (R i) (fun y => g (Function.update x i y)) (x i)) f

/-- Reflection preserves the finite model, conjugates its projection and transports
each partial averaging operator, including the identity and the full average. -/
@[expose] public def FiniteProjectionReflection : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ), FiniteSettingIco D I k f →
    ∀ G ⊆ finiteRectangles D I k,
      let D' := fun i => reflectGrid (D i) (hD i)
      let I' := reflectRect I
      let G' := reflectRect '' G
      let f' := fun x => f (-x)
      FiniteSetting D' I' k f' ∧ G' ⊆ finiteRectangles D' I' k ∧
        ((fun x => projectionIco D I k G f (-x)) = projection D' I' k G' f') ∧
        (∀ (R : Rectangle d) (x : ProductPoint d),
          x ∈ productRectangleIco R ↔ -x ∈ productRectangle (reflectRect R)) ∧
        ∀ (A : Finset (Fin m)) (R : Rectangle d) (g : ProductPoint d → ℝ) (x : ProductPoint d),
          partialAverageIco A R g x =
            partialAverage A (fun i => reflectRect R i) (fun y => g (-y)) (-x)

/-- The maximal-candidate construction of the averaging rectangles commutes with
reflection of the cubes and grid. -/
@[expose] public def AveragingFamilyReflection : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (I : Rectangle d) (k : ℤ) (G : Set (Rectangle d)),
    reflectRect '' averagingRectangles D I k G =
      averagingRectangles (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k (reflectRect '' G)

/-- The signed proper-subset expansion of the original projection at each point
of a half-open rectangle in the enlarged family. -/
@[expose] public def EnlargedSignedRepresentationIco : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ}, 2 ≤ m → (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)), (∀ i, IcoGrid (D i)) →
      ∀ (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ),
        FiniteSettingIco D I k f →
        ∀ G ⊆ finiteRectangles D I k, ∀ R ∈ G ∪ averagingRectangles D I k G,
          ∀ x ∈ productRectangleIco R,
            let F := projectionIco D I k G f
            fullAverageIco R F x =
              ∑ A ∈ (Finset.univ : Finset (Fin m)).ssubsets,
                (-1 : ℝ) ^ (m + 1 + A.card) * partialAverageIco A R F x

/-- Every averaging rectangle of the finite model preserves the original
average, as an identity of half-open averaging functions. -/
@[expose] public def AveragingRectanglePreservationIco : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ}, 2 ≤ m → (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)), (∀ i, IcoGrid (D i)) →
      ∀ (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ),
        FiniteSettingIco D I k f → ∀ G ⊆ finiteRectangles D I k,
          ∀ R ∈ averagingRectangles D I k G,
            fullAverageIco R (projectionIco D I k G f) = fullAverageIco R f

end

end Zygmund.HalfOpen.Projection
