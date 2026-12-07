module

public import Zygmund.MaximalEstimates.Dyadic.Definitions
public import Zygmund.Measures.Constants

open BoxIntegral MeasureTheory Set
open scoped BigOperators Classical

namespace Zygmund.HalfOpen.Projection

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
open Zygmund.DyadicFamilies.Maximal Zygmund.DyadicFamilies.HalfOpen.Measures

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The product of the half-open factors in grouped coordinates. -/
@[expose] public def productRectangleIco (R : Rectangle d) : Set (ProductPoint d) :=
  {x | ∀ i, x i ∈ cubeIco (R i)}

/-- The average on a half-open cube, multiplied by its indicator. -/
@[expose] public def cubeAverageIco {k : ℕ} (Q : Box (Fin k)) (f : (Fin k → ℝ) → ℝ) :
    (Fin k → ℝ) → ℝ :=
  (cubeIco Q).indicator
    (fun _ => (∫ x in cubeIco Q, f x ∂volume) / volume.real (cubeIco Q))

/-- The sum of the child averages minus the parent average on half-open cubes. -/
@[expose] public def cubeDifferenceIco {k : ℕ} (Q : Box (Fin k)) (f : (Fin k → ℝ) → ℝ) :
    (Fin k → ℝ) → ℝ :=
  (∑ J ∈ (Prepartition.splitCenter Q).boxes, cubeAverageIco J f) - cubeAverageIco Q f

/-- The composition of the half-open averages in all coordinate blocks. -/
@[expose] public def fullAverageIco (R : Rectangle d) (f : ProductPoint d → ℝ) :
    ProductPoint d → ℝ :=
  let A : Finset (Fin m) := Finset.univ
  ((Finset.univ : Finset A).sort (· ≤ ·)).foldr
    (fun i g x => cubeAverageIco (R i) (fun y => g (Function.update x i y)) (x i)) f

/-- The composition of the half-open differences in all coordinate blocks. -/
@[expose] public def fullDifferenceIco (R : Rectangle d) (f : ProductPoint d → ℝ) :
    ProductPoint d → ℝ :=
  let A : Finset (Fin m) := Finset.univ
  ((Finset.univ : Finset A).sort (· ≤ ·)).foldr
    (fun i g x => cubeDifferenceIco (R i) (fun y => g (Function.update x i y)) (x i)) f

/-- The projection on the half-open grid subtracts each removed difference once.
The index set depends on box inclusion, which is the same for both half-open conventions. -/
@[expose] public def projectionIco (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ)
    (G : Set (Rectangle d)) (f : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ :=
  f x - ∑' L : removedRectangles D I k G, fullDifferenceIco L.1 f x

/-- The finite setting for the martingale projection on half-open rectangles. -/
public structure FiniteSettingIco (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ)
    (f : ProductPoint d → ℝ) : Prop where
  top : ∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l
  support : ∀ x ∉ productRectangleIco I, f x = 0
  pos : ∀ x ∈ productRectangleIco I, 0 < f x
  const : ∀ J : Rectangle d, (∀ i, J i ∈ bottomCubes (D i) (I i) k) →
    ∀ x ∈ productRectangleIco J, ∀ y ∈ productRectangleIco J, f x = f y

/-- The arbitrary-test-rectangle preservation clause of the formula on the enlarged family for the
right-closed operator representation. -/
@[expose] public def TestRectanglePreservationIoc : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ}, 2 ≤ m → (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ),
      FiniteSetting D I k f →
      ∀ G ⊆ finiteRectangles D I k, ∀ R ∈ finiteRectangles D I k,
        (∀ J ∈ G, ¬ ∀ i, R i < J i) →
        fullAverage R (projection D I k G f) = fullAverage R f

/-- The formula on the enlarged family, preservation of the average on an arbitrary test rectangle that
avoids strict containment in every coordinate by any member of the family. -/
@[expose] public def TestRectanglePreservationIco : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ}, 2 ≤ m → (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)), (∀ i, IcoGrid (D i)) →
      ∀ (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ),
        FiniteSettingIco D I k f →
        ∀ G ⊆ finiteRectangles D I k, ∀ R ∈ finiteRectangles D I k,
          (∀ J ∈ G, ¬ ∀ i, cubeIco (R i) ⊂ cubeIco (J i)) →
          fullAverageIco R (projectionIco D I k G f) = fullAverageIco R f

/-- The weak incomparability of slices in the full range of its mixed sign premise, with the last block
distinguished. The overlap equality holds at every point of the half-open slices. -/
@[expose] public def FullRangeSliceIco : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {d : Fin (n + 1) → ℕ}, (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)), (∀ i, IcoGrid (D i)) →
      ∀ E ⊆ gridRectangles D,
        (∀ I ∈ E, ∀ J ∈ E,
          ¬ ((∀ i : Fin n, cubeIco (I i.castSucc) ⊂ cubeIco (J i.castSucc)) ∧
            cubeIco (J (Fin.last n)) ⊂ cubeIco (I (Fin.last n)))) →
        ∀ G ⊆ E, IncomparableIco G → ∀ t : Fin (d (Fin.last n)) → ℝ,
          WeaklyIncomparableIco (sliceFamilyIco G t) ∧
            (∀ R' ∈ sliceFamilyIco G t, ∃! R : Rectangle d,
              R ∈ G ∧ t ∈ cubeIco (R (Fin.last n)) ∧ initialProjection R = R') ∧
            ∀ x', overlapIco G (appendLastPoint x' t) = overlapIco (sliceFamilyIco G t) x'

end

end Zygmund.HalfOpen.Projection
