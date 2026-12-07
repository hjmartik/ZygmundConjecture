module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.BoxIntegral.Box.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Products of cube factors

`Fin m` indexes the coordinate blocks and `d i` is the dimension of block `i`.
The same corner data has an open carrier for continuous families and a
half-open carrier for dyadic families.
-/

open BoxIntegral
open scoped BigOperators

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- Euclidean space of dimension `∑ i, d i`. -/
abbrev Point {m : ℕ} (d : Fin m → ℕ) := Fin (∑ i, d i) → ℝ

/-- A tuple of nonempty box factors. The grid and side-length conditions
below select products of cubes. -/
abbrev Rectangle {m : ℕ} (d : Fin m → ℕ) := ∀ i, Box (Fin (d i))

/-- The half-open product of the box factors. `finSigmaFinEquiv` lists scalar
coordinates block by block. -/
def rectangleIco {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) :
    Set (Point d) :=
  {x | ∀ i j, (R i).lower j ≤ x (finSigmaFinEquiv (n := d) ⟨i, j⟩) ∧
    x (finSigmaFinEquiv (n := d) ⟨i, j⟩) < (R i).upper j}

/-- The `[lower, upper)` cube with the given corners. -/
def cubeIco {d : ℕ} (Q : Box (Fin d)) : Set (Fin d → ℝ) :=
  {x | ∀ j, Q.lower j ≤ x j ∧ x j < Q.upper j}

/-- Append the last coordinate block to a point in the first blocks.
`Fin.addCases` concatenates the two coordinate lists; `Fin.cast` uses the
identity that the total dimension is the sum of their dimensions. -/
def appendLastPoint {n : ℕ} {d : Fin (n + 1) → ℕ}
    (x : Point (fun i : Fin n => d i.castSucc))
    (t : Fin (d (Fin.last n)) → ℝ) : Point d :=
  fun j => Fin.addCases x t (Fin.cast (Fin.sum_univ_castSucc d) j)

/-- Projection of a rectangle onto its first `n` factors.
`i.castSucc` regards an index of these factors as an index of all `n + 1`. -/
def initialProjection {n : ℕ} {d : Fin (n + 1) → ℕ} (R : Rectangle d) :
    Rectangle (fun i : Fin n => d i.castSucc) := fun i => R i.castSucc

/-- The open product of the box factors. -/
def openRectangle {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) : Set (Point d) :=
  {x | ∀ i j, (R i).lower j < x (finSigmaFinEquiv (n := d) ⟨i, j⟩) ∧
    x (finSigmaFinEquiv (n := d) ⟨i, j⟩) < (R i).upper j}

/-- The closed product of the box factors. -/
def closedRectangle {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) : Set (Point d) :=
  {x | ∀ i j, (R i).lower j ≤ x (finSigmaFinEquiv (n := d) ⟨i, j⟩) ∧
    x (finSigmaFinEquiv (n := d) ⟨i, j⟩) ≤ (R i).upper j}

/-- The sides of the cube in block `i` all have length `s i`. -/
def HasSides {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) (s : Fin m → ℝ) : Prop :=
  ∀ i j, (R i).upper j - (R i).lower j = s i

/-- All positions of all products of cubes with side-length tuple in `S`. -/
def scaleRectangles {m : ℕ} {d : Fin m → ℕ} (S : Set (Fin m → ℝ)) : Set (Rectangle d) :=
  {R | ∃ s ∈ S, HasSides R s}

/-- Every factor of `R` is a cube: all of its side lengths are equal. -/
def IsCubeProduct {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) : Prop :=
  ∀ i j j', (R i).upper j - (R i).lower j = (R i).upper j' - (R i).lower j'
 
/-- All products of axis-parallel cubes in the given coordinate blocks. -/
def cubeRectangles {m : ℕ} (d : Fin m → ℕ) : Set (Rectangle d) :=
  {R | IsCubeProduct R}

/-- Side length of a cube in a coordinate space of positive dimension. -/
def cubeSide {n : ℕ} (Q : Box (Fin n)) (hn : 0 < n) : ℝ :=
  Q.upper ⟨0, hn⟩ - Q.lower ⟨0, hn⟩
 
/-- Products formed by choosing a rectangle from the first family and a cube independently from the last. -/
def independentLastRectangles {n : ℕ} {d : Fin (n + 1) → ℕ}
    (E : Set (Rectangle (fun i : Fin n => d i.castSucc)))
    (F : Set (Box (Fin (d (Fin.last n))))) : Set (Rectangle d) :=
  {R | initialProjection R ∈ E ∧ R (Fin.last n) ∈ F}

/-- The point with block `t` in position `j` and the remaining blocks supplied by `x'`. -/
def insertBlock {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (x' : Point (fun k : Fin n => d (j.succAbove k))) (t : Fin (d j) → ℝ) : Point d :=
  fun q => Fin.insertNth (α := fun i => Fin (d i) → ℝ) j t
    (fun k l => x' (finSigmaFinEquiv (n := fun k : Fin n => d (j.succAbove k)) ⟨k, l⟩))
    ((finSigmaFinEquiv (n := d)).symm q).1 ((finSigmaFinEquiv (n := d)).symm q).2

end

end Zygmund.Specification
