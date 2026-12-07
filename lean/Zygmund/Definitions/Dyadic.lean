module

public import Zygmund.Definitions.Geometry

/-! # Dyadic grids and coordinate containments

A product grid places no restriction on the relative scales of the factors.
A scale family restricts those scales. A containment pattern is a pair of
disjoint sets of coordinates on which opposite strict inclusions are prescribed.
-/

open BoxIntegral
open scoped Classical

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- At scale `k` the half-open cubes of side length `2^k` partition the coordinate
space. Any two intersecting cubes of the grid are nested. -/
structure HalfOpenGrid (n : ℕ) where
  cubes : ℤ → Set (Box (Fin n))
  side_length : ∀ k Q, Q ∈ cubes k → ∀ j, Q.upper j - Q.lower j = (2 : ℝ) ^ k
  pairwise_disjoint : ∀ k, (cubes k).Pairwise (fun Q R => Disjoint (cubeIco Q) (cubeIco R))
  covers : ∀ k x, ∃ Q ∈ cubes k, x ∈ cubeIco Q
  nested : ∀ k l Q R, Q ∈ cubes k → R ∈ cubes l →
    Disjoint (cubeIco Q) (cubeIco R) ∨ cubeIco Q ⊆ cubeIco R ∨ cubeIco R ⊆ cubeIco Q

variable {m : ℕ} {d : Fin m → ℕ}

/-- All products of cubes from the half-open grids. -/
def halfOpenGridRectangles (D : ∀ i, HalfOpenGrid (d i)) : Set (Rectangle d) :=
  {R | ∀ i, ∃ k : ℤ, R i ∈ (D i).cubes k}

/-- The half-open rectangles in the grid with their scale tuple in `Γ`. -/
def dyadicScaleRectangles (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ)) :
    Set (Rectangle d) :=
  {R | ∃ k ∈ Γ, ∀ i, R i ∈ (D i).cubes (k i)}

/-- The dyadic family whose last scale is the value of `Φ` on the preceding scales. -/
def dyadicZygmundRectangles {n : ℕ} {d : Fin (n + 1) → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (Φ : (Fin n → ℤ) → ℤ) : Set (Rectangle d) :=
  dyadicScaleRectangles D (Set.range fun k => Fin.snoc k (Φ k))

/-- Corners of the cubes `2^k ([0,1)^d + a + (-1)^k τ/3)` for integer vectors `a`. -/
def shiftedCubes {d : ℕ} (τ : Fin d → Fin 3) (k : ℤ) : Set (Box (Fin d)) :=
  {Q | ∃ a : Fin d → ℤ, ∀ j,
    Q.lower j = (2 : ℝ) ^ k *
      ((a j : ℝ) + (-1 : ℝ) ^ k * ((τ j).val : ℝ) / 3) ∧
    Q.upper j = Q.lower j + (2 : ℝ) ^ k}

/-- Children have half the side length of their parent and are contained in it. -/
def gridChildren {n : ℕ} (D : HalfOpenGrid n) (Q : Box (Fin n)) :
    Set (Box (Fin n)) :=
  {P | ∃ k : ℤ, Q ∈ D.cubes k ∧ P ∈ D.cubes (k - 1) ∧ cubeIco P ⊆ cubeIco Q}

/-- A child of a rectangle is a product of children in every factor. -/
def rectangleChildren (D : ∀ i, HalfOpenGrid (d i)) (R : Rectangle d) : Set (Rectangle d) :=
  {Q | ∀ i, Q i ∈ gridChildren (D i) (R i)}

/-- The half-open rectangles intersect. -/
def RectanglesIntersect (I J : Rectangle d) : Prop :=
  (rectangleIco I ∩ rectangleIco J).Nonempty

/-- Strict containment in the indicated half-open cube factor. -/
def FactorSSubset (I J : Rectangle d) (i : Fin m) : Prop :=
  cubeIco (I i) ⊂ cubeIco (J i)

/-- The two sign sets partition the prescribed coordinates. -/
def IsPatternOn (S Ppos Pneg : Set (Fin m)) : Prop :=
  Disjoint Ppos Pneg ∧ Ppos ∪ Pneg = S

/-- A sign pattern is mixed if each of its sign sets is nonempty. -/
def IsMixedPattern (Ppos Pneg : Set (Fin m)) : Prop :=
  Ppos.Nonempty ∧ Pneg.Nonempty

/-- A family realizes a pattern if an intersecting ordered pair has the prescribed inclusions. -/
def FamilyRealizes (E : Set (Rectangle d)) (Ppos Pneg : Set (Fin m)) : Prop :=
  ∃ I ∈ E, ∃ J ∈ E, RectanglesIntersect I J ∧
    (∀ i ∈ Ppos, FactorSSubset I J i) ∧ (∀ i ∈ Pneg, FactorSSubset J I i)

/-- Exclusion of a pattern given by its positive and negative coordinate sets. -/
def ExcludesContainmentPattern (E : Set (Rectangle d)) (Ppos Pneg : Set (Fin m)) : Prop :=
  ¬ FamilyRealizes E Ppos Pneg

/-- Exclusion of a strict comparison pattern by a set of tuples. -/
def TuplesExclude {α : Type*} [LT α] (U : Set (Fin m → α)) (Ppos Pneg : Set (Fin m)) : Prop :=
  ¬ ∃ u ∈ U, ∃ v ∈ U, (∀ i ∈ Ppos, u i < v i) ∧ (∀ i ∈ Pneg, v i < u i)

/-- Inclusion between two members of the family implies equality. -/
def Incomparable (E : Set (Rectangle d)) : Prop :=
  ∀ I ∈ E, ∀ J ∈ E, rectangleIco I ⊆ rectangleIco J → I = J

/-- A family excludes the pattern with positive coordinates `P` and negative coordinates `Pᶜ`. -/
def SignedWeaklyIncomparable (E : Set (Rectangle d)) (P : Set (Fin m)) : Prop :=
  ExcludesContainmentPattern E P Pᶜ

/-- No member is strictly contained in another member in every coordinate. -/
def WeaklyIncomparable (E : Set (Rectangle d)) : Prop :=
  ∀ I ∈ E, ∀ J ∈ E, ¬ ∀ i, cubeIco (I i) ⊂ cubeIco (J i)

/-- A family excludes the given partition with each sign occurring. -/
def WeaklyIncomparableWithMixedSigns (E : Set (Rectangle d)) (P : Set (Fin m)) : Prop :=
  IsMixedPattern P Pᶜ ∧ SignedWeaklyIncomparable E P

/-- The half-open slice of the family at a point of the last coordinate block. -/
def sliceFamilyIco {n : ℕ} {d : Fin (n + 1) → ℕ}
    (G : Set (Rectangle d)) (t : Fin (d (Fin.last n)) → ℝ) :
    Set (Rectangle (fun i : Fin n => d i.castSucc)) :=
  initialProjection '' {R | R ∈ G ∧ t ∈ cubeIco (R (Fin.last n))}

/-- Increasing in coordinate `i`, holding the other coordinates fixed. -/
def CoordinateMonotone {n : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (φ : (Fin n → α) → β) (i : Fin n) : Prop :=
  ∀ a b, (∀ j, j ≠ i → a j = b j) → a i ≤ b i → φ a ≤ φ b

/-- Decreasing in coordinate `i`, holding the other coordinates fixed. -/
def CoordinateAntitone {n : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (φ : (Fin n → α) → β) (i : Fin n) : Prop :=
  ∀ a b, (∀ j, j ≠ i → a j = b j) → a i ≤ b i → φ b ≤ φ a

end

end Zygmund.Specification
