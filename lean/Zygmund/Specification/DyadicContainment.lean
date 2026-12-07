module
public import Zygmund.Definitions.StandardGrid

public import Zygmund.Definitions.Dyadic

/-! # Containment patterns and scale tuples -/

open BoxIntegral
open scoped Classical

@[expose] public section

namespace Zygmund.Specification

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- Interchanging the two rectangles interchanges the sign sets of an excluded pattern. -/
def ExclusionReverses : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (E : Set (Rectangle d)) (Ppos Pneg : Set (Fin m)),
    ExcludesContainmentPattern E Ppos Pneg ↔ ExcludesContainmentPattern E Pneg Ppos

/-- Incomparability implies ordinary weak incomparability. Two rectangles strictly nested
in every coordinate instead exclude all mixed patterns and fail ordinary weak incomparability. -/
def ContainmentClassRelations : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 0 < m → (∀ i, 0 < d i) →
    (∀ E : Set (Rectangle d), Incomparable E → WeaklyIncomparable E) ∧
    ∀ I J : Rectangle d, (∀ i, FactorSSubset I J i) →
      (∀ P : Set (Fin m), IsMixedPattern P Pᶜ →
        SignedWeaklyIncomparable ({I, J} : Set (Rectangle d)) P) ∧
      ¬ WeaklyIncomparable ({I, J} : Set (Rectangle d))

/-- For intersecting rectangles in a common product grid, strict containment in a
coordinate is equivalent to strict increase of that coordinate's scale. -/
def IntersectionsDetermineScaleSigns : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (I J : Rectangle d) (a b : Fin m → ℤ),
      (∀ i, I i ∈ (D i).cubes (a i)) → (∀ i, J i ∈ (D i).cubes (b i)) →
      RectanglesIntersect I J → ∀ i, FactorSSubset I J i ↔ a i < b i

/-- The positive coordinates among the free sides, with the last coordinate omitted. -/
def positiveGraphCoordinates {n : ℕ} (A : Set (Fin n)) : Set (Fin (n + 1)) :=
  Fin.castSucc '' A

/-- The strict comparison pattern prohibited by a single coordinatewise monotone relation. -/
def MonotoneGraphExcludesPattern : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ A : Set (Fin n),
    (∀ φ : (Fin n → ℤ) → ℝ,
      (∀ i ∈ A, CoordinateMonotone φ i) → (∀ i ∉ A, CoordinateAntitone φ i) →
      TuplesExclude (Set.range fun a => Fin.snoc (fun i => (a i : ℝ)) (φ a))
        (positiveGraphCoordinates A) (positiveGraphCoordinates A)ᶜ) ∧
    (∀ φ : (Fin n → Set.Ioi (0 : ℝ)) → ℝ,
      (∀ i ∈ A, CoordinateMonotone φ i) → (∀ i ∉ A, CoordinateAntitone φ i) →
      TuplesExclude (Set.range fun a => Fin.snoc (fun i => (a i : ℝ)) (φ a))
        (positiveGraphCoordinates A) (positiveGraphCoordinates A)ᶜ) ∧
    (∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (Φ : (Fin n → ℤ) → ℤ),
        (∀ i ∈ A, CoordinateMonotone Φ i) → (∀ i ∉ A, CoordinateAntitone Φ i) →
        SignedWeaklyIncomparable (dyadicZygmundRectangles D Φ) (positiveGraphCoordinates A))


end

end Zygmund.Specification
