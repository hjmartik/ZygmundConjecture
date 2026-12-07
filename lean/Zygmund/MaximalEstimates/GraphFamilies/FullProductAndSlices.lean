module

public import Zygmund.Continuous.PrescribedCover
public import Zygmund.Slicing.Statements
public import Zygmund.FixedFamily.Exhaustion.StrongRange

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.DyadicFamilies.HalfOpen.GraphFamilies

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange

/-- The family of products of open cubes with arbitrary positive sides. -/
public abbrev allOpenProducts {m : ℕ} (d : Fin m → ℕ) : Set (Rectangle d) :=
  Continuous.scaleRectangles (d := d) {s | ∀ i, 0 < s i}

/-- The full strong maximal operator satisfies the JMZ endpoint estimate and
the strong bound with power m. Both estimates pass to every subfamily. -/
@[expose] public def FullOpenMaximalUpper : Prop :=
  ∀ m N : ℕ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ E ⊆ allOpenProducts d,
      Continuous.EndpointBound volume Continuous.openRectangle E ((m : ℝ) - 1) C ∧
      FullStrongEstimate volume Continuous.openRectangle E m C

/-- On the unrestricted family the norm grows at least as (p′)^m near 1.
The two exponents of the strong maximal theorem are necessary. -/
@[expose] public def FullOpenMaximalLower : Prop :=
  ∀ m N : ℕ, 2 ≤ m → ∃ c : ℝ, 0 < c ∧
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      (∀ p : ℝ, 1 < p → p ≤ 2 → Continuous.NormLowerBound volume Continuous.openRectangle
        (allOpenProducts d) p (c * (p / (p - 1)) ^ m)) ∧
      (∀ α C : ℝ, 0 ≤ α → Continuous.EndpointBound volume Continuous.openRectangle
        (allOpenProducts d) α C → (m : ℝ) - 1 ≤ α) ∧
      (∀ β B : ℝ, 0 ≤ β → FullStrongEstimate volume Continuous.openRectangle
        (allOpenProducts d) β B → (m : ℝ) ≤ β)

/-- In a slice of an incomparable exact graph family, containment of the
first factors implies equality of the original rectangles. -/
@[expose] public def ExactGraphSlice {n : ℕ} {d : Fin (n + 1) → ℕ}
    (G : Set (Rectangle d)) (t : Fin (d (Fin.last n)) → ℝ) : Prop :=
  (∀ I ∈ G, ∀ J ∈ G, t ∈ I (Fin.last n) → t ∈ J (Fin.last n) →
    rectangle (initialProjection I) ⊆ rectangle (initialProjection J) →
    I (Fin.last n) ≤ J (Fin.last n) ∧ I = J) ∧
  Incomparable (sliceFamily G t) ∧
  (∀ R' ∈ sliceFamily G t, ∃! R : Rectangle d,
    R ∈ G ∧ t ∈ R (Fin.last n) ∧ initialProjection R = R') ∧
  (∀ x', overlap G (appendLastPoint x' t) = overlap (sliceFamily G t) x')

/-- Every incomparable subfamily of an exact nondecreasing graph has
incomparable slices. The ordered selection also has half-sparse slices and
shadow comparable to that of the original finite family. -/
@[expose] public def ExactGraphSliceSelection : Prop :=
  ∀ n N : ℕ, 2 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, CubeGrid (d i)) (Φ : (Fin n → ℤ) → ℤ),
      (∀ i, Slicing.NondecreasingInVariable Φ i) →
      (∀ G ⊆ dyadicZygmundRectangles D Φ, Incomparable G → ∀ t, ExactGraphSlice G t) ∧
      (∀ F ⊆ dyadicZygmundRectangles D Φ, F.Finite → ∃ G ⊆ F,
        Incomparable G ∧ Sparse (1/2) G ∧
        volume (shadow F) ≤ ENNReal.ofReal C * volume (shadow G) ∧
        ∀ t, Sparse (1/2) (sliceFamily G t) ∧ ExactGraphSlice G t)

end Zygmund.DyadicFamilies.HalfOpen.GraphFamilies
