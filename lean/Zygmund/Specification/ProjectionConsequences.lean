module

public import Zygmund.Specification.Projection

/-! # Identities used in the finite projection argument -/

open BoxIntegral MeasureTheory Filter
open scoped BigOperators Classical ENNReal

@[expose] public section

namespace Zygmund.Specification.Martingale

noncomputable section

/-- Averaging a rectangular difference is zero unless all coordinates are
strict descendants, in which case it restricts the difference to the rectangle. -/
def AverageOfDifference : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (R I : Rectangle d),
      R ∈ halfOpenGridRectangles D → I ∈ halfOpenGridRectangles D →
      ∀ f : ProductPoint d → ℝ, LocallyIntegrable f volume →
        fullAverage R (fullDifference I f) =ᵐ[volume]
          (if ∀ i, FactorSSubset R I i then (productRectangle R).indicator (fullDifference I f)
           else fun _ => 0)

/-- On L² each rectangular difference is a self-adjoint projection, and
projections at distinct indices annihilate one another. -/
def OrthogonalDifferences : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (I J : Rectangle d),
      I ∈ halfOpenGridRectangles D → J ∈ halfOpenGridRectangles D →
      ∀ f g : ProductPoint d → ℝ, MemLp f 2 volume → MemLp g 2 volume →
        (fullDifference I (fullDifference I f) =ᵐ[volume] fullDifference I f) ∧
        (I ≠ J → fullDifference I (fullDifference J f) =ᵐ[volume] fun _ => 0) ∧
        (∫ x, fullDifference I f x * g x) = ∫ x, f x * fullDifference I g x

/-- Coordinate maximal function, applied to nonnegative functions with values
in the extended nonnegative reals so intermediate suprema may be infinite. -/
def coordinateMaximal {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i)) (i : Fin m)
    (f : ProductPoint d → ℝ≥0∞) (x : ProductPoint d) : ℝ≥0∞ :=
  ⨆ k : ℤ, ⨆ Q ∈ (D i).cubes k, ⨆ (_ : x i ∈ cubeIco Q),
    (∫⁻ y in cubeIco Q, f (Function.update x i y)) / volume (cubeIco Q)

/-- The ordinary product maximal estimate factors through the one-coordinate
maximal operators, with constant (p')^m. -/
def OrdinaryProductMaximalEstimate : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (p : ℝ), 1 < p →
      ∀ f : ProductPoint d → ℝ, MemLp f (ENNReal.ofReal p) volume →
        let iterated := (List.finRange m).foldr (coordinateMaximal D) (fun x => ENNReal.ofReal |f x|)
        let q := ENNReal.ofReal p
        eLpNorm (productMaximal (halfOpenGridRectangles D) f) q volume ≤ eLpNorm iterated q volume ∧
          eLpNorm iterated q volume ≤ ENNReal.ofReal ((p / (p - 1)) ^ m) * eLpNorm f q volume

/-- Support, bottom constancy, top averages and removed differences of the projection. -/
def ProjectionProperties : Prop :=
  InFiniteSetting fun D I k G f =>
    let F := projection D I k G f
    (∀ x ∉ productRectangle I, F x = 0) ∧ ConstantOnBottomRectangles D I k F ∧
    (∀ i, coordinateAverage i (I i) F = coordinateAverage i (I i) f) ∧
    (∀ L ∈ halfOpenGridRectangles D, (∃ R ∈ G, productRectangle L ⊆ productRectangle R) →
      fullDifference L F = 0) ∧
    (∀ L ∈ halfOpenGridRectangles D, productRectangle L ⊆ productRectangle I →
      (∃ i l, L i ∈ (D i).cubes l ∧ l ≤ -k) → fullDifference L f = 0)

/-- The maximal candidates form a partition of the omitted top cube. -/
def CrossPartitionCovers : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) I k, IsFiniteTop D I k →
      ∀ G ⊆ finiteRectangles D I k, ∀ (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j)),
      (∀ i : (Finset.univ.erase j : Finset (Fin m)), K i ∈ finiteCubes (D i) (I i) k) →
      let P := crossPartition D I k G j K
      P.Pairwise (fun Q Q' => Disjoint (cubeIco Q) (cubeIco Q')) ∧
        (⋃ Q ∈ P, cubeIco Q) = cubeIco (I j)

/-- The cross average of a partial average is a rectangle average, bounded by
the maximal function on averaging rectangles. These rectangles cover the top. -/
def CrossAverageDenominator : Prop :=
  InFiniteSetting fun {m} {d} D I k G f =>
    let B := averagingRectangles D I k G
    (∀ x ∈ productRectangle I, 0 < productMaximal B f x) ∧
    ∀ (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j)),
      (∀ i : (Finset.univ.erase j : Finset (Fin m)), K i ∈ finiteCubes (D i) (I i) k) →
      ∀ x ∈ partialRectangleRegion I (Finset.univ.erase j) K,
        let v := crossAverage D I k G j K (partialAverage (Finset.univ.erase j) K f) x
        (∃ R ∈ B, (∀ i : (Finset.univ.erase j : Finset (Fin m)), R i = K i) ∧
          R j ∈ crossPartition D I k G j K ∧ x ∈ productRectangle R ∧ v = fullAverage R f x) ∧
          ENNReal.ofReal v ≤ productMaximal B f x

end

end Zygmund.Specification.Martingale
