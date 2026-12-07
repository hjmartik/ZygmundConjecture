module

public import Zygmund.Specification.Martingale

/-!
# The finite martingale projection and its square-function estimates

The signed maximal function takes the absolute value after averaging. The positive
maximal function in the denominator averages the absolute value.
-/

open BoxIntegral MeasureTheory Filter
open scoped BigOperators ENNReal Classical Topology

@[expose] public section

namespace Zygmund.Specification.Martingale

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- Each factor of the top rectangle belongs to its grid at or above the common scale cutoff. -/
def IsFiniteTop (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ) : Prop :=
  ∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l

/-- The test function is supported on the top rectangle, positive there, and
constant on each bottom rectangle. -/
def FiniteTestFunction (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ)
    (f : ProductPoint d → ℝ) : Prop :=
  (∀ x ∉ productRectangle I, f x = 0) ∧ (∀ x ∈ productRectangle I, 0 < f x) ∧
    ConstantOnBottomRectangles D I k f

/-- The inclusion-exclusion expression over all proper subsets of the coordinates.
The empty subset contributes the identity on the function. -/
def properCoordinateSum (R : Rectangle d) (f : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ :=
  ∑ B ∈ (Finset.univ : Finset (Fin m)).ssubsets,
    (-1 : ℝ) ^ (m + 1 + B.card) * partialAverage B (fun i => R i) f x

/-- The product maximal square-function estimate. The exponent range includes one. -/
def MaximalSquareFunctionEstimate : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (H : Finset (Rectangle d)),
      (H : Set (Rectangle d)) ⊆ halfOpenGridRectangles D →
      ∀ (g : ProductPoint d → ℝ), LocallyIntegrable g volume →
        g = (fun x => ∑ R ∈ H, fullDifference R g x) →
        ∀ (p : ℝ), 1 ≤ p → p ≤ 3 / 2 →
          eLpNorm (signedFamilyMaximal (halfOpenGridRectangles D) g) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal ((2 : ℝ) ^ (6 * (∑ i, d i) + 10)) *
              eLpNorm (squareFunction D g) (ENNReal.ofReal p) volume

/-- The scalar estimate. Both endpoint denominators in the scalar inequality are positive. -/
def ScalarEstimate : Prop :=
  ∀ (p a h b eta : ℝ), 1 < p → p ≤ 2 → 0 < b → 0 < b + eta →
    (p - 1) / (3 - p) * (h ^ 2 / (max b (b + eta)) ^ (2 - p)) ≤
      (a + h) ^ 2 / (b + eta) ^ (2 - p) - a ^ 2 / b ^ (2 - p) -
        2 * a * h / b ^ (2 - p) + (2 - p) * a ^ 2 * eta / b ^ (3 - p)

/-- All grid descendants of a top cube, including the top cube. -/
def descendants {n : ℕ} (D : HalfOpenGrid n) (I : Box (Fin n)) : Set (Box (Fin n)) :=
  {Q | (∃ l : ℤ, Q ∈ D.cubes l) ∧ cubeIco Q ⊆ cubeIco I}

/-- The weighted square-function estimate. The sum extends over all generations. -/
def WeightedSquareFunctionEstimate : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (D : HalfOpenGrid n) (I : Box (Fin n)), (∃ l, I ∈ D.cubes l) →
    ∀ (u v : (Fin n → ℝ) → ℝ), IntegrableOn u (cubeIco I) volume →
      IntegrableOn v (cubeIco I) volume → (∀ᵐ x ∂volume.restrict (cubeIco I), 0 < v x) →
      ∀ (p : ℝ), 1 < p → p ≤ 2 →
        (∑' Q : descendants D I,
          ∫⁻ x in cubeIco Q.1,
            ENNReal.ofReal ((cubeDifference Q.1 u x) ^ 2 / (cubeMean Q.1 v) ^ (2 - p))) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
            ∫⁻ x in cubeIco I, ENNReal.ofReal ((u x) ^ 2 / (v x) ^ (2 - p))

/-- The product square-function estimate. The numerator and denominator may be different functions. -/
def ProductWeightedSquareFunctionEstimate : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d), I ∈ halfOpenGridRectangles D →
      ∀ (u v : ProductPoint d → ℝ), IntegrableOn u (productRectangle I) volume →
        IntegrableOn v (productRectangle I) volume →
        (∀ᵐ x ∂volume.restrict (productRectangle I), 0 < v x) →
        ∀ (A : Finset (Fin m)), A.Nonempty → ∀ (p : ℝ), 1 < p → p ≤ 2 →
          let indices := {K : PartialRectangle d A | ∀ i : A, K i ∈ descendants (D i) (I i)}
          (∑' K : indices, ∫⁻ x in partialRectangleRegion I A K.1,
            ENNReal.ofReal ((partialDifference A K.1 u x) ^ 2 /
              (partialAverage A K.1 v x) ^ (2 - p))) ≤
            ENNReal.ofReal ((2 : ℝ) ^ ((2 - p) * ∑ i ∈ A, (d i : ℝ)) *
              ((3 - p) / (p - 1)) ^ A.card) *
              ∫⁻ x in productRectangle I, ENNReal.ofReal ((u x) ^ 2 / (v x) ^ (2 - p))

/-- The finite product-grid setting with a positive test function constant on bottom rectangles. -/
def InFiniteSetting (P : ∀ {m : ℕ} {d : Fin m → ℕ}, (∀ i, HalfOpenGrid (d i)) →
    Rectangle d → ℤ → Set (Rectangle d) → (ProductPoint d → ℝ) → Prop) : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ D I k, IsFiniteTop D I k → ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
    ∀ f, FiniteTestFunction D I k f → P D I k G f

/-- The geometric part of the finite setting, independent of a choice of test function. -/
def InFiniteGeometry (P : ∀ {m : ℕ} {d : Fin m → ℕ}, (∀ i, HalfOpenGrid (d i)) →
    Rectangle d → ℤ → Set (Rectangle d) → Prop) : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ D I k, IsFiniteTop D I k → ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
      P D I k G

/-- The projection sums the interior martingale differences indexed by rectangles
contained in a member of the family; the full sum gives the same function. -/
def ProjectionFullSum : Prop :=
  InFiniteSetting fun {_} {_} D I k G f =>
    ∀ x, projection D I k G f x = f x -
      ∑' L : {L ∈ halfOpenGridRectangles D | ∃ R ∈ G, productRectangle L ⊆ productRectangle R},
        fullDifference L.1 f x

/-- The formula in fewer coordinates. Either containment in a family member or a single bottom factor suffices. -/
def ProjectionPartialAverages : Prop :=
  InFiniteSetting fun {_} {_} D I k G f =>
    ∀ R ∈ finiteRectangles D I k,
      ((∃ S ∈ G, productRectangle R ⊆ productRectangle S) ∨ ∃ i, R i ∈ bottomCubes (D i) (I i) k) →
      ∀ x ∈ productRectangle R,
        fullAverage R (projection D I k G f) x = properCoordinateSum R (projection D I k G f) x

/-- The differences of the projected function. The cross-coordinate operator averages only in the omitted factor. -/
def ProjectionDifferences : Prop :=
  InFiniteSetting fun {m} {d} D I k G f =>
    ∀ (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j)),
      (∀ i : (Finset.univ.erase j : Finset (Fin m)), K i ∈ finiteCubes (D i) (I i) k) →
        partialDifference (Finset.univ.erase j) K (projection D I k G f) =
          crossAverage D I k G j K (partialDifference (Finset.univ.erase j) K f)

/-- The averaging rectangles. A member is obtained by adjoining a partition cube to the
tuple of cubes in the complementary coordinates. -/
def AveragingRectanglesDescription : Prop :=
  InFiniteGeometry fun {m} {d} D I k G =>
    ∀ R, R ∈ averagingRectangles D I k G ↔
      ∃ (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j)),
        (∀ i : (Finset.univ.erase j : Finset (Fin m)), K i ∈ finiteCubes (D i) (I i) k) ∧
        (∀ i : (Finset.univ.erase j : Finset (Fin m)), R i = K i) ∧ R j ∈ crossPartition D I k G j K

/-- The containment of averaging rectangles. Every interior averaging rectangle is contained in a family member. -/
def AveragingRectangleContainment : Prop :=
  InFiniteGeometry fun {_} {_} D I k G =>
    ∀ R ∈ averagingRectangles D I k G, (∀ i, R i ∈ interiorCubes (D i) (I i) k) →
      ∃ S ∈ G, productRectangle R ⊆ productRectangle S

/-- The geometry of the enlarged family. At least one coordinate is equal whenever such a containment holds. -/
def AveragingFamilyGeometry : Prop :=
  InFiniteGeometry fun {_} {_} D I k G =>
    ∀ R ∈ averagingRectangles D I k G, ∀ S ∈ G, productRectangle R ⊆ productRectangle S →
      ∃ i, R i = S i

/-- On the enlarged family, partial averages admit an alternating-sum formula.
The preservation criterion applies in particular on every averaging rectangle. -/
def RepresentationOfAverages : Prop :=
  InFiniteSetting fun {_} {_} D I k G f =>
    let F := projection D I k G f
    let B := averagingRectangles D I k G
    (∀ R ∈ G ∪ B, ∀ x ∈ productRectangle R, fullAverage R F x = properCoordinateSum R F x) ∧
      (∀ R ∈ finiteRectangles D I k, (¬ ∃ S ∈ G, ∀ i, FactorSSubset R S i) →
        fullAverage R F = fullAverage R f) ∧
      (∀ R ∈ B, fullAverage R F = fullAverage R f)

/-- For a weakly incomparable family, the projection preserves the average on each member. -/
def ProjectionPreservesAverages : Prop :=
  InFiniteSetting fun {_} {_} D I k G f =>
    WeaklyIncomparable G → ∀ R ∈ G, fullAverage R f = fullAverage R (projection D I k G f)

/-- The constant in a finite-grid norm bound may depend on the number of factors
and the total dimension, uniformly over grids, top rectangles, families and functions. -/
def UniformFiniteEstimate (P : ∀ {m : ℕ} {d : Fin m → ℕ}, ℝ → (∀ i, HalfOpenGrid (d i)) →
    Rectangle d → ℤ → Set (Rectangle d) → (ProductPoint d → ℝ) → Prop) : Prop :=
  ∀ m N : ℕ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → (∑ i, d i) = N →
      ∀ D I k, IsFiniteTop D I k → ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
        ∀ f, FiniteTestFunction D I k f → P C D I k G f

/-- The reduction to square functions. The family may be arbitrary. The signed maximal function on
the left acts on the projected function. -/
def MaximalSquareFunctionReduction : Prop :=
  UniformFiniteEstimate fun {m} {_} C D I k G f =>
    ∀ p : ℝ, 1 < p → p ≤ 3 / 2 →
      let F := projection D I k G f
      let B := averagingRectangles D I k G
      let q := ENNReal.ofReal p
      eLpNorm (signedFamilyMaximal (G ∪ B) F) q volume ≤
        ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 2)) * eLpNorm f q volume +
          ENNReal.ofReal C * eLpNorm (combinedSquareFunction D I k F) q volume

/-- The square-function estimate for the projected function. The positive maximal function in the denominator uses the
averaging rectangles. -/
def ProjectedSquareFunctionEstimate : Prop :=
  UniformFiniteEstimate fun {m} {_} C D I k G f =>
    ∀ p : ℝ, 1 < p → p ≤ 2 →
      let F := projection D I k G f
      let B := averagingRectangles D I k G
      (∫⁻ x in productRectangle I,
        combinedSquareFunction D I k F x ^ 2 / productMaximal B f x ^ (2 - p)) ≤
        ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) * eLpNorm f (ENNReal.ofReal p) volume ^ p

/-- The maximal estimate for the projected function. The signed maximal function of the projection over the
original family, without a geometric restriction on the family. -/
def ProjectedMaximalEstimate : Prop :=
  UniformFiniteEstimate fun {m} {_} C D I k G f =>
    ∀ p : ℝ, 1 < p → p ≤ 3 / 2 →
      eLpNorm (signedFamilyMaximal G (projection D I k G f)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) * eLpNorm f (ENNReal.ofReal p) volume

/-- On a finite weakly incomparable family the maximal bound holds for every `p > 1`. -/
def FiniteMaximalEstimate : Prop :=
  UniformFiniteEstimate fun {m} {_} C _ _ _ G f =>
    WeaklyIncomparable G → ∀ p : ℝ, 1 < p →
      eLpNorm (productMaximal G f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) * eLpNorm f (ENNReal.ofReal p) volume

end

end Zygmund.Specification.Martingale
