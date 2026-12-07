module

public import Zygmund.Specification.ContinuousTransfer
public import Zygmund.Specification.DyadicSideLengths

/-! # Maximal estimates for several dependent sides -/

open MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- Exclusions on every set of `k + 1` coordinates give strong power `k`
for continuous families. When `k = m`, the bound is the full-family estimate. -/
def ContinuousProjectionStrong : Prop :=
  ∀ m totalDim k : ℕ, 2 ≤ m → 1 ≤ k → k ≤ m → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ S : Set (Fin m → ℝ), (∀ a ∈ S, ∀ i, 0 < a i) →
    (k < m → HasProjectionExclusions S k) →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      StrongEstimate (weightedMeasure w) openRectangle (scaleRectangles S) k C

/-- The two distinguished-coordinate exclusions give continuous endpoint
power `m - 5/2`. -/
def ContinuousTwoCoordinateEndpoint : Prop :=
  ∀ m totalDim : ℕ, 4 ≤ m → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ S : Set (Fin m → ℝ), (∀ a ∈ S, ∀ i, 0 < a i) →
    (∃ i j, i ≠ j ∧ HasTwoCoordinateExclusions S i j) →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      EndpointEstimate (weightedMeasure w) openRectangle (scaleRectangles S) ((m : ℝ) - 5 / 2) C

/-- Adjoining a free side to a family with projection bound `k` gives the
weak endpoint of power `k` under slice weights and family doubling. -/
def ContinuousIndependentSideEndpoint : Prop :=
  ∀ n totalDim k : ℕ, 2 ≤ n → 1 ≤ k → k < n → ∀ s A D : ℝ, 1 < s →
    ∃ C > (0 : ℝ), ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ S : Set (Fin n → ℝ), (∀ a ∈ S, ∀ i, 0 < a i) → HasProjectionExclusions S k →
    ∀ w : Point d → ℝ, IsWeight w → SliceApBound s A w →
      FamilyDoubling (weightedMeasure w) D (scaleRectangles (adjoinSideLength S)) →
      EndpointEstimate (weightedMeasure w) openRectangle (scaleRectangles (adjoinSideLength S)) k C

/-- With rectangular weights, adjoining a free side also gives the endpoint
of power `k` by counting incomparable labels. -/
def ContinuousIndependentSideCountingEndpoint : Prop :=
  ∀ n totalDim k : ℕ, 2 ≤ n → 1 ≤ k → k < n → ∀ s A : ℝ, 1 < s →
    ∃ C > (0 : ℝ), ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ S : Set (Fin n → ℝ), (∀ a ∈ S, ∀ i, 0 < a i) → HasProjectionExclusions S k →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      EndpointEstimate (weightedMeasure w) openRectangle (scaleRectangles (adjoinSideLength S)) k C

/-- Every dyadic level occurs as a rounded positive length. Consequently adjoining a
free side gives precisely the product with the whole last grid. -/
def RoundedIndependentSideFamily : Prop :=
  (∀ k : ℤ, ∃ s : ℝ, 0 < s ∧ rounding s = k) ∧
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ S : Set (Fin n → ℝ), (∀ a ∈ S, ∀ i, 0 < a i) →
      roundedRectangles D (adjoinSideLength S) =
        independentLastRectangles (roundedRectangles (fun i : Fin n => D i.castSucc) S)
          (⋃ k, (D (Fin.last n)).cubes k)

/-- Deleting the independent last side bounds the incomparable count by
the distinct-label count in the original rounded grid. -/
def RoundedIndependentSideCount : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ S : Set (Fin n → ℝ), (∀ a ∈ S, ∀ i, 0 < a i) →
    ∀ T : ℕ, LabelCounts.pairwiseWidthCount (roundedRectangles D (adjoinSideLength S)) T ≤
      LabelCounts.pairwiseDistinctCount (roundedRectangles (fun i : Fin n => D i.castSucc) S) T

/-- The continuous rectangle family with successively dependent sides. -/
def successiveRectangles {k r : ℕ} (d : Fin (k + r) → ℕ) (hk : 0 < k)
    (φ : SideLengthMap k) (χ : Fin r → PositiveSide → PositiveSide → PositiveSide) :
    Set (Rectangle d) :=
  scaleRectangles (realSideLengths (successiveSideLengths hk φ χ))

/-- Strong and endpoint estimates for successively dependent sides, with or
without an independent last side. Each constant is uniform in the maps
at fixed total dimension and characteristic bound. -/
structure SuccessiveSideMaximalBounds : Prop where
  /-- Strong power `k` for `k` free sides. -/
  strong : ∀ k r totalDim : ℕ, ∀ hk : 0 < k, 2 ≤ k → 1 ≤ r → ∀ s A : ℝ, 1 < s →
    ∃ C > (0 : ℝ), ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (φ : SideLengthMap k) (χ : Fin r → PositiveSide → PositiveSide → PositiveSide),
      Monotone φ → (∀ j : Fin r, 0 < j.val → Monotone (Function.uncurry (χ j))) →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      StrongEstimate (weightedMeasure w) openRectangle (successiveRectangles d hk φ χ) k C
  /-- Endpoint power `k - 1/2` for two dependent sides. -/
  endpoint : ∀ k totalDim : ℕ, ∀ hk : 0 < k, 2 ≤ k → ∀ s A : ℝ, 1 < s →
    ∃ C > (0 : ℝ), ∀ d : Fin (k + 2) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (φ : SideLengthMap k) (χ : Fin 2 → PositiveSide → PositiveSide → PositiveSide),
      Monotone φ → (∀ j : Fin 2, 0 < j.val → Monotone (Function.uncurry (χ j))) →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      EndpointEstimate (weightedMeasure w) openRectangle (successiveRectangles d hk φ χ)
        ((k : ℝ) - 1 / 2) C
  /-- Adjoining a side gives endpoint power `k` and strong power `k + 1`. -/
  independent : ∀ k r totalDim : ℕ, ∀ hk : 0 < k, 2 ≤ k → 1 ≤ r → ∀ s A : ℝ, 1 < s →
    ∃ C > (0 : ℝ), ∀ d : Fin ((k + r) + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (φ : SideLengthMap k) (χ : Fin r → PositiveSide → PositiveSide → PositiveSide),
      Monotone φ → (∀ j : Fin r, 0 < j.val → Monotone (Function.uncurry (χ j))) →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      let E := scaleRectangles (adjoinSideLength (realSideLengths (successiveSideLengths hk φ χ)))
      EndpointEstimate (weightedMeasure w) openRectangle E k C ∧
      StrongEstimate (weightedMeasure w) openRectangle E ((k : ℝ) + 1) C

/-- Monomial sides give strong growth with the number of free sides.
Two nonnegative monomials give the improved endpoint. A free side missing
from all monomials gives the independent-side endpoint. The integer coefficient
versions hold in every product grid. -/
structure MonomialMaximalBounds : Prop where
  /-- Continuous upper bounds uniform in the real coefficients. -/
  continuous : ∀ k r totalDim : ℕ, 1 ≤ k → 1 ≤ r → ∀ s A : ℝ, 1 < s →
    ∃ C > (0 : ℝ), ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ a : Fin r → Fin k → ℝ, ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      let μ := weightedMeasure w
      let E := scaleRectangles (monomialSideLengths a)
      StrongEstimate μ openRectangle E k C ∧
      ((2 ≤ k ∧ r = 2 ∧ ∀ j i, 0 ≤ a j i) →
        EndpointEstimate μ openRectangle E ((k : ℝ) - 1 / 2) C) ∧
      ((2 ≤ k ∧ ∃ i, ∀ j, a j i = 0) → EndpointEstimate μ openRectangle E ((k : ℝ) - 1) C)
  /-- Dyadic upper bounds uniform in the integer coefficients and the grids. -/
  dyadic : ∀ k r totalDim : ℕ, 1 ≤ k → 1 ≤ r → ∀ s A : ℝ, 1 < s →
    ∃ C > (0 : ℝ), ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ a : Fin r → Fin k → ℤ,
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      let μ := weightedMeasure w
      let E := dyadicScaleRectangles D (linearSideLengths a)
      StrongEstimate μ rectangleIco E k C ∧
      ((2 ≤ k ∧ r = 2 ∧ ∀ j i, 0 ≤ a j i) →
        EndpointEstimate μ rectangleIco E ((k : ℝ) - 1 / 2) C) ∧
      ((2 ≤ k ∧ ∃ i, ∀ j, a j i = 0) → EndpointEstimate μ rectangleIco E ((k : ℝ) - 1) C)

/-- Dyadic exponents in the free coordinates and positive dependent sides
prescribed on precisely those tuples. -/
def freeDyadicSideLengths {k r : ℕ} (σ : (Fin k → ℤ) → (Fin r → PositiveSide)) :
    Set (Fin (k + r) → ℝ) :=
  Set.range fun a => Fin.append (fun i => (2 : ℝ) ^ a i) (fun j => (σ a j : ℝ))

/-- The free coordinates alone force the strong norm growth and the endpoint
lower power, both in every product grid and for continuous rectangles. -/
structure FreeSideLowerBounds : Prop where
  /-- Integer exponents for both free and dependent dyadic sides. -/
  dyadic : ∀ k r totalDim : ℕ, 1 ≤ k → 1 ≤ r → ∃ c > (0 : ℝ),
    ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ σ : (Fin k → ℤ) → (Fin r → ℤ),
      let E := dyadicScaleRectangles D (Set.range fun a => Fin.append a (σ a))
      (∀ p : ℝ, 1 < p →
        NormLowerBound volume rectangleIco E p (c * (p / (p - 1)) ^ (k : ℝ))) ∧
      EndpointPowerLowerBound volume rectangleIco E ((k : ℝ) - 1)
  /-- Positive dependent sides over all tuples of dyadic free sides. -/
  continuous : ∀ k r totalDim : ℕ, 1 ≤ k → 1 ≤ r → ∃ c > (0 : ℝ),
    ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ σ : (Fin k → ℤ) → (Fin r → PositiveSide),
      let E := scaleRectangles (d := d) (freeDyadicSideLengths σ)
      (∀ p : ℝ, 1 < p →
        NormLowerBound volume openRectangle E p (c * (p / (p - 1)) ^ (k : ℝ))) ∧
      EndpointPowerLowerBound volume openRectangle E ((k : ℝ) - 1)

end

end Zygmund.Specification
