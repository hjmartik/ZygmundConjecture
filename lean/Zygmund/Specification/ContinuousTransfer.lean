module

public import Zygmund.Specification.Monotone

/-! # Continuous comparison and slice weights -/

open BoxIntegral MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- The open dilation of a rectangle about its centre by the factor `c`. -/
def concentricDilate {m : ℕ} {d : Fin m → ℕ} (c : ℝ) (R : Rectangle d) :
    Set (Point d) :=
  {x | ∀ i j, |x (finSigmaFinEquiv (n := d) ⟨i, j⟩) - ((R i).lower j + (R i).upper j) / 2| <
    c * (((R i).upper j - (R i).lower j) / 2)}

/-- The measure of the twofold open dilate is at most `D` times the measure of
each rectangle of the family. -/
def FamilyDoubling {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) (D : ℝ)
    (G : Set (Rectangle d)) : Prop :=
  ∀ R ∈ G, μ (concentricDilate 2 R) ≤ ENNReal.ofReal D * μ (openRectangle R)

/-- The operator norm is the infimum of the constants in the `L^p` inequality. -/
def maximalOpNorm {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (carrier : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (p : ℝ) : ℝ≥0∞ :=
  sInf {B : ℝ≥0∞ | ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) μ →
    eLpNorm (setAverageMaximal μ carrier G f) (ENNReal.ofReal p) μ ≤
      B * eLpNorm f (ENNReal.ofReal p) μ}

/-- The prescribed rounded family in the adjacent grid with shift τ. Its
definition uses the explicit shifted cubes, so a caller need only give side lengths. -/
def adjacentRoundedRectangles {m : ℕ} {d : Fin m → ℕ}
    (τ : ∀ i, Fin (d i) → Fin 3) (S : Set (Fin m → ℝ)) : Set (Rectangle d) :=
  {R | ∃ s ∈ S, ∀ i, R i ∈ shiftedCubes (τ i) (rounding (s i))}

/-- For a locally finite Borel measure with family doubling, the continuous
maximal operator is dominated by the maximum over the adjacent product grids. A doubling endpoint integrand yields
a weak estimate, and the strong norm incurs the factor `3^(d/p)` in addition
to the pointwise domination constant. -/
structure ContinuousTransfer : Prop where
  /-- Pointwise comparison with the rounded dyadic operators. -/
  pointwise : ∀ totalDim : ℕ, ∀ D : ℝ, 1 ≤ D → ∃ K ≥ (1 : ℝ),
    ∀ m : ℕ, 1 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
    ∀ μ : Measure (Point d), IsLocallyFiniteMeasure μ → FamilyDoubling μ D (scaleRectangles S) →
    ∀ (f : Point d → ℝ) (x : Point d),
      setAverageMaximal μ openRectangle (scaleRectangles S) f x ≤
        ENNReal.ofReal K * ⨆ τ : ∀ i, Fin (d i) → Fin 3,
          setAverageMaximal μ rectangleIco (adjacentRoundedRectangles τ S) f x
  /-- The endpoint transfer for a nonnegative nondecreasing doubling integrand. -/
  endpoint : ∀ totalDim : ℕ, ∀ D DΘ : ℝ, 1 ≤ D → 1 ≤ DΘ → ∃ C > (0 : ℝ),
    ∀ m : ℕ, 1 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
    ∀ μ : Measure (Point d), IsLocallyFiniteMeasure μ → FamilyDoubling μ D (scaleRectangles S) →
    ∀ Θ : ℝ → ℝ, (∀ t ≥ 0, 0 ≤ Θ t) → MonotoneOn Θ (Set.Ici 0) →
      (∀ t > 0, Θ (2 * t) ≤ DΘ * Θ t) →
    ∀ C₀ > (0 : ℝ), (∀ τ : ∀ i, Fin (d i) → Fin 3,
      WeakEndpoint μ rectangleIco (adjacentRoundedRectangles τ S) Θ C₀) →
      WeakEndpoint μ openRectangle (scaleRectangles S) Θ (C * C₀)
  /-- The comparison of strong operator norms. -/
  strong : ∀ totalDim : ℕ, ∀ D : ℝ, 1 ≤ D → ∃ K ≥ (1 : ℝ),
    ∀ m : ℕ, 1 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
    ∀ μ : Measure (Point d), IsLocallyFiniteMeasure μ → FamilyDoubling μ D (scaleRectangles S) →
    ∀ p : ℝ, 1 < p →
      maximalOpNorm μ openRectangle (scaleRectangles S) p ≤
        ENNReal.ofReal ((3 : ℝ) ^ ((totalDim : ℝ) / p) * K) *
          ⨆ τ : ∀ i, Fin (d i) → Fin 3,
            maximalOpNorm μ rectangleIco (adjacentRoundedRectangles τ S) p

/-- A rectangular `A_s` density doubles on every continuous cube-product family
with constant `2^(ds) [w]_{A_s}`. -/
def RectangularWeightFamilyDoubling : Prop :=
  ∀ m : ℕ, ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ s A : ℝ, 1 < s → ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
    ∀ S : Set (Fin m → ℝ),
      FamilyDoubling (weightedMeasure w) ((2 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A)
        (scaleRectangles S)

/-- The distinguished sign group is the singleton coordinate `j`. -/
def SingletonGroup {n : ℕ} (φ : SideLengthMap n) (j : Fin (n + 1)) : Prop :=
  (j = Fin.last n ∧ ∀ i, CoordinateMonotone φ i) ∨
    ∃ i : Fin n, j = i.castSucc ∧ CoordinateMonotone φ i ∧ ∀ i', i' ≠ i → CoordinateAntitone φ i'

/-- Slice weights off the singleton coordinate and family doubling give the
mixed weak endpoint and the strong power for a separately monotone dependent side. -/
def ContinuousSliceWeightBounds : Prop :=
  ∀ n totalDim : ℕ, 2 ≤ n → ∀ s A D : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (φ : SideLengthMap n) (j : Fin (n + 1)), SingletonGroup φ j →
    ∀ w : Point d → ℝ, IsWeight w → SliceApBoundAt j s A w →
      FamilyDoubling (weightedMeasure w) D (zygmundRectangles d φ) →
        EndpointEstimate (weightedMeasure w) openRectangle (zygmundRectangles d φ) ((n : ℝ) - 1) C ∧
        StrongEstimate (weightedMeasure w) openRectangle (zygmundRectangles d φ) n C

end

end Zygmund.Specification
