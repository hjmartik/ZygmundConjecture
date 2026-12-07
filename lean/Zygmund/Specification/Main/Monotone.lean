module

public import Zygmund.Definitions.SideLengths
public import Zygmund.Definitions.Maximal

/-! # Zygmund estimates for a separately monotone side-length map -/

open MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Specification

/-- Every weak endpoint with a nonnegative logarithmic power has power at least `α₀`. -/
def EndpointPowerLowerBound {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (carrier : Rectangle d → Set (Point d)) (E : Set (Rectangle d)) (α₀ : ℝ) : Prop :=
  ∀ α B : ℝ, 0 ≤ α → 0 < B → EndpointEstimate μ carrier E α B → α₀ ≤ α

/-- Strong and endpoint estimates for Lebesgue measure. The free sides give the
strong lower bound for each map and the endpoint lower bound when a variable is
nondecreasing. The volume-one graph gives the lower bound for the all-nonincreasing class. -/
structure LebesgueSeparatelyMonotoneMaximalBounds : Prop where
  /-- The strong bound is uniform over separately monotone maps. -/
  strong : ∀ n totalDim : ℕ, 2 ≤ n → ∃ C > (0 : ℝ),
      ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
      ∀ φ : SideLengthMap n, SeparatelyMonotone φ →
        StrongEstimate volume openRectangle (zygmundRectangles d φ) (n : ℝ) C
  /-- The matching strong norm lower bound for each map. -/
  strongSharp : ∀ n totalDim : ℕ, 2 ≤ n → ∃ c > (0 : ℝ),
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
      ∀ φ : SideLengthMap n, SeparatelyMonotone φ → ∀ p : ℝ, 1 < p →
        NormLowerBound volume openRectangle (zygmundRectangles d φ) p
          (c * (p / (p - 1)) ^ (n : ℝ))
  /-- A nondecreasing variable gives endpoint power `n - 1`. -/
  endpoint : ∀ n totalDim : ℕ, 2 ≤ n → ∃ C > (0 : ℝ),
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
      ∀ φ : SideLengthMap n, SeparatelyMonotone φ → (∃ i, CoordinateMonotone φ i) →
        EndpointEstimate volume openRectangle (zygmundRectangles d φ) ((n : ℝ) - 1) C
  /-- The endpoint power is necessary for each map with a nondecreasing variable. -/
  endpointSharp : ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ φ : SideLengthMap n, SeparatelyMonotone φ → (∃ i, CoordinateMonotone φ i) →
      EndpointPowerLowerBound volume openRectangle (zygmundRectangles d φ) ((n : ℝ) - 1)
  /-- The all-nonincreasing class has endpoint power `n`. -/
  nonincreasingEndpoint : ∀ n totalDim : ℕ, 2 ≤ n → ∃ C > (0 : ℝ),
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
      ∀ φ : SideLengthMap n, (∀ i, CoordinateAntitone φ i) →
        EndpointEstimate volume openRectangle (zygmundRectangles d φ) n C
  /-- The volume-one side-length map is nonincreasing in every variable. -/
  volumeOneAntitone : ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ i, CoordinateAntitone (volumeOnePhiReal d) i
  /-- The volume-one side-length map gives exactly the cube products of volume one. -/
  volumeOneFamily : ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ R : Rectangle d,
      R ∈ zygmundRectangles d (volumeOnePhiReal d) ↔
        R ∈ cubeRectangles d ∧ volume (openRectangle R) = 1
  /-- The volume-one family requires `n` logarithms. -/
  volumeOneSharp : ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    EndpointPowerLowerBound volume openRectangle (zygmundRectangles d (volumeOnePhiReal d)) n

end Zygmund.Specification
