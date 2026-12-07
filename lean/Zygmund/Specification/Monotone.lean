module
public import Zygmund.Specification.Main.Monotone

public import Zygmund.Definitions.SideLengths
public import Zygmund.Definitions.Maximal
public import Zygmund.Definitions.Weights

/-! # Maximal estimates for one dependent side -/

open MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Specification

/-- For a rectangular weight, the strong bound and the endpoint with a
nondecreasing variable are uniform in the map and at fixed characteristic bound.
Both the averages and the level-set measures use the weight. -/
def WeightedMonotoneBounds : Prop :=
  ∀ n totalDim : ℕ, 2 ≤ n → ∀ s A : ℝ, 1 < s →
    ∃ Cstrong Clog : ℝ, 0 < Cstrong ∧ 0 < Clog ∧
      ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
        ∀ φ : SideLengthMap n, SeparatelyMonotone φ →
          ∀ w : Point d → ℝ, LocallyIntegrable w volume → (∀ᵐ x ∂volume, 0 < w x) →
            rectangularCharacteristic s w ≤ ENNReal.ofReal A →
            StrongEstimate (weightedMeasure w) openRectangle (zygmundRectangles d φ) n
              Cstrong ∧
            ((∃ i, CoordinateMonotone φ i) →
              EndpointEstimate (weightedMeasure w) openRectangle (zygmundRectangles d φ)
                ((n : ℝ) - 1) Clog)

/-- The weighted ordinary endpoint with an all-nonincreasing dependent side. -/
def WeightedNonincreasingEndpoint : Prop :=
  ∀ n totalDim : ℕ, 2 ≤ n → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
      ∀ φ : SideLengthMap n, (∀ i, CoordinateAntitone φ i) →
        ∀ w : Point d → ℝ, LocallyIntegrable w volume → (∀ᵐ x ∂volume, 0 < w x) →
          rectangularCharacteristic s w ≤ ENNReal.ofReal A →
            EndpointEstimate (weightedMeasure w) openRectangle (zygmundRectangles d φ) n C

/-- The separate monotonicity of a map excludes the sign pattern of its
nondecreasing and nonincreasing coordinates, with the dependent side negative. -/
def GraphSideLengthExclusion : Prop :=
  ∀ n : ℕ, ∀ φ : SideLengthMap n, ∀ P : Set (Fin n),
    (∀ i ∈ P, CoordinateMonotone φ i) → (∀ i ∉ P, CoordinateAntitone φ i) →
      TuplesExclude (graphSideLengths φ) (Fin.castSucc '' P) (Fin.castSucc '' P)ᶜ

end Zygmund.Specification
