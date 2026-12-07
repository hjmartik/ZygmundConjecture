module

public import Zygmund.Specification.Main.Monotone

/-! # Strong growth and successive side lengths -/

open MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- The strong norm is bounded below by `c (p')^β` for every `p > 1`. -/
def StrongGrowthLowerBound {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (carrier : Rectangle d → Set (Point d)) (E : Set (Rectangle d)) (β c : ℝ) : Prop :=
  ∀ p : ℝ, 1 < p → NormLowerBound μ carrier E p (c * (p / (p - 1)) ^ β)

/-- The four side lengths `(s,t,φ(s,t),χ(φ(s,t),t))`. -/
def twoDependentSideLengths (φ : SideLengthMap 2)
    (χ : PositiveSide → PositiveSide → PositiveSide) : Set (Fin 4 → ℝ) :=
  realSideLengths (successiveSideLengths (k := 2) (r := 2) (by decide) φ (fun _ => χ))

end

end Zygmund.Specification
