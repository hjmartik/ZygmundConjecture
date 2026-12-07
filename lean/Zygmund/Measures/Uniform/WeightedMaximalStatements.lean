module

public import Zygmund.MaximalEstimates.Dyadic.Statements

open MeasureTheory
open scoped ENNReal

namespace Zygmund.DyadicFamilies.HalfOpen.Measures

open Zygmund.RectangleGeometry Zygmund.Weighted

/-- Uniform change of measure on the same dyadic rectangle family, with real power β ≥ 0. -/
@[expose] public def UniformWeightedTransfer : Prop :=
  ∀ (m N : ℕ), 2 ≤ m → ∀ s : ℝ, 1 < s → ∀ A C₀ β : ℝ, 0 ≤ β →
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
    (∀ p : ℝ, 1 < p → p ≤ 2 → MaximalBound volume G p (C₀ * (p / (p - 1)) ^ β)) →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ p : ℝ, 1 < p → MaximalBound (weightedMeasure w) G p (C * (p / (p - 1)) ^ β)

/-- Uniform comparison with the Lebesgue maximal operator on the same rectangle family. -/
@[expose] public def UniformWeightedComparison : Prop :=
  ∀ (m N : ℕ), 2 ≤ m → ∀ s : ℝ, 1 < s → ∀ A : ℝ,
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
    ∀ p : ℝ, 1 < p → ∀ f : Point d → ℝ, AEMeasurable f (weightedMeasure w) →
      eLpNorm (measureMaximal (weightedMeasure w) G f) (ENNReal.ofReal p) (weightedMeasure w) ≤
        ENNReal.ofReal C *
          eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x)
            (ENNReal.ofReal p) (weightedMeasure w)

/-- Uniform weighted maximal estimate for weakly incomparable families. -/
@[expose] public def UniformWeightedMaximal : Prop :=
  ∀ (m N : ℕ), 2 ≤ m → ∀ s : ℝ, 1 < s → ∀ A : ℝ,
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
    WeaklyIncomparable G → ∀ p : ℝ, 1 < p →
      MaximalBound (weightedMeasure w) G p (C * (p / (p - 1)) ^ ((m : ℝ) - 1))

end Zygmund.DyadicFamilies.HalfOpen.Measures
