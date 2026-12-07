module

public import Zygmund.Specification.WeaklyIncomparable

/-! # Rectangular densities and comparison of weighted maximal operators -/

open MeasureTheory Filter
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Specification

/-- The comparison of weighted and Lebesgue maximal operators. The comparison uses Lebesgue averages of the product w f and
the same constant for all p. -/
def WeightedMaximalComparison : Prop :=
  ∀ m N : ℕ, 1 ≤ m → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w → ∀ p : ℝ, 1 < p →
    ∀ f : Point d → ℝ, LocallyIntegrable f (weightedMeasure w) →
      let q := ENNReal.ofReal p
      eLpNorm (setAverageMaximal (weightedMeasure w) rectangleIco G f) q (weightedMeasure w) ≤
        ENNReal.ofReal C * eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ *
          setAverageMaximal volume rectangleIco G (w * f) x) q (weightedMeasure w)

/-- The two inequalities in the rectangular density comparison, in ratio form. -/
def RectangularDensityComparison : Prop :=
  ∀ m N : ℕ, 1 ≤ m → ∀ s A : ℝ, 1 < s → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
    ∀ R ∈ cubeRectangles d, ∀ E ⊆ openRectangle R, NullMeasurableSet E volume →
      let a := volume E / volume (openRectangle R)
      let b := weightedMeasure w E / weightedMeasure w (openRectangle R)
      (rectangularCharacteristic s w)⁻¹ * a ^ s ≤ b ∧ b ≤ ENNReal.ofReal C * a ^ δ

end Zygmund.Specification
