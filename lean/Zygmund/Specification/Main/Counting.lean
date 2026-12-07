module

public import Zygmund.Definitions.LabelCounts
public import Zygmund.Definitions.Weights

/-! # The weighted counting principle -/

open MeasureTheory
open scoped BigOperators Classical ENNReal

@[expose] public section

namespace Zygmund.Specification

open _root_.Zygmund.Specification.LabelCounts

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- A positive locally integrable density with rectangular characteristic at most `A`. -/
def HasRectangularWeightBound (s A : ℝ) (w : Point d → ℝ) : Prop :=
  IsWeight w ∧ ApBound s A w

/-- The two finite counts agree with evaluation at the integer part of a real budget. -/
def distinctCount (E : Set (Rectangle d)) (T : ℝ) : ℕ :=
  pairwiseDistinctCount E ⌊T⌋₊

/-- The width at a real budget allows only integer labels at most that budget. -/
def widthCount (E : Set (Rectangle d)) (T : ℝ) : ℕ :=
  pairwiseWidthCount E ⌊T⌋₊

/-- The endpoint, strong and sparse moment estimates for a given family and measure. -/
def DyadicLabelCountBoundsForFamily (μ : Measure (Point d))
    (E : Set (Rectangle d)) (C : ℝ) : Prop :=
  (∀ (f : Point d → ℝ), LocallyIntegrable f μ → ∀ lam : ℝ, 0 < lam →
    μ {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco E f x} ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|f x| / lam) *
        (widthCount E (Real.logb 2 (Real.exp 1 + |f x| / lam)) : ℝ≥0∞) ∂μ) ∧
  (∀ p : ℝ, 1 < p →
    StrongBound μ rectangleIco E p (C * (distinctCount E (p / (p - 1)) : ℝ))) ∧
  (∀ G ⊆ E, ∀ η : ℝ, 0 < η → η ≤ 1 → SetSparse μ rectangleIco η G →
    ∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun x => ENNReal.ofReal η * setOverlap rectangleIco G x) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (C * (distinctCount E q : ℝ)) * μ (setShadow rectangleIco G) ^ (1 / q))

/-- The weighted counting principle. One constant serves the dimension splits, weights,
grids and subfamilies at the specified total dimension and characteristic bound. -/
def HalfOpenWeightedLabelCountEstimates (m totalDim : ℕ) (s A : ℝ) : Prop :=
  2 ≤ m → 1 < s →
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (w : Point d → ℝ), HasRectangularWeightBound s A w →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      DyadicLabelCountBoundsForFamily (weightedMeasure w) E C

end

end Zygmund.Specification
