module

public import Zygmund.MartingaleEstimates.Statements
public import Zygmund.MaximalEstimates.WeakIncomparability.CountableGridFamilies
public import Zygmund.MartingaleEstimates.OperatorComparison
public import Zygmund.MeasureTheory.LpSeminorm

/-! # The maximal estimate for weakly incomparable families

Weak incomparability means that containment of two members
leaves one cube factor unchanged. For `L^p` inputs, local integrability identifies
the nonnegative averages of `maximal` with the real integrals of `|f|` in Euclidean coordinates. The estimate on the whole grid then follows from
the finite maximal estimate by localization to disjoint top
rectangles, averaging the input on the smallest cubes, positive perturbation of the
input and monotone convergence over finite subfamilies. The almost-everywhere
finite maximal function has the same `L^p` norm as its real representative.
-/

open BoxIntegral MeasureTheory
open scoped BigOperators ENNReal Classical

@[expose] public section

namespace Zygmund.Dyadic.Specification

open Zygmund.RectangleGeometry
open Zygmund.Dyadic.Geometry

/-- Weak incomparability gives the equal-factor condition:
containment of the product rectangles leaves one factor unchanged. -/
theorem equal_factor_of_weaklyIncomparable {m : ℕ} {d : Fin m → ℕ}
    (G : Set (Rectangle d)) (hweak : WeaklyIncomparable G) :
    ∀ R ∈ G, ∀ S ∈ G, productRectangle R ⊆ productRectangle S → ∃ i, R i = S i := by
  intro R hR S hS hRS
  exact (weaklyIncomparable_iff_equal_factor G).mp hweak R hR S hS
    ((productRectangle_subset_iff R S).mp hRS)

/-- The maximal estimate for weakly incomparable families,
for every `1 < p < ∞`. -/
theorem weakly_incomparable_maximal_estimate : WeaklyIncomparableMaximalEstimate := by
  intro m totalDim hm
  let C : ℝ := (2 * (1 + ((m : ℝ) * (2 : ℝ) ^ m *
      ((2 : ℝ) ^ (6 * totalDim + 10) + (2 : ℝ) ^ (m - 1))) *
    (1 + Real.sqrt ((m : ℝ) * (2 : ℝ) ^ (totalDim + (m - 1)))))) ^ 2 + 3
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro d hd hdim grids G hG hweak p hp f hf
  have hweak' := equal_factor_of_weaklyIncomparable G hweak
  have hCeq : _root_.Zygmund.Dyadic.maximalDimensionConstant d + 3 = C := by
    unfold _root_.Zygmund.Dyadic.maximalDimensionConstant
    rw [hdim]
  rw [maximal_eq_euclidean_of_memLp G f p hp hf,
    eLpNorm_eq_toReal (ENNReal.ofReal p)
      (_root_.Zygmund.Dyadic.euclidean_weaker_grid_maximal_ae_finite hm hd grids G hG hweak' f p hp hf),
    ← hCeq]
  exact _root_.Zygmund.Dyadic.euclidean_weaker_grid_maximal_eLpNorm hm hd grids G hG hweak' f p hp hf

end Zygmund.Dyadic.Specification
