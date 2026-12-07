module

public import Zygmund.Continuous.PrescribedCover
public import Zygmund.Slicing.Statements
public import Zygmund.ChangeOfMeasure.EndpointWeights

/-!
# The slice hypothesis in a distinguished coordinate

The singleton case of the maximal estimates for separately monotone maps assumes the uniform rectangular weight condition on complementary slices off the
distinguished coordinate `j`: for almost every `t ∈ ℝ^{d_j}`, the slice `ϱ(·, t)` satisfies
`[ϱ(·, t)]_{A_s} ≤ A` in the other factors. In this section it is `SliceApBoundAt j s A w`,
with the bound written as `ApBound`; in the slicing theorem of the maximal and sparse overlap estimates it is
`Slicing.SliceCoordinateWeight j s A w`, with the bound on the rectangular characteristic.
Both insert the block `t` in factor `j` in the same way, and `ApBound s A v` is the bound
`[v]_{A_s} ≤ A` (`Endpoint.apBound_iff_characteristic`), so the two hypotheses coincide for
every distinguished coordinate `j`.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Zygmund.DyadicFamilies.Continuous

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- The point `(x', t)` with block `t` in factor `j` is the same in both formulations. -/
theorem insertBlock_eq_slicing (j : Fin (n + 1))
    (x' : Point (fun k : Fin n => d (j.succAbove k))) (t : Fin (d j) → ℝ) :
    insertBlock j x' t = Slicing.insertBlock j x' t :=
  rfl

/-- The uniform rectangular weight condition on complementary slices in the distinguished coordinate `j`: the formulation of this
section is that of the slicing theorem, with the same `s`, `A` and weight. -/
theorem sliceApBoundAt_iff_sliceCoordinateWeight {j : Fin (n + 1)} {s A : ℝ}
    {w : Point d → ℝ} :
    SliceApBoundAt j s A w ↔ Slicing.SliceCoordinateWeight j s A w := by
  unfold SliceApBoundAt Slicing.SliceCoordinateWeight
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun t => ?_)
  rw [Endpoint.apBound_iff_characteristic]
  rfl

/-- The direction of `sliceApBoundAt_iff_sliceCoordinateWeight` used by the dyadic singleton-sign endpoint. -/
theorem sliceCoordinateWeight_of_sliceApBoundAt {j : Fin (n + 1)} {s A : ℝ}
    {w : Point d → ℝ} (h : SliceApBoundAt j s A w) : Slicing.SliceCoordinateWeight j s A w :=
  sliceApBoundAt_iff_sliceCoordinateWeight.1 h

end Zygmund.DyadicFamilies.Continuous
