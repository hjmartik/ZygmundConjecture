module

public import Zygmund.Definitions.Weights
public import Zygmund.Weights.Specification.Statements
import Zygmund.Continuous.Comparison
import Zygmund.Endpoint.BoundaryConvention

/-! # The rectangular characteristic and null faces -/

namespace Zygmund.Proofs

open MeasureTheory
open scoped ENNReal

private theorem open_ae_rectangle {m : ℕ} {d : Fin m → ℕ} (R : Zygmund.Specification.Rectangle d) :
    Zygmund.Specification.openRectangle R =ᵐ[(volume : Measure (Zygmund.Specification.Point d))]
      Zygmund.RectangleGeometry.rectangle R := by
  change (Zygmund.DyadicFamilies.Continuous.openRectangle R) =ᵐ[volume]
    Zygmund.RectangleGeometry.rectangle R
  rw [Zygmund.DyadicFamilies.Continuous.openRectangle_eq_interior]
  exact Zygmund.Endpoint.interior_rectangle_ae_eq_rectangle (Measure.AbsolutelyContinuous.rfl) R

/-- The open and half-open products have the same Lebesgue averages, hence the
same rectangular weight characteristic. -/
public theorem rectangularCharacteristic_eq_library {m : ℕ} {d : Fin m → ℕ} (s : ℝ) (w : Zygmund.Specification.Point d → ℝ) :
    Zygmund.Specification.rectangularCharacteristic s w =
      Zygmund.Weighted.rectangularCharacteristic s w := by
  have hav (R : Zygmund.Specification.Rectangle d) (g : Zygmund.Specification.Point d → ℝ≥0∞) :
      Zygmund.Specification.setAverage volume (Zygmund.Specification.openRectangle R) g =
        Zygmund.Weighted.measureAverage volume R g := by
    unfold Zygmund.Specification.setAverage Zygmund.Weighted.measureAverage
    rw [Measure.restrict_congr_set (open_ae_rectangle R), measure_congr (open_ae_rectangle R)]
  unfold Zygmund.Specification.rectangularCharacteristic Zygmund.Weighted.rectangularCharacteristic
  apply iSup_congr
  intro R
  change (⨆ _ : R ∈ Zygmund.Specification.cubeRectangles d, _) =
    (⨆ _ : R ∈ Zygmund.Specification.cubeRectangles d, _)
  apply iSup_congr
  intro _
  rw [hav, hav]

end Zygmund.Proofs
