module

public import Zygmund.Endpoint.Specification.Statements
public import Zygmund.Weights.Specification.Statements

/-!
# Rectangular weight bounds in the endpoint and weighted statements

Both statements use Lebesgue averages over all products of axis-parallel cubes.
The endpoint formulation bounds each product of averages; the weighted formulation
bounds their supremum.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry

/-- The endpoint's rectangular `A_s` bound is exactly the bound on the weighted
rectangular characteristic, with the same cubes, density and constant. -/
theorem apBound_iff_characteristic {m : ℕ} {d : Fin m → ℕ} {s A : ℝ}
    {v : Point d → ℝ} :
    Specification.ApBound s A v ↔ Weighted.rectangularCharacteristic s v ≤ ENNReal.ofReal A := by
  constructor
  · intro h
    exact iSup₂_le fun R hR => h R hR
  · intro h R hR
    exact (le_iSup₂_of_le R hR le_rfl).trans h

end Zygmund.Endpoint
