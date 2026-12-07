module

public import Zygmund.DyadicGeometry.GlobalDifferences

/-! The finite supremum of absolute values of signed rectangle averages. The empty
family has value zero; the absolute value is outside each integral.
-/

open BoxIntegral MeasureTheory
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.Dyadic

open Geometry

/-- `sup_{Q ∈ H} 1_Q(x) |⟨f⟩_Q|` for a finite family `H`, with values in `[0, ∞]`. -/
noncomputable def finiteSignedGridMaximal {m : ℕ} {d : Fin m → ℕ}
    (H : Finset (∀ i, Box (Fin (d i)))) (f : ProductPoint d → ℝ)
    (x : ProductPoint d) : ℝ≥0∞ :=
  H.sup (fun Q => ENNReal.ofReal ((productRectangle Q).indicator
    (fun _ => |(∫ y in productRectangle Q, f y) / volume.real (productRectangle Q)|) x))

end Zygmund.Dyadic
