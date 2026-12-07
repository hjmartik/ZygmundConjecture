module

public import Zygmund.Definitions.StandardGrid
public import Zygmund.Definitions.Maximal

/-! # The volume-one dyadic family -/

open MeasureTheory
open scoped BigOperators Classical ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- The dyadic volume-one family in the standard grid. -/
def volumeOneDyadicRectangles {m : ℕ} (d : Fin m → ℕ) : Set (Rectangle d) :=
  {R ∈ standardDyadicRectangles d | volume (rectangleIco R) = 1}

end

end Zygmund.Specification
