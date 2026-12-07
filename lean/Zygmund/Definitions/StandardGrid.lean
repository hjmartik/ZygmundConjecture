module

public import Zygmund.Definitions.Dyadic

/-! # Standard dyadic cubes and rectangles -/

open BoxIntegral
open scoped Classical

@[expose] public section

namespace Zygmund.Specification

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- A distinct standard dyadic cube at each translation and side-length exponent. -/
def standardDyadicCubes (n : ℕ) (k : ℤ) : Set (Box (Fin n)) :=
  shiftedCubes (fun _ => (0 : Fin 3)) k

/-- Products of standard dyadic cubes. -/
def standardDyadicRectangles (d : Fin m → ℕ) : Set (Rectangle d) :=
  {R | ∀ i, ∃ k : ℤ, R i ∈ standardDyadicCubes (d i) k}

end

end Zygmund.Specification
