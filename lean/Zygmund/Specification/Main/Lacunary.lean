module

public import Zygmund.Definitions.Maximal
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.VecNotation

/-! # The lacunary volume-one family and its endpoint growth -/

open Filter MeasureTheory
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- The side lengths at scale `s` and ratio `2^(2^j)`. -/
def lacunarySideLengths (s : ℝ) (j : ℕ) : Fin 3 → ℝ :=
  let r : ℝ := 2 ^ ((2 : ℕ) ^ j)
  ![r * s, s / r, (s ^ 2)⁻¹]

/-- The allowed tuples of side lengths. -/
def lacunarySides : Set (Fin 3 → ℝ) :=
  {l | ∃ s > (0 : ℝ), ∃ j : ℕ, 1 ≤ j ∧ l = lacunarySideLengths s j}

/-- The family containing every translate of each rectangle of the specified size. -/
def lacunaryFamily : Set (Rectangle (fun _ : Fin 3 => 1)) :=
  scaleRectangles lacunarySides

/-- The growth `t log(e + t) log(log(e^e + t))` on the nonnegative real axis. -/
def iteratedLogGrowth (t : ℝ) : ℝ :=
  t * Real.log (Real.exp 1 + t) * Real.log (Real.log (Real.exp (Real.exp 1) + t))

/-- A finite Young function on the nonnegative axis. -/
def YoungFunction (Θ : ℝ → ℝ) : Prop :=
  Θ 0 = 0 ∧ MonotoneOn Θ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) Θ ∧
    Tendsto Θ atTop atTop

/-- Young-function necessity when infinite values are allowed. The
normalization and monotonicity suffice for the necessity assertion. -/
def LacunarySharpnessExtended : Prop :=
  ∀ Θ : ℝ → ℝ≥0∞, Θ 0 = 0 → MonotoneOn Θ (Set.Ici 0) →
    (∃ B > (0 : ℝ), WeakEndpointENNReal volume openRectangle lacunaryFamily Θ B) →
    ∃ c > (0 : ℝ), ∃ t₀ ≥ (0 : ℝ), ∀ t : ℝ, t₀ ≤ t →
      ENNReal.ofReal (c * iteratedLogGrowth t) ≤ Θ t

end

end Zygmund.Specification
