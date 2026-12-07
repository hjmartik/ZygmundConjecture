module

public import Zygmund.Continuous.FamilyDoubling.TransferStatements
public import Zygmund.Lacunary.GrowthFunction

/-!
# Dilation of the log-power and iterated-log growth functions

The log-power case supplies the endpoint comparison in the transfer to continuous families.
The iterated-log case supplies the upper bound in the lacunary volume-one estimate and uses
the same growth function as its dyadic and sharpness results.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.FamilyDoubling

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
  Zygmund.DyadicFamilies.Continuous

noncomputable section

/-! ## The growth functions -/

/-- The dilation constant `K (1 + log K)(1 + log(1 + log K / e))` for `Ψ`. -/
def iteratedLogDilationConstant (K : ℝ) : ℝ :=
  K * (1 + Real.log K) * (1 + Real.log (1 + Real.log K / Real.exp 1))

/-- The log-power growth function `t [log(e + t)]^α`, `α ≥ 0`: nonnegative, nondecreasing
on `[0, ∞)` and measurable, with `Θ(Kt) ≤ K (1 + log K)^α Θ(t)` for every `K ≥ 1` and
`t ≥ 0`. -/
def LogPowerGrowth : Prop :=
  ∀ α : ℝ, 0 ≤ α →
    (∀ t : ℝ, 0 ≤ t → 0 ≤ logOrliczReal α t) ∧
    MonotoneOn (logOrliczReal α) (Set.Ici 0) ∧
    Measurable (logOrliczReal α) ∧
    ∀ K : ℝ, 1 ≤ K → DilationBound (logOrliczReal α) K (K * (1 + Real.log K) ^ α)

/-- The growth function `Ψ`: nonnegative, nondecreasing on `[0, ∞)` and measurable, with
`Ψ(0) = 0`; for every `K ≥ 1` the constant `C_Ψ(K)` is at least `1`, equals `1` at
`K = 1`, and `Ψ(Kt) ≤ C_Ψ(K) Ψ(t)` for all `t ≥ 0`. -/
def IteratedLogGrowth : Prop :=
  (∀ t : ℝ, 0 ≤ t → 0 ≤ _root_.Zygmund.Lacunary.iteratedLogGrowth t) ∧
  MonotoneOn _root_.Zygmund.Lacunary.iteratedLogGrowth (Set.Ici 0) ∧
  Measurable _root_.Zygmund.Lacunary.iteratedLogGrowth ∧
  _root_.Zygmund.Lacunary.iteratedLogGrowth 0 = 0 ∧
  iteratedLogDilationConstant 1 = 1 ∧
  ∀ K : ℝ, 1 ≤ K →
    1 ≤ iteratedLogDilationConstant K ∧
    DilationBound _root_.Zygmund.Lacunary.iteratedLogGrowth K (iteratedLogDilationConstant K)

end

end Zygmund.FamilyDoubling
