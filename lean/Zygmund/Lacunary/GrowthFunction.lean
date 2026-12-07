module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Zygmund.Lacunary

/-- The endpoint growth on nonnegative real arguments. -/
@[expose] public noncomputable def iteratedLogGrowth (t : ℝ) : ℝ :=
  t * Real.log (Real.exp 1 + t) * Real.log (Real.log (Real.exp (Real.exp 1) + t))

end Zygmund.Lacunary
