module

public import Zygmund.Proofs.IntegerPowers.ScaleCountsPower
import Zygmund.Proofs.IntegerPowers.FiniteBlockBounds

/-! # The count comparison of the separate integer-power proof -/

open scoped Classical

namespace Zygmund.Statements.IntegerPowers
open _root_.Zygmund.Specification
/-- The distinct-label count of the dyadic family has power `scalePower Γ`. -/
public theorem dyadicCount :
    ∀ {m : ℕ}, 0 < m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ Γ : Set (Fin m → ℤ), Γ.Nonempty → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (T : ℝ), 0 ≤ T →
      let N : ℝ := distinctCount (dyadicScaleRectangles D Γ) T
      c * (1 + T) ^ scalePower Γ ≤ N ∧ N ≤ C * (1 + T) ^ scalePower Γ :=
  dyadicCount_of_missingLabelBound missingLabelBound

end Zygmund.Statements.IntegerPowers
