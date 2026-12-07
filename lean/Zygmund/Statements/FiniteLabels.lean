module

public import Zygmund.Statements.Counting

/-! # The finite count in the second proof of Rey’s conjecture and the associated estimates -/

open scoped Classical

@[expose] public section

namespace Zygmund.Statements
open _root_.Zygmund.Specification
/-- Subtracting the least coordinate sends a set with no strictly increasing
pair injectively to the boundary of the label box. The boundary has exactly
`(T + 1)^m - T^m` points. -/
def MinimumCoordinateLabelBound : Prop :=
  ∀ m T : ℕ, ∀ hm : 0 < m, ∀ V : Finset (Fin m → Fin (T + 1)),
    (∀ u ∈ V, ∀ v ∈ V, ¬ ∀ i, u i < v i) →
    let least := fun (u : Fin m → Fin (T + 1)) =>
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) u
    let w := fun (u : Fin m → Fin (T + 1)) (i : Fin m) =>
      (⟨(u i).val - (least u).val, lt_of_le_of_lt (Nat.sub_le _ _) (u i).isLt⟩ : Fin (T + 1))
    let boundary := Finset.univ.filter (fun u : Fin m → Fin (T + 1) => ∃ i, u i = 0)
    Set.InjOn w V ∧ (∀ u ∈ V, w u ∈ boundary) ∧ V.card ≤ boundary.card ∧
      boundary.card = (T + 1)^m - T^m

end Zygmund.Statements
