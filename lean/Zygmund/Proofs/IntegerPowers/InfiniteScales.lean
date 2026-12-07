module

public import Zygmund.Statements.IntegerPowers
import Zygmund.Proofs.IntegerPowers.FiniteBlocksIntervals
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic

/-! # An infinite scale family realizes arbitrarily many labels on one axis -/

open scoped Classical

namespace Zygmund.Statements.IntegerPowers
open _root_.Zygmund.Specification
/-- A finite union of finite coordinate ranges cannot give infinitely many
tuples. On an infinite range, any prescribed number of chosen values can
be put in increasing order and given distinct labels. -/
public theorem scalePower_pos_of_infinite {m : ℕ} {Γ : Set (Fin m → ℤ)} (hΓ : Γ.Infinite) :
    0 < scalePower Γ := by
  classical
  let ranges (i : Fin m) := (fun g : Fin m → ℤ => g i) '' Γ
  have haxis : ∃ i, (ranges i).Infinite := by
    by_contra! h
    apply hΓ
    exact (Set.Finite.pi h).subset
      (fun g hg i _ => ⟨g, hg, rfl⟩)
  obtain ⟨i, hi⟩ := haxis
  let A : Finset (Fin m) := {i}
  let a : A := ⟨i, by simp [A]⟩
  have hreal (q : ℕ) (hq : 2 ≤ q) : RealizesLabels Γ A q := by
    obtain ⟨P, hP, hcard⟩ := hi.exists_subset_card_eq q
    let e := P.orderEmbOfFin hcard
    obtain ⟨l, hl⟩ := orderedIntervalLabels (show 0 < q by omega) e e
      (fun _ _ h => e.strictMono h)
    refine ⟨fun _ => l, fun w => ?_⟩
    have hx := hP (P.orderEmbOfFin_mem hcard (w a))
    obtain ⟨g, hg, he⟩ := hx
    refine ⟨g, hg, fun b => ?_⟩
    have hb : b = a := Subtype.ext (Finset.mem_singleton.mp b.2)
    subst b
    change l (g i) = w a
    change g i = e (w a) at he
    rw [he]
    exact hl _ _ le_rfl le_rfl
  have mem : A ∈ Finset.univ.filter (fun A : Finset (Fin m) =>
      A.Nonempty ∧ ∀ q : ℕ, 2 ≤ q → RealizesLabels Γ A q) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_nonempty _, hreal⟩
  rw [scalePower, ite_eq_right hΓ]
  exact lt_of_lt_of_le (show 0 < A.card by simp [A]) (Finset.le_sup (f := Finset.card) mem)

end Zygmund.Statements.IntegerPowers
