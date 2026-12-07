module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Antichain

/-! # Counting label vectors by their coordinate sums -/

open scoped BigOperators

@[expose] public section

namespace Zygmund.IncomparableLabelVectors

variable {m T : ℕ}

/-- The largest size of a coordinatewise antichain contained in `V`. -/
noncomputable def width (V : Finset (Fin m → Fin (T + 1))) : ℕ := by
  classical
  exact (V.powerset.filter fun A : Finset (Fin m → Fin (T + 1)) =>
    IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1)))).sup Finset.card

/-- Distinct label vectors with the same coordinate sum are incomparable. -/
theorem isAntichain_coordinateSum_fiber (V : Finset (Fin m → Fin (T + 1))) (s : ℕ) :
    IsAntichain (· ≤ ·)
      (↑(V.filter fun v => ∑ i, (v i).val = s) : Set (Fin m → Fin (T + 1))) := by
  classical
  intro a ha b hb hne hab
  have hval (i : Fin m) : (a i).val ≤ (b i).val := hab i
  have hstrict : ∃ i : Fin m, (a i).val < (b i).val := by
    by_contra! h
    apply hne
    funext i
    exact Fin.ext (le_antisymm (hval i) (h i))
  obtain ⟨i, hi⟩ := hstrict
  have hsum : (∑ j, (a j).val) < ∑ j, (b j).val :=
    Finset.sum_lt_sum (fun j _ => hval j) ⟨i, Finset.mem_univ i, hi⟩
  change a ∈ V.filter _ at ha
  change b ∈ V.filter _ at hb
  rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2] at hsum
  exact (lt_irrefl s) hsum

theorem width_le_card (V : Finset (Fin m → Fin (T + 1))) : width V ≤ V.card := by
  classical
  unfold width
  apply Finset.sup_le
  intro A hA
  exact Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1)

/-- Grouping by coordinate sum gives at most `m * T + 1` antichains. -/
theorem card_le_mul_width (V : Finset (Fin m → Fin (T + 1))) :
    V.card ≤ (m * T + 1) * width V := by
  classical
  let coordinateSum (v : Fin m → Fin (T + 1)) : ℕ := ∑ i, (v i).val
  have hrange (v : Fin m → Fin (T + 1)) : coordinateSum v ∈ Finset.range (m * T + 1) := by
    have hsum : coordinateSum v ≤ ∑ _i : Fin m, T :=
      Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (v i).isLt
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using hsum))
  have hfiber (s : ℕ) : (V.filter fun v => coordinateSum v = s).card ≤ width V := by
    unfold width
    apply Finset.le_sup
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), isAntichain_coordinateSum_fiber V s⟩
  calc
    V.card ≤ width V * (Finset.range (m * T + 1)).card :=
      Finset.card_le_mul_card_image_of_maps_to (fun v _ => hrange v) _ (fun s _ => hfiber s)
    _ = (m * T + 1) * width V := by rw [Finset.card_range, Nat.mul_comm]

end Zygmund.IncomparableLabelVectors
