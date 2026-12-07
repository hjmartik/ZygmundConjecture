module

public import Zygmund.DependentSides.MonotoneChains.Definitions

/-! The position of each dependent side and the pairs at which its scale relation is used. -/

namespace Zygmund.DyadicFamilies.HalfOpen.Chains.Coupled

open Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions

@[expose] public section

/-- Position of `c_j` (`0 ≤ j ≤ r`, with `c₀ = a`) inside a tuple `(a, b, c₁, …, cᵣ)`
indexed by `Fin (r + 2)`: `c₀` sits at index `0`, and `c_{k+1}` (`k : Fin r`) sits at
index `k + 2`. -/
def chainCoord (r : ℕ) (j : Fin (r + 1)) : Fin (r + 2) :=
  Fin.cases (0 : Fin (r + 2)) (fun k : Fin r => ⟨k.1 + 2, by omega⟩) j

/-- The coordinate order `(a, c₁, …, cᵣ, b)` for successive dependence, on `Fin (r + 2)`:
`[0, 2, …, r + 1, 1]`. For `r = 1` this is `threeCoordOrder = [0, 2, 1]`; for `r = 2`
it is `coupledOrder = [0, 2, 3, 1]`. -/
def chainOrder (r : ℕ) : List (Fin (r + 2)) :=
  List.ofFn (chainCoord r) ++ [(1 : Fin (r + 2))]

/-- The set of input pairs `(c_k, b)` actually attained at link `k : Fin r` by tuples
in `U`. -/
def attainedInputs {r : ℕ} {α : Type*} (U : Set (Fin (r + 2) → α)) (k : Fin r) :
    Set (α × α) :=
  {p | ∃ u ∈ U, p = (u (chainCoord r k.castSucc), u 1)}

/-- A set `U` of tuples `(a, b, c₁, …, cᵣ)` satisfies the coupled chain relations for `χ`
with monotonicity required only on the attained input pairs `attainedInputs U k` at each
link `k : Fin r`. -/
def IsCoupledChainOn {r : ℕ} {α : Type*} [Preorder α]
    (U : Set (Fin (r + 2) → α)) (χ : Fin r → α × α → α) : Prop :=
  (∀ u ∈ U, ∀ k : Fin r,
    u (chainCoord r k.succ) = χ k (u (chainCoord r k.castSucc), u 1)) ∧
  (∀ k : Fin r, MonotoneOn (χ k) (attainedInputs U k))

end

/-- **The common exclusion for successive monotone dependence, tuple form**: for every `r` (in particular every
integer `r ≥ 1`), an attained coupled chain `U` has at most one sign change in the order
`(a, c₁, …, cᵣ, b)`. -/
public theorem coupledChain_tuplesAtMostSignChanges {r : ℕ} {α : Type*} [LinearOrder α]
    {U : Set (Fin (r + 2) → α)} {χ : Fin r → α × α → α}
    (hU : IsCoupledChainOn U χ) :
    TuplesAtMostSignChanges U (chainOrder r) 1 := by
  rw [tuplesAtMostSignChanges_one_iff_excludesAlternatingTriples]
  have hlen : (chainOrder r).length = r + 2 := by
    simp [chainOrder]
  have hget_lt : ∀ (i : ℕ) (hi : i < r + 1),
      (chainOrder r)[i]'(by omega) = chainCoord r ⟨i, hi⟩ := by
    intro i hi
    unfold chainOrder
    rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
  have hget_last : (chainOrder r)[r + 1]'(by omega) = (1 : Fin (r + 2)) := by
    unfold chainOrder
    rw [List.getElem_append]
    simp
  -- Single-link monotonicity: when `b ≤ b'`, `c_k ≤ c'_k` implies `c_{k+1} ≤ c'_{k+1}`.
  have hstep : ∀ {x y : Fin (r + 2) → α}, x ∈ U → y ∈ U → x 1 ≤ y 1 →
      ∀ k : Fin r, x (chainCoord r k.castSucc) ≤ y (chainCoord r k.castSucc) →
        x (chainCoord r k.succ) ≤ y (chainCoord r k.succ) := by
    intro x y hx hy hb k hck
    rw [hU.1 x hx k, hU.1 y hy k]
    exact hU.2 k ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (Prod.mk_le_mk.2 ⟨hck, hb⟩)
  -- Forward propagation along `(c₀, c₁, …, cᵣ)`.
  have hprop_chain : ∀ {x y : Fin (r + 2) → α}, x ∈ U → y ∈ U → x 1 ≤ y 1 →
      ∀ {p q : ℕ} (hpq : p ≤ q) (hp_lt : p < r + 1) (hq : q < r + 1),
        x (chainCoord r ⟨p, hp_lt⟩) ≤ y (chainCoord r ⟨p, hp_lt⟩) →
        x (chainCoord r ⟨q, hq⟩) ≤ y (chainCoord r ⟨q, hq⟩) := by
    intro x y hx hy hb p q hpq hp_lt hq hp
    induction q with
    | zero =>
      have hp0 : p = 0 := by omega
      subst hp0
      exact hp
    | succ q ih =>
      rcases eq_or_lt_of_le hpq with rfl | hlt
      · exact hp
      · exact hstep hx hy hb ⟨q, by omega⟩ (ih (by omega) (by omega))
  -- Forward propagation along the full order `(a, c₁, …, cᵣ, b)`.
  have hprop : ∀ {x y : Fin (r + 2) → α}, x ∈ U → y ∈ U → x 1 ≤ y 1 →
      ∀ {p q : ℕ} (hpq : p ≤ q) (hq : q < (chainOrder r).length),
        x ((chainOrder r)[p]'(by omega)) ≤ y ((chainOrder r)[p]'(by omega)) →
        x ((chainOrder r)[q]'hq) ≤ y ((chainOrder r)[q]'hq) := by
    intro x y hx hy hb p q hpq hq hp
    by_cases hqr : q < r + 1
    · rw [hget_lt q hqr]
      rw [hget_lt p (by omega)] at hp
      exact hprop_chain hx hy hb hpq (by omega) hqr hp
    · have hqeq : q = r + 1 := by omega
      subst hqeq
      rw [hget_last]
      exact hb
  -- Rule out any `(+, -, +)` triple by ordering `u` and `v` in the shared coordinate `b`.
  intro u hu v hv a b c hab hbc hc ⟨ha, hb, hc'⟩
  rcases le_total (u 1) (v 1) with huv | hvu
  · exact not_lt_of_ge (hprop hu hv huv hab.le (hbc.trans hc) ha.le) hb
  · exact not_lt_of_ge (hprop hv hu hvu hbc.le hc hb.le) hc'

end Zygmund.DyadicFamilies.HalfOpen.Chains.Coupled
