module

public import Zygmund.DependentSides.SuccessiveMonotonicity.ChainStatements

/-!
# A common exclusion from successive monotone dependence

Proof of the common exclusion for successive monotone dependence, for tuples (`coupledGraph`) and for the
dyadic families `𝒟_Γ` (`coupledGraphGrid`). The statements and the indexing of the tuples
`(s₁, …, s_{k-1}, c₁, …, c_r, t)` are in `ChainStatements`: with `k = a + 1` and
`r = b + 1`, the list `(c₁, …, c_r, t)` occupies the places `Fin.natAdd a x`,
`x : Fin (b + 2)`, and the free sides `s_q` the first `a = k - 1` places.


* `le_of_le_of_chain`: for two tuples with `t ≤ t'`, the inequality `c_i ≤ c'_i` at one
  entry of the list propagates to every later entry. Interchanging the tuples gives the
  reverse implication.
* An ordered pair realizing `(+, …, +, -, +)` must have `t < t'` (the last two retained
  coordinates lie in the list, with signs `(-, +)`); at most two retained coordinates lie
  in the list (otherwise the signs `(+, -)` of the third and second to last contradict
  propagation); so the first `k - 1` retained coordinates are `s₁, …, s_{k-1}`, whence
  `c₁ ≤ c'₁` and, by propagation, `c_j ≤ c'_j` on the penultimate retained coordinate,
  against its sign `-`.
-/

namespace Zygmund.SuccessiveMonotonicity

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions

/-! ## Strictly increasing choices of coordinates -/

/-- A strictly increasing map `p : Fin n → Fin m` increases by at least `j - i` from `i`
to `j`: `p i + (j - i) ≤ p j` for `i ≤ j`. -/
public theorem val_add_sub_le_of_strictMono {n m : ℕ} {p : Fin n → Fin m} (hp : StrictMono p)
    {i j : Fin n} (hij : i ≤ j) : (p i : ℕ) + ((j : ℕ) - i) ≤ p j := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  rw [Fin.mk_le_mk] at hij
  revert hj
  induction j, hij using Nat.le_induction with
  | base => intro hj; simp
  | succ k hik ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 : p ⟨k, by omega⟩ < p ⟨k + 1, hj⟩ := hp (Fin.mk_lt_mk.2 (by omega))
    rw [Fin.lt_def] at h2
    simp only at h1 h2 ⊢
    omega

/-! ## Monotonicity of the chain maps -/

section Monotone

variable {a b : ℕ}

/-- If `φ(s, t)` is nondecreasing in each variable `s_q` separately, it is nondecreasing in
the vector `s`: changing one variable at a time, `s ≤ s'` gives `φ(s, t) ≤ φ(s', t)`. -/
public theorem le_of_separatelyMonotone {α : Type*} [Preorder α] {φ : (Fin a → α) → α → α}
    (hφ : ∀ (s : Fin a → α) (t : α) (q : Fin a) (x y : α), x ≤ y →
      φ (Function.update s q x) t ≤ φ (Function.update s q y) t)
    {s s' : Fin a → α} (hss : ∀ q, s q ≤ s' q) (t : α) : φ s t ≤ φ s' t := by
  classical
  -- `mix k` agrees with `s'` in the first `k` variables and with `s` in the others.
  let mix : ℕ → Fin a → α := fun k q => if (q : ℕ) < k then s' q else s q
  have key : ∀ k, φ s t ≤ φ (mix k) t := by
    intro k
    induction k with
    | zero =>
      have h0 : mix 0 = s := by
        funext q
        simp [mix]
      rw [h0]
    | succ k ih =>
      refine ih.trans ?_
      by_cases hk : k < a
      · have h1 : mix k = Function.update (mix k) ⟨k, hk⟩ (s ⟨k, hk⟩) := by
          funext q
          by_cases hq : q = ⟨k, hk⟩
          · subst hq
            simp [mix]
          · rw [Function.update_of_ne hq]
        have h2 : mix (k + 1) = Function.update (mix k) ⟨k, hk⟩ (s' ⟨k, hk⟩) := by
          funext q
          by_cases hq : q = ⟨k, hk⟩
          · subst hq
            simp [mix]
          · rw [Function.update_of_ne hq]
            have hqk : (q : ℕ) ≠ k := fun h => hq (Fin.ext h)
            simp only [mix]
            split_ifs <;> first | rfl | (exfalso; omega)
        calc φ (mix k) t = φ (Function.update (mix k) ⟨k, hk⟩ (s ⟨k, hk⟩)) t := by
              rw [← h1]
          _ ≤ φ (Function.update (mix k) ⟨k, hk⟩ (s' ⟨k, hk⟩)) t := hφ _ _ _ _ _ (hss _)
          _ = φ (mix (k + 1)) t := by rw [h2]
      · have h3 : mix (k + 1) = mix k := by
          funext q
          have hq := q.isLt
          simp only [mix]
          split_ifs <;> first | rfl | (exfalso; omega)
        rw [h3]
  have ha : mix a = s' := by
    funext q
    simp [mix, q.isLt]
  simpa [ha] using key a

/-- **Propagation along the chain** (proof of the common exclusion for successive monotone dependence, first display). Let
`u = (s, c₁, …, c_r, t)` and `v = (s', c'₁, …, c'_r, t')` lie in `Γ`, with `t ≤ t'`. If
`c_i ≤ c'_i` at the entry `x` of the list `(c₁, …, c_r, t)`, then `c_j ≤ c'_j` at every
later entry `y`: one step is `c_{i+1} = χ(c_i, t) ≤ χ(c'_i, t) ≤ χ(c'_i, t') = c'_{i+1}`,
and at `y = t` the conclusion is the hypothesis `t ≤ t'`. -/
public theorem le_of_le_of_chain_list {α : Type*} [LinearOrder α] {φ : (Fin a → α) → α → α}
    {χ : Fin b → α → α → α} {Γ : Set (Fin (a + (b + 2)) → α)}
    (hmono : SeparatelyMonotoneChainMaps φ χ) (hΓ : IsSuccessiveChain φ χ Γ)
    {u v : Fin (a + (b + 2)) → α} (hu : u ∈ Γ) (hv : v ∈ Γ)
    (ht : u chainLast ≤ v chainLast) {x y : Fin (b + 2)} (hxy : x ≤ y)
    (hx : u (Fin.natAdd a x) ≤ v (Fin.natAdd a x)) :
    u (Fin.natAdd a y) ≤ v (Fin.natAdd a y) := by
  obtain ⟨y, hy⟩ := y
  rw [Fin.le_def] at hxy
  simp only at hxy
  revert hy
  induction y, hxy using Nat.le_induction with
  | base => intro hy; simpa using hx
  | succ n hxn ih =>
    intro hy
    have ih' := ih (by omega)
    by_cases hn : n < b
    · -- the entry `c_{n+2} = χ_{n+1}(c_{n+1}, t)` of the list
      have e1 : (Fin.natAdd a ⟨n + 1, hy⟩ : Fin (a + (b + 2))) =
          chainDep (⟨n, hn⟩ : Fin b).succ := by
        ext
        simp [chainDep]
      have e0 : (Fin.natAdd a ⟨n, by omega⟩ : Fin (a + (b + 2))) =
          chainDep (⟨n, hn⟩ : Fin b).castSucc := by
        ext
        simp [chainDep]
      rw [e0] at ih'
      rw [e1, ((hΓ u hu).2 ⟨n, hn⟩), ((hΓ v hv).2 ⟨n, hn⟩)]
      calc χ ⟨n, hn⟩ (u (chainDep (⟨n, hn⟩ : Fin b).castSucc)) (u chainLast)
          ≤ χ ⟨n, hn⟩ (v (chainDep (⟨n, hn⟩ : Fin b).castSucc)) (u chainLast) :=
            hmono.2.2.1 _ _ ih'
        _ ≤ χ ⟨n, hn⟩ (v (chainDep (⟨n, hn⟩ : Fin b).castSucc)) (v chainLast) :=
            hmono.2.2.2 _ _ ht
    · -- the last entry `t` of the list
      have e : (Fin.natAdd a ⟨n + 1, hy⟩ : Fin (a + (b + 2))) = chainLast := by
        ext
        simp [chainLast]
        omega
      rw [e]
      exact ht

/-- Propagation along the chain, stated for places of the tuple: if `t ≤ t'`, then
`u z ≤ v z` at a place `z` of the list `(c₁, …, c_r, t)` (that is, `a ≤ z`) gives
`u w ≤ v w` at every later place `w`. -/
public theorem le_of_le_of_chain {α : Type*} [LinearOrder α] {φ : (Fin a → α) → α → α}
    {χ : Fin b → α → α → α} {Γ : Set (Fin (a + (b + 2)) → α)}
    (hmono : SeparatelyMonotoneChainMaps φ χ) (hΓ : IsSuccessiveChain φ χ Γ)
    {u v : Fin (a + (b + 2)) → α} (hu : u ∈ Γ) (hv : v ∈ Γ)
    (ht : u chainLast ≤ v chainLast) {z w : Fin (a + (b + 2))} (haz : a ≤ (z : ℕ))
    (hzw : z ≤ w) (hz : u z ≤ v z) : u w ≤ v w := by
  have hzw' : (z : ℕ) ≤ w := hzw
  have hzlt := z.isLt
  have hwlt := w.isLt
  have ez : (Fin.natAdd a ⟨(z : ℕ) - a, by omega⟩ : Fin (a + (b + 2))) = z := by
    ext
    simp
    omega
  have ew : (Fin.natAdd a ⟨(w : ℕ) - a, by omega⟩ : Fin (a + (b + 2))) = w := by
    ext
    simp
    omega
  rw [← ez] at hz
  rw [← ew]
  exact le_of_le_of_chain_list hmono hΓ hu hv ht (Fin.mk_le_mk.2 (by omega)) hz

end Monotone

/-! ## The common exclusion for successive monotone dependence -/

/-- **A common exclusion from successive monotone dependence** (the common exclusion for successive monotone dependence), for
tuples: whichever `k + 1` coordinates are retained, `Γ` excludes `(+, …, +, -, +)` on
them. -/
public theorem coupledGraph : CoupledGraphStatement := by
  intro a b ha α _ φ χ Γ hmono hΓ p hp
  rintro ⟨u, hu, v, hv, hpos, hneg⟩
  -- The signs of the ordered pair `(u, v)` on the retained coordinates.
  have hplus : ∀ q : Fin (a + 2), q ≠ chainMinusPlace a → u (p q) < v (p q) := fun q hq =>
    hpos _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hq, Finset.mem_univ _⟩))
  have hminus : v (p (chainMinusPlace a)) < u (p (chainMinusPlace a)) :=
    hneg _ (Finset.mem_singleton_self _)
  have hmval : ((chainMinusPlace a : Fin (a + 2)) : ℕ) = a := by simp [chainMinusPlace]
  -- Only `k - 1 = a` places precede the list, so the penultimate retained coordinate
  -- `p (chainMinusPlace a)` lies in the list `(c₁, …, c_r, t)`.
  have hQa : a ≤ (p (chainMinusPlace a) : ℕ) := by
    have := val_add_sub_le_of_strictMono hp (Fin.zero_le (chainMinusPlace a))
    simp only [hmval, Fin.val_zero] at this
    omega
  have hQP : p (chainMinusPlace a) < p (Fin.last (a + 1)) :=
    hp (Fin.lt_def.2 (by simp [hmval]))
  have hlast : Fin.last (a + 1) ≠ chainMinusPlace a := by
    intro h
    have := congrArg Fin.val h
    simp [hmval] at this
  -- The last two retained coordinates have signs `(-, +)`, so `t < t'`.
  have ht : u chainLast < v chainLast := by
    by_contra h
    have hle := le_of_le_of_chain hmono hΓ hv hu (not_lt.1 h) hQa hQP.le hminus.le
    exact absurd (hplus _ hlast) (not_lt.2 hle)
  -- The third retained coordinate from the end, with sign `+`, precedes the list:
  -- otherwise the signs `(+, -)` contradict propagation.
  obtain ⟨R, hRval⟩ : ∃ R : Fin (a + 2), (R : ℕ) = a - 1 := ⟨⟨a - 1, by omega⟩, rfl⟩
  have hRne : R ≠ chainMinusPlace a := by
    intro h
    have := congrArg Fin.val h
    rw [hmval] at this
    omega
  have hRQ : p R < p (chainMinusPlace a) := hp (Fin.lt_def.2 (by rw [hmval]; omega))
  have hRa : (p R : ℕ) < a := by
    by_contra h
    have hle := le_of_le_of_chain hmono hΓ hu hv ht.le (not_lt.1 h) hRQ.le (hplus R hRne).le
    exact absurd hminus (not_lt.2 hle)
  -- Hence exactly two retained coordinates lie in the list, and the first `k - 1` retained
  -- coordinates are the free sides `s₁, …, s_{k-1}`, all with sign `+`.
  have hfree : ∀ q : Fin a, p ⟨q, by omega⟩ = chainFree q := by
    intro q
    have hq := q.isLt
    have h1 := val_add_sub_le_of_strictMono hp (Fin.zero_le (⟨q, by omega⟩ : Fin (a + 2)))
    have h2 := val_add_sub_le_of_strictMono hp
      (show (⟨q, by omega⟩ : Fin (a + 2)) ≤ R from
        Fin.le_def.2 (show (q : ℕ) ≤ (R : ℕ) by omega))
    simp only [Fin.val_zero] at h1 h2
    ext
    simp only [chainFree, Fin.val_castAdd]
    omega
  have hs : ∀ q : Fin a, u (chainFree q) ≤ v (chainFree q) := by
    intro q
    rw [← hfree q]
    refine (hplus _ ?_).le
    intro h
    have := congrArg Fin.val h
    simp only [hmval] at this
    omega
  -- `s < s'` and `t ≤ t'` give `c₁ = φ(s, t) ≤ φ(s', t') = c'₁`.
  have hc₁ : u (chainDep 0) ≤ v (chainDep 0) := by
    rw [(hΓ u hu).1, (hΓ v hv).1]
    calc φ (fun q => u (chainFree q)) (u chainLast)
        ≤ φ (fun q => v (chainFree q)) (u chainLast) :=
          le_of_separatelyMonotone hmono.1 hs _
      _ ≤ φ (fun q => v (chainFree q)) (v chainLast) := hmono.2.1 _ ht.le
  -- Propagation from `c₁` gives `c_j ≤ c'_j` on the penultimate retained coordinate,
  -- contradicting its sign `-`.
  have hdep0 : ((chainDep 0 : Fin (a + (b + 2))) : ℕ) = a := by simp [chainDep]
  have hle := le_of_le_of_chain hmono hΓ hu hv ht.le (z := chainDep 0)
    (w := p (chainMinusPlace a)) hdep0.ge (Fin.le_def.2 (by omega)) hc₁
  exact absurd hminus (not_lt.2 hle)

/-- **The common exclusion for successive monotone dependence for dyadic families**: for integer `Γ` whose real image has
successive monotone dependence, `𝒟_Γ = scaleRectangles D Γ` excludes `(+, …, +, -, +)` on
every set of `k + 1` retained coordinates. Intersecting dyadic cubes are nested, so the
pair of rectangles and the pair of scale tuples have the same signs. -/
public theorem coupledGraphGrid : CoupledGraphGridStatement := by
  intro a b ha φ χ Γ hmono hΓ d hd D p hp
  exact scaleRectangles_excludes_of_strictMono (f := fun _ => (Int.cast : ℤ → ℝ))
    (U := (fun γ i => (γ i : ℝ)) '' Γ) hd (fun _ => Int.cast_strictMono)
    (fun γ hγ => ⟨γ, hγ, rfl⟩) (coupledGraph a b ha ℝ φ χ _ hmono hΓ p hp) _ subset_rfl

end Zygmund.SuccessiveMonotonicity
