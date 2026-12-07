module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Logic.Function.DependsOn
public import Zygmund.Counting.Exclusions.Patterns

/-!
# Functions of few coordinates on the label grid

Label vectors are maps `u : Fin m → Fin (T + 1)`, that is, vectors with entries
in `{0, …, T}`. This file contains the linear algebra behind the polynomial
method for incomparable label vectors: a set `A` of label vectors on which every
point indicator `u ↦ 1_{u = v}` agrees with a combination of functions of at
most `r` coordinates has at most `∑_{j=0}^{r} C(m, j) T^j` elements.

* `fewCoordinates m T r` is the space `W r` of `ℚ`-valued functions of a label
  vector spanned by the functions depending on at most `r` coordinates
  (`Function.DependsOn`). It contains the constants and the functions of one
  coordinate, increases with `r`, and `W r * W s ⊆ W (r + s)`.
* A function of the coordinates in `S` is a combination of the products
  `∏_{i ∈ S'} 1_{u_i = t_i}` with `S' ⊆ S` and `t_i ∈ {1, …, T}`, because the
  constant and the indicators of `1, …, T` span the functions of one coordinate
  on `{0, …, T}`. A pair `(S', (t_i)_{i ∈ S'})` is recorded as the label vector
  equal to `t_i` on `S'` and to `0` elsewhere; its support is `S'`.
* There are `∑_{j=0}^{r} C(m, j) T^j` label vectors with at most `r` nonzero
  entries. Linear independence of the point indicators on `A` then gives the
  rank bound `card_le_of_delta_mem_fewCoordinates`.
* For natural `x ≤ n`, `∏_{i=1}^{n} (1 - x / i)` is `1` when `x = 0` and `0`
  otherwise. Applied to the numbers of coordinates with `u_i < v_i` and with
  `v_i < u_i`, which are functions in `W 1`, this produces the point indicators
  required above (`card_le_of_strictCount_pattern`).
* The endpoint step of the proof of the uniform label bounds under coordinate exclusions
  (`antichainProjectionCount`): an antichain of label vectors all of whose
  distinct pairs `(a(u, v), a(v, u))` lie in `Λ` has at most
  `∑_{j=0}^{k_*-1} C(m, j) T^j` elements. If `k_* = m`, two of its vectors
  agreeing in the first `m - 1` coordinates coincide; otherwise some
  `(a₀, b₀) ∉ Λ` with `a₀, b₀ ≥ 1` and `a₀ + b₀ = k_* + 1` forces
  `a(u, v) < a₀` or `a(v, u) < b₀`, and the polynomial bound applies.

Scalars are rational numbers.
-/

open scoped BigOperators Pointwise

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Classification

open Finset Function

variable {m T : ℕ}

/-! ### The space of functions of few coordinates -/

/-- The space `W r` spanned by the `ℚ`-valued functions of a label vector
`u : Fin m → Fin (T + 1)` which depend only on the coordinates in some set of at
most `r` coordinates. -/
def fewCoordinates (m T r : ℕ) : Submodule ℚ ((Fin m → Fin (T + 1)) → ℚ) :=
  Submodule.span ℚ
    {f | ∃ S : Finset (Fin m), S.card ≤ r ∧ DependsOn f (S : Set (Fin m))}

/-- A function depending only on the coordinates in `S` lies in `W |S|`. -/
theorem mem_fewCoordinates_of_dependsOn {r : ℕ} {f : (Fin m → Fin (T + 1)) → ℚ}
    {S : Finset (Fin m)} (hS : S.card ≤ r) (hf : DependsOn f (S : Set (Fin m))) :
    f ∈ fewCoordinates m T r :=
  Submodule.subset_span ⟨S, hS, hf⟩

/-- Constant functions lie in `W 0`. -/
theorem const_mem_fewCoordinates (c : ℚ) :
    (fun _ : Fin m → Fin (T + 1) => c) ∈ fewCoordinates m T 0 :=
  mem_fewCoordinates_of_dependsOn (S := ∅) (by simp) (fun _ _ _ => rfl)

/-- A function of the single coordinate `u i` lies in `W 1`. -/
theorem comp_eval_mem_fewCoordinates (i : Fin m) (g : Fin (T + 1) → ℚ) :
    (fun u : Fin m → Fin (T + 1) => g (u i)) ∈ fewCoordinates m T 1 :=
  mem_fewCoordinates_of_dependsOn (S := {i}) (by simp)
    (fun _ _ h => congrArg g (h i (by simp)))

/-- `W r` increases with `r`. -/
theorem fewCoordinates_mono {r s : ℕ} (h : r ≤ s) :
    fewCoordinates m T r ≤ fewCoordinates m T s :=
  Submodule.span_mono fun _ ⟨S, hS, hf⟩ => ⟨S, hS.trans h, hf⟩

/-- A product of functions depending on `S` and on `S'` depends on `S ∪ S'`. -/
theorem dependsOn_mul_union {f g : (Fin m → Fin (T + 1)) → ℚ} {S S' : Finset (Fin m)}
    (hf : DependsOn f (S : Set (Fin m))) (hg : DependsOn g (S' : Set (Fin m))) :
    DependsOn (f * g) ((S ∪ S' : Finset (Fin m)) : Set (Fin m)) := by
  intro x y hxy
  simp only [Pi.mul_apply]
  rw [hf fun i hi => hxy i (by simp [Finset.mem_coe.mp hi]),
    hg fun i hi => hxy i (by simp [Finset.mem_coe.mp hi])]

/-- Multiplication of functions: `W r * W s ⊆ W (r + s)`. -/
theorem mul_mem_fewCoordinates {r s : ℕ} {f g : (Fin m → Fin (T + 1)) → ℚ}
    (hf : f ∈ fewCoordinates m T r) (hg : g ∈ fewCoordinates m T s) :
    f * g ∈ fewCoordinates m T (r + s) := by
  have hle : fewCoordinates m T r * fewCoordinates m T s ≤ fewCoordinates m T (r + s) := by
    rw [fewCoordinates, fewCoordinates, Submodule.span_mul_span, fewCoordinates,
      Submodule.span_le]
    rintro _ ⟨f, ⟨S, hS, hf⟩, g, ⟨S', hS', hg⟩, rfl⟩
    exact Submodule.subset_span
      ⟨S ∪ S', (card_union_le S S').trans (Nat.add_le_add hS hS'), dependsOn_mul_union hf hg⟩
  exact hle (Submodule.mul_mem_mul hf hg)

/-- A finite product of functions in `W r` lies in `W (n r)`, where `n` is the
number of factors. -/
theorem prod_mem_fewCoordinates {ι : Type*} (s : Finset ι)
    (f : ι → (Fin m → Fin (T + 1)) → ℚ) {r : ℕ} (h : ∀ i ∈ s, f i ∈ fewCoordinates m T r) :
    (∏ i ∈ s, f i) ∈ fewCoordinates m T (s.card * r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, card_empty, Nat.zero_mul]
    exact const_mem_fewCoordinates 1
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    exact fewCoordinates_mono (Nat.le_of_eq (by ring))
      (mul_mem_fewCoordinates (h a (mem_insert_self a s))
        (ih fun i hi => h i (mem_insert_of_mem hi)))

/-! ### Spanning by products of coordinate indicators -/

/-- The support `{i : t i ≠ 0}` of a label vector. -/
def coordSupport (t : Fin m → Fin (T + 1)) : Finset (Fin m) :=
  univ.filter fun i => t i ≠ 0

/-- The product of coordinate indicators `∏_{i ∈ S'} 1_{u_i = t_i}`, where `S'`
is the support of `t`, so that every `t_i` with `i ∈ S'` lies in `{1, …, T}`. -/
def coordIndicator (t : Fin m → Fin (T + 1)) : (Fin m → Fin (T + 1)) → ℚ :=
  fun u => ∏ i ∈ coordSupport t, if u i = t i then 1 else 0

/-- The span of the products of coordinate indicators supported in `S`. -/
def coordIndicatorSpan (S : Finset (Fin m)) : Submodule ℚ ((Fin m → Fin (T + 1)) → ℚ) :=
  Submodule.span ℚ (coordIndicator '' {t | coordSupport t ⊆ S})

theorem coordIndicatorSpan_mono {S S' : Finset (Fin m)} (h : S ⊆ S') :
    coordIndicatorSpan (T := T) S ≤ coordIndicatorSpan S' :=
  Submodule.span_mono (Set.image_mono fun _ (ht : coordSupport _ ⊆ S) => ht.trans h)

/-- Multiplying by the indicator of `u_a = c` with `c ≠ 0` maps products supported
in `S ∌ a` to products supported in `insert a S`. -/
theorem indicator_mul_mem_coordIndicatorSpan {S : Finset (Fin m)} {a : Fin m}
    (ha : a ∉ S) {c : Fin (T + 1)} (hc : c ≠ 0) {h : (Fin m → Fin (T + 1)) → ℚ}
    (hh : h ∈ coordIndicatorSpan S) :
    (fun u : Fin m → Fin (T + 1) => if u a = c then (1 : ℚ) else 0) * h ∈
      coordIndicatorSpan (insert a S) := by
  classical
  set e : (Fin m → Fin (T + 1)) → ℚ := fun u => if u a = c then (1 : ℚ) else 0
  have key : coordIndicatorSpan (T := T) S ≤
      (coordIndicatorSpan (insert a S)).comap (LinearMap.mulLeft ℚ e) := by
    rw [coordIndicatorSpan, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    have ht' : coordSupport t ⊆ S := ht
    have hat : a ∉ coordSupport t := fun h => ha (ht' h)
    have hsupp : coordSupport (update t a c) = insert a (coordSupport t) := by
      ext i
      by_cases hi : i = a
      · subst hi; simp [coordSupport, hc]
      · simp [coordSupport, hi]
    refine Submodule.subset_span ⟨update t a c, ?_, ?_⟩
    · show coordSupport (update t a c) ⊆ insert a S
      rw [hsupp]
      exact insert_subset_insert a ht'
    · funext u
      simp only [LinearMap.mulLeft_apply, Pi.mul_apply, coordIndicator, hsupp,
        prod_insert hat, update_self, e]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      have hia : i ≠ a := fun h => hat (h ▸ hi)
      rw [update_of_ne hia]
  exact key hh

/-- Every function depending only on the coordinates in `S` is a linear
combination of products `∏_{i ∈ S'} 1_{u_i = t_i}` with `S' ⊆ S` and
`t_i ∈ {1, …, T}`. -/
theorem mem_coordIndicatorSpan_of_dependsOn (S : Finset (Fin m))
    (f : (Fin m → Fin (T + 1)) → ℚ) (hf : DependsOn f (S : Set (Fin m))) :
    f ∈ coordIndicatorSpan S := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    -- A function of no coordinates is the constant `f 0`, a multiple of the
    -- empty product `coordIndicator 0 = 1`.
    have h0 : coordIndicator (fun _ : Fin m => (0 : Fin (T + 1))) = fun _ => 1 := by
      funext u
      simp [coordIndicator, coordSupport]
    have hf' : f = f (fun _ => 0) • coordIndicator (fun _ : Fin m => (0 : Fin (T + 1))) := by
      funext u
      rw [h0, Pi.smul_apply, smul_eq_mul, mul_one]
      exact hf (by simp)
    rw [hf']
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun _ => 0, ?_, rfl⟩)
    show coordSupport (fun _ : Fin m => (0 : Fin (T + 1))) ⊆ ∅
    simp [coordSupport]
  | insert a S ha ih =>
    -- Freeze the coordinate `a` at the value `c`; the result depends on `S` only.
    set g : Fin (T + 1) → (Fin m → Fin (T + 1)) → ℚ := fun c u => f (update u a c)
    have hg : ∀ c, g c ∈ coordIndicatorSpan S := by
      intro c
      refine ih (g c) fun x y hxy => hf fun i hi => ?_
      by_cases hia : i = a
      · subst hia; simp
      · have hi' : i ∈ S := by
          simpa [hia] using hi
        simp [update_of_ne hia, hxy i (Finset.mem_coe.mpr hi')]
    -- `f(u) = f(u|_{u_a = 0}) + ∑_{c ≠ 0} 1_{u_a = c} (f(u|_{u_a = c}) - f(u|_{u_a = 0}))`.
    have hdecomp : f = g 0 + ∑ c ∈ univ.filter (fun c : Fin (T + 1) => c ≠ 0),
        (fun u : Fin m → Fin (T + 1) => if u a = c then (1 : ℚ) else 0) * (g c - g 0) := by
      funext u
      simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, mem_filter, mem_univ, true_and, g]
      split_ifs with hua
      · rw [update_eq_self]
        ring
      · have hua' : u a = 0 := by simpa using hua
        rw [← hua', update_eq_self, add_zero]
    rw [hdecomp]
    refine Submodule.add_mem _ (coordIndicatorSpan_mono (subset_insert a S) (hg 0)) ?_
    refine Submodule.sum_mem _ fun c hc => ?_
    exact indicator_mul_mem_coordIndicatorSpan ha (mem_filter.mp hc).2
      (Submodule.sub_mem _ (hg c) (hg 0))

/-- The label vectors with at most `r` nonzero entries. They index the products
`∏_{i ∈ S'} 1_{u_i = t_i}` with `|S'| ≤ r` and `t_i ∈ {1, …, T}`. -/
def lowSupport (m T r : ℕ) : Finset (Fin m → Fin (T + 1)) :=
  univ.filter fun t => (coordSupport t).card ≤ r

/-- `W r` is contained in the span of the products of at most `r` coordinate
indicators `1_{u_i = t_i}` with `t_i ∈ {1, …, T}`. -/
theorem fewCoordinates_le_span_coordIndicator (r : ℕ) :
    fewCoordinates m T r ≤
      Submodule.span ℚ (((lowSupport m T r).image coordIndicator :
        Finset ((Fin m → Fin (T + 1)) → ℚ)) : Set ((Fin m → Fin (T + 1)) → ℚ)) := by
  classical
  rw [fewCoordinates, Submodule.span_le]
  rintro f ⟨S, hS, hf⟩
  refine (Submodule.span_mono ?_) (mem_coordIndicatorSpan_of_dependsOn S f hf)
  rintro _ ⟨t, ht, rfl⟩
  have ht' : coordSupport t ⊆ S := ht
  exact Finset.mem_coe.mpr (mem_image.mpr
    ⟨t, mem_filter.mpr ⟨mem_univ t, (card_le_card ht').trans hS⟩, rfl⟩)

/-! ### Counting the products of coordinate indicators -/

/-- There are `T^{|S|}` label vectors with support exactly `S`. -/
theorem card_filter_coordSupport_eq (S : Finset (Fin m)) :
    (univ.filter fun t : Fin m → Fin (T + 1) => coordSupport t = S).card = T ^ S.card := by
  classical
  have hset : (univ.filter fun t : Fin m → Fin (T + 1) => coordSupport t = S) =
      Fintype.piFinset fun i =>
        if i ∈ S then univ.filter (fun c : Fin (T + 1) => c ≠ 0) else {0} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl i
      by_cases hi : t i = 0 <;> simp [coordSupport, hi]
    · intro h
      ext i
      have hi := h i
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte, mem_filter, mem_univ, true_and] at hi
        simp [coordSupport, hi, hiS]
      · simp only [hiS, ↓reduceIte, mem_singleton] at hi
        simp [coordSupport, hi, hiS]
  have hT : (univ.filter fun c : Fin (T + 1) => c ≠ 0).card = T := by
    rw [filter_ne' univ (0 : Fin (T + 1)), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  rw [hset, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, hT, card_singleton]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- There are `∑_{j=0}^{r} C(m, j) T^j` label vectors with at most `r` nonzero
entries. -/
theorem card_lowSupport (m T r : ℕ) :
    (lowSupport m T r).card = ∑ j ∈ range (r + 1), m.choose j * T ^ j := by
  classical
  -- Group the label vectors according to their support.
  have h1 : (lowSupport m T r).card =
      ∑ S ∈ univ.filter (fun S : Finset (Fin m) => S.card ≤ r), T ^ S.card := by
    rw [card_eq_sum_card_fiberwise (f := coordSupport) (t := univ.filter fun S => S.card ≤ r)
      (fun t ht => by simpa [lowSupport] using ht)]
    refine sum_congr rfl fun S hS => ?_
    rw [← card_filter_coordSupport_eq S]
    congr 1
    ext t
    simp only [lowSupport, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ (mem_filter.mp hS).2, h⟩
  -- Group the supports according to their size.
  have h2 : ∑ S ∈ univ.filter (fun S : Finset (Fin m) => S.card ≤ r), T ^ S.card =
      ∑ j ∈ range (r + 1), m.choose j * T ^ j := by
    rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (r + 1))
      (fun S hS => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hS).2))]
    refine sum_congr rfl fun j hj => ?_
    have hfib : (univ.filter (fun S : Finset (Fin m) => S.card ≤ r)).filter
        (fun S => S.card = j) = powersetCard j univ := by
      ext S
      simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ Nat.le_of_lt_succ (mem_range.mp hj), h⟩
    rw [hfib, sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2], sum_const,
      card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h1, h2]

/-! ### The rank bound -/

/-- **Rank bound.** If for every `v ∈ A` some function in `W r` agrees on `A`
with the point indicator `u ↦ 1_{u = v}`, then `|A| ≤ ∑_{j=0}^{r} C(m, j) T^j`.
The `|A|` functions are linearly independent, and they lie in the span of the
`∑_{j=0}^{r} C(m, j) T^j` products of at most `r` coordinate indicators. -/
theorem card_le_of_delta_mem_fewCoordinates (A : Finset (Fin m → Fin (T + 1))) (r : ℕ)
    (h : ∀ v ∈ A, ∃ f ∈ fewCoordinates m T r, ∀ u ∈ A, f u = if u = v then 1 else 0) :
    A.card ≤ ∑ j ∈ range (r + 1), m.choose j * T ^ j := by
  classical
  choose! F hFW hFδ using h
  let b : A → (Fin m → Fin (T + 1)) → ℚ := fun v => F v
  -- Evaluating a vanishing combination at the points of `A` kills each coefficient.
  have hli : LinearIndependent ℚ b := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hev := congrFun hg (i : Fin m → Fin (T + 1))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b] at hev
    have hterm : ∀ j ∈ s, g j * F j i = if j = i then g j else 0 := by
      intro j _
      rw [hFδ j j.2 i i.2]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : (i : Fin m → Fin (T + 1)) ≠ j := fun h => hji (Subtype.ext h.symm)
        simp [hne, hji]
    rw [sum_congr rfl hterm, sum_ite_eq' s i g] at hev
    simpa [hi] using hev
  have hle : Submodule.span ℚ (Set.range b) ≤
      Submodule.span ℚ (((lowSupport m T r).image coordIndicator :
        Finset ((Fin m → Fin (T + 1)) → ℚ)) : Set ((Fin m → Fin (T + 1)) → ℚ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact fewCoordinates_le_span_coordIndicator r (hFW v v.2)
  calc A.card = Fintype.card A := (Fintype.card_coe A).symm
    _ = Module.finrank ℚ (Submodule.span ℚ (Set.range b)) := (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank ℚ (Submodule.span ℚ (((lowSupport m T r).image coordIndicator :
          Finset ((Fin m → Fin (T + 1)) → ℚ)) : Set ((Fin m → Fin (T + 1)) → ℚ))) :=
        Submodule.finrank_mono hle
    _ ≤ ((lowSupport m T r).image coordIndicator).card := finrank_span_finset_le_card _
    _ ≤ (lowSupport m T r).card := card_image_le
    _ = ∑ j ∈ range (r + 1), m.choose j * T ^ j := card_lowSupport m T r

/-! ### Point indicators from numbers of strict coordinate comparisons -/

/-- For natural numbers `x ≤ n`, `∏_{i=1}^{n} (1 - x / i)` equals `1` if `x = 0`
and `0` otherwise: for `1 ≤ x ≤ n` the factor with `i = x` vanishes. -/
theorem prod_one_sub_div_eq_ite {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {x n : ℕ} (h : x ≤ n) :
    ∏ i ∈ range n, (1 - (x : 𝕜) / (i + 1)) = if x = 0 then 1 else 0 := by
  split_ifs with hx
  · simp [hx]
  · refine prod_eq_zero (i := x - 1) (mem_range.mpr (by omega)) ?_
    have hcast : ((x - 1 : ℕ) : 𝕜) + 1 = x := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hx), Nat.cast_one, sub_add_cancel]
    rw [hcast, div_self (Nat.cast_ne_zero.mpr hx), sub_self]

/-- The number of coordinates `i` at which `u_i` satisfies a prescribed condition
`P i` is a sum of functions of one coordinate, hence lies in `W 1`. -/
theorem card_filter_mem_fewCoordinates (P : Fin m → Fin (T + 1) → Prop)
    [∀ i, DecidablePred (P i)] :
    (fun u : Fin m → Fin (T + 1) => ((univ.filter fun i => P i (u i)).card : ℚ)) ∈
      fewCoordinates m T 1 := by
  have h : (fun u : Fin m → Fin (T + 1) => ((univ.filter fun i => P i (u i)).card : ℚ)) =
      ∑ i, fun u : Fin m → Fin (T + 1) => if P i (u i) then (1 : ℚ) else 0 := by
    funext u
    rw [Finset.sum_apply, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [h]
  exact Submodule.sum_mem _ fun i _ =>
    comp_eval_mem_fewCoordinates i fun a => if P i a then (1 : ℚ) else 0

/-- For fixed `v`, the number of coordinates with `u_i < v_i` lies in `W 1` as a
function of `u`. -/
theorem card_filter_lt_mem_fewCoordinates (v : Fin m → Fin (T + 1)) :
    (fun u : Fin m → Fin (T + 1) => ((univ.filter fun i => u i < v i).card : ℚ)) ∈
      fewCoordinates m T 1 :=
  card_filter_mem_fewCoordinates fun i a => a < v i

/-- For fixed `v`, the number of coordinates with `v_i < u_i` lies in `W 1` as a
function of `u`. -/
theorem card_filter_gt_mem_fewCoordinates (v : Fin m → Fin (T + 1)) :
    (fun u : Fin m → Fin (T + 1) => ((univ.filter fun i => v i < u i).card : ℚ)) ∈
      fewCoordinates m T 1 :=
  card_filter_mem_fewCoordinates fun i a => v i < a

/-- If `c ∈ W 1`, then `∏_{i=1}^{n} (1 - c / i) ∈ W n`. -/
theorem prod_one_sub_div_mem_fewCoordinates {c : (Fin m → Fin (T + 1)) → ℚ}
    (hc : c ∈ fewCoordinates m T 1) (n : ℕ) :
    (fun u => ∏ i ∈ range n, (1 - c u / (i + 1))) ∈ fewCoordinates m T n := by
  have hfac : ∀ i ∈ range n,
      (fun u => 1 - c u / ((i : ℚ) + 1)) ∈ fewCoordinates m T 1 := by
    intro i _
    have h : (fun u => 1 - c u / ((i : ℚ) + 1)) =
        (fun _ => (1 : ℚ)) - ((i : ℚ) + 1)⁻¹ • c := by
      funext u
      simp [div_eq_inv_mul]
    rw [h]
    exact Submodule.sub_mem _ (fewCoordinates_mono (Nat.zero_le 1) (const_mem_fewCoordinates 1))
      (Submodule.smul_mem _ _ hc)
  have h := prod_mem_fewCoordinates (range n) (fun i u => 1 - c u / ((i : ℚ) + 1)) hfac
  rw [card_range, Nat.mul_one] at h
  convert h using 1
  funext u
  simp [Finset.prod_apply]

/-- For fixed `v` and natural `p, q`, with `a(u, v) = #{i : u_i < v_i}`, the function
`u ↦ ∏_{i=1}^{p} (1 - a(u, v) / i) ∏_{j=1}^{q} (1 - a(v, u) / j)` lies in `W (p + q)`. -/
theorem strictCount_prod_mem_fewCoordinates (v : Fin m → Fin (T + 1)) (p q : ℕ) :
    (fun u : Fin m → Fin (T + 1) =>
      (∏ i ∈ range p, (1 - ((univ.filter fun l => u l < v l).card : ℚ) / (i + 1))) *
        ∏ j ∈ range q, (1 - ((univ.filter fun l => v l < u l).card : ℚ) / (j + 1))) ∈
      fewCoordinates m T (p + q) :=
  mul_mem_fewCoordinates
    (prod_one_sub_div_mem_fewCoordinates (card_filter_lt_mem_fewCoordinates v) p)
    (prod_one_sub_div_mem_fewCoordinates (card_filter_gt_mem_fewCoordinates v) q)

/-- **Polynomial bound for strict comparison patterns.** Let `A` be a set of label
vectors such that for distinct `u, v ∈ A` both `a(u, v) = #{i : u_i < v_i}` and
`a(v, u)` are positive, and `a(u, v) ≤ p` or `a(v, u) ≤ q`. Then
`|A| ≤ ∑_{j=0}^{p+q} C(m, j) T^j`. -/
theorem card_le_of_strictCount_pattern (A : Finset (Fin m → Fin (T + 1))) (p q : ℕ)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
      0 < (univ.filter fun i => u i < v i).card ∧
      0 < (univ.filter fun i => v i < u i).card ∧
      ((univ.filter fun i => u i < v i).card ≤ p ∨
        (univ.filter fun i => v i < u i).card ≤ q)) :
    A.card ≤ ∑ j ∈ range (p + q + 1), m.choose j * T ^ j := by
  refine card_le_of_delta_mem_fewCoordinates A (p + q) fun v hv => ?_
  refine ⟨_, strictCount_prod_mem_fewCoordinates v p q, fun u hu => ?_⟩
  by_cases huv : u = v
  · subst huv
    simp
  · simp only [huv, ↓reduceIte]
    obtain ⟨h1, h2, h3⟩ := hA u hu v hv huv
    rcases h3 with h3 | h3
    · rw [prod_one_sub_div_eq_ite h3]
      simp [Nat.pos_iff_ne_zero.mp h1]
    · rw [prod_one_sub_div_eq_ite h3 (n := q)]
      simp [Nat.pos_iff_ne_zero.mp h2]

/-! ### A binomial comparison for the case `k_* = m` -/

/-- For `m ≥ 1`, `(T + 1)^{m-1} ≤ ∑_{j=0}^{m-1} C(m, j) T^j`: expand the left side
by the binomial theorem and use `C(m - 1, j) ≤ C(m, j)`. -/
theorem pow_pred_le_sum_choose {m : ℕ} (hm : 1 ≤ m) (T : ℕ) :
    (T + 1) ^ (m - 1) ≤ ∑ j ∈ range m, m.choose j * T ^ j := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, add_pow]
  refine sum_le_sum fun j _ => ?_
  rw [one_pow, Nat.mul_one, Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose j (Nat.le_succ n))

/-! ### The antichain count of the uniform label bounds under coordinate exclusions -/

section Antichain

variable {Λ : Set (ℕ × ℕ)}

open scoped Classical in
/-- `k_* ≤ m`. -/
theorem incomparablePairsMax_le (m : ℕ) (Λ : Set (ℕ × ℕ)) : incomparablePairsMax m Λ ≤ m :=
  Nat.findGreatest_le m

open scoped Classical in
/-- Every `(a, b)` with `a, b ≥ 1` and `a + b ≤ k_*` lies in `Λ`: the defining condition of
`k_*` holds at `k_*`, since it holds vacuously at `j = 0`. -/
theorem mem_of_le_incomparablePairsMax {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b ≤ incomparablePairsMax m Λ) : (a, b) ∈ Λ := by
  have h0 : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ 0 → (a, b) ∈ Λ :=
    fun a b ha _ hab => absurd hab (by omega)
  exact Nat.findGreatest_spec (P := fun j => ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ j → (a, b) ∈ Λ)
    (Nat.zero_le m) h0 a b ha hb hab

open scoped Classical in
/-- If `k_* < m`, there is `(a₀, b₀) ∉ Λ` with `a₀, b₀ ≥ 1` and `a₀ + b₀ = k_* + 1`: the
defining condition fails at `j = k_* + 1`, and pairs with `a + b ≤ k_*` lie in `Λ`. -/
theorem exists_not_mem_of_incomparablePairsMax_lt (h : incomparablePairsMax m Λ < m) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = incomparablePairsMax m Λ + 1 ∧ (a, b) ∉ Λ := by
  have hnot : ¬ ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ incomparablePairsMax m Λ + 1 → (a, b) ∈ Λ :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self (incomparablePairsMax m Λ)) h
  push Not at hnot
  obtain ⟨a, b, ha, hb, hab, hnm⟩ := hnot
  refine ⟨a, b, ha, hb, le_antisymm hab ?_, hnm⟩
  by_contra hlt
  exact hnm (mem_of_le_incomparablePairsMax (m := m) ha hb (by omega))

/-- For label vectors, `a(u, v) = #{i : u_i < v_i}` is the count used in
`card_le_of_strictCount_pattern`. -/
theorem labelLtCount_eq_card (u v : Fin m → Fin (T + 1)) :
    labelLtCount u v = (univ.filter fun i => u i < v i).card := by
  unfold labelLtCount
  convert rfl

/-- If `v ≤ u` fails, some coordinate has `u_i < v_i`, so `a(u, v) ≥ 1`. -/
theorem one_le_labelLtCount_of_not_le {α : Type*} [LinearOrder α] {u v : Fin m → α}
    (h : ¬ v ≤ u) : 1 ≤ labelLtCount u v := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ v i ≤ u i := by
    by_contra hcon
    push Not at hcon
    exact h hcon
  have hpos : 0 < (univ.filter fun j => u j < v j).card :=
    Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, not_le.1 hi⟩⟩
  have heq : labelLtCount u v = (univ.filter fun j => u j < v j).card := by
    unfold labelLtCount
    convert rfl
  rw [heq]
  exact hpos

/-- For `m ≥ 1`, an antichain of label vectors has at most `(T + 1)^{m-1}` elements: two of
its vectors agreeing in the first `m - 1` coordinates are comparable, hence equal. -/
theorem card_antichain_le_pow_pred (hm : 1 ≤ m) (A : Finset (Fin m → Fin (T + 1)))
    (hA : IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1)))) :
    A.card ≤ (T + 1) ^ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  -- Vectors agreeing in the first `n` coordinates are ordered by their last coordinate.
  have key : ∀ w w' : Fin (n + 1) → Fin (T + 1), (∀ j : Fin n, w j.castSucc = w' j.castSucc) →
      w (Fin.last n) ≤ w' (Fin.last n) → w ≤ w' := by
    intro w w' h hl i
    induction i using Fin.lastCases with
    | last => exact hl
    | cast j => exact (h j).le
  have hinj : Set.InjOn (fun u : Fin (n + 1) → Fin (T + 1) => fun j : Fin n => u j.castSucc)
      (A : Set (Fin (n + 1) → Fin (T + 1))) := by
    intro u hu v hv huv
    by_contra hne
    have heq : ∀ j : Fin n, u j.castSucc = v j.castSucc := fun j => congrFun huv j
    rcases le_total (u (Fin.last n)) (v (Fin.last n)) with hl | hl
    · exact hA hu hv hne (key u v heq hl)
    · exact hA hv hu (Ne.symm hne) (key v u (fun j => (heq j).symm) hl)
  calc A.card ≤ (univ : Finset (Fin n → Fin (T + 1))).card :=
        Finset.card_le_card_of_injOn _ (by intro _ _; simp) hinj
    _ = (T + 1) ^ n := by simp

/-- **Coordinate projections on an antichain** (endpoint step of the proof of
the uniform label bounds under coordinate exclusions). If `k_* = m`, an antichain has at most
`(T + 1)^{m-1} ≤ ∑_{j=0}^{m-1} C(m, j) T^j` elements. Otherwise choose `(a₀, b₀) ∉ Λ` with
`a₀, b₀ ≥ 1` and `a₀ + b₀ = k_* + 1`. For distinct `u, v` of the antichain both `a(u, v)` and
`a(v, u)` are positive, and `(a(u, v), a(v, u)) ∈ Λ` with downward closure gives
`a(u, v) ≤ a₀ - 1` or `a(v, u) ≤ b₀ - 1`; the polynomial bound with
`(a₀ - 1) + (b₀ - 1) = k_* - 1` applies. -/
theorem antichainProjectionCount : AntichainProjectionCount := by
  intro m T Λ hm hΛ A hA hAΛ
  rcases (incomparablePairsMax_le m Λ).lt_or_eq with hlt | heq
  · obtain ⟨a₀, b₀, ha₀, hb₀, hab₀, hnot⟩ := exists_not_mem_of_incomparablePairsMax_lt hlt
    have h := card_le_of_strictCount_pattern A (a₀ - 1) (b₀ - 1) fun u hu v hv huv => by
      have hpos₁ := one_le_labelLtCount_of_not_le (hA hv hu (Ne.symm huv))
      have hpos₂ := one_le_labelLtCount_of_not_le (hA hu hv huv)
      have hmem := hAΛ u hu v hv huv
      rw [← labelLtCount_eq_card, ← labelLtCount_eq_card]
      refine ⟨hpos₁, hpos₂, ?_⟩
      by_contra hcon
      push Not at hcon
      exact hnot (hΛ.down _ _ _ _ hmem (by omega) (by omega))
    have hk : a₀ - 1 + (b₀ - 1) + 1 = incomparablePairsMax m Λ := by omega
    rw [hk] at h
    exact h
  · rw [heq]
    exact (card_antichain_le_pow_pred hm A hA).trans (pow_pred_le_sum_choose hm T)

end Antichain

end Zygmund.DyadicFamilies.HalfOpen.Classification
