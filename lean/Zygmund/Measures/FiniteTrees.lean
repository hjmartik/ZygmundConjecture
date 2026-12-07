module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Zygmund.Rectangles.Definitions

/-!
# Assigning children to equal subintervals with prescribed counts

In the proof of the product-measure maximal estimate with dyadic rational child masses, an interval
`K` attached to the cube `Q_K` is divided into `2^N` equal dyadic intervals `K'`, and each `K'`
is assigned a child `Q_{K'}` of `Q_K` so that exactly `2^N μ(J)/μ(Q_K)` of the `K'` are assigned
to the child `J`.

* `sum_eq_two_pow_of_cast_eq`: the prescribed counts `c_J = 2^N μ(J)/μ(Q)` add up to `2^N`,
  because the child masses add up to `μ(Q) ≠ 0`.
* `exists_fiber_card_eq`: given natural numbers `c_i` with `∑ c_i = #T`, there is a map
  `σ : T → ι` whose fiber over each `i` has exactly `c_i` points. The map is read off from an
  enumeration of the disjoint union of the sets `{0, …, c_i - 1}`.
* `exists_fin_two_pow_fiber_card_eq`: the case `T = {0, …, 2^N - 1}`, which indexes the `2^N`
  equal subintervals `K'`.
* `exists_fin_two_pow_assignment`: one step of the construction, below a cube of positive mass.

The construction is then carried out level by level for a finite weighted tree, with nodes
`Node ℓ` at depth `ℓ`, parent maps `up ℓ : Node (ℓ + 1) → Node ℓ` and masses `ν ℓ`. The
intervals of length `2^(-N ℓ)` are indexed by `Fin (2^(N ℓ))`.

* `TreeSimulation`: an attachment of nodes to the intervals, to depth `L`, with the prescribed
  counts at every step; `exists_treeSimulation` constructs one.
* `TreeSimulation.upIter_A` and `TreeSimulation.card_iter`: iterating the steps, the intervals
  at depth `ℓ + n` below an interval `K` at depth `ℓ` are attached to the descendants `J` of the
  node attached to `K`, exactly `2^(N n) ν(J) / ν(Q_K)` of them to each `J`. This is the ratio
  `|K| ν(J) / ν(Q_K)` used in the proof of the corollary.
-/

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Measures

noncomputable section

section FiberCounts

variable {ι : Type*}

/-- **The prescribed counts add up to `2^N`.** If `c_j = 2^N m_j / M` for the masses `m_j` of
the children and `∑_j m_j = M ≠ 0`, then `∑_j c_j = 2^N`. -/
theorem sum_eq_two_pow_of_cast_eq {S : Finset ι} {mass : ι → ℝ} {M : ℝ} (hM : M ≠ 0)
    (hsum : ∑ j ∈ S, mass j = M) (c : ι → ℕ) {N : ℕ}
    (hc : ∀ j ∈ S, (c j : ℝ) = 2 ^ N * mass j / M) :
    ∑ j ∈ S, c j = 2 ^ N := by
  have h : ((∑ j ∈ S, c j : ℕ) : ℝ) = ((2 ^ N : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl hc, ← Finset.sum_div, ← Finset.mul_sum, hsum]
    field_simp
  exact_mod_cast h

variable [Fintype ι] [DecidableEq ι]

/-- **Maps with prescribed fiber counts.** If `c : ι → ℕ` and `#T = ∑_i c_i`, there is
`σ : T → ι` with `#{t : σ t = i} = c_i` for every `i`. -/
theorem exists_fiber_card_eq {T : Type*} [Fintype T] (c : ι → ℕ)
    (h : Fintype.card T = ∑ i, c i) :
    ∃ σ : T → ι, ∀ i, (Finset.univ.filter fun t => σ t = i).card = c i := by
  have hcard : Fintype.card T = Fintype.card (Σ i, Fin (c i)) := by
    rw [Fintype.card_sigma]
    simpa using h
  -- Enumerate `T` by the disjoint union of the sets `{0, …, c_i - 1}`; `σ` is the label `i`.
  let e : T ≃ Σ i, Fin (c i) := Fintype.equivOfCardEq hcard
  refine ⟨fun t => (e t).1, fun i => ?_⟩
  rw [← Fintype.card_subtype]
  calc Fintype.card {t // (e t).1 = i}
      = Fintype.card {x : Σ j, Fin (c j) // x.1 = i} :=
        Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
    _ = Fintype.card (Fin (c i)) := Fintype.card_congr (Equiv.sigmaSubtype i)
    _ = c i := Fintype.card_fin _

/-- **Assigning children to the `2^N` equal subintervals.** If `∑_i c_i = 2^N`, there is
`σ : {0, …, 2^N - 1} → ι` with exactly `c_i` points in the fiber over each `i`. -/
theorem exists_fin_two_pow_fiber_card_eq (c : ι → ℕ) {N : ℕ} (h : ∑ i, c i = 2 ^ N) :
    ∃ σ : Fin (2 ^ N) → ι, ∀ i, (Finset.univ.filter fun t => σ t = i).card = c i :=
  exists_fiber_card_eq c (by rw [Fintype.card_fin, h])

/-- **One step of the interval construction.** Let `S` be the children of a cube of mass
`M > 0`, with masses adding up to `M`, and suppose each `2^N m_J / M` is an integer. Then the
`2^N` equal subintervals can be assigned children so that exactly `2^N m_J / M` of them are
assigned to `J`. Every assigned child has positive mass. -/
theorem exists_fin_two_pow_assignment {S : Finset ι} {mass : ι → ℝ} {M : ℝ} (hM : 0 < M)
    (hsum : ∑ J ∈ S, mass J = M) {N : ℕ}
    (hc : ∀ J ∈ S, ∃ c : ℕ, (2 : ℝ) ^ N * mass J = c * M) :
    ∃ σ : Fin (2 ^ N) → ι, (∀ r, σ r ∈ S ∧ 0 < mass (σ r)) ∧
      ∀ J ∈ S, ((Finset.univ.filter fun r => σ r = J).card : ℝ) * M = 2 ^ N * mass J := by
  -- The counts `c_J`, extended by zero outside `S`.
  have hc' : ∀ J, ∃ c : ℕ, (J ∈ S → (2 : ℝ) ^ N * mass J = c * M) ∧ (J ∉ S → c = 0) := by
    intro J
    by_cases hJ : J ∈ S
    · obtain ⟨c, hcJ⟩ := hc J hJ
      exact ⟨c, fun _ => hcJ, fun h => absurd hJ h⟩
    · exact ⟨0, fun h => absurd h hJ, fun _ => rfl⟩
  choose c hc1 hc2 using hc'
  have hsumc : ∑ J, c J = 2 ^ N := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun J _ hJ => hc2 J hJ]
    exact sum_eq_two_pow_of_cast_eq hM.ne' hsum c fun J hJ =>
      (eq_div_iff hM.ne').2 (hc1 J hJ).symm
  obtain ⟨σ, hσ⟩ := exists_fin_two_pow_fiber_card_eq c hsumc
  refine ⟨σ, fun r => ?_, fun J hJ => ?_⟩
  · -- The child assigned to `r` has a nonzero count, hence lies in `S` and has positive mass.
    have hpos : 0 < c (σ r) := by
      rw [← hσ]
      exact Finset.card_pos.2 ⟨r, by simp⟩
    have hmem : σ r ∈ S := by
      by_contra h
      rw [hc2 _ h] at hpos
      exact lt_irrefl 0 hpos
    refine ⟨hmem, ?_⟩
    have h2 : (0 : ℝ) < 2 ^ N * mass (σ r) := by
      rw [hc1 _ hmem]
      exact mul_pos (by exact_mod_cast hpos) hM
    exact pos_of_mul_pos_right h2 (by positivity)
  · rw [hσ J]
    exact (hc1 J hJ).symm

end FiberCounts

/-! ### Simulating a weighted tree by nested dyadic intervals

The intervals of length `2^(-N ℓ)` in `[0, 1)` are indexed by `Fin (2^(N ℓ))`. The interval of
index `t` at depth `ℓ + 1` lies in the interval of index `t / 2^N` at depth `ℓ`, at position
`t % 2^N` among its `2^N` subintervals. -/

section IntervalIndices

theorem two_pow_mul_add (N ℓ n : ℕ) : 2 ^ (N * (ℓ + n)) = 2 ^ (N * ℓ) * 2 ^ (N * n) := by
  rw [Nat.mul_add, pow_add]

theorem two_pow_mul_succ (N ℓ : ℕ) : 2 ^ (N * (ℓ + 1)) = 2 ^ (N * ℓ) * 2 ^ N := by
  rw [two_pow_mul_add, Nat.mul_one]

/-- The interval of index `t` at depth `ℓ + 1` lies in the interval of index `t / 2^N` at
depth `ℓ`. -/
def parentIndex (N ℓ : ℕ) (t : Fin (2 ^ (N * (ℓ + 1)))) : Fin (2 ^ (N * ℓ)) :=
  ⟨t / 2 ^ N, by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) N), ← two_pow_mul_succ]
    exact t.isLt⟩

/-- Iterated parent: the interval of index `t` at depth `ℓ + n` lies in the interval of index
`t / 2^(N n)` at depth `ℓ`. -/
def ancestorIndex (N ℓ n : ℕ) (t : Fin (2 ^ (N * (ℓ + n)))) : Fin (2 ^ (N * ℓ)) :=
  ⟨t / 2 ^ (N * n), by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) _), ← two_pow_mul_add N ℓ n]
    exact t.isLt⟩

/-- Position `t % 2^N` of the interval `t` at depth `ℓ + 1` among the `2^N` subintervals of
its parent. -/
def childPos (N ℓ : ℕ) (t : Fin (2 ^ (N * (ℓ + 1)))) : Fin (2 ^ N) :=
  ⟨t % 2 ^ N, Nat.mod_lt _ (pow_pos (by norm_num) N)⟩

/-- The `r`-th of the `2^N` subintervals of the interval `t` at depth `ℓ`, of index
`t 2^N + r`. -/
def childIndex (N ℓ : ℕ) (t : Fin (2 ^ (N * ℓ))) (r : Fin (2 ^ N)) : Fin (2 ^ (N * (ℓ + 1))) :=
  ⟨t * 2 ^ N + r, by
    rw [two_pow_mul_succ]
    calc (t : ℕ) * 2 ^ N + r < t * 2 ^ N + 2 ^ N := Nat.add_lt_add_left r.isLt _
      _ = (t + 1) * 2 ^ N := by rw [Nat.succ_mul]
      _ ≤ 2 ^ (N * ℓ) * 2 ^ N := Nat.mul_le_mul_right _ t.isLt⟩

variable {N ℓ : ℕ}

@[simp]
theorem parentIndex_childIndex (t : Fin (2 ^ (N * ℓ))) (r : Fin (2 ^ N)) :
    parentIndex N ℓ (childIndex N ℓ t r) = t := Fin.ext <| by
  simp only [parentIndex, childIndex]
  rw [add_comm, Nat.add_mul_div_right _ _ (pow_pos (by norm_num) N), Nat.div_eq_of_lt r.isLt,
    zero_add]

@[simp]
theorem childPos_childIndex (t : Fin (2 ^ (N * ℓ))) (r : Fin (2 ^ N)) :
    childPos N ℓ (childIndex N ℓ t r) = r := Fin.ext <| by
  simp only [childPos, childIndex]
  rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]

theorem childIndex_parentIndex_childPos (t : Fin (2 ^ (N * (ℓ + 1)))) :
    childIndex N ℓ (parentIndex N ℓ t) (childPos N ℓ t) = t := Fin.ext <| by
  simp only [parentIndex, childPos, childIndex]
  exact Nat.div_add_mod' t (2 ^ N)

theorem ancestorIndex_zero (t : Fin (2 ^ (N * ℓ))) : ancestorIndex N ℓ 0 t = t := Fin.ext <| by
  simp [ancestorIndex]

/-- The ancestor `n + 1` levels up is the ancestor `n` levels up of the parent. -/
theorem ancestorIndex_succ {n : ℕ} (t : Fin (2 ^ (N * (ℓ + n + 1)))) :
    ancestorIndex N ℓ (n + 1) t = ancestorIndex N ℓ n (parentIndex N (ℓ + n) t) := Fin.ext <| by
  simp only [ancestorIndex, parentIndex]
  rw [Nat.div_div_eq_div_mul, ← pow_add, show N * (n + 1) = N + N * n by ring]

/-- **The subintervals of a fixed interval.** For each interval `t` at depth `ℓ`, the map
`t' ↦ t' % 2^N` is a bijection from the intervals at depth `ℓ + 1` inside `t` onto
`{0, …, 2^N - 1}`. -/
theorem card_filter_parentIndex_eq (t : Fin (2 ^ (N * ℓ))) (P : Fin (2 ^ N) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun t' => parentIndex N ℓ t' = t ∧ P (childPos N ℓ t')).card =
      (Finset.univ.filter P).card := by
  refine Finset.card_nbij' (childPos N ℓ) (childIndex N ℓ t) ?_ ?_ ?_ ?_
  · intro t' ht'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
    exact ht'.2
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨parentIndex_childIndex t r, by rwa [childPos_childIndex]⟩
  · intro t' ht'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
    obtain ⟨rfl, -⟩ := ht'
    exact childIndex_parentIndex_childPos t'
  · intro r _
    exact childPos_childIndex t r

end IntervalIndices

section TreeSimulation

variable {Node : ℕ → Type*}

/-- Iterated parent map of the tree: `upIter up ℓ n` sends a node at depth `ℓ + n` to its
ancestor at depth `ℓ`. -/
def upIter (up : ∀ ℓ, Node (ℓ + 1) → Node ℓ) (ℓ : ℕ) : ∀ n, Node (ℓ + n) → Node ℓ
  | 0, J => J
  | n + 1, J => upIter up ℓ n (up (ℓ + n) J)

variable [∀ ℓ, DecidableEq (Node ℓ)]

/-- A simulation of the weighted tree `(Node, up, ν)` to depth `L` by dyadic intervals:
`A ℓ t` is the node attached to the `t`-th interval of length `2^(-N ℓ)`. The root is attached
to `[0, 1)`; attached nodes have positive mass; the subintervals of an interval are attached to
children of its node; and among the `2^N` subintervals of the interval `t`, exactly
`2^N ν(J) / ν(A ℓ t)` are attached to the child `J`. -/
structure TreeSimulation (up : ∀ ℓ, Node (ℓ + 1) → Node ℓ) (ν : ∀ ℓ, Node ℓ → ℝ) (L N : ℕ)
    (root : Node 0) where
  /-- The node attached to the `t`-th interval at depth `ℓ`. -/
  A : ∀ ℓ, Fin (2 ^ (N * ℓ)) → Node ℓ
  A_zero : ∀ t, A 0 t = root
  pos : ∀ ℓ ≤ L, ∀ t, 0 < ν ℓ (A ℓ t)
  up_A : ∀ ℓ < L, ∀ t, up ℓ (A (ℓ + 1) t) = A ℓ (parentIndex N ℓ t)
  card : ∀ ℓ < L, ∀ t J, up ℓ J = A ℓ t →
    ((Finset.univ.filter fun t' => parentIndex N ℓ t' = t ∧ A (ℓ + 1) t' = J).card : ℝ) *
      ν ℓ (A ℓ t) = 2 ^ N * ν (ℓ + 1) J

variable [∀ ℓ, Fintype (Node ℓ)]

/-- **One level of the construction.** Given the nodes `a t` attached to the intervals at
depth `ℓ`, the subintervals of every interval `t` with `ν(a t) > 0` can be attached to children
of `a t` with the prescribed counts. -/
theorem exists_levelStep (up : ∀ ℓ, Node (ℓ + 1) → Node ℓ) (ν : ∀ ℓ, Node ℓ → ℝ) (N ℓ : ℕ)
    [Nonempty (Node (ℓ + 1))]
    (hadd : ∀ Q : Node ℓ, ν ℓ Q = ∑ J ∈ Finset.univ.filter (fun J => up ℓ J = Q), ν (ℓ + 1) J)
    (hdy : ∀ J : Node (ℓ + 1), 0 < ν ℓ (up ℓ J) →
      ∃ c : ℕ, (2 : ℝ) ^ N * ν (ℓ + 1) J = c * ν ℓ (up ℓ J))
    (a : Fin (2 ^ (N * ℓ)) → Node ℓ) :
    ∃ a' : Fin (2 ^ (N * (ℓ + 1))) → Node (ℓ + 1), ∀ t, 0 < ν ℓ (a t) →
      (∀ t', parentIndex N ℓ t' = t → 0 < ν (ℓ + 1) (a' t') ∧ up ℓ (a' t') = a t) ∧
      ∀ J, up ℓ J = a t →
        ((Finset.univ.filter fun t' => parentIndex N ℓ t' = t ∧ a' t' = J).card : ℝ) *
          ν ℓ (a t) = 2 ^ N * ν (ℓ + 1) J := by
  -- For each interval `t`, an assignment `σ t` of children to its `2^N` subintervals.
  have hσ : ∀ t, ∃ σ : Fin (2 ^ N) → Node (ℓ + 1), 0 < ν ℓ (a t) →
      (∀ r, σ r ∈ Finset.univ.filter (fun J => up ℓ J = a t) ∧ 0 < ν (ℓ + 1) (σ r)) ∧
      ∀ J ∈ Finset.univ.filter (fun J => up ℓ J = a t),
        ((Finset.univ.filter fun r => σ r = J).card : ℝ) * ν ℓ (a t) =
          2 ^ N * ν (ℓ + 1) J := by
    intro t
    by_cases ht : 0 < ν ℓ (a t)
    · obtain ⟨σ, hσ⟩ := exists_fin_two_pow_assignment ht (hadd (a t)).symm fun J hJ => by
        rw [Finset.mem_filter] at hJ
        obtain ⟨c, hc⟩ := hdy J (by rw [hJ.2]; exact ht)
        exact ⟨c, by rw [← hJ.2]; exact hc⟩
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨fun _ => Classical.arbitrary _, fun h => absurd h ht⟩
  choose σ hσ using hσ
  refine ⟨fun t' => σ (parentIndex N ℓ t') (childPos N ℓ t'), fun t ht => ⟨?_, fun J hJ => ?_⟩⟩
  · rintro t' rfl
    obtain ⟨hmem, hpos⟩ := (hσ _ ht).1 (childPos N ℓ t')
    exact ⟨hpos, (Finset.mem_filter.1 hmem).2⟩
  · have hfilter : (Finset.univ.filter fun t' => parentIndex N ℓ t' = t ∧
        σ (parentIndex N ℓ t') (childPos N ℓ t') = J) =
        Finset.univ.filter fun t' => parentIndex N ℓ t' = t ∧ σ t (childPos N ℓ t') = J := by
      ext t'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl, h⟩
        exact ⟨rfl, h⟩
      · rintro ⟨rfl, h⟩
        exact ⟨rfl, h⟩
    rw [hfilter, card_filter_parentIndex_eq t (fun r => σ t r = J)]
    exact (hσ t ht).2 J (Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ⟩)

/-- **Existence of the interval simulation.** If the masses are nonnegative and additive over
children to depth `L`, the root has positive mass, and every child-to-parent mass ratio below
depth `L` is a multiple of `2^(-N)`, then the tree can be simulated to depth `L` by intervals,
with `2^N` subintervals at each step. -/
theorem exists_treeSimulation (up : ∀ ℓ, Node (ℓ + 1) → Node ℓ) (ν : ∀ ℓ, Node ℓ → ℝ)
    (L N : ℕ) (hne : ∀ ℓ, Nonempty (Node ℓ))
    (hadd : ∀ ℓ < L, ∀ Q : Node ℓ,
      ν ℓ Q = ∑ J ∈ Finset.univ.filter (fun J => up ℓ J = Q), ν (ℓ + 1) J)
    (root : Node 0) (hroot : 0 < ν 0 root)
    (hdy : ∀ ℓ < L, ∀ J : Node (ℓ + 1), 0 < ν ℓ (up ℓ J) →
      ∃ c : ℕ, (2 : ℝ) ^ N * ν (ℓ + 1) J = c * ν ℓ (up ℓ J)) :
    Nonempty (TreeSimulation up ν L N root) := by
  have hstep : ∀ ℓ (a : Fin (2 ^ (N * ℓ)) → Node ℓ),
      ∃ a' : Fin (2 ^ (N * (ℓ + 1))) → Node (ℓ + 1), ℓ < L → ∀ t, 0 < ν ℓ (a t) →
        (∀ t', parentIndex N ℓ t' = t → 0 < ν (ℓ + 1) (a' t') ∧ up ℓ (a' t') = a t) ∧
        ∀ J, up ℓ J = a t →
          ((Finset.univ.filter fun t' => parentIndex N ℓ t' = t ∧ a' t' = J).card : ℝ) *
            ν ℓ (a t) = 2 ^ N * ν (ℓ + 1) J := by
    intro ℓ a
    by_cases hℓ : ℓ < L
    · have := hne (ℓ + 1)
      obtain ⟨a', ha'⟩ := exists_levelStep up ν N ℓ (hadd ℓ hℓ) (hdy ℓ hℓ) a
      exact ⟨a', fun _ => ha'⟩
    · exact ⟨fun _ => (hne (ℓ + 1)).some, fun h => absurd h hℓ⟩
  choose step hstep using hstep
  -- The construction, level by level.
  obtain ⟨A, hA0, hA⟩ : ∃ A : ∀ ℓ, Fin (2 ^ (N * ℓ)) → Node ℓ,
      (∀ t, A 0 t = root) ∧ ∀ ℓ, A (ℓ + 1) = step ℓ (A ℓ) :=
    ⟨fun ℓ => Nat.rec (motive := fun ℓ => Fin (2 ^ (N * ℓ)) → Node ℓ) (fun _ => root)
      (fun ℓ a => step ℓ a) ℓ, fun _ => rfl, fun _ => rfl⟩
  have hpos : ∀ ℓ ≤ L, ∀ t, 0 < ν ℓ (A ℓ t) := by
    intro ℓ
    induction ℓ with
    | zero => intro _ t; rw [hA0]; exact hroot
    | succ ℓ ih =>
      intro hℓ t'
      have hℓ' : ℓ < L := hℓ
      rw [hA]
      exact ((hstep ℓ (A ℓ) hℓ' _ (ih hℓ'.le _)).1 t' rfl).1
  refine ⟨{ A := A, A_zero := hA0, pos := hpos, up_A := ?_, card := ?_ }⟩
  · intro ℓ hℓ t'
    rw [hA]
    exact ((hstep ℓ (A ℓ) hℓ _ (hpos ℓ hℓ.le _)).1 t' rfl).2
  · intro ℓ hℓ t J hJ
    rw [hA]
    exact (hstep ℓ (A ℓ) hℓ t (hpos ℓ hℓ.le t)).2 J hJ

variable {up : ∀ ℓ, Node (ℓ + 1) → Node ℓ} {ν : ∀ ℓ, Node ℓ → ℝ} {L N : ℕ} {root : Node 0}

omit [∀ ℓ, Fintype (Node ℓ)] in
/-- **Consistency of iterated parents.** The ancestor `n` levels up of the node attached to an
interval is the node attached to the ancestor interval. -/
theorem TreeSimulation.upIter_A (S : TreeSimulation up ν L N root) {ℓ n : ℕ} (h : ℓ + n ≤ L)
    (t : Fin (2 ^ (N * (ℓ + n)))) :
    upIter up ℓ n (S.A (ℓ + n) t) = S.A ℓ (ancestorIndex N ℓ n t) := by
  induction n with
  | zero => rw [ancestorIndex_zero]; rfl
  | succ n ih =>
    rw [ancestorIndex_succ]
    show upIter up ℓ n (up (ℓ + n) (S.A (ℓ + n + 1) t)) = _
    rw [S.up_A (ℓ + n) (by omega) t, ih (by omega)]

/-- **Iterated counts.** Below the interval `t` at depth `ℓ`, the number of intervals at depth
`ℓ + n` attached to `J` is `2^(N n) ν(J) / ν(A ℓ t)` if `J` lies below `A ℓ t`, and zero
otherwise. The proof splits the intervals at depth `ℓ + n + 1` according to their parents at
depth `ℓ + n` and multiplies the one-step ratios. -/
theorem TreeSimulation.card_iter (S : TreeSimulation up ν L N root) (hν0 : ∀ ℓ Q, 0 ≤ ν ℓ Q)
    (hadd : ∀ ℓ < L, ∀ Q : Node ℓ,
      ν ℓ Q = ∑ J ∈ Finset.univ.filter (fun J => up ℓ J = Q), ν (ℓ + 1) J)
    {ℓ n : ℕ} (h : ℓ + n ≤ L) (t : Fin (2 ^ (N * ℓ))) (J : Node (ℓ + n)) :
    ((Finset.univ.filter fun t' => ancestorIndex N ℓ n t' = t ∧ S.A (ℓ + n) t' = J).card : ℝ) *
        ν ℓ (S.A ℓ t) =
      if upIter up ℓ n J = S.A ℓ t then 2 ^ (N * n) * ν (ℓ + n) J else 0 := by
  induction n with
  | zero =>
    show ((Finset.univ.filter fun t' : Fin (2 ^ (N * ℓ)) =>
        ancestorIndex N ℓ 0 t' = t ∧ S.A ℓ t' = J).card : ℝ) * ν ℓ (S.A ℓ t) =
      if J = S.A ℓ t then 2 ^ (N * 0) * ν ℓ J else 0
    simp only [ancestorIndex_zero]
    split_ifs with hJ
    · rw [hJ]
      have hsingle : (Finset.univ.filter fun t' => t' = t ∧ S.A ℓ t' = S.A ℓ t) = {t} := by
        ext t'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl
          exact ⟨rfl, rfl⟩
      rw [hsingle, Finset.card_singleton]
      simp
    · have hempty : (Finset.univ.filter fun t' => t' = t ∧ S.A ℓ t' = J) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 ?_
        rintro t' - ⟨rfl, h⟩
        exact hJ h.symm
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
  | succ n ih =>
    show ((Finset.univ.filter fun t' : Fin (2 ^ (N * (ℓ + n + 1))) =>
        ancestorIndex N ℓ (n + 1) t' = t ∧ S.A (ℓ + n + 1) t' = J).card : ℝ) *
          ν ℓ (S.A ℓ t) =
      if upIter up ℓ n (up (ℓ + n) J) = S.A ℓ t then 2 ^ (N * (n + 1)) * ν (ℓ + n + 1) J
        else 0
    have hℓn : ℓ + n < L := by omega
    -- Split the intervals at depth `ℓ + n + 1` according to their parents at depth `ℓ + n`.
    have hsplit : ((Finset.univ.filter fun t' : Fin (2 ^ (N * (ℓ + n + 1))) =>
        ancestorIndex N ℓ (n + 1) t' = t ∧ S.A (ℓ + n + 1) t' = J).card : ℝ) =
        ∑ s ∈ Finset.univ.filter (fun s => ancestorIndex N ℓ n s = t),
          ((Finset.univ.filter fun t' : Fin (2 ^ (N * (ℓ + n + 1))) =>
            parentIndex N (ℓ + n) t' = s ∧ S.A (ℓ + n + 1) t' = J).card : ℝ) := by
      rw [← Nat.cast_sum]
      congr 1
      rw [Finset.card_eq_sum_card_fiberwise (f := parentIndex N (ℓ + n))
        (t := Finset.univ.filter fun s => ancestorIndex N ℓ n s = t)]
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.filter_filter]
        refine congrArg Finset.card (Finset.filter_congr fun t' _ => ?_)
        rw [Finset.mem_filter] at hs
        constructor
        · rintro ⟨⟨-, hA⟩, hs'⟩
          exact ⟨hs', hA⟩
        · rintro ⟨hs', hA⟩
          exact ⟨⟨by rw [ancestorIndex_succ, hs', hs.2], hA⟩, hs'⟩
      · intro t' ht'
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht' ⊢
        rw [← ancestorIndex_succ]
        exact ht'.1
    -- One step below each interval `s` at depth `ℓ + n`.
    have hfib : ∀ s : Fin (2 ^ (N * (ℓ + n))),
        ((Finset.univ.filter fun t' : Fin (2 ^ (N * (ℓ + n + 1))) =>
          parentIndex N (ℓ + n) t' = s ∧ S.A (ℓ + n + 1) t' = J).card : ℝ) *
            ν (ℓ + n) (up (ℓ + n) J) =
          if S.A (ℓ + n) s = up (ℓ + n) J then 2 ^ N * ν (ℓ + n + 1) J else 0 := by
      intro s
      split_ifs with hs
      · rw [← hs]
        exact S.card (ℓ + n) hℓn s J hs.symm
      · have hempty : (Finset.univ.filter fun t' : Fin (2 ^ (N * (ℓ + n + 1))) =>
            parentIndex N (ℓ + n) t' = s ∧ S.A (ℓ + n + 1) t' = J) = ∅ := by
          refine Finset.filter_eq_empty_iff.2 ?_
          rintro t' - ⟨hts, htJ⟩
          apply hs
          rw [← hts, ← S.up_A (ℓ + n) hℓn t', htJ]
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
    have hsum : ((Finset.univ.filter fun t' : Fin (2 ^ (N * (ℓ + n + 1))) =>
        ancestorIndex N ℓ (n + 1) t' = t ∧ S.A (ℓ + n + 1) t' = J).card : ℝ) *
          ν (ℓ + n) (up (ℓ + n) J) =
        ((Finset.univ.filter fun s => ancestorIndex N ℓ n s = t ∧
          S.A (ℓ + n) s = up (ℓ + n) J).card : ℝ) * (2 ^ N * ν (ℓ + n + 1) J) := by
      rw [hsplit, Finset.sum_mul, Finset.sum_congr rfl fun s _ => hfib s, ← Finset.sum_filter,
        Finset.sum_const, Finset.filter_filter, nsmul_eq_mul]
    have hih := ih (by omega) (up (ℓ + n) J)
    by_cases hJpos : 0 < ν (ℓ + n + 1) J
    · -- The parent of `J` has positive mass, and the counts multiply.
      have hPpos : 0 < ν (ℓ + n) (up (ℓ + n) J) := by
        rw [hadd (ℓ + n) hℓn (up (ℓ + n) J)]
        exact lt_of_lt_of_le hJpos (Finset.single_le_sum (fun J' _ => hν0 _ J')
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
      apply mul_right_cancel₀ hPpos.ne'
      rw [mul_right_comm _ (ν ℓ (S.A ℓ t)), hsum, mul_right_comm _ (2 ^ N * ν (ℓ + n + 1) J),
        hih]
      split_ifs
      · rw [show N * (n + 1) = N * n + N by ring, pow_add]
        ring
      · ring
    · -- A node of zero mass is attached to no interval.
      have hJ0 : ν (ℓ + n + 1) J = 0 := le_antisymm (not_lt.1 hJpos) (hν0 _ J)
      have hempty : (Finset.univ.filter fun t' : Fin (2 ^ (N * (ℓ + n + 1))) =>
          ancestorIndex N ℓ (n + 1) t' = t ∧ S.A (ℓ + n + 1) t' = J) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 ?_
        rintro t' - ⟨-, htJ⟩
        have := S.pos (ℓ + n + 1) h t'
        rw [htJ] at this
        exact hJpos this
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul, hJ0, mul_zero, ite_self]

end TreeSimulation

/-! ### Dyadic intervals in `(0, 1]`

The intervals of length `2^(-M)` in `(0, 1]` are `(a 2^(-M), (a + 1) 2^(-M)]` for
`a ∈ {0, …, 2^M - 1}`; they partition `(0, 1]`. The half-open convention `(lower, upper]` is the
one used by `rectangle`. -/

section DyadicIntervals

open Set

/-- The index of the interval of length `2^(-M)` containing `y ∈ (0, 1]`, namely `⌈2^M y⌉ - 1`.
The value is truncated to `2^M - 1`, which matters only outside `(0, 1]`. -/
def cellIndex (M : ℕ) (y : ℝ) : Fin (2 ^ M) :=
  ⟨min (⌈y * 2 ^ M⌉₊ - 1) (2 ^ M - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (pow_pos (by norm_num) M) one_pos)⟩

/-- A point of the interval of index `a` has index `a`. -/
theorem cellIndex_eq_of_mem {M : ℕ} {y : ℝ} {a : Fin (2 ^ M)}
    (h : y ∈ Ioc (((a : ℕ) : ℝ) / 2 ^ M) ((((a : ℕ) : ℝ) + 1) / 2 ^ M)) :
    cellIndex M y = a := by
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  obtain ⟨h1, h2⟩ := h
  rw [div_lt_iff₀ hM] at h1
  rw [le_div_iff₀ hM] at h2
  have hceil : ⌈y * 2 ^ M⌉₊ = (a : ℕ) + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), Nat.succ_sub_one, Nat.cast_succ]
    exact ⟨h1, h2⟩
  apply Fin.ext
  simp only [cellIndex, hceil, Nat.add_sub_cancel]
  exact min_eq_left (Nat.le_sub_one_of_lt a.isLt)

/-- A point of `(0, 1]` lies in the interval of its index. -/
theorem mem_Ioc_cellIndex {M : ℕ} {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1) :
    y ∈ Ioc (((cellIndex M y : ℕ) : ℝ) / 2 ^ M) ((((cellIndex M y : ℕ) : ℝ) + 1) / 2 ^ M) := by
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  obtain ⟨hy0, hy1⟩ := hy
  have hcpos : 0 < ⌈y * 2 ^ M⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hcle : ⌈y * 2 ^ M⌉₊ ≤ 2 ^ M := by
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_of_le_one_left hM.le hy1
  have hidx : (cellIndex M y : ℕ) = ⌈y * 2 ^ M⌉₊ - 1 :=
    min_eq_left (Nat.sub_le_sub_right hcle 1)
  have hcast : ((cellIndex M y : ℕ) : ℝ) = (⌈y * 2 ^ M⌉₊ : ℝ) - 1 := by
    rw [hidx, Nat.cast_sub hcpos, Nat.cast_one]
  rw [hcast, sub_add_cancel]
  refine ⟨?_, ?_⟩
  · rw [div_lt_iff₀ hM]
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ y * 2 ^ M)
    linarith
  · rw [le_div_iff₀ hM]
    exact Nat.le_ceil _

/-- Every interval of length `2^(-M)` lies in `(0, 1]`. -/
theorem Ioc_subset_Ioc_zero_one (M : ℕ) (a : Fin (2 ^ M)) :
    Ioc (((a : ℕ) : ℝ) / 2 ^ M) ((((a : ℕ) : ℝ) + 1) / 2 ^ M) ⊆ Ioc (0 : ℝ) 1 := by
  have hM : (0 : ℝ) < 2 ^ M := by positivity
  apply Ioc_subset_Ioc (by positivity)
  rw [div_le_one hM]
  have : (a : ℕ) + 1 ≤ 2 ^ M := a.isLt
  exact_mod_cast this

/-- **Nesting of the dyadic intervals.** The interval of index `s` and length `2^(-(a + b))`
lies in the interval of index `⌊s / 2^b⌋` and length `2^(-a)`. -/
theorem Ioc_subset_Ioc_div (a b s : ℕ) :
    Ioc ((s : ℝ) / 2 ^ (a + b)) (((s : ℝ) + 1) / 2 ^ (a + b)) ⊆
      Ioc (((s / 2 ^ b : ℕ) : ℝ) / 2 ^ a) ((((s / 2 ^ b : ℕ) : ℝ) + 1) / 2 ^ a) := by
  have ha : (0 : ℝ) < 2 ^ a := by positivity
  have hb : (0 : ℝ) < 2 ^ b := by positivity
  have h1 : ((s / 2 ^ b : ℕ) : ℝ) * 2 ^ b ≤ s := by
    exact_mod_cast Nat.div_mul_le_self s (2 ^ b)
  have h2 : (s : ℝ) + 1 ≤ (((s / 2 ^ b : ℕ) : ℝ) + 1) * 2 ^ b := by
    have : s + 1 ≤ (s / 2 ^ b + 1) * 2 ^ b := by
      rw [Nat.succ_mul]
      exact Nat.succ_le_of_lt (Nat.lt_div_mul_add (pow_pos (by norm_num) b))
    exact_mod_cast this
  rw [pow_add]
  apply Ioc_subset_Ioc
  · rw [div_le_div_iff₀ ha (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1 ha.le]
  · rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith [mul_le_mul_of_nonneg_right h2 ha.le]

/-- **Ancestors of a point's interval.** If `a + b = M` and `y ∈ (0, 1]`, then `y` lies in the
interval of index `t` and length `2^(-a)` exactly when the index of its interval of length
`2^(-M)` has quotient `t` by `2^b`. -/
theorem mem_Ioc_iff_cellIndex_div {a b M : ℕ} (hM : a + b = M) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) 1)
    (t : Fin (2 ^ a)) :
    y ∈ Ioc (((t : ℕ) : ℝ) / 2 ^ a) ((((t : ℕ) : ℝ) + 1) / 2 ^ a) ↔
      (cellIndex M y : ℕ) / 2 ^ b = t := by
  subst hM
  have hmem := Ioc_subset_Ioc_div a b _ (mem_Ioc_cellIndex (M := a + b) hy)
  constructor
  · intro ht
    have hq : (cellIndex (a + b) y : ℕ) / 2 ^ b < 2 ^ a := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) b), ← pow_add]
      exact (cellIndex (a + b) y).isLt
    have e1 := cellIndex_eq_of_mem (a := ⟨_, hq⟩) hmem
    have e2 := cellIndex_eq_of_mem ht
    exact congrArg Fin.val (e1.symm.trans e2)
  · intro h
    rw [← h]
    exact hmem

end DyadicIntervals

/-! ### Realizing tree simulations by products of intervals

Given tree simulations `S i` in the factors `i = 1, …, m`, the node attached to the bottom
interval containing the `i`-th coordinate defines the map `π` from `(0, 1]^m` to products of
bottom nodes. A function `g` of these products lifts to the function `g ∘ π` on `(0, 1]^m`.
Its average over a product of constructed intervals is the average of `g` with respect to the
product of the normalized masses, and its `L^p` norm is the weighted `ℓ^p` norm of `g`. -/

section Boxes

open Set BoxIntegral Zygmund.RectangleGeometry

/-- The interval `(t 2^(-N ℓ), (t + 1) 2^(-N ℓ)]`, the `t`-th constructed interval at depth `ℓ`,
as a box in `ℝ¹`. -/
def intervalBox (N ℓ : ℕ) (t : Fin (2 ^ (N * ℓ))) : Box (Fin 1) where
  lower := fun _ => ((t : ℕ) : ℝ) / 2 ^ (N * ℓ)
  upper := fun _ => (((t : ℕ) : ℝ) + 1) / 2 ^ (N * ℓ)
  lower_lt_upper := fun _ => by
    gcongr
    exact lt_add_one _

/-- **Containment of constructed intervals.** For `N ≥ 1`, the interval of index `t` at depth
`ℓ` lies in the interval of index `t'` at depth `ℓ'` exactly when `ℓ' ≤ ℓ` and `t'` is the
ancestor `⌊t / 2^(N (ℓ - ℓ'))⌋` of `t`. -/
theorem coe_intervalBox_subset_iff {N : ℕ} (hN : 1 ≤ N) {ℓ ℓ' : ℕ} (t : Fin (2 ^ (N * ℓ)))
    (t' : Fin (2 ^ (N * ℓ'))) :
    (intervalBox N ℓ t : Set (Fin 1 → ℝ)) ⊆ intervalBox N ℓ' t' ↔
      ℓ' ≤ ℓ ∧ (t : ℕ) / 2 ^ (N * (ℓ - ℓ')) = t' := by
  rw [Box.coe_subset_coe, Box.le_iff_bounds]
  simp only [intervalBox, Pi.le_def, forall_const]
  have hA : (0 : ℝ) < 2 ^ (N * ℓ) := by positivity
  have hB : (0 : ℝ) < 2 ^ (N * ℓ') := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    -- Comparing the lengths gives `2^(-N ℓ) ≤ 2^(-N ℓ')`, hence `ℓ' ≤ ℓ`.
    have hlen : 1 / (2 : ℝ) ^ (N * ℓ) ≤ 1 / 2 ^ (N * ℓ') := by
      rw [add_div] at h2
      rw [add_div] at h2
      linarith
    rw [one_div_le_one_div hA hB, pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hlen
    have hle : ℓ' ≤ ℓ := Nat.le_of_mul_le_mul_left hlen hN
    refine ⟨hle, ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_sub_cancel_left]
    have hP : (0 : ℝ) < 2 ^ (N * k) := by positivity
    have hsplit : (2 : ℝ) ^ (N * (ℓ' + k)) = 2 ^ (N * ℓ') * 2 ^ (N * k) := by
      rw [Nat.mul_add, pow_add]
    rw [hsplit] at h1 h2
    rw [div_le_div_iff₀ hB (by positivity)] at h1
    rw [div_le_div_iff₀ (by positivity) hB] at h2
    have h1' : ((t' : ℕ) : ℝ) * 2 ^ (N * k) ≤ (t : ℕ) := by
      refine le_of_mul_le_mul_right ?_ hB
      linarith
    have h2' : ((t : ℕ) : ℝ) + 1 ≤ (((t' : ℕ) : ℝ) + 1) * 2 ^ (N * k) := by
      refine le_of_mul_le_mul_right ?_ hB
      linarith
    have n1 : (t' : ℕ) * 2 ^ (N * k) ≤ t := by exact_mod_cast h1'
    have n2 : (t : ℕ) + 1 ≤ ((t' : ℕ) + 1) * 2 ^ (N * k) := by exact_mod_cast h2'
    exact Nat.div_eq_of_lt_le n1 n2
  · rintro ⟨hle, hdiv⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_sub_cancel_left] at hdiv
    have hsub := Ioc_subset_Ioc_div (N * ℓ') (N * k) t
    rw [hdiv, ← Nat.mul_add] at hsub
    have hlt : ((t : ℕ) : ℝ) / 2 ^ (N * (ℓ' + k)) < (((t : ℕ) : ℝ) + 1) / 2 ^ (N * (ℓ' + k)) := by
      gcongr
      exact lt_add_one _
    obtain ⟨h1, h2⟩ := (Ioc_subset_Ioc_iff hlt).1 hsub
    exact ⟨h2, h1⟩

/-- **Strict containment lowers the depth.** For `N ≥ 1`, if the interval of index `t` at depth
`ℓ` lies strictly inside the interval of index `t'` at depth `ℓ'`, then `ℓ' < ℓ`. -/
theorem lt_of_coe_intervalBox_ssubset {N : ℕ} (hN : 1 ≤ N) {ℓ ℓ' : ℕ} (t : Fin (2 ^ (N * ℓ)))
    (t' : Fin (2 ^ (N * ℓ')))
    (h : (intervalBox N ℓ t : Set (Fin 1 → ℝ)) ⊂ intervalBox N ℓ' t') : ℓ' < ℓ := by
  obtain ⟨hle, hdiv⟩ := (coe_intervalBox_subset_iff hN t t').1 h.1
  refine lt_of_le_of_ne hle fun heq => ?_
  subst heq
  rw [Nat.sub_self, Nat.mul_zero, pow_zero, Nat.div_one] at hdiv
  have : t = t' := Fin.ext hdiv
  subst this
  exact ssubset_irrefl _ h

end Boxes

/-! ### Proportions of bottom intervals -/

section Ancestors

variable {Node : ℕ → Type*}

/-- The ancestor at depth `ℓ` of a node at depth `L = ℓ + n`. -/
def upTo (up : ∀ ℓ, Node (ℓ + 1) → Node ℓ) {ℓ n L : ℕ} (h : ℓ + n = L) (J : Node L) :
    Node ℓ :=
  upIter up ℓ n (cast (congrArg Node h.symm) J)

variable [∀ ℓ, DecidableEq (Node ℓ)] [∀ ℓ, Fintype (Node ℓ)]
  {up : ∀ ℓ, Node (ℓ + 1) → Node ℓ} {ν : ∀ ℓ, Node ℓ → ℝ} {L N : ℕ} {root : Node 0}

/-- **Proportion of bottom intervals attached to a node.** Let `L = ℓ + n`. Among the
`2^(N n)` intervals at depth `L` inside the interval `t` at depth `ℓ`, the proportion attached
to the node `J` at depth `L` is `ν(J) / ν(A ℓ t)` if `J` lies below `A ℓ t`, and zero
otherwise. This is the one-factor case of the ratio `μ^i(J^i) / μ^i(I^i)` in the proof of the
corollary. -/
theorem TreeSimulation.card_div_two_pow (S : TreeSimulation up ν L N root)
    (hν0 : ∀ ℓ Q, 0 ≤ ν ℓ Q)
    (hadd : ∀ ℓ < L, ∀ Q : Node ℓ,
      ν ℓ Q = ∑ J ∈ Finset.univ.filter (fun J => up ℓ J = Q), ν (ℓ + 1) J)
    {ℓ n : ℕ} (hL : ℓ + n = L) (t : Fin (2 ^ (N * ℓ))) (J : Node L) :
    ((Finset.univ.filter fun s : Fin (2 ^ (N * L)) =>
        (s : ℕ) / 2 ^ (N * n) = t ∧ S.A L s = J).card : ℝ) / 2 ^ (N * n) =
      if upTo up hL J = S.A ℓ t then ν L J / ν ℓ (S.A ℓ t) else 0 := by
  subst hL
  have hpos := S.pos ℓ (by omega) t
  have h := S.card_iter hν0 hadd le_rfl t J
  have hfilter : (Finset.univ.filter fun s : Fin (2 ^ (N * (ℓ + n))) =>
      (s : ℕ) / 2 ^ (N * n) = t ∧ S.A (ℓ + n) s = J) =
      Finset.univ.filter fun s => ancestorIndex N ℓ n s = t ∧ S.A (ℓ + n) s = J := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, ancestorIndex]
  have hup : upTo up rfl J = upIter up ℓ n J := rfl
  rw [hfilter, hup]
  split_ifs at h ⊢ with hJ
  · rw [div_eq_div_iff (by positivity) hpos.ne']
    linarith
  · have hc : ((Finset.univ.filter fun s =>
        ancestorIndex N ℓ n s = t ∧ S.A (ℓ + n) s = J).card : ℝ) = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hpos.ne'
    rw [hc, zero_div]

end Ancestors

/-! ### Lebesgue measure of rectangles -/

section RectangleVolume

open Set MeasureTheory Zygmund.RectangleGeometry

variable {m : ℕ} {d : Fin m → ℕ}

/-- A rectangle is the product of its scalar sides, the scalar coordinates being listed through
`finSigmaFinEquiv`. -/
theorem rectangle_eq_pi (R : Rectangle d) :
    rectangle R = Set.pi univ fun k =>
      Ioc ((R ((finSigmaFinEquiv (n := d)).symm k).1).lower ((finSigmaFinEquiv (n := d)).symm k).2)
        ((R ((finSigmaFinEquiv (n := d)).symm k).1).upper ((finSigmaFinEquiv (n := d)).symm k).2) := by
  ext x
  simp only [rectangle, mem_ofPred_eq, mem_pi, mem_univ, true_implies, mem_Ioc]
  constructor
  · intro h k
    have := h ((finSigmaFinEquiv (n := d)).symm k).1 ((finSigmaFinEquiv (n := d)).symm k).2
    rwa [Sigma.eta, Equiv.apply_symm_apply] at this
  · intro h i j
    have := h (finSigmaFinEquiv ⟨i, j⟩)
    rwa [Equiv.symm_apply_apply] at this

theorem measurableSet_rectangle (R : Rectangle d) : MeasurableSet (rectangle R) := by
  rw [rectangle_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- The Lebesgue measure of a rectangle is the product of its side lengths. -/
theorem volume_rectangle (R : Rectangle d) :
    volume (rectangle R) = ∏ i, ∏ j, ENNReal.ofReal ((R i).upper j - (R i).lower j) := by
  rw [rectangle_eq_pi, Real.volume_pi_Ioc]
  rw [← Fintype.prod_sigma
    (fun p : Σ i, Fin (d i) => ENNReal.ofReal ((R p.1).upper p.2 - (R p.1).lower p.2))]
  exact Fintype.prod_equiv (finSigmaFinEquiv (n := d)).symm
    (fun k => ENNReal.ofReal
      ((R ((finSigmaFinEquiv (n := d)).symm k).1).upper ((finSigmaFinEquiv (n := d)).symm k).2 -
        (R ((finSigmaFinEquiv (n := d)).symm k).1).lower ((finSigmaFinEquiv (n := d)).symm k).2))
    (fun p : Σ i, Fin (d i) => ENNReal.ofReal ((R p.1).upper p.2 - (R p.1).lower p.2))
    fun _ => rfl

end RectangleVolume

section Realization

open Set MeasureTheory BoxIntegral Zygmund.RectangleGeometry

/-- Dimensions of a product of `m` intervals. -/
abbrev intervalDims (m : ℕ) : Fin m → ℕ := fun _ => 1

/-- The scalar coordinate of the `i`-th interval factor of `ℝ^m`. -/
def factorCoord {m : ℕ} (i : Fin m) : Fin (∑ i, intervalDims m i) :=
  finSigmaFinEquiv ⟨i, 0⟩

/-- The product `∏_i (t_i 2^(-N ℓ_i), (t_i + 1) 2^(-N ℓ_i)]` of constructed intervals. -/
def simRect {m : ℕ} (N : ℕ) (ℓ : Fin m → ℕ) (t : ∀ i, Fin (2 ^ (N * ℓ i))) :
    Rectangle (intervalDims m) :=
  fun i => intervalBox N (ℓ i) (t i)

/-- The unit cube `(0, 1]^m`. -/
def unitCube (m : ℕ) : Set (Point (intervalDims m)) :=
  {x | ∀ i, x (factorCoord i) ∈ Ioc (0 : ℝ) 1}

theorem mem_rectangle_simRect {m N : ℕ} {ℓ : Fin m → ℕ} {t : ∀ i, Fin (2 ^ (N * ℓ i))}
    {x : Point (intervalDims m)} :
    x ∈ rectangle (simRect N ℓ t) ↔ ∀ i, x (factorCoord i) ∈
      Ioc (((t i : ℕ) : ℝ) / 2 ^ (N * ℓ i)) ((((t i : ℕ) : ℝ) + 1) / 2 ^ (N * ℓ i)) := by
  simp only [rectangle, simRect, intervalBox, mem_ofPred_eq, mem_Ioc, factorCoord]
  constructor
  · intro h i
    exact h i 0
  · intro h i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact h i

/-- The Lebesgue measure of a product of constructed intervals. -/
theorem volume_rectangle_simRect {m N : ℕ} (ℓ : Fin m → ℕ) (t : ∀ i, Fin (2 ^ (N * ℓ i))) :
    volume (rectangle (simRect N ℓ t)) = ENNReal.ofReal (∏ i, 1 / (2 : ℝ) ^ (N * ℓ i)) := by
  rw [volume_rectangle, ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_unique]
  simp only [simRect, intervalBox]
  congr 1
  ring

variable {m L N : ℕ}

/-- **Membership in a product of constructed intervals.** If `ℓ_i + n_i = L`, a point lies in
the product of the intervals `t_i` at depths `ℓ_i` exactly when it lies in `(0, 1]^m` and the
index of its `i`-th bottom interval (at depth `L`) has ancestor `t_i`. -/
theorem mem_rectangle_simRect_iff {ℓ n : Fin m → ℕ} (hL : ∀ i, ℓ i + n i = L)
    (t : ∀ i, Fin (2 ^ (N * ℓ i))) (x : Point (intervalDims m)) :
    x ∈ rectangle (simRect N ℓ t) ↔
      x ∈ unitCube m ∧ ∀ i, (cellIndex (N * L) (x (factorCoord i)) : ℕ) / 2 ^ (N * n i) = t i := by
  rw [mem_rectangle_simRect]
  have hM : ∀ i, N * ℓ i + N * n i = N * L := fun i => by rw [← Nat.mul_add, hL i]
  constructor
  · intro h
    have hU : x ∈ unitCube m := fun i => Ioc_subset_Ioc_zero_one _ (t i) (h i)
    exact ⟨hU, fun i => (mem_Ioc_iff_cellIndex_div (hM i) (hU i) (t i)).1 (h i)⟩
  · rintro ⟨hU, h⟩ i
    exact (mem_Ioc_iff_cellIndex_div (hM i) (hU i) (t i)).2 (h i)

/-- Membership in a product of bottom intervals. -/
theorem mem_rectangle_simRect_bottom_iff (s : Fin m → Fin (2 ^ (N * L)))
    (x : Point (intervalDims m)) :
    x ∈ rectangle (simRect N (fun _ => L) s) ↔
      x ∈ unitCube m ∧ ∀ i, cellIndex (N * L) (x (factorCoord i)) = s i := by
  rw [mem_rectangle_simRect_iff (n := fun _ => 0) (fun _ => Nat.add_zero L)]
  simp only [Nat.mul_zero, pow_zero, Nat.div_one, Fin.val_inj]

/-- A product of constructed intervals is the disjoint union of the products of bottom intervals
below it. -/
theorem rectangle_simRect_eq_biUnion {ℓ n : Fin m → ℕ} (hL : ∀ i, ℓ i + n i = L)
    (t : ∀ i, Fin (2 ^ (N * ℓ i))) :
    rectangle (simRect N ℓ t) = ⋃ s ∈ Finset.univ.filter (fun s : Fin m → Fin (2 ^ (N * L)) =>
      ∀ i, (s i : ℕ) / 2 ^ (N * n i) = t i), rectangle (simRect N (fun _ => L) s) := by
  ext x
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop,
    mem_rectangle_simRect_iff hL, mem_rectangle_simRect_bottom_iff]
  constructor
  · rintro ⟨hU, h⟩
    exact ⟨fun i => cellIndex (N * L) (x (factorCoord i)), h, hU, fun _ => rfl⟩
  · rintro ⟨s, hs, hU, h⟩
    refine ⟨hU, fun i => ?_⟩
    rw [h i]
    exact hs i

theorem pairwiseDisjoint_rectangle_simRect_bottom (T : Finset (Fin m → Fin (2 ^ (N * L)))) :
    (T : Set (Fin m → Fin (2 ^ (N * L)))).PairwiseDisjoint
      fun s => rectangle (simRect N (fun _ => L) s) := by
  intro s _ s' _ hss'
  change Disjoint (rectangle _) (rectangle _)
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_rectangle_simRect_bottom_iff] at hx hx'
  exact hss' (funext fun i => (hx.2 i).symm.trans (hx'.2 i))

variable {Node : Fin m → ℕ → Type*} [∀ i ℓ, DecidableEq (Node i ℓ)]
  {up : ∀ i ℓ, Node i (ℓ + 1) → Node i ℓ} {ν : ∀ i ℓ, Node i ℓ → ℝ} {root : ∀ i, Node i 0}

/-- **The lifted function `g ∘ π`.** On `(0, 1]^m`, the value of `g` at the nodes attached to
the bottom intervals (at depth `L`) containing the coordinates; zero outside `(0, 1]^m`. -/
def simLift (S : ∀ i, TreeSimulation (up i) (ν i) L N (root i)) (g : (∀ i, Node i L) → ℝ) :
    Point (intervalDims m) → ℝ :=
  (unitCube m).indicator fun x => g fun i => (S i).A L (cellIndex (N * L) (x (factorCoord i)))

/-- On a product of bottom intervals the lift is constant. -/
theorem setLIntegral_simLift_bottom (S : ∀ i, TreeSimulation (up i) (ν i) L N (root i))
    (g : (∀ i, Node i L) → ℝ) (s : Fin m → Fin (2 ^ (N * L))) :
    ∫⁻ y in rectangle (simRect N (fun _ => L) s), ENNReal.ofReal |simLift S g y| =
      ENNReal.ofReal |g fun i => (S i).A L (s i)| *
        volume (rectangle (simRect N (fun _ => L) s)) := by
  have h : EqOn (fun y => ENNReal.ofReal |simLift S g y|)
      (fun _ => ENNReal.ofReal |g fun i => (S i).A L (s i)|)
      (rectangle (simRect N (fun _ => L) s)) := by
    intro y hy
    rw [mem_rectangle_simRect_bottom_iff] at hy
    simp only [simLift, Set.indicator_of_mem hy.1, hy.2]
  rw [setLIntegral_congr_fun (measurableSet_rectangle _) h, setLIntegral_const]

variable [∀ i ℓ, Fintype (Node i ℓ)]

/-- **Averages of the lift.** Let `ℓ_i + n_i = L`. The average of `|g ∘ π|`
over the product of the constructed intervals `t_i` at depths `ℓ_i` is the average of `|g|`
with respect to the product of the normalized masses below the attached nodes `A ℓ_i t_i`:
`⟨|g ∘ π|⟩_{Ĩ} = ∑_J |g(J)| ∏_i ν(J_i) / ν(A ℓ_i t_i)`, the sum over the `J` below `I`. -/
theorem setLIntegral_simLift_div_volume (S : ∀ i, TreeSimulation (up i) (ν i) L N (root i))
    (hν0 : ∀ i ℓ Q, 0 ≤ ν i ℓ Q)
    (hadd : ∀ i, ∀ ℓ < L, ∀ Q : Node i ℓ,
      ν i ℓ Q = ∑ J ∈ Finset.univ.filter (fun J => up i ℓ J = Q), ν i (ℓ + 1) J)
    (g : (∀ i, Node i L) → ℝ) {ℓ n : Fin m → ℕ} (hL : ∀ i, ℓ i + n i = L)
    (t : ∀ i, Fin (2 ^ (N * ℓ i))) :
    (∫⁻ y in rectangle (simRect N ℓ t), ENNReal.ofReal |simLift S g y|) /
        volume (rectangle (simRect N ℓ t)) =
      ENNReal.ofReal (∑ J, |g J| * ∏ i,
        if upTo (up i) (hL i) (J i) = (S i).A (ℓ i) (t i) then
          ν i L (J i) / ν i (ℓ i) ((S i).A (ℓ i) (t i)) else 0) := by
  set T := Finset.univ.filter (fun s : Fin m → Fin (2 ^ (N * L)) =>
    ∀ i, (s i : ℕ) / 2 ^ (N * n i) = t i) with hT
  -- The integral is the sum over the bottom boxes below `Ĩ`.
  have hint : ∫⁻ y in rectangle (simRect N ℓ t), ENNReal.ofReal |simLift S g y| =
      ENNReal.ofReal (∑ s ∈ T, |g fun i => (S i).A L (s i)| *
        ∏ _i : Fin m, 1 / (2 : ℝ) ^ (N * L)) := by
    rw [rectangle_simRect_eq_biUnion hL t, lintegral_biUnion_finset
      (pairwiseDisjoint_rectangle_simRect_bottom _) (fun _ _ => measurableSet_rectangle _)]
    rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => by positivity)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [setLIntegral_simLift_bottom, volume_rectangle_simRect, ENNReal.ofReal_mul (abs_nonneg _)]
  have hvol_pos : 0 < ∏ i, 1 / (2 : ℝ) ^ (N * ℓ i) := Finset.prod_pos fun i _ => by positivity
  rw [hint, volume_rectangle_simRect, ← ENNReal.ofReal_div_of_pos hvol_pos]
  congr 1
  -- The ratio of the volumes of a bottom box and of `Ĩ`.
  have hratio : (∏ _i : Fin m, 1 / (2 : ℝ) ^ (N * L)) / ∏ i, 1 / (2 : ℝ) ^ (N * ℓ i) =
      ∏ i, 1 / (2 : ℝ) ^ (N * n i) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hL i, Nat.mul_add, pow_add]
    field_simp
  -- The number of bottom boxes below `Ĩ` attached to `J` is the product of the factor counts.
  have hcount : ∀ J : ∀ i, Node i L,
      ((T.filter fun s => (fun i => (S i).A L (s i)) = J).card : ℝ) =
        ∏ i, ((Finset.univ.filter fun s : Fin (2 ^ (N * L)) =>
          (s : ℕ) / 2 ^ (N * n i) = t i ∧ (S i).A L s = J i).card : ℝ) := by
    intro J
    have hset : (T.filter fun s => (fun i => (S i).A L (s i)) = J) =
        Fintype.piFinset fun i => Finset.univ.filter fun s : Fin (2 ^ (N * L)) =>
          (s : ℕ) / 2 ^ (N * n i) = t i ∧ (S i).A L s = J i := by
      ext s
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        funext_iff, forall_and]
    rw [hset, Fintype.card_piFinset, Nat.cast_prod]
  -- Group the bottom boxes according to the attached product of nodes.
  have hfib : ∑ s ∈ T, |g fun i => (S i).A L (s i)| =
      ∑ J, ((T.filter fun s => (fun i => (S i).A L (s i)) = J).card : ℝ) * |g J| := by
    rw [← Finset.sum_fiberwise T (fun s i => (S i).A L (s i))]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2], Finset.sum_const,
      nsmul_eq_mul]
  rw [← Finset.sum_mul, mul_div_assoc, hratio, hfib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [hcount J, mul_comm _ |g J|, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← div_eq_mul_one_div]
  exact (S i).card_div_two_pow (hν0 i) (hadd i) (hL i) (t i) (J i)

/-- **Norm of the lift.** For `p > 0`, `‖g ∘ π‖_p^p` is the `p`-th power sum
of `|g|` with respect to the product of the normalized masses `ν(J_i) / ν(root_i)`, over the
products `J` of nodes below the roots. -/
theorem lintegral_simLift_rpow (S : ∀ i, TreeSimulation (up i) (ν i) L N (root i))
    (hν0 : ∀ i ℓ Q, 0 ≤ ν i ℓ Q)
    (hadd : ∀ i, ∀ ℓ < L, ∀ Q : Node i ℓ,
      ν i ℓ Q = ∑ J ∈ Finset.univ.filter (fun J => up i ℓ J = Q), ν i (ℓ + 1) J)
    (g : (∀ i, Node i L) → ℝ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ y, ENNReal.ofReal (|simLift S g y| ^ p) =
      ENNReal.ofReal (∑ J, |g J| ^ p * ∏ i,
        if upTo (up i) (zero_add L) (J i) = root i then ν i L (J i) / ν i 0 (root i) else 0) := by
  let t0 : Fin m → Fin (2 ^ (N * 0)) := fun _ => ⟨0, pow_pos (by norm_num) _⟩
  -- `(0, 1]^m` is the product of the constructed intervals at depth zero.
  have hU : unitCube m = rectangle (simRect N (fun _ => 0) t0) := by
    ext x
    rw [mem_rectangle_simRect]
    simp [unitCube, t0]
  have hpt : ∀ y, ENNReal.ofReal (|simLift S g y| ^ p) =
      (unitCube m).indicator (fun y => ENNReal.ofReal |simLift S (fun J => |g J| ^ p) y|) y := by
    intro y
    by_cases hy : y ∈ unitCube m
    · simp only [simLift, Set.indicator_of_mem hy,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    · simp only [simLift, Set.indicator_of_notMem hy, abs_zero, Real.zero_rpow hp.ne',
        ENNReal.ofReal_zero]
  rw [lintegral_congr hpt, lintegral_indicator (hU ▸ measurableSet_rectangle _), hU]
  have havg := setLIntegral_simLift_div_volume S hν0 hadd (fun J => |g J| ^ p)
    (ℓ := fun _ => 0) (n := fun _ => L) (fun _ => zero_add L) t0
  rw [volume_rectangle_simRect] at havg
  simp only [Nat.mul_zero, pow_zero, div_one, Finset.prod_const_one, ENNReal.ofReal_one] at havg
  rw [havg]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [(S i).A_zero]

/-- The norm of the lift when each factor has the single root `root i` at depth zero. -/
theorem lintegral_simLift_rpow_of_root (S : ∀ i, TreeSimulation (up i) (ν i) L N (root i))
    (hν0 : ∀ i ℓ Q, 0 ≤ ν i ℓ Q)
    (hadd : ∀ i, ∀ ℓ < L, ∀ Q : Node i ℓ,
      ν i ℓ Q = ∑ J ∈ Finset.univ.filter (fun J => up i ℓ J = Q), ν i (ℓ + 1) J)
    (hroot : ∀ i (Q : Node i 0), Q = root i) (g : (∀ i, Node i L) → ℝ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ y, ENNReal.ofReal (|simLift S g y| ^ p) =
      ENNReal.ofReal (∑ J, |g J| ^ p * ∏ i, ν i L (J i) / ν i 0 (root i)) := by
  rw [lintegral_simLift_rpow S hν0 hadd g hp]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun i _ => ite_eq_left (hroot i _)

/-- The norm identity with the power taken in `[0, ∞]`. -/
theorem lintegral_simLift_ofReal_rpow (S : ∀ i, TreeSimulation (up i) (ν i) L N (root i))
    (hν0 : ∀ i ℓ Q, 0 ≤ ν i ℓ Q)
    (hadd : ∀ i, ∀ ℓ < L, ∀ Q : Node i ℓ,
      ν i ℓ Q = ∑ J ∈ Finset.univ.filter (fun J => up i ℓ J = Q), ν i (ℓ + 1) J)
    (g : (∀ i, Node i L) → ℝ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ y, ENNReal.ofReal |simLift S g y| ^ p =
      ENNReal.ofReal (∑ J, |g J| ^ p * ∏ i,
        if upTo (up i) (zero_add L) (J i) = root i then ν i L (J i) / ν i 0 (root i) else 0) := by
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  exact lintegral_simLift_rpow S hν0 hadd g hp

end Realization

end

end Zygmund.DyadicFamilies.HalfOpen.Measures
