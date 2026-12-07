module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Algebra.BigOperators.Field

/-!
# Dyadic probability vectors and limits of finite averages

The product-measure maximal estimate uses two elementary approximation facts
to “approximate each vector of child ratios by dyadic probability vectors
with the same support”.

* `exists_dyadic_approx`: a probability vector `w` on a finite index set is the limit of
  probability vectors `q n` whose entries are integer multiples of a power `2^{-N}` and which
  vanish exactly where `w` vanishes. Positive entries are rounded down to multiples of
  `2^{-(n+n₀)}`, with `n₀` so large that every positive entry keeps at least one unit; the
  rounding error, a nonnegative multiple of `2^{-(n+n₀)}`, is added to one fixed positive
  entry. Zero entries (children of zero mass) stay zero.
* Finite sums, weighted averages `∑_{i∈S} g(i) a_i / ∑_{i∈S} a_i`, their maxima over finitely
  many index sets, and `ℓ^p`-type expressions `(∑ |G_i|^p a_i)^{1/p}` depend continuously on
  finitely many convergent coordinates. In the coordinates are the masses
  `μ_n(J)`, `J ∈ 𝒬`; the averages are `⟨f⟩_I^{μ_n}` over rectangles of positive limiting mass,
  and the maximal function on `J` is the maximum of finitely many such averages.
* `prod_eq_zero_iff_of_forall_eq_zero_iff`: products of vectors with the same zero set have the
  same zero set, so the positive-mass rectangles are the same for every `n`.
* `exists_dyadic_tree_approx`: additive weights on a finite tree of dyadic cubes are limits of
  additive weights with the same root weights and zero set whose child ratios lie in `2^{-N} ℕ`
  for one `N`; the weights are multiplied out from the root (`treeWeightsOfRatios`).
* `finiteMaximal_inequality_of_tendsto`: an `L^p` bound for the maximum of finitely many
  weighted averages (`finiteMaximal`) with respect to weights `wn n` passes to their limit `w`
  when the zero set is unchanged.
-/

open Filter Topology

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Measures

noncomputable section

section DyadicApproximation

variable {ι : Type*} [Fintype ι]

/-- Dyadic rounding from below: `⌊2^M x⌋ / 2^M → x` as `M → ∞`, for `x ≥ 0`. -/
theorem tendsto_dyadic_floor {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun M : ℕ => (⌊(2 : ℝ) ^ M * x⌋₊ : ℝ) / 2 ^ M) atTop (𝓝 x) := by
  have h2 : Tendsto (fun M : ℕ => (2 : ℝ) ^ M) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  refine ((tendsto_nat_floor_mul_div_atTop hx).comp h2).congr fun M => ?_
  simp only [Function.comp_apply, mul_comm x]

/-- A nonnegative real number which is an integer is a natural number. -/
theorem exists_nat_eq_of_int_eq {x : ℝ} {k : ℤ} (hk : x = k) (hx : 0 ≤ x) :
    ∃ c : ℕ, x = c := by
  have hk0 : 0 ≤ k := by
    rw [hk] at hx
    exact_mod_cast hx
  refine ⟨k.toNat, ?_⟩
  rw [hk]
  exact_mod_cast (Int.toNat_of_nonneg hk0).symm

/-- **Dyadic probability vectors with the same support.** Every probability vector `w` on a
finite index set is the limit of probability vectors `q n` with entries in `2^{-N} ℕ` for some
`N` (depending on `n`), and with `q n i = 0` exactly when `w i = 0`. -/
theorem exists_dyadic_approx {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∃ q : ℕ → ι → ℝ,
      (∀ n i, 0 ≤ q n i) ∧ (∀ n i, q n i = 0 ↔ w i = 0) ∧ (∀ n, ∑ i, q n i = 1) ∧
      (∀ n, ∃ N : ℕ, ∀ i, ∃ c : ℕ, (2 : ℝ) ^ N * q n i = c) ∧
      Tendsto q atTop (𝓝 w) := by
  classical
  -- An entry of positive mass; it absorbs the rounding error.
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, 0 < w i₀ := by
    by_contra h
    push Not at h
    have : ∑ i, w i ≤ 0 := Finset.sum_nonpos fun i _ => h i
    linarith
  -- A scale at which every positive entry contains at least one dyadic unit.
  have hscale : ∀ i, ∃ n : ℕ, 0 < w i → 1 ≤ (2 : ℝ) ^ n * w i := by
    intro i
    by_cases hi : 0 < w i
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w i)⁻¹ one_lt_two
      refine ⟨n, fun _ => ?_⟩
      have h := mul_lt_mul_of_pos_right hn hi
      rw [inv_mul_cancel₀ hi.ne'] at h
      exact h.le
    · exact ⟨0, fun h => absurd h hi⟩
  choose n₁ hn₁ using hscale
  set n₀ := Finset.univ.sup n₁ with hn₀
  -- Rounding down to the dyadic grid `2^{-M} ℤ`.
  set r : ℕ → ι → ℝ := fun M j => (⌊(2 : ℝ) ^ M * w j⌋₊ : ℝ) / 2 ^ M with hr
  have hr_nonneg : ∀ M j, 0 ≤ r M j := fun M j => by positivity
  have hr_le : ∀ M j, r M j ≤ w j := by
    intro M j
    simp only [hr]
    rw [div_le_iff₀ (by positivity)]
    calc (⌊(2 : ℝ) ^ M * w j⌋₊ : ℝ) ≤ (2 : ℝ) ^ M * w j :=
          Nat.floor_le (mul_nonneg (by positivity) (hw0 j))
      _ = w j * 2 ^ M := mul_comm _ _
  have hr_pos : ∀ M j, n₀ ≤ M → 0 < w j → 0 < r M j := by
    intro M j hM hj
    have h2 : (2 : ℝ) ^ n₁ j ≤ 2 ^ M :=
      pow_le_pow_right₀ one_le_two ((Finset.le_sup (Finset.mem_univ j)).trans hM)
    have h1 : (1 : ℝ) ≤ 2 ^ M * w j :=
      (hn₁ j hj).trans (mul_le_mul_of_nonneg_right h2 (hw0 j))
    have hfl : 1 ≤ ⌊(2 : ℝ) ^ M * w j⌋₊ := Nat.le_floor (by exact_mod_cast h1)
    have : (1 : ℝ) ≤ ⌊(2 : ℝ) ^ M * w j⌋₊ := by exact_mod_cast hfl
    simp only [hr]
    exact div_pos (by linarith) (by positivity)
  have hr_zero : ∀ M j, w j = 0 → r M j = 0 := by
    intro M j hj
    simp [hr, hj]
  have hr_lim : ∀ j, Tendsto (fun n => r (n + n₀) j) atTop (𝓝 (w j)) := fun j =>
    (tendsto_dyadic_floor (hw0 j)).comp (tendsto_add_atTop_nat n₀)
  -- The approximating vectors.
  set s := Finset.univ.erase i₀ with hs
  set q : ℕ → ι → ℝ := fun n i =>
    if i = i₀ then 1 - ∑ j ∈ s, r (n + n₀) j else r (n + n₀) i with hq
  have hw_erase : 1 - ∑ j ∈ s, w j = w i₀ := by
    have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀)
    rw [hw1] at this
    linarith
  have hq₀ : ∀ n, q n i₀ = 1 - ∑ j ∈ s, r (n + n₀) j := fun n => by simp [hq]
  have hq₁ : ∀ n i, i ≠ i₀ → q n i = r (n + n₀) i := fun n i hi => by simp [hq, hi]
  have hq₀_pos : ∀ n, 0 < q n i₀ := by
    intro n
    rw [hq₀]
    have : ∑ j ∈ s, r (n + n₀) j ≤ ∑ j ∈ s, w j := Finset.sum_le_sum fun j _ => hr_le _ j
    linarith
  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i
    by_cases hi : i = i₀
    · subst hi
      exact (hq₀_pos n).le
    · rw [hq₁ n i hi]
      exact hr_nonneg _ _
  · intro n i
    by_cases hi : i = i₀
    · subst hi
      exact ⟨fun h => absurd h (hq₀_pos n).ne', fun h => absurd h hi₀.ne'⟩
    · rw [hq₁ n i hi]
      refine ⟨fun h => ?_, hr_zero _ i⟩
      by_contra hw
      have := hr_pos (n + n₀) i (Nat.le_add_left _ _) (lt_of_le_of_ne (hw0 i) (Ne.symm hw))
      exact this.ne' h
  · intro n
    rw [← Finset.add_sum_erase Finset.univ (q n) (Finset.mem_univ i₀), hq₀]
    have : ∑ j ∈ s, q n j = ∑ j ∈ s, r (n + n₀) j :=
      Finset.sum_congr rfl fun j hj => hq₁ n j (Finset.ne_of_mem_erase hj)
    rw [← hs, this]
    ring
  · intro n
    refine ⟨n + n₀, fun i => ?_⟩
    have hpow : (2 : ℝ) ^ (n + n₀) ≠ 0 := by positivity
    by_cases hi : i = i₀
    · subst hi
      obtain ⟨c, hc⟩ := exists_nat_eq_of_int_eq
        (x := (2 : ℝ) ^ (n + n₀) * q n i)
        (k := 2 ^ (n + n₀) - ∑ j ∈ s, (⌊(2 : ℝ) ^ (n + n₀) * w j⌋₊ : ℤ))
        (by
          rw [hq₀, mul_sub, mul_one, Finset.mul_sum]
          push_cast
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hr]
          field_simp)
        (mul_nonneg (by positivity) (hq₀_pos n).le)
      exact ⟨c, hc⟩
    · refine ⟨⌊(2 : ℝ) ^ (n + n₀) * w i⌋₊, ?_⟩
      rw [hq₁ n i hi]
      simp only [hr]
      field_simp
  · refine tendsto_pi_nhds.2 fun i => ?_
    by_cases hi : i = i₀
    · subst hi
      rw [← hw_erase]
      refine (tendsto_const_nhds.sub (tendsto_finsetSum s fun j _ => hr_lim j)).congr
        fun n => ?_
      rw [hq₀]
    · exact (hr_lim i).congr fun n => (hq₁ n i hi).symm

/-- **Dyadic approximation of child ratios.** For nonnegative masses `v_i` of positive total,
the ratios `v_i / ∑_j v_j` are the limit of dyadic probability vectors vanishing exactly where
`v` vanishes. In the corollary, `v` is the vector of child masses `μ^i(J)`, `J ∈ ch(Q)`, of a
cube `Q` of positive mass. -/
theorem exists_dyadic_approx_ratio {v : ι → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv : 0 < ∑ i, v i) :
    ∃ q : ℕ → ι → ℝ,
      (∀ n i, 0 ≤ q n i) ∧ (∀ n i, q n i = 0 ↔ v i = 0) ∧ (∀ n, ∑ i, q n i = 1) ∧
      (∀ n, ∃ N : ℕ, ∀ i, ∃ c : ℕ, (2 : ℝ) ^ N * q n i = c) ∧
      Tendsto q atTop (𝓝 fun i => v i / ∑ j, v j) := by
  obtain ⟨q, h0, hsupp, h1, hdy, hlim⟩ := exists_dyadic_approx
    (w := fun i => v i / ∑ j, v j) (fun i => div_nonneg (hv0 i) hv.le)
    (by rw [← Finset.sum_div, div_self hv.ne'])
  refine ⟨q, h0, fun n i => ?_, h1, hdy, hlim⟩
  rw [hsupp n i, div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right hv.ne', Or.inl⟩

end DyadicApproximation

section CommonLevel

/-- A multiple of `2^{-N}` is a multiple of `2^{-N'}` whenever `N ≤ N'`. -/
theorem exists_nat_two_pow_mul_eq_of_le {x : ℝ} {N N' : ℕ} (hN : N ≤ N') {c : ℕ}
    (hc : (2 : ℝ) ^ N * x = c) : ∃ c' : ℕ, (2 : ℝ) ^ N' * x = c' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  refine ⟨2 ^ k * c, ?_⟩
  rw [pow_add, mul_comm ((2 : ℝ) ^ N), mul_assoc, hc]
  push_cast
  ring

/-- **A common dyadic level.** Finitely many vectors, each with entries in `2^{-N_k} ℕ`, all
have entries in `2^{-N} ℕ` for a single `N`. The proof of the corollary uses one `N` for the
child ratios of all cubes `Q`. -/
theorem exists_common_dyadic_level {κ : Type*} [Fintype κ] {ι : κ → Type*}
    {q : (k : κ) → ι k → ℝ} (h : ∀ k, ∃ N : ℕ, ∀ i, ∃ c : ℕ, (2 : ℝ) ^ N * q k i = c) :
    ∃ N : ℕ, ∀ k i, ∃ c : ℕ, (2 : ℝ) ^ N * q k i = c := by
  choose N hN using h
  refine ⟨Finset.univ.sup N, fun k i => ?_⟩
  obtain ⟨c, hc⟩ := hN k i
  exact exists_nat_two_pow_mul_eq_of_le (Finset.le_sup (Finset.mem_univ k)) hc

end CommonLevel

section FiniteLimits

variable {α ι κ : Type*} {l : Filter α}

/-- Finite sums `∑_{i∈S} G_n(i) a_n(i)` converge when every coordinate converges. -/
theorem tendsto_sum_mul_of_tendsto {G a : α → ι → ℝ} {g b : ι → ℝ} (S : Finset ι)
    (hG : ∀ i ∈ S, Tendsto (fun n => G n i) l (𝓝 (g i)))
    (ha : ∀ i ∈ S, Tendsto (fun n => a n i) l (𝓝 (b i))) :
    Tendsto (fun n => ∑ i ∈ S, G n i * a n i) l (𝓝 (∑ i ∈ S, g i * b i)) :=
  tendsto_finsetSum S fun i hi => (hG i hi).mul (ha i hi)

/-- **Convergence of weighted averages.** If the masses `a_n(i)` converge to `b(i)` and the
total limiting mass of `S` is nonzero, the averages `∑_{i∈S} g(i) a_n(i) / ∑_{i∈S} a_n(i)`
converge to the corresponding average for `b`. -/
theorem tendsto_average_of_tendsto {a : α → ι → ℝ} {b : ι → ℝ} (g : ι → ℝ) (S : Finset ι)
    (ha : ∀ i ∈ S, Tendsto (fun n => a n i) l (𝓝 (b i))) (hb : ∑ i ∈ S, b i ≠ 0) :
    Tendsto (fun n => (∑ i ∈ S, g i * a n i) / ∑ i ∈ S, a n i) l
      (𝓝 ((∑ i ∈ S, g i * b i) / ∑ i ∈ S, b i)) := by
  have hnum : Tendsto (fun n => ∑ i ∈ S, g i * a n i) l (𝓝 (∑ i ∈ S, g i * b i)) :=
    tendsto_sum_mul_of_tendsto (G := fun _ i => g i) S (fun i _ => tendsto_const_nhds) ha
  have hden : Tendsto (fun n => ∑ i ∈ S, a n i) l (𝓝 (∑ i ∈ S, b i)) :=
    tendsto_finsetSum S ha
  exact hnum.div hden hb

/-- **Convergence of a maximum of finitely many averages.** For a nonempty finite family of
index sets `S k`, `k ∈ T`, each of nonzero limiting mass, the maximum over `k ∈ T` of the
averages of `g` over `S k` converges to the maximum of the limiting averages. -/
theorem tendsto_sup'_average_of_tendsto {a : α → ι → ℝ} {b : ι → ℝ} (g : ι → ℝ)
    (T : Finset κ) (hT : T.Nonempty) (S : κ → Finset ι)
    (ha : ∀ i, Tendsto (fun n => a n i) l (𝓝 (b i))) (hb : ∀ k ∈ T, ∑ i ∈ S k, b i ≠ 0) :
    Tendsto (fun n => T.sup' hT fun k => (∑ i ∈ S k, g i * a n i) / ∑ i ∈ S k, a n i) l
      (𝓝 (T.sup' hT fun k => (∑ i ∈ S k, g i * b i) / ∑ i ∈ S k, b i)) :=
  Filter.Tendsto.finset_sup'_nhds_apply hT fun k hk =>
    tendsto_average_of_tendsto g (S k) (fun i _ => ha i) (hb k hk)

/-- **Convergence of `ℓ^p`-type sums.** For `0 < p`, the quantities
`(∑_{i∈S} |G_n(i)|^p a_n(i))^{1/p}` converge when every coordinate converges. -/
theorem tendsto_sum_rpow_mul_of_tendsto {G a : α → ι → ℝ} {g b : ι → ℝ} (S : Finset ι)
    {p : ℝ} (hp : 0 < p)
    (hG : ∀ i ∈ S, Tendsto (fun n => G n i) l (𝓝 (g i)))
    (ha : ∀ i ∈ S, Tendsto (fun n => a n i) l (𝓝 (b i))) :
    Tendsto (fun n => (∑ i ∈ S, |G n i| ^ p * a n i) ^ (1 / p)) l
      (𝓝 ((∑ i ∈ S, |g i| ^ p * b i) ^ (1 / p))) := by
  refine Tendsto.rpow_const ?_ (Or.inr (by positivity))
  exact tendsto_sum_mul_of_tendsto S
    (fun i hi => ((hG i hi).abs).rpow_const (Or.inr hp.le)) ha

/-- Products of two families with the same zero set have the same zero set. In the
corollary: a rectangle has positive `μ_n`-mass exactly when it has positive `μ`-mass. -/
theorem prod_eq_zero_iff_of_forall_eq_zero_iff {S : Finset ι} {q w : ι → ℝ}
    (h : ∀ i ∈ S, q i = 0 ↔ w i = 0) :
    ∏ i ∈ S, q i = 0 ↔ ∏ i ∈ S, w i = 0 := by
  simp only [Finset.prod_eq_zero_iff]
  exact ⟨fun ⟨i, hi, hq⟩ => ⟨i, hi, (h i hi).1 hq⟩, fun ⟨i, hi, hw⟩ => ⟨i, hi, (h i hi).2 hw⟩⟩

/-- Products of finitely many convergent coordinates converge. In the corollary: the product
masses `μ_n(J) = ∏_i μ_n^i(J^i)` converge to `μ(J)`. -/
theorem tendsto_prod_of_tendsto {a : α → ι → ℝ} {b : ι → ℝ} (S : Finset ι)
    (ha : ∀ i ∈ S, Tendsto (fun n => a n i) l (𝓝 (b i))) :
    Tendsto (fun n => ∏ i ∈ S, a n i) l (𝓝 (∏ i ∈ S, b i)) :=
  tendsto_finsetProd S ha

end FiniteLimits

section TreeWeights

variable {Node : ℕ → Type*}

/-- Weights on the levels of a tree, determined by the weights `ν₀` of the root level and the
ratios `r ℓ J` of the weight of a node `J` of level `ℓ + 1` to the weight of its parent
`up ℓ J`. -/
def treeWeightsOfRatios (up : ∀ ℓ, Node (ℓ + 1) → Node ℓ) (ν₀ : Node 0 → ℝ)
    (r : ∀ ℓ, Node (ℓ + 1) → ℝ) : ∀ ℓ, Node ℓ → ℝ
  | 0 => ν₀
  | ℓ + 1 => fun J => treeWeightsOfRatios up ν₀ r ℓ (up ℓ J) * r ℓ J

theorem treeWeightsOfRatios_zero (up : ∀ ℓ, Node (ℓ + 1) → Node ℓ) (ν₀ : Node 0 → ℝ)
    (r : ∀ ℓ, Node (ℓ + 1) → ℝ) : treeWeightsOfRatios up ν₀ r 0 = ν₀ := rfl

theorem treeWeightsOfRatios_succ (up : ∀ ℓ, Node (ℓ + 1) → Node ℓ) (ν₀ : Node 0 → ℝ)
    (r : ∀ ℓ, Node (ℓ + 1) → ℝ) (ℓ : ℕ) (J : Node (ℓ + 1)) :
    treeWeightsOfRatios up ν₀ r (ℓ + 1) J = treeWeightsOfRatios up ν₀ r ℓ (up ℓ J) * r ℓ J :=
  rfl

end TreeWeights

section TreeApproximation

variable {Node : ℕ → Type*} [∀ ℓ, Fintype (Node ℓ)] [∀ ℓ, DecidableEq (Node ℓ)]

/-- An additive nonnegative weight vanishes on every child of a node of zero weight. -/
theorem eq_zero_of_parent_eq_zero (up : ∀ ℓ, Node (ℓ + 1) → Node ℓ) (ν : ∀ ℓ, Node ℓ → ℝ)
    {ℓ : ℕ} (hν0 : ∀ J : Node (ℓ + 1), 0 ≤ ν (ℓ + 1) J) (J : Node (ℓ + 1))
    (hadd : ν ℓ (up ℓ J) = ∑ J' ∈ Finset.univ.filter (fun J' => up ℓ J' = up ℓ J), ν (ℓ + 1) J')
    (h : ν ℓ (up ℓ J) = 0) : ν (ℓ + 1) J = 0 := by
  refine le_antisymm ?_ (hν0 J)
  calc ν (ℓ + 1) J
      ≤ ∑ J' ∈ Finset.univ.filter (fun J' => up ℓ J' = up ℓ J), ν (ℓ + 1) J' :=
        Finset.single_le_sum (fun J' _ => hν0 J') (by simp)
    _ = 0 := by rw [← hadd, h]

/-- **Dyadic approximation of tree weights with the same zero set.** Let `ν` be nonnegative
weights on the levels `0, …, L` of a finite tree (`up ℓ J` is the parent of a node `J` of level
`ℓ + 1`), additive in the sense that each node of level `ℓ < L` carries the total weight of its
children. Then `ν` is the limit of additive nonnegative weights `ν' n` with the same root
weights and the same zero set, whose child-to-parent ratios at positive-weight parents all lie in
`2^{-N} ℕ` for a single `N` (depending on `n`).

The construction is the one of the product-measure maximal estimate: the ratios of the children of
each positive-weight node are approximated by dyadic probability vectors with the same support
(`exists_dyadic_approx_ratio`), and the weights are multiplied out from the root. -/
theorem exists_dyadic_tree_approx (up : ∀ ℓ, Node (ℓ + 1) → Node ℓ) (ν : ∀ ℓ, Node ℓ → ℝ)
    (L : ℕ) (hν0 : ∀ ℓ Q, 0 ≤ ν ℓ Q)
    (hadd : ∀ ℓ < L, ∀ Q : Node ℓ,
      ν ℓ Q = ∑ J ∈ Finset.univ.filter (fun J => up ℓ J = Q), ν (ℓ + 1) J) :
    ∃ ν' : ℕ → ∀ ℓ, Node ℓ → ℝ,
      (∀ n ℓ Q, 0 ≤ ν' n ℓ Q) ∧
      (∀ n, ∀ ℓ < L, ∀ Q : Node ℓ,
        ν' n ℓ Q = ∑ J ∈ Finset.univ.filter (fun J => up ℓ J = Q), ν' n (ℓ + 1) J) ∧
      (∀ n Q, ν' n 0 Q = ν 0 Q) ∧
      (∀ n, ∀ ℓ ≤ L, ∀ Q, ν' n ℓ Q = 0 ↔ ν ℓ Q = 0) ∧
      (∀ n, ∃ N : ℕ, ∀ ℓ < L, ∀ J : Node (ℓ + 1), 0 < ν' n ℓ (up ℓ J) →
        ∃ c : ℕ, (2 : ℝ) ^ N * ν' n (ℓ + 1) J = c * ν' n ℓ (up ℓ J)) ∧
      (∀ ℓ ≤ L, ∀ Q, Tendsto (fun n => ν' n ℓ Q) atTop (𝓝 (ν ℓ Q))) := by
  -- The child masses of `Q`, extended by zero to all nodes of the next level.
  set v : ∀ ℓ, Node ℓ → Node (ℓ + 1) → ℝ := fun ℓ Q J => if up ℓ J = Q then ν (ℓ + 1) J else 0
    with hv
  have hv_sum : ∀ ℓ (Q : Node ℓ),
      ∑ J, v ℓ Q J = ∑ J ∈ Finset.univ.filter (fun J => up ℓ J = Q), ν (ℓ + 1) J := by
    intro ℓ Q
    rw [Finset.sum_filter]
  have hv_self : ∀ ℓ (J : Node (ℓ + 1)), v ℓ (up ℓ J) J = ν (ℓ + 1) J := by
    intro ℓ J
    simp [hv]
  -- Dyadic approximations of the child ratios of every node of positive total child mass.
  have hex : ∀ ℓ (Q : Node ℓ), ∃ q : ℕ → Node (ℓ + 1) → ℝ,
      (∀ n J, 0 ≤ q n J) ∧ (∀ n, ∃ N : ℕ, ∀ J, ∃ c : ℕ, (2 : ℝ) ^ N * q n J = c) ∧
      (0 < ∑ J, v ℓ Q J →
        (∀ n J, q n J = 0 ↔ v ℓ Q J = 0) ∧ (∀ n, ∑ J, q n J = 1) ∧
        Tendsto q atTop (𝓝 fun J => v ℓ Q J / ∑ J', v ℓ Q J')) := by
    intro ℓ Q
    by_cases hpos : 0 < ∑ J, v ℓ Q J
    · obtain ⟨q, h0, hsupp, h1, hdy, hlim⟩ :=
        exists_dyadic_approx_ratio (v := v ℓ Q)
          (fun J => by simp only [hv]; split_ifs <;> simp [hν0]) hpos
      exact ⟨q, h0, hdy, fun _ => ⟨hsupp, h1, hlim⟩⟩
    · exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ => ⟨0, fun _ => ⟨0, by simp⟩⟩,
        fun h => absurd h hpos⟩
  choose q hq0 hqdy hqpos using hex
  -- The approximating weights: multiply the approximate ratios out from the root.
  set ν' : ℕ → ∀ ℓ, Node ℓ → ℝ := fun n =>
    treeWeightsOfRatios up (ν 0) (fun ℓ J => q ℓ (up ℓ J) n J) with hν'
  have hν'_succ : ∀ n ℓ (J : Node (ℓ + 1)),
      ν' n (ℓ + 1) J = ν' n ℓ (up ℓ J) * q ℓ (up ℓ J) n J := fun _ _ _ => rfl
  have hpos_of : ∀ ℓ < L, ∀ Q : Node ℓ, 0 < ν ℓ Q → 0 < ∑ J, v ℓ Q J := by
    intro ℓ hℓ Q hQ
    rw [hv_sum, ← hadd ℓ hℓ Q]
    exact hQ
  have hnonneg : ∀ n ℓ Q, 0 ≤ ν' n ℓ Q := by
    intro n ℓ
    induction ℓ with
    | zero => exact hν0 0
    | succ ℓ ih =>
      intro J
      rw [hν'_succ]
      exact mul_nonneg (ih _) (hq0 _ _ _ _)
  have hzero : ∀ n, ∀ ℓ ≤ L, ∀ Q, ν' n ℓ Q = 0 ↔ ν ℓ Q = 0 := by
    intro n ℓ
    induction ℓ with
    | zero => exact fun _ _ => Iff.rfl
    | succ ℓ ih =>
      intro hℓ J
      have hℓ' : ℓ < L := hℓ
      rw [hν'_succ]
      rcases (hν0 ℓ (up ℓ J)).eq_or_lt with h | h
      · have h' := (ih hℓ'.le (up ℓ J)).2 h.symm
        rw [h', zero_mul]
        exact ⟨fun _ => eq_zero_of_parent_eq_zero up ν (hν0 (ℓ + 1)) J (hadd ℓ hℓ' _) h.symm,
          fun _ => rfl⟩
      · have hne : ν' n ℓ (up ℓ J) ≠ 0 := fun h0 => h.ne' ((ih hℓ'.le _).1 h0)
        rw [mul_eq_zero, or_iff_right hne, ((hqpos ℓ (up ℓ J) (hpos_of ℓ hℓ' _ h)).1 n J),
          hv_self]
  refine ⟨ν', hnonneg, ?_, fun _ _ => rfl, hzero, ?_, ?_⟩
  · -- Additivity: the approximate ratios of the children of a positive-weight node sum to one.
    intro n ℓ hℓ Q
    have hsum : ∑ J ∈ Finset.univ.filter (fun J => up ℓ J = Q), ν' n (ℓ + 1) J =
        ν' n ℓ Q * ∑ J ∈ Finset.univ.filter (fun J => up ℓ J = Q), q ℓ Q n J := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ => ?_
      rw [hν'_succ, (Finset.mem_filter.1 hJ).2]
    rw [hsum]
    rcases (hν0 ℓ Q).eq_or_lt with h | h
    · rw [(hzero n ℓ hℓ.le Q).2 h.symm, zero_mul]
    · obtain ⟨hsupp, h1, -⟩ := hqpos ℓ Q (hpos_of ℓ hℓ Q h)
      have hfilter : ∑ J ∈ Finset.univ.filter (fun J => up ℓ J = Q), q ℓ Q n J =
          ∑ J, q ℓ Q n J := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun J _ => ?_
        split_ifs with hJ
        · rfl
        · exact ((hsupp n J).2 (by simp [hv, hJ])).symm
      rw [hfilter, h1, mul_one]
  · -- One dyadic level for the finitely many ratio vectors of levels `ℓ < L`.
    intro n
    obtain ⟨N, hN⟩ := exists_common_dyadic_level (κ := Σ ℓ : Fin L, Node ℓ)
      (ι := fun k => Node (k.1.1 + 1)) (q := fun k J => q k.1.1 k.2 n J)
      (fun k => hqdy k.1.1 k.2 n)
    refine ⟨N, fun ℓ hℓ J _ => ?_⟩
    obtain ⟨c, hc⟩ := hN ⟨⟨ℓ, hℓ⟩, up ℓ J⟩ J
    refine ⟨c, ?_⟩
    rw [hν'_succ, ← hc]
    ring
  · -- Convergence, level by level from the root.
    intro ℓ
    induction ℓ with
    | zero => exact fun _ Q => tendsto_const_nhds
    | succ ℓ ih =>
      intro hℓ J
      have hℓ' : ℓ < L := hℓ
      simp only [hν'_succ]
      rcases (hν0 ℓ (up ℓ J)).eq_or_lt with h | h
      · have h0 : ∀ n, ν' n ℓ (up ℓ J) = 0 := fun n => (hzero n ℓ hℓ'.le _).2 h.symm
        simp only [h0, zero_mul]
        rw [eq_zero_of_parent_eq_zero up ν (hν0 (ℓ + 1)) J (hadd ℓ hℓ' _) h.symm]
        exact tendsto_const_nhds
      · have hlim := (hqpos ℓ (up ℓ J) (hpos_of ℓ hℓ' _ h)).2.2
        have hJ : Tendsto (fun n => q ℓ (up ℓ J) n J) atTop
            (𝓝 (v ℓ (up ℓ J) J / ∑ J', v ℓ (up ℓ J) J')) :=
          (continuous_apply J).continuousAt.tendsto.comp hlim
        have heq : ν ℓ (up ℓ J) * (v ℓ (up ℓ J) J / ∑ J', v ℓ (up ℓ J) J') = ν (ℓ + 1) J := by
          rw [hv_self, hv_sum, ← hadd ℓ hℓ' _]
          field_simp
        rw [← heq]
        exact (ih hℓ'.le _).mul hJ

end TreeApproximation

open scoped NNReal

section FiniteMaximal

variable {ι κ : Type*}

/-- The average `∑_{i∈S} g(i) w(i) / ∑_{i∈S} w(i)` of `g` over `S` with respect to the weights
`w`; it is zero when `S` has zero weight. -/
def finiteAverage (w : ι → ℝ≥0) (S : Finset ι) (g : ι → ℝ≥0) : ℝ≥0 :=
  (∑ i ∈ S, g i * w i) / ∑ i ∈ S, w i

/-- The largest average of `g` over the sets `S k`, `k ∈ T`, containing `j` (zero if there is
none). -/
def finiteMaximal [DecidableEq ι] (w : ι → ℝ≥0) (T : Finset κ) (S : κ → Finset ι)
    (g : ι → ℝ≥0) (j : ι) : ℝ≥0 :=
  (T.filter fun k => j ∈ S k).sup fun k => finiteAverage w (S k) g

/-- Averages converge when the weights converge and keep their zero set. On a set of positive
limiting weight this is `tendsto_average_of_tendsto`; on a set of zero weight all the averages
vanish. -/
theorem tendsto_finiteAverage {w : ι → ℝ≥0} {wn : ℕ → ι → ℝ≥0} (S : Finset ι) (g : ι → ℝ≥0)
    (hlim : ∀ i, Tendsto (fun n => wn n i) atTop (𝓝 (w i)))
    (hzero : ∀ n i, wn n i = 0 ↔ w i = 0) :
    Tendsto (fun n => finiteAverage (wn n) S g) atTop (𝓝 (finiteAverage w S g)) := by
  by_cases hS : ∑ i ∈ S, w i = 0
  · have hw : ∀ i ∈ S, w i = 0 := (Finset.sum_eq_zero_iff).1 hS
    have hwn : ∀ n, finiteAverage (wn n) S g = finiteAverage w S g := by
      intro n
      have h1 : ∑ i ∈ S, wn n i = 0 :=
        Finset.sum_eq_zero fun i hi => (hzero n i).2 (hw i hi)
      simp only [finiteAverage, h1, hS, div_zero]
    simp only [hwn]
    exact tendsto_const_nhds
  · rw [← NNReal.tendsto_coe]
    simp only [finiteAverage, NNReal.coe_div, NNReal.coe_sum, NNReal.coe_mul]
    exact tendsto_average_of_tendsto (fun i => (g i : ℝ)) S
      (fun i _ => NNReal.tendsto_coe.2 (hlim i)) (by exact_mod_cast hS)

/-- The finite maximal function converges when the weights converge and keep their zero set:
it is the maximum of finitely many convergent averages. -/
theorem tendsto_finiteMaximal [DecidableEq ι] {w : ι → ℝ≥0} {wn : ℕ → ι → ℝ≥0} (T : Finset κ)
    (S : κ → Finset ι) (g : ι → ℝ≥0)
    (hlim : ∀ i, Tendsto (fun n => wn n i) atTop (𝓝 (w i)))
    (hzero : ∀ n i, wn n i = 0 ↔ w i = 0) (j : ι) :
    Tendsto (fun n => finiteMaximal (wn n) T S g j) atTop (𝓝 (finiteMaximal w T S g j)) :=
  Filter.Tendsto.finset_sup_nhds_apply fun k _ => tendsto_finiteAverage (S k) g hlim hzero

/-- **Passage of a finite weighted maximal inequality to the limit.** If the weights `wn n`
converge to `w` and have the same zero set, an `L^p` bound with constant `B` for the finite
maximal function with respect to every `wn n` gives the same bound with respect to `w`. In the
corollary, `wn n` are the dyadic product masses `μ_n(J)`, `J ∈ 𝒬`. -/
theorem finiteMaximal_inequality_of_tendsto [Fintype ι] [DecidableEq ι] (T : Finset κ)
    (S : κ → Finset ι) (g : ι → ℝ≥0) {p : ℝ} (hp : 0 < p) (B : ℝ≥0) (w : ι → ℝ≥0)
    (wn : ℕ → ι → ℝ≥0)
    (hlim : ∀ i, Tendsto (fun n => wn n i) atTop (𝓝 (w i)))
    (hzero : ∀ n i, wn n i = 0 ↔ w i = 0)
    (hn : ∀ n, ∑ j, finiteMaximal (wn n) T S g j ^ p * wn n j ≤
      B ^ p * ∑ j, g j ^ p * wn n j) :
    ∑ j, finiteMaximal w T S g j ^ p * w j ≤ B ^ p * ∑ j, g j ^ p * w j := by
  have hrpow := NNReal.continuous_rpow_const hp.le
  have hleft : Tendsto (fun n => ∑ j, finiteMaximal (wn n) T S g j ^ p * wn n j) atTop
      (𝓝 (∑ j, finiteMaximal w T S g j ^ p * w j)) :=
    tendsto_finsetSum _ fun j _ =>
      ((hrpow.tendsto _).comp (tendsto_finiteMaximal T S g hlim hzero j)).mul (hlim j)
  have hright : Tendsto (fun n => B ^ p * ∑ j, g j ^ p * wn n j) atTop
      (𝓝 (B ^ p * ∑ j, g j ^ p * w j)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (hlim j))
  exact le_of_tendsto_of_tendsto' hleft hright hn

end FiniteMaximal

end

end Zygmund.DyadicFamilies.HalfOpen.Measures
