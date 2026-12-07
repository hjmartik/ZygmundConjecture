module

public import Zygmund.Endpoint.Specification.Statements

/-!
# The shifted dyadic grids

For `τ ∈ {0, 1, 2}^d`, standing for the shift `a = τ/3 ∈ {0, 1/3, 2/3}^d`, the cubes
`2^k ([0,1)^d + z + (-1)^k a)`, `k ∈ ℤ`, `z ∈ ℤ^d`, used in the proof of
the dyadic covering at a prescribed scale form a dyadic grid, with either boundary convention.

The argument is coordinatewise. In one scalar coordinate with shift `t ∈ {0, 1, 2}`, the
lower endpoints at scale `k` form the coset `2^k (ℤ + (-1)^k t/3)` of `2^k ℤ`. The shifts at
consecutive scales differ by
`2^{k+1} (-1)^{k+1} t/3 - 2^k (-1)^k t/3 = -2^k (-1)^k t ∈ 2^k ℤ`,
so an endpoint at a coarser scale is an endpoint at every finer scale. Two intervals of
length `L` with endpoints in one coset of `L ℤ` coincide or are disjoint, and an interval of
length `L` and an interval whose endpoints lie in the same coset are disjoint or nested.
-/

open BoxIntegral Set

@[expose] public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry

/-! ## Cosets of `L ℤ` on the line -/

/-- If `b - a ∈ L ℤ` and `b < a + L`, then `b ≤ a`. -/
theorem le_of_sub_eq_intCast_mul {L a b : ℝ} {n : ℤ} (hL : 0 < L) (h : b - a = n * L)
    (hlt : b < a + L) : b ≤ a := by
  have hn : (n : ℝ) < 1 := by
    by_contra hn
    push Not at hn
    nlinarith
  have hn' : n ≤ 0 := by
    have : n < 1 := by exact_mod_cast hn
    omega
  have : (n : ℝ) ≤ 0 := by exact_mod_cast hn'
  nlinarith

/-- Two points of one coset of `L ℤ` at distance less than `L` coincide. -/
theorem eq_of_sub_eq_intCast_mul {L a b : ℝ} {n : ℤ} (hL : 0 < L) (h : b - a = n * L)
    (h₁ : b < a + L) (h₂ : a < b + L) : a = b := by
  have h' : a - b = ((-n : ℤ) : ℝ) * L := by push_cast; linarith
  exact le_antisymm (le_of_sub_eq_intCast_mul hL h' h₂) (le_of_sub_eq_intCast_mul hL h h₁)

/-- The intervals from `a` to `a + L` and from `b` to `c`, with `b, c ∈ a + L ℤ`, are
separated or nested: `a + L ≤ b`, or `c ≤ a`, or `b ≤ a` and `a + L ≤ c`. -/
theorem separated_or_nested {L a b c : ℝ} (hL : 0 < L) (hb : ∃ n : ℤ, b - a = n * L)
    (hc : ∃ n : ℤ, c - a = n * L) :
    a + L ≤ b ∨ c ≤ a ∨ (b ≤ a ∧ a + L ≤ c) := by
  obtain ⟨n, hn⟩ := hb
  obtain ⟨n', hn'⟩ := hc
  by_cases h₁ : a + L ≤ b
  · exact Or.inl h₁
  by_cases h₂ : c ≤ a
  · exact Or.inr (Or.inl h₂)
  push Not at h₁ h₂
  refine Or.inr (Or.inr ⟨le_of_sub_eq_intCast_mul hL hn h₁, ?_⟩)
  by_contra h₃
  push Not at h₃
  have := le_of_sub_eq_intCast_mul hL hn' h₃
  linarith

/-- Every real number lies in an interval `(L(z + c), L(z + c) + L]`, `z ∈ ℤ`. -/
theorem exists_intCast_Ioc {L : ℝ} (hL : 0 < L) (c x : ℝ) :
    ∃ z : ℤ, L * ((z : ℝ) + c) < x ∧ x ≤ L * ((z : ℝ) + c) + L := by
  have hL0 : L ≠ 0 := hL.ne'
  have hx : L * (x / L) = x := by field_simp
  refine ⟨⌈x / L - c⌉ - 1, ?_, ?_⟩
  · have h := Int.ceil_lt_add_one (x / L - c)
    have := mul_lt_mul_of_pos_left
      (show ((⌈x / L - c⌉ - 1 : ℤ) : ℝ) + c < x / L by push_cast; linarith) hL
    linarith
  · have h := Int.le_ceil (x / L - c)
    have := mul_le_mul_of_nonneg_left
      (show x / L ≤ ((⌈x / L - c⌉ - 1 : ℤ) : ℝ) + c + 1 by push_cast; linarith) hL.le
    rw [mul_add_one] at this
    linarith

/-- Every real number lies in an interval `[L(z + c), L(z + c) + L)`, `z ∈ ℤ`. -/
theorem exists_intCast_Ico {L : ℝ} (hL : 0 < L) (c x : ℝ) :
    ∃ z : ℤ, L * ((z : ℝ) + c) ≤ x ∧ x < L * ((z : ℝ) + c) + L := by
  have hL0 : L ≠ 0 := hL.ne'
  have hx : L * (x / L) = x := by field_simp
  refine ⟨⌊x / L - c⌋, ?_, ?_⟩
  · have h := Int.floor_le (x / L - c)
    have := mul_le_mul_of_nonneg_left
      (show ((⌊x / L - c⌋ : ℤ) : ℝ) + c ≤ x / L by linarith) hL.le
    linarith
  · have h := Int.lt_floor_add_one (x / L - c)
    have := mul_lt_mul_of_pos_left
      (show x / L < ((⌊x / L - c⌋ : ℤ) : ℝ) + c + 1 by linarith) hL
    rw [mul_add_one] at this
    linarith

/-! ## The endpoint lattices `2^k (ℤ + (-1)^k t/3)` -/

theorem neg_one_zpow_eq_one_or_eq_neg_one (k : ℤ) :
    (-1 : ℝ) ^ k = 1 ∨ (-1 : ℝ) ^ k = -1 := by
  rcases Int.even_or_odd k with h | h
  · exact Or.inl h.neg_one_zpow
  · exact Or.inr h.neg_one_zpow

/-- Consecutive scales: an endpoint `2^{k+1} (z + (-1)^{k+1} t/3)` is an endpoint
`2^k (z' + (-1)^k t/3)`, because the two shifts differ by `-2^k (-1)^k t ∈ 2^k ℤ`. -/
theorem shifted_endpoint_succ (k z : ℤ) (t : ℕ) :
    ∃ z' : ℤ, (2 : ℝ) ^ (k + 1) * ((z : ℝ) + (-1 : ℝ) ^ (k + 1) * (t : ℝ) / 3) =
      (2 : ℝ) ^ k * ((z' : ℝ) + (-1 : ℝ) ^ k * (t : ℝ) / 3) := by
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  rcases neg_one_zpow_eq_one_or_eq_neg_one k with h | h
  · refine ⟨2 * z - t, ?_⟩
    rw [h]
    push_cast
    ring
  · refine ⟨2 * z + t, ?_⟩
    rw [h]
    push_cast
    ring

/-- An endpoint at scale `l` is an endpoint at every scale `k ≤ l`. -/
theorem shifted_endpoint_mono {k l : ℤ} (hkl : k ≤ l) (z : ℤ) (t : ℕ) :
    ∃ z' : ℤ, (2 : ℝ) ^ l * ((z : ℝ) + (-1 : ℝ) ^ l * (t : ℝ) / 3) =
      (2 : ℝ) ^ k * ((z' : ℝ) + (-1 : ℝ) ^ k * (t : ℝ) / 3) := by
  obtain ⟨p, rfl⟩ := Int.le.dest hkl
  clear hkl
  induction p generalizing z with
  | zero => exact ⟨z, by simp⟩
  | succ p ih =>
    obtain ⟨z₁, hz₁⟩ := shifted_endpoint_succ (k + p) z t
    obtain ⟨z₂, hz₂⟩ := ih z₁
    refine ⟨z₂, ?_⟩
    rw [show k + ((p + 1 : ℕ) : ℤ) = k + p + 1 by push_cast; ring, hz₁, hz₂]

/-! ## Shifted cubes -/

section ShiftedCubes

variable {d : ℕ} {tau : Fin d → Fin 3}

theorem shiftedCubes_upper {k : ℤ} {Q : Box (Fin d)} (hQ : Q ∈ shiftedCubes tau k)
    (j : Fin d) : Q.upper j = Q.lower j + 2 ^ k := by
  obtain ⟨z, hz⟩ := hQ
  exact (hz j).2

/-- For cubes at scales `k ≤ l` with the same shift, the endpoints of the coarser cube lie in
the coset of `2^k ℤ` containing the lower endpoint of the finer cube. -/
theorem shiftedCubes_coset {k l : ℤ} (hkl : k ≤ l) {Q R : Box (Fin d)}
    (hQ : Q ∈ shiftedCubes tau k) (hR : R ∈ shiftedCubes tau l) (j : Fin d) :
    (∃ n : ℤ, R.lower j - Q.lower j = n * 2 ^ k) ∧
      ∃ n : ℤ, R.upper j - Q.lower j = n * 2 ^ k := by
  obtain ⟨z, hz⟩ := hQ
  obtain ⟨z', hz'⟩ := hR
  obtain ⟨z'', hz''⟩ := shifted_endpoint_mono hkl (z' j) (tau j).val
  obtain ⟨p, rfl⟩ := Int.le.dest hkl
  have h2 : (2 : ℝ) ^ (k + p) = ((2 ^ p : ℤ) : ℝ) * 2 ^ k := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, mul_comm]
    push_cast
    rfl
  have hlow : R.lower j - Q.lower j = ((z'' - z j : ℤ) : ℝ) * 2 ^ k := by
    rw [(hz' j).1, hz'', (hz j).1]
    push_cast
    ring
  refine ⟨⟨_, hlow⟩, ⟨z'' - z j + 2 ^ p, ?_⟩⟩
  rw [(hz' j).2, add_sub_right_comm, hlow, h2]
  push_cast
  ring

/-- Shifted cubes at scales `k ≤ l` with the same shift are disjoint or nested, for the
`(lower, upper]` and the `[lower, upper)` conventions. -/
theorem shiftedCubes_disjoint_or_subset {k l : ℤ} (hkl : k ≤ l) {Q R : Box (Fin d)}
    (hQ : Q ∈ shiftedCubes tau k) (hR : R ∈ shiftedCubes tau l) :
    (Disjoint (Q : Set (Fin d → ℝ)) R ∨ (Q : Set (Fin d → ℝ)) ⊆ R) ∧
      (Disjoint (cubeIco Q) (cubeIco R) ∨ cubeIco Q ⊆ cubeIco R) := by
  have hside := shiftedCubes_upper hQ
  have key : ∀ j, Q.lower j + 2 ^ k ≤ R.lower j ∨ R.upper j ≤ Q.lower j ∨
      (R.lower j ≤ Q.lower j ∧ Q.lower j + 2 ^ k ≤ R.upper j) := fun j =>
    separated_or_nested (zpow_pos two_pos k) (shiftedCubes_coset hkl hQ hR j).1
      (shiftedCubes_coset hkl hQ hR j).2
  by_cases hsep : ∃ j, Q.lower j + 2 ^ k ≤ R.lower j ∨ R.upper j ≤ Q.lower j
  · obtain ⟨j, hj⟩ := hsep
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · rw [Set.disjoint_left]
      intro x hxQ hxR
      rw [Box.mem_coe, Box.mem_def] at hxQ hxR
      have h1 := hxQ j
      have h2 := hxR j
      rw [mem_Ioc] at h1 h2
      rcases hj with hj | hj <;> linarith [h1.1, h1.2, h2.1, h2.2, hside j]
    · rw [Set.disjoint_left]
      intro x hxQ hxR
      have h1 : Q.lower j ≤ x j ∧ x j < Q.upper j := hxQ j
      have h2 : R.lower j ≤ x j ∧ x j < R.upper j := hxR j
      rcases hj with hj | hj <;> linarith [h1.1, h1.2, h2.1, h2.2, hside j]
  · push Not at hsep
    have hnest : ∀ j, R.lower j ≤ Q.lower j ∧ Q.lower j + 2 ^ k ≤ R.upper j := fun j =>
      ((key j).resolve_left (not_le.2 (hsep j).1)).resolve_left (not_le.2 (hsep j).2)
    refine ⟨Or.inr ?_, Or.inr ?_⟩
    · intro x hx
      rw [Box.mem_coe, Box.mem_def] at hx ⊢
      intro j
      have h1 := hx j
      rw [mem_Ioc] at h1 ⊢
      constructor <;> linarith [h1.1, h1.2, (hnest j).1, (hnest j).2, hside j]
    · intro x hx
      show ∀ j, R.lower j ≤ x j ∧ x j < R.upper j
      intro j
      have h1 : Q.lower j ≤ x j ∧ x j < Q.upper j := hx j
      constructor <;> linarith [h1.1, h1.2, (hnest j).1, (hnest j).2, hside j]

/-- Distinct shifted cubes at one scale are disjoint, in both boundary conventions. -/
theorem shiftedCubes_disjoint {k : ℤ} {Q R : Box (Fin d)} (hQ : Q ∈ shiftedCubes tau k)
    (hR : R ∈ shiftedCubes tau k) (hne : Q ≠ R) :
    Disjoint (Q : Set (Fin d → ℝ)) R ∧ Disjoint (cubeIco Q) (cubeIco R) := by
  have hL : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  have hQu := shiftedCubes_upper hQ
  have hRu := shiftedCubes_upper hR
  -- Cubes with the same lower corner coincide.
  have heq : (∀ j, Q.lower j = R.lower j) → Q = R := fun h =>
    Box.ext fun x => by simp only [Box.mem_def, hQu, hRu, h]
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hxQ hxR
    rw [Box.mem_coe, Box.mem_def] at hxQ hxR
    refine hne (heq fun j => ?_)
    obtain ⟨n, hn⟩ := (shiftedCubes_coset le_rfl hQ hR j).1
    have h1 := hxQ j
    have h2 := hxR j
    rw [mem_Ioc] at h1 h2
    exact eq_of_sub_eq_intCast_mul hL hn (by linarith [h1.1, h2.2, hRu j, hQu j])
      (by linarith [h2.1, h1.2, hRu j, hQu j])
  · rw [Set.disjoint_left]
    intro x hxQ hxR
    refine hne (heq fun j => ?_)
    obtain ⟨n, hn⟩ := (shiftedCubes_coset le_rfl hQ hR j).1
    have h1 : Q.lower j ≤ x j ∧ x j < Q.upper j := hxQ j
    have h2 : R.lower j ≤ x j ∧ x j < R.upper j := hxR j
    exact eq_of_sub_eq_intCast_mul hL hn (by linarith [h1.2, h2.1, hRu j, hQu j])
      (by linarith [h2.2, h1.1, hRu j, hQu j])

end ShiftedCubes

/-! ## The grids -/

variable {d : ℕ}

/-- The shifted dyadic grid `D^a = {2^k ([0,1)^d + z + (-1)^k a) : k ∈ ℤ, z ∈ ℤ^d}`,
`a = τ/3`, of the dyadic covering at a prescribed scale, with the `(lower, upper]` convention of `CubeGrid`. -/
def shiftedGrid (tau : Fin d → Fin 3) : CubeGrid d where
  cubes := shiftedCubes tau
  side_length k Q hQ j := by
    rw [shiftedCubes_upper hQ j]
    ring
  pairwise_disjoint k := by
    intro Q hQ R hR hne
    exact (shiftedCubes_disjoint hQ hR hne).1
  covers k x := by
    have hL : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
    choose z hz using fun j =>
      exists_intCast_Ioc hL ((-1 : ℝ) ^ k * ((tau j).val : ℝ) / 3) (x j)
    refine ⟨⟨fun j => 2 ^ k * ((z j : ℝ) + (-1 : ℝ) ^ k * ((tau j).val : ℝ) / 3),
      fun j => 2 ^ k * ((z j : ℝ) + (-1 : ℝ) ^ k * ((tau j).val : ℝ) / 3) + 2 ^ k,
      fun j => lt_add_of_pos_right _ hL⟩, ⟨z, fun j => ⟨rfl, rfl⟩⟩, ?_⟩
    rw [Box.mem_def]
    exact fun j => hz j
  nested k l Q R hQ hR := by
    rcases le_total k l with hkl | hlk
    · rcases (shiftedCubes_disjoint_or_subset hkl hQ hR).1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (shiftedCubes_disjoint_or_subset hlk hR hQ).1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)

theorem shiftedGrid_cubes (tau : Fin d → Fin 3) : (shiftedGrid tau).cubes = shiftedCubes tau :=
  rfl

/-- The shifted grids also partition and nest with the `[lower, upper)` convention. -/
theorem icoGrid_shiftedGrid (tau : Fin d → Fin 3) : IcoGrid (shiftedGrid tau) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k Q hQ R hR hne
    exact (shiftedCubes_disjoint hQ hR hne).2
  · intro k x
    have hL : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
    choose z hz using fun j =>
      exists_intCast_Ico hL ((-1 : ℝ) ^ k * ((tau j).val : ℝ) / 3) (x j)
    exact ⟨⟨fun j => 2 ^ k * ((z j : ℝ) + (-1 : ℝ) ^ k * ((tau j).val : ℝ) / 3),
      fun j => 2 ^ k * ((z j : ℝ) + (-1 : ℝ) ^ k * ((tau j).val : ℝ) / 3) + 2 ^ k,
      fun j => lt_add_of_pos_right _ hL⟩, ⟨z, fun j => ⟨rfl, rfl⟩⟩, fun j => hz j⟩
  · intro k l Q R hQ hR
    rcases le_total k l with hkl | hlk
    · rcases (shiftedCubes_disjoint_or_subset hkl hQ hR).2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases (shiftedCubes_disjoint_or_subset hlk hR hQ).2 with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)

end Zygmund.Endpoint
