module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FinCases
public import Zygmund.Counting.FiniteFamilies.Projections

/-!
# Counting incomparable labels in the coupled four-parameter class

The coupled condition reads the four coordinates in the order `(1, 3, 4, 2)`,
which is `coupledOrder = ![0, 2, 3, 1]` with zero-based indices. On every
ordered triple `a < b < c` of positions in this order, no ordered pair of label
vectors realizes the signs `(+, -, +)`. Since the pair may be interchanged,
`(-, +, -)` is excluded as well. Equivalently, after
equal entries are omitted, the comparison signs in this order change at most once
(this reformulation is not used or proved here).

For two distinguished coordinates, a
coordinatewise antichain of such label vectors in `{0, …, T}^4` has at most
`2T + 1 + T √(2T + 1)` members.

The two-coordinate count bounds the width count of a coupled family of rectangles.
Passing from rectangles to their labels is a separate step: at a common point,
labels that are monotone under inclusion carry the coupled exclusion to every
pairwise incomparable set of label vectors.
-/

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

open Zygmund.DyadicFamilies.LabelCounting

variable {T : ℕ}

/-- Cauchy–Schwarz for a finite family of natural numbers: if `∑ x_g² ≤ T²`
then `∑ x_g ≤ T √B`, where `B` is the number of terms. -/
theorem sum_le_mul_sqrt_card_of_sum_sq_le {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (T : ℕ) (hsq : ∑ g ∈ s, x g ^ 2 ≤ T ^ 2) :
    ((∑ g ∈ s, x g : ℕ) : ℝ) ≤ T * Real.sqrt s.card := by
  have hcs : ((∑ g ∈ s, x g : ℕ) : ℝ) ^ 2 ≤ s.card * ((T : ℝ) ^ 2) := by
    have h1 : ((∑ g ∈ s, x g : ℕ) : ℝ) ^ 2 ≤ s.card * ∑ g ∈ s, ((x g : ℝ)) ^ 2 := by
      push_cast
      exact sq_sum_le_card_mul_sum_sq
    have h2 : ∑ g ∈ s, ((x g : ℝ)) ^ 2 ≤ (T : ℝ) ^ 2 := by exact_mod_cast hsq
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hnn : (0 : ℝ) ≤ T * Real.sqrt s.card := by positivity
  rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hnn two_ne_zero, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith

/-- The order `(1, 3, 4, 2)` of the four coordinates, with zero-based indices. -/
def coupledOrder : Fin 4 → Fin 4 := ![0, 2, 3, 1]

/-- The coupled exclusion: on every ordered triple of positions in
`coupledOrder`, no ordered pair of members realizes the signs `(+, -, +)`. -/
def CoupledExcludes {α : Type*} [LT α] (V : Set (Fin 4 → α)) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, ∀ a b c : Fin 4, a < b → b < c →
    ¬ (u (coupledOrder a) < v (coupledOrder a) ∧
      v (coupledOrder b) < u (coupledOrder b) ∧
      u (coupledOrder c) < v (coupledOrder c))

/-! The coordinates at the four positions of the coupled order. -/

@[simp] theorem coupledOrder_zero : coupledOrder 0 = 0 := rfl
@[simp] theorem coupledOrder_one : coupledOrder 1 = 2 := rfl
@[simp] theorem coupledOrder_two : coupledOrder 2 = 3 := rfl
@[simp] theorem coupledOrder_three : coupledOrder 3 = 1 := rfl

/-- The coupled order lists each coordinate once. -/
theorem coupledOrder_injective : Function.Injective coupledOrder := by
  decide

/-! ### Consequences of the one-change condition -/

section OneChange

variable {α : Type*} [LinearOrder α] {V : Set (Fin 4 → α)}

/-- If the first two entries increase strictly from `x` to `y`, the other two
entries do not decrease. A strict decrease of the third entry would realize
`(+, -, +)` on the positions `(0, 1, 3)` of the coupled order, and one of the
fourth entry on the positions `(0, 2, 3)`. -/
theorem le_of_lt_zero_of_lt_one (hcoupled : CoupledExcludes V) {x y : Fin 4 → α}
    (hx : x ∈ V) (hy : y ∈ V) (h0 : x 0 < y 0) (h1 : x 1 < y 1) : x ≤ y := by
  have h2 : x 2 ≤ y 2 := by
    by_contra h
    have := hcoupled x hx y hy 0 1 3 (by decide) (by decide)
    simp only [coupledOrder_zero, coupledOrder_one, coupledOrder_three] at this
    exact this ⟨h0, not_le.mp h, h1⟩
  have h3 : x 3 ≤ y 3 := by
    by_contra h
    have := hcoupled x hx y hy 0 2 3 (by decide) (by decide)
    simp only [coupledOrder_zero, coupledOrder_two, coupledOrder_three] at this
    exact this ⟨h0, not_le.mp h, h1⟩
  intro i
  fin_cases i
  · exact h0.le
  · exact h1.le
  · exact h2
  · exact h3

/-- If the third entry increases and the fourth decreases strictly from `x` to
`y`, then the first entry does not decrease and the second does not increase.
Otherwise `(+, -, +)` is realized on the positions `(0, 1, 2)` (by the pair
`(y, x)`) or `(1, 2, 3)` (by the pair `(x, y)`) of the coupled order. -/
theorem le_zero_and_le_one_of_lt_two_of_lt_three (hcoupled : CoupledExcludes V)
    {x y : Fin 4 → α} (hx : x ∈ V) (hy : y ∈ V) (h2 : x 2 < y 2) (h3 : y 3 < x 3) :
    x 0 ≤ y 0 ∧ y 1 ≤ x 1 := by
  constructor
  · by_contra h
    have := hcoupled y hy x hx 0 1 2 (by decide) (by decide)
    simp only [coupledOrder_zero, coupledOrder_one, coupledOrder_two] at this
    exact this ⟨not_le.mp h, h2, h3⟩
  · by_contra h
    have := hcoupled x hx y hy 1 2 3 (by decide) (by decide)
    simp only [coupledOrder_one, coupledOrder_two, coupledOrder_three] at this
    exact this ⟨h2, h3, not_le.mp h⟩

end OneChange

/-! ### Groups with the same first two entries -/

/-- The first two entries of a label vector. Label vectors are grouped by them. -/
def firstTwo {α : Type*} (x : Fin 4 → α) : α × α := (x 0, x 1)

section Groups

variable {α : Type*} [LinearOrder α] {V : Set (Fin 4 → α)}

/-- Within a group of an antichain, if the third entry does not decrease from
`x ≠ y` to `y`, the fourth entry decreases strictly; otherwise `x ≤ y`. -/
theorem lt_three_of_le_two (hanti : IsAntichain (· ≤ ·) V) {x y : Fin 4 → α}
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) (h : firstTwo x = firstTwo y)
    (h2 : x 2 ≤ y 2) : y 3 < x 3 := by
  simp only [firstTwo, Prod.mk.injEq] at h
  obtain ⟨h0, h1⟩ := h
  by_contra h3
  apply hanti hx hy hxy
  intro i
  fin_cases i
  · exact h0.le
  · exact h1.le
  · exact h2
  · exact not_lt.mp h3

/-- Distinct members of a group of an antichain have distinct third entries. -/
theorem two_ne_of_firstTwo_eq (hanti : IsAntichain (· ≤ ·) V) {x y : Fin 4 → α}
    (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) (h : firstTwo x = firstTwo y) :
    x 2 ≠ y 2 := fun h2 =>
  lt_asymm (lt_three_of_le_two hanti hx hy hxy h h2.le)
    (lt_three_of_le_two hanti hy hx hxy.symm h.symm h2.ge)

end Groups

variable {V : Finset (Fin 4 → Fin (T + 1))}

/-- The box of the group of `V` with first two entries `p`: the lattice points
`(s, t)` with `x₂ ≤ s < y₂` and `y₃ ≤ t < x₃` for members `x, y` of the group.
With `(a, d)` and `(b, c)` the last two entries of the members of least and
largest third entry, it contains the lattice points of the box `[a, b) × [c, d)`
in `[0, T)²`; only this inclusion is used. -/
def groupBox (V : Finset (Fin 4 → Fin (T + 1))) (p : Fin (T + 1) × Fin (T + 1)) :
    Finset (ℕ × ℕ) :=
  (Finset.range T ×ˢ Finset.range T).filter fun st =>
    ∃ x ∈ V, ∃ y ∈ V, firstTwo x = p ∧ firstTwo y = p ∧
      (x 2 : ℕ) ≤ st.1 ∧ st.1 < y 2 ∧ (y 3 : ℕ) ≤ st.2 ∧ st.2 < x 3

/-- The boxes of distinct groups are disjoint. If the box of `p` meets the box
of `q`, comparing the member of `q` with small third entry to the member of `p`
with large third entry gives `q₁ ≤ p₁` and `p₂ ≤ q₂`; interchanging the groups
gives the reverse inequalities. -/
theorem disjoint_groupBox (hcoupled : CoupledExcludes (V : Set (Fin 4 → Fin (T + 1))))
    {p q : Fin (T + 1) × Fin (T + 1)} (hpq : p ≠ q) :
    Disjoint (groupBox V p) (groupBox V q) := by
  rw [Finset.disjoint_left]
  rintro ⟨s, t⟩ hp hq
  simp only [groupBox, Finset.mem_filter] at hp hq
  obtain ⟨-, x, hx, y, hy, rfl, hyp, hxs, hsy, hyt, htx⟩ := hp
  obtain ⟨-, x', hx', y', hy', rfl, hyq, hxs', hsy', hyt', htx'⟩ := hq
  have h1 := le_zero_and_le_one_of_lt_two_of_lt_three hcoupled (Finset.mem_coe.2 hx')
    (Finset.mem_coe.2 hy) (Fin.lt_def.2 (by omega))
    (Fin.lt_def.2 (by omega))
  have h2 := le_zero_and_le_one_of_lt_two_of_lt_three hcoupled (Finset.mem_coe.2 hx)
    (Finset.mem_coe.2 hy') (Fin.lt_def.2 (by omega))
    (Fin.lt_def.2 (by omega))
  apply hpq
  simp only [firstTwo, Prod.mk.injEq] at hyp hyq ⊢
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [← hyq.1]; exact h2.1
  · rw [← hyp.1]; exact h1.1
  · rw [← hyp.2]; exact h1.2
  · rw [← hyq.2]; exact h2.2

/-- A group of `L` members has a box with at least `(L - 1)²` lattice points:
its `L` third entries are distinct in `[a, b]` and its `L` fourth entries are
distinct in `[c, d]`, so `b - a ≥ L - 1` and `d - c ≥ L - 1`. -/
theorem sq_le_card_groupBox (hanti : IsAntichain (· ≤ ·) (V : Set (Fin 4 → Fin (T + 1))))
    {p : Fin (T + 1) × Fin (T + 1)} (hp : p ∈ V.image firstTwo) :
    ((V.filter fun x => firstTwo x = p).card - 1) ^ 2 ≤ (groupBox V p).card := by
  have hF : ∀ x ∈ V.filter (fun x => firstTwo x = p), x ∈ V ∧ firstTwo x = p :=
    fun x hx => Finset.mem_filter.mp hx
  have hne : (V.filter fun x => firstTwo x = p).Nonempty := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  obtain ⟨xl, hxl, hxlmin⟩ :=
    (V.filter fun x => firstTwo x = p).exists_min_image (fun x => (x 2 : ℕ)) hne
  obtain ⟨xu, hxu, hxumax⟩ :=
    (V.filter fun x => firstTwo x = p).exists_max_image (fun x => (x 2 : ℕ)) hne
  -- Within the group the fourth entry is antitone in the third.
  have anti : ∀ x ∈ V.filter (fun x => firstTwo x = p),
      ∀ y ∈ V.filter (fun x => firstTwo x = p), (x 2 : ℕ) ≤ y 2 → (y 3 : ℕ) ≤ x 3 := by
    intro x hx y hy h
    by_cases hxy : x = y
    · subst hxy; exact le_rfl
    · exact Fin.le_def.1 (lt_three_of_le_two hanti (Finset.mem_coe.2 (hF x hx).1)
        (Finset.mem_coe.2 (hF y hy).1) hxy ((hF x hx).2.trans (hF y hy).2.symm)
        (Fin.le_def.2 h)).le
  have hcard2 : (V.filter fun x => firstTwo x = p).card ≤ (xu 2 : ℕ) + 1 - xl 2 := by
    have := Finset.card_le_card_of_injOn (fun x : Fin 4 → Fin (T + 1) => (x 2 : ℕ))
      (t := Finset.Icc (xl 2 : ℕ) (xu 2)) (fun x hx => by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hx ⊢
        exact ⟨hxlmin x hx, hxumax x hx⟩) (fun x hx y hy h => by
        by_contra hxy
        exact two_ne_of_firstTwo_eq hanti (Finset.mem_coe.2 (hF x hx).1)
          (Finset.mem_coe.2 (hF y hy).1) hxy ((hF x hx).2.trans (hF y hy).2.symm)
          (Fin.ext h))
    simpa using this
  have hcard3 : (V.filter fun x => firstTwo x = p).card ≤ (xl 3 : ℕ) + 1 - xu 3 := by
    have := Finset.card_le_card_of_injOn (fun x : Fin 4 → Fin (T + 1) => (x 3 : ℕ))
      (t := Finset.Icc (xu 3 : ℕ) (xl 3)) (fun x hx => by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hx ⊢
        exact ⟨anti x hx xu hxu (hxumax x hx), anti xl hxl x hx (hxlmin x hx)⟩)
        (fun x hx y hy h => by
        by_contra hxy
        have hxy2 := two_ne_of_firstTwo_eq hanti (Finset.mem_coe.2 (hF x hx).1)
          (Finset.mem_coe.2 (hF y hy).1) hxy ((hF x hx).2.trans (hF y hy).2.symm)
        have h3 : (x 3 : ℕ) = y 3 := h
        rcases lt_or_gt_of_ne hxy2 with h2 | h2
        · have := lt_three_of_le_two hanti (Finset.mem_coe.2 (hF x hx).1)
            (Finset.mem_coe.2 (hF y hy).1) hxy ((hF x hx).2.trans (hF y hy).2.symm) h2.le
          rw [Fin.lt_def] at this
          omega
        · have := lt_three_of_le_two hanti (Finset.mem_coe.2 (hF y hy).1)
            (Finset.mem_coe.2 (hF x hx).1) (Ne.symm hxy)
            ((hF y hy).2.trans (hF x hx).2.symm) h2.le
          rw [Fin.lt_def] at this
          omega)
    simpa using this
  have hsub : Finset.Ico (xl 2 : ℕ) (xu 2) ×ˢ Finset.Ico (xu 3 : ℕ) (xl 3) ⊆ groupBox V p := by
    rintro ⟨s, t⟩ hst
    simp only [Finset.mem_product, Finset.mem_Ico] at hst
    have hb := (xu 2).isLt
    have hd := (xl 3).isLt
    simp only [groupBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, xl, (hF xl hxl).1, xu, (hF xu hxu).1, (hF xl hxl).2,
      (hF xu hxu).2, hst.1.1, hst.1.2, hst.2.1, hst.2.2⟩
  have hbox := Finset.card_le_card hsub
  rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico] at hbox
  calc ((V.filter fun x => firstTwo x = p).card - 1) ^ 2
      = ((V.filter fun x => firstTwo x = p).card - 1) *
          ((V.filter fun x => firstTwo x = p).card - 1) := sq _
    _ ≤ ((xu 2 : ℕ) - xl 2) * ((xl 3 : ℕ) - xu 3) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := hbox

/-- The disjoint boxes lie in `[0, T)²`, so `∑ (L - 1)² ≤ T²` over the groups. -/
theorem sum_sq_card_group_le (hanti : IsAntichain (· ≤ ·) (V : Set (Fin 4 → Fin (T + 1))))
    (hcoupled : CoupledExcludes (V : Set (Fin 4 → Fin (T + 1)))) :
    ∑ p ∈ V.image firstTwo, ((V.filter fun x => firstTwo x = p).card - 1) ^ 2 ≤ T ^ 2 := by
  calc _ ≤ ∑ p ∈ V.image firstTwo, (groupBox V p).card :=
        Finset.sum_le_sum fun p hp => sq_le_card_groupBox hanti hp
    _ = ((V.image firstTwo).biUnion (groupBox V)).card :=
        (Finset.card_biUnion fun p _ q _ hpq => disjoint_groupBox hcoupled hpq).symm
    _ ≤ (Finset.range T ×ˢ Finset.range T).card :=
        Finset.card_le_card (Finset.biUnion_subset.2 fun p _ => Finset.filter_subset _ _)
    _ = T ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]

/-- There are at most `2T + 1` groups: distinct groups have distinct differences
`u - v ∈ [-T, T]` of their first two entries. If `u - v = u' - v'` with `u < u'`,
then also `v < v'`, and members of the two groups are comparable. -/
theorem card_image_firstTwo_le (hanti : IsAntichain (· ≤ ·) (V : Set (Fin 4 → Fin (T + 1))))
    (hcoupled : CoupledExcludes (V : Set (Fin 4 → Fin (T + 1)))) :
    (V.image firstTwo).card ≤ 2 * T + 1 := by
  have hIcc : (Finset.Icc (-(T : ℤ)) T).card = 2 * T + 1 := by
    rw [Int.card_Icc]; omega
  rw [← hIcc]
  refine Finset.card_le_card_of_injOn (fun p => ((p.1 : ℕ) : ℤ) - (p.2 : ℕ)) ?_ ?_
  · intro p _
    have := p.1.isLt
    have := p.2.isLt
    simp only [Finset.mem_coe, Finset.mem_Icc]
    constructor <;> omega
  · intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_image] at hp hq
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, rfl⟩ := hq
    simp only [firstTwo] at hpq ⊢
    rcases lt_trichotomy (x 0) (y 0) with h0 | h0 | h0
    · exfalso
      have h1 : x 1 < y 1 := by
        rw [Fin.lt_def] at h0 ⊢; omega
      exact hanti (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy)
        (fun h => h0.ne (congrFun h 0)) (le_of_lt_zero_of_lt_one hcoupled hx hy h0 h1)
    · have h0' : (x 0 : ℕ) = y 0 := congrArg Fin.val h0
      have h1 : x 1 = y 1 := Fin.ext (by omega)
      rw [h0, h1]
    · exfalso
      have h1 : y 1 < x 1 := by
        rw [Fin.lt_def] at h0 ⊢; omega
      exact hanti (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx)
        (fun h => h0.ne (congrFun h 0)) (le_of_lt_zero_of_lt_one hcoupled hy hx h0 h1)

/-- Finite core of the incomparable vectors with two distinguished coordinates. -/
theorem card_le_of_coupledExcludes (V : Finset (Fin 4 → Fin (T + 1)))
    (hanti : IsAntichain (· ≤ ·) (V : Set (Fin 4 → Fin (T + 1))))
    (hcoupled : CoupledExcludes (V : Set (Fin 4 → Fin (T + 1)))) :
    (V.card : ℝ) ≤ 2 * T + 1 + T * Real.sqrt (2 * T + 1) := by
  -- Every group is nonempty, so `|V| = B + ∑ (L - 1)` with `B` groups.
  have hpos : ∀ p ∈ V.image firstTwo, 1 ≤ (V.filter fun x => firstTwo x = p).card := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hV : V.card = ∑ p ∈ V.image firstTwo, ((V.filter fun x => firstTwo x = p).card - 1) +
      (V.image firstTwo).card := by
    rw [Finset.card_eq_sum_card_image firstTwo V, Finset.card_eq_sum_ones (V.image firstTwo),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp => (Nat.sub_add_cancel (hpos p hp)).symm
  have hB : ((V.image firstTwo).card : ℝ) ≤ 2 * T + 1 := by
    exact_mod_cast card_image_firstTwo_le hanti hcoupled
  -- Cauchy–Schwarz with `∑ (L - 1)² ≤ T²`.
  have hCS := sum_le_mul_sqrt_card_of_sum_sq_le (V.image firstTwo)
    (fun p => (V.filter fun x => firstTwo x = p).card - 1) T (sum_sq_card_group_le hanti hcoupled)
  calc (V.card : ℝ)
      = ((∑ p ∈ V.image firstTwo, ((V.filter fun x => firstTwo x = p).card - 1) : ℕ) : ℝ) +
          (V.image firstTwo).card := by rw [hV, Nat.cast_add]
    _ ≤ T * Real.sqrt (V.image firstTwo).card + (V.image firstTwo).card := by linarith
    _ ≤ T * Real.sqrt (2 * T + 1) + (2 * T + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (Nat.cast_nonneg _)) hB
    _ = 2 * T + 1 + T * Real.sqrt (2 * T + 1) := by ring

/-- On the coordinates of an ordered triple of positions `a < b < c` of the
coupled order, the coupled condition excludes the signs `+` at `coupledOrder a`
and `coupledOrder c` and `-` at `coupledOrder b`. -/
theorem excludesSigns_of_coupledExcludes {α : Type*} [LT α] {V : Set (Fin 4 → α)}
    (hcoupled : CoupledExcludes V) {a b c : Fin 4} (hab : a < b) (hbc : b < c)
    {S : Finset (Fin 4)} (ha : coupledOrder a ∈ S) (hb : coupledOrder b ∈ S)
    (hc : coupledOrder c ∈ S) :
    ExcludesSigns V S (fun i => decide (i ≠ coupledOrder b)) := by
  intro u hu v hv h
  have hna : coupledOrder a ≠ coupledOrder b := coupledOrder_injective.ne hab.ne
  have hnc : coupledOrder c ≠ coupledOrder b := coupledOrder_injective.ne hbc.ne'
  have h1 := h _ ha
  have h2 := h _ hb
  have h3 := h _ hc
  simp [StrictSign, hna, hnc] at h1 h2 h3
  exact hcoupled u hu v hv a b c hab hbc ⟨h1, h2, h3⟩

/-- Every triple of the four coordinates excludes a sign pattern: the coupled
condition gives the hypothesis of the projection count with `k = 2`. -/
theorem excludesOnSubsets_two_of_coupledExcludes {α : Type*} [LT α]
    (V : Set (Fin 4 → α)) (hcoupled : CoupledExcludes V) :
    ExcludesOnSubsets 2 V := by
  intro S hS
  -- A three-element set of coordinates omits exactly one coordinate `j`; its
  -- elements are the coordinates at three positions of the coupled order.
  have hc : Sᶜ.card = 1 := by rw [Finset.card_compl, hS]; simp
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
  have hmem : ∀ i, i ≠ j → i ∈ S := fun i hi => by
    by_contra h
    exact hi (Finset.mem_singleton.mp (hj ▸ Finset.mem_compl.mpr h))
  fin_cases j
  · exact ⟨_, excludesSigns_of_coupledExcludes hcoupled (a := 1) (b := 2) (c := 3)
      (by decide) (by decide) (hmem _ (by decide)) (hmem _ (by decide)) (hmem _ (by decide))⟩
  · exact ⟨_, excludesSigns_of_coupledExcludes hcoupled (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (hmem _ (by decide)) (hmem _ (by decide)) (hmem _ (by decide))⟩
  · exact ⟨_, excludesSigns_of_coupledExcludes hcoupled (a := 0) (b := 2) (c := 3)
      (by decide) (by decide) (hmem _ (by decide)) (hmem _ (by decide)) (hmem _ (by decide))⟩
  · exact ⟨_, excludesSigns_of_coupledExcludes hcoupled (a := 0) (b := 1) (c := 3)
      (by decide) (by decide) (hmem _ (by decide)) (hmem _ (by decide)) (hmem _ (by decide))⟩

/-- The label-vector count used in the endpoint with two distinguished coordinates for distinct labels: a set
of label vectors in `{0, …, T}^4` satisfying the coupled exclusion has at most
`1 + 4T + 6T²` members. It combines the triple exclusions with the projection
count for `k = 2`. -/
theorem card_le_of_coupledExcludes_distinct (V : Finset (Fin 4 → Fin (T + 1)))
    (hcoupled : CoupledExcludes (V : Set (Fin 4 → Fin (T + 1)))) :
    V.card ≤ 1 + 4 * T + 6 * T ^ 2 := by
  rw [← projectionCount_four_two]
  exact card_le_projectionCount 2 V (excludesOnSubsets_two_of_coupledExcludes _ hcoupled)

end Zygmund.DyadicFamilies.Soria
