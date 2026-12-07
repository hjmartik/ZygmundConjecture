module

public import Zygmund.DependentSides.Soria.DigitConstruction.DigitCells

/-!
# The retained intervals of the local overlap lower bound for the Soria example

In each coordinate `i` the construction retains a fraction `2^{-b}` at each of the
`N²` group steps. With `g_{i,k} = min_{z : kᵢ(z) = k} nᵢ(z)`, the first
generation of the group `k`, put `E⁰ = [0,1)` and

`E^k = ⋃ { [inf P, inf P + 2^{-g_{i,k}}) : P ∈ 𝒟, P ⊆ E^{k-1}, ℓ(P) = 2^{b - g_{i,k}} }`,

so that `E^k` keeps the leftmost descendant `b` generations below each standard dyadic
interval `P` of generation `g_{i,k} - b` contained in `E^{k-1}`. The intervals here are the
half-open intervals `[q 2^{-n}, (q + 1) 2^{-n})` of the standard dyadic grid.

**Translated generation table.** The generations are those of the retained family:
`gen b N z i = nᵢ(z) + cᵢ b` with `c = (1, 1, 2, 3)`, where `nᵢ(z)` denotes the initial generation vector. The construction uses `A = L²N + 1` in `a₁, a₂`. Consequently
`groupFirst b N i k = g_{i,k} + cᵢ b`. The offsets preserve the group positions `kᵢ(z)`, the
side-length relations and the separation between scale groups, so the construction applies to the translated indices.

The retained set has the following density: for a standard dyadic
interval `Q` of generation `gen b N z i` meeting `E^{N²}` and `kᵢ(z) ≤ l ≤ N²`,
`|Q ∩ E^l| = 2^{-b(l - kᵢ(z))} |Q|`.

-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

noncomputable section

/-- The standard dyadic interval `[q 2^{-n}, (q + 1) 2^{-n})` of generation `n`. -/
def leftCell (n : ℕ) (q : ℤ) : Set ℝ :=
  Set.Ico ((q : ℝ) / 2 ^ n) (((q : ℝ) + 1) / 2 ^ n)

/-- The retained set `E^k` of coordinate `i`: `E⁰ = [0,1)`, and `E^{k+1}` is
the union of the leftmost descendants `[inf P, inf P + 2^{-g})`, of generation
`g = groupFirst b N i (k + 1)`, of the standard dyadic intervals `P ⊆ E^k` of generation
`g - b`. The descendant of `P = [q 2^{b-g}, (q + 1) 2^{b-g})` is the interval of generation `g`
and index `2^b q`. For the translated table, `g = g_{i,k+1} + cᵢ b` with `c = (1, 1, 2, 3)`. -/
def retainedSet (b N : ℕ) (i : Fin 4) : ℕ → Set ℝ
  | 0 => Set.Ico 0 1
  | k + 1 =>
      ⋃ q ∈ {q : ℤ | leftCell (groupFirst b N i (k + 1) - b) q ⊆ retainedSet b N i k},
        leftCell (groupFirst b N i (k + 1)) (2 ^ b * q)

/-- **Retained intervals**. For `b ≥ 1` and `N ≥ 2`, in each coordinate:

* each step keeps a fraction `2^{-b}`: `|E^k| = 2^{-b} |E^{k-1}|` for `1 ≤ k ≤ N²`;
* if `Q` is a standard dyadic interval of generation `gen b N z i` meeting `E^{N²}`, then
  `Q ⊆ E^{kᵢ(z)}` and
  `|Q ∩ E^l| = 2^{-b(l - kᵢ(z))} |Q|` for `kᵢ(z) ≤ l ≤ N²`.

The generations are those of the translated table, `gen b N z i = nᵢ(z) + cᵢ b` with
`c = (1, 1, 2, 3)`. -/
def SoriaRetainedDensity : Prop :=
  ∀ b N : ℕ, 1 ≤ b → 2 ≤ N → ∀ i : Fin 4,
    (∀ k : ℕ, k < N ^ 2 →
      volume (retainedSet b N i (k + 1)) = (2⁻¹ : ℝ≥0∞) ^ b * volume (retainedSet b N i k)) ∧
    ∀ (z : ScaleIndex N) (q : ℤ),
      (leftCell (gen b N z i) q ∩ retainedSet b N i (N ^ 2)).Nonempty →
      leftCell (gen b N z i) q ⊆ retainedSet b N i (soriaGroup N z i) ∧
      ∀ l : ℕ, soriaGroup N z i ≤ l → l ≤ N ^ 2 →
        volume (leftCell (gen b N z i) q ∩ retainedSet b N i l) =
          (2⁻¹ : ℝ≥0∞) ^ (b * (l - soriaGroup N z i)) * volume (leftCell (gen b N z i) q)

/-! ## Left-closed dyadic intervals

A point `x` lies in the interval `[q 2^{-n}, (q + 1) 2^{-n})` exactly when `q = ⌊2^n x⌋`. The
index at a coarser generation is obtained by integer division, so the intervals of a generation
partition the line and each interval of generation `m` is the disjoint union of its descendants
of any later generation. -/

theorem mem_leftCell_iff {n : ℕ} {q : ℤ} {x : ℝ} :
    x ∈ leftCell n q ↔ ⌊(2 : ℝ) ^ n * x⌋ = q := by
  have h := two_pow_pos' n
  rw [leftCell, Set.mem_Ico, Int.floor_eq_iff, div_le_iff₀ h, lt_div_iff₀ h]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

theorem mem_leftCell_floor (n : ℕ) (x : ℝ) : x ∈ leftCell n ⌊(2 : ℝ) ^ n * x⌋ :=
  mem_leftCell_iff.2 rfl

theorem measurableSet_leftCell (n : ℕ) (q : ℤ) : MeasurableSet (leftCell n q) :=
  measurableSet_Ico

/-- An interval of generation `n` has length `2^{-n}`. -/
theorem volume_leftCell (n : ℕ) (q : ℤ) : volume (leftCell n q) = (2⁻¹ : ℝ≥0∞) ^ n := by
  have h : ((q : ℝ) + 1) / 2 ^ n - (q : ℝ) / 2 ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    field_simp
    ring
  rw [leftCell, Real.volume_Ico, h, ENNReal.ofReal_inv_of_pos (two_pow_pos' n),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.inv_pow]

theorem leftCell_disjoint {n : ℕ} {q r : ℤ} (h : q ≠ r) :
    Disjoint (leftCell n q) (leftCell n r) := by
  refine Set.disjoint_left.2 fun x hq hr => h ?_
  rw [mem_leftCell_iff] at hq hr
  rw [← hq, ← hr]

/-- The index at a coarser generation: `⌊2^n x⌋ = ⌊⌊2^{n+k} x⌋ / 2^k⌋`. -/
theorem floor_two_pow_mul_eq_div (n k : ℕ) (x : ℝ) :
    ⌊(2 : ℝ) ^ n * x⌋ = ⌊(2 : ℝ) ^ (n + k) * x⌋ / 2 ^ k := by
  have hc1 : (⌊(2 : ℝ) ^ (n + k) * x⌋ : ℝ) ≤ 2 ^ (n + k) * x := Int.floor_le _
  have hc2 : 2 ^ (n + k) * x < (⌊(2 : ℝ) ^ (n + k) * x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  set c := ⌊(2 : ℝ) ^ (n + k) * x⌋ with hc
  have hk : (0 : ℤ) < 2 ^ k := pow_pos two_pos k
  set e := c / 2 ^ k with he
  have h1 : e * 2 ^ k ≤ c := Int.ediv_mul_le c hk.ne'
  have h2 : c < (e + 1) * 2 ^ k := Int.lt_ediv_add_one_mul_self c hk
  have h1' : (e : ℝ) * 2 ^ k ≤ c := by exact_mod_cast h1
  have h2' : (c : ℝ) + 1 ≤ ((e : ℝ) + 1) * 2 ^ k := by
    have : c + 1 ≤ (e + 1) * 2 ^ k := h2
    exact_mod_cast this
  have hpow : (2 : ℝ) ^ (n + k) * x = (2 ^ n * x) * 2 ^ k := by rw [pow_add]; ring
  rw [hpow] at hc1 hc2
  have hkpos := two_pow_pos' k
  rw [Int.floor_eq_iff]
  constructor
  · exact le_of_mul_le_mul_right (h1'.trans hc1) hkpos
  · have hB : (2 ^ n * x) * 2 ^ k < ((e : ℝ) + 1) * 2 ^ k := by linarith
    exact lt_of_mul_lt_mul_right hB hkpos.le

theorem floor_two_pow_mul_eq_div_of_le {n m : ℕ} (h : n ≤ m) (x : ℝ) :
    ⌊(2 : ℝ) ^ n * x⌋ = ⌊(2 : ℝ) ^ m * x⌋ / 2 ^ (m - n) := by
  have := floor_two_pow_mul_eq_div n (m - n) x
  rwa [Nat.add_sub_cancel' h] at this

/-- The descendant of index `2^b q`, `b` generations below `[q 2^{-m}, (q + 1) 2^{-m})`, is its
leftmost descendant `[q 2^{-m}, q 2^{-m} + 2^{-m-b})`; in particular it lies in that interval. -/
theorem leftCell_child_subset (m b : ℕ) (q : ℤ) :
    leftCell (m + b) (2 ^ b * q) ⊆ leftCell m q := by
  intro x hx
  rw [mem_leftCell_iff] at hx ⊢
  rw [floor_two_pow_mul_eq_div m b x, hx]
  exact mul_div_cancel_left₀ q (pow_ne_zero b two_ne_zero)

/-! ## Unions of intervals of one generation -/

/-- Membership in `S` depends only on the interval of generation `m` containing the point, so
`S` is a union of intervals of generation `m`. -/
def LeftDeterminedAt (m : ℕ) (S : Set ℝ) : Prop :=
  ∀ x y, ⌊(2 : ℝ) ^ m * x⌋ = ⌊(2 : ℝ) ^ m * y⌋ → (x ∈ S ↔ y ∈ S)

theorem LeftDeterminedAt.mono {m m' : ℕ} {S : Set ℝ} (hS : LeftDeterminedAt m S)
    (h : m ≤ m') : LeftDeterminedAt m' S := fun x y hxy =>
  hS x y (by rw [floor_two_pow_mul_eq_div_of_le h x, floor_two_pow_mul_eq_div_of_le h y, hxy])

theorem LeftDeterminedAt.inter {m : ℕ} {S T : Set ℝ} (hS : LeftDeterminedAt m S)
    (hT : LeftDeterminedAt m T) : LeftDeterminedAt m (S ∩ T) := fun x y hxy =>
  and_congr (hS x y hxy) (hT x y hxy)

theorem leftDeterminedAt_univ (m : ℕ) : LeftDeterminedAt m Set.univ := fun _ _ _ => Iff.rfl

theorem leftDeterminedAt_leftCell {n m : ℕ} (h : n ≤ m) (q : ℤ) :
    LeftDeterminedAt m (leftCell n q) := fun x y hxy => by
  simp only [mem_leftCell_iff, floor_two_pow_mul_eq_div_of_le h x,
    floor_two_pow_mul_eq_div_of_le h y, hxy]

theorem LeftDeterminedAt.biUnion {m : ℕ} {A : Set ℤ} {S : ℤ → Set ℝ}
    (h : ∀ q ∈ A, LeftDeterminedAt m (S q)) : LeftDeterminedAt m (⋃ q ∈ A, S q) :=
  fun x y hxy => by
    simp only [Set.mem_iUnion, exists_prop]
    exact exists_congr fun q => and_congr_right fun hq => h q hq x y hxy

/-- An interval of generation `m` meeting a union of intervals of generation `m` lies in it. -/
theorem LeftDeterminedAt.leftCell_subset {m : ℕ} {S : Set ℝ} (hS : LeftDeterminedAt m S)
    {q : ℤ} {x : ℝ} (hx : x ∈ leftCell m q) (hxS : x ∈ S) : leftCell m q ⊆ S := fun y hy =>
  (hS x y ((mem_leftCell_iff.1 hx).trans (mem_leftCell_iff.1 hy).symm)).1 hxS

theorem LeftDeterminedAt.eq_iUnion {m : ℕ} {S : Set ℝ} (hS : LeftDeterminedAt m S) :
    S = ⋃ q ∈ {q : ℤ | leftCell m q ⊆ S}, leftCell m q := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hx
    exact ⟨⌊(2 : ℝ) ^ m * x⌋, hS.leftCell_subset (mem_leftCell_floor m x) hx,
      mem_leftCell_floor m x⟩
  · rintro ⟨q, hq, hx⟩
    exact hq hx

/-- A union of intervals of generation `m` has measure `2^{-m}` times their number. -/
theorem LeftDeterminedAt.volume_eq {m : ℕ} {S : Set ℝ} (hS : LeftDeterminedAt m S) :
    volume S = ∑' _q : {q : ℤ | leftCell m q ⊆ S}, (2⁻¹ : ℝ≥0∞) ^ m := by
  conv_lhs => rw [hS.eq_iUnion]
  rw [measure_biUnion (Set.to_countable _) (fun q _ r _ h => leftCell_disjoint h)
    fun q _ => measurableSet_leftCell _ _]
  simp only [volume_leftCell]

/-- **Leftmost descendants**. Let `S` and `E` be unions of intervals of
generation `m`. Keeping, in each interval `P ⊆ E` of generation `m`, its leftmost descendant
`b` generations below keeps the fraction `2^{-b}` of `S ∩ E`. -/
theorem volume_inter_leftmost {m b : ℕ} {S E : Set ℝ} (hS : LeftDeterminedAt m S)
    (hE : LeftDeterminedAt m E) :
    volume (S ∩ ⋃ q ∈ {q : ℤ | leftCell m q ⊆ E}, leftCell (m + b) (2 ^ b * q)) =
      (2⁻¹ : ℝ≥0∞) ^ b * volume (S ∩ E) := by
  have hT : LeftDeterminedAt m (S ∩ E) := hS.inter hE
  -- The kept descendants inside `S` are those of the intervals `P ⊆ S ∩ E`.
  have hset : S ∩ ⋃ q ∈ {q : ℤ | leftCell m q ⊆ E}, leftCell (m + b) (2 ^ b * q) =
      ⋃ q ∈ {q : ℤ | leftCell m q ⊆ S ∩ E}, leftCell (m + b) (2 ^ b * q) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨hxS, q, hq, hx⟩
      have hxq := leftCell_child_subset m b q hx
      exact ⟨q, Set.subset_inter (hS.leftCell_subset hxq hxS) hq, hx⟩
    · rintro ⟨q, hq, hx⟩
      have hxq := leftCell_child_subset m b q hx
      exact ⟨(hq hxq).1, q, fun y hy => (hq hy).2, hx⟩
  have hdisj : {q : ℤ | leftCell m q ⊆ S ∩ E}.PairwiseDisjoint
      fun q => leftCell (m + b) (2 ^ b * q) := fun q _ r _ h =>
    leftCell_disjoint fun h' => h (mul_left_cancel₀ (pow_ne_zero b two_ne_zero) h')
  rw [hset, measure_biUnion (Set.to_countable _) hdisj fun q _ => measurableSet_leftCell _ _,
    hT.volume_eq]
  simp only [volume_leftCell, pow_add]
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext q
  ring

/-! ## The retained sets

`E^k` is a union of intervals of generation `F_k = groupFirst b N i k` for `k ≥ 1`, and
`E⁰ = [0, 1)` is the interval of generation `0` and index `0`. By the separation of the first
generations, `F_k ≤ F_{k+1} - b`, so the intervals `P` of generation `F_{k+1} - b` contained in
`E^k` partition `E^k`, and each step keeps a fraction `2^{-b}` of every union of such
intervals. -/

section Retained

variable {b N : ℕ} {i : Fin 4}

theorem retainedSet_zero : retainedSet b N i 0 = leftCell 0 0 := by
  simp [retainedSet, leftCell]

theorem retainedSet_succ (k : ℕ) :
    retainedSet b N i (k + 1) =
      ⋃ q ∈ {q : ℤ | leftCell (groupFirst b N i (k + 1) - b) q ⊆ retainedSet b N i k},
        leftCell (groupFirst b N i (k + 1)) (2 ^ b * q) :=
  rfl

/-- `E^{k+1}` is a union of intervals of generation `F_{k+1}`. -/
theorem leftDeterminedAt_retainedSet_succ (k : ℕ) :
    LeftDeterminedAt (groupFirst b N i (k + 1)) (retainedSet b N i (k + 1)) := by
  rw [retainedSet_succ]
  exact LeftDeterminedAt.biUnion fun q _ => leftDeterminedAt_leftCell le_rfl _

/-- `E^k` is a union of intervals of every generation `m ≥ F_k` (every `m` when `k = 0`). -/
theorem leftDeterminedAt_retainedSet {k m : ℕ} (hm : 1 ≤ k → groupFirst b N i k ≤ m) :
    LeftDeterminedAt m (retainedSet b N i k) := by
  cases k with
  | zero =>
    rw [retainedSet_zero]
    exact leftDeterminedAt_leftCell (Nat.zero_le m) 0
  | succ k => exact (leftDeterminedAt_retainedSet_succ k).mono (hm (by omega))

/-- The retained sets decrease: `E^{k+1} ⊆ E^k` for `k < N²`. -/
theorem retainedSet_succ_subset (hN : 2 ≤ N) {k : ℕ} (hk : k < N ^ 2) :
    retainedSet b N i (k + 1) ⊆ retainedSet b N i k := by
  have hbF : b ≤ groupFirst b N i (k + 1) := le_groupFirst hN i (by omega) hk
  rw [retainedSet_succ]
  refine Set.iUnion₂_subset fun q hq => ?_
  have h := leftCell_child_subset (groupFirst b N i (k + 1) - b) b q
  rw [Nat.sub_add_cancel hbF] at h
  exact h.trans hq

theorem retainedSet_antitone (hN : 2 ≤ N) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ N ^ 2) :
    retainedSet b N i l ⊆ retainedSet b N i k := by
  revert hl
  induction l, hkl using Nat.le_induction with
  | base => exact fun _ => subset_rfl
  | succ l hkl ih =>
    intro hl
    exact (retainedSet_succ_subset hN (by omega)).trans (ih (by omega))

/-- **One step**. If `S` is a union of intervals of generation
`F_{k+1} - b`, then `|S ∩ E^{k+1}| = 2^{-b} |S ∩ E^k|`. -/
theorem volume_inter_retainedSet_succ (hN : 2 ≤ N) {k : ℕ} (hk : k < N ^ 2) {S : Set ℝ}
    (hS : LeftDeterminedAt (groupFirst b N i (k + 1) - b) S) :
    volume (S ∩ retainedSet b N i (k + 1)) =
      (2⁻¹ : ℝ≥0∞) ^ b * volume (S ∩ retainedSet b N i k) := by
  have hbF : b ≤ groupFirst b N i (k + 1) := le_groupFirst hN i (by omega) hk
  -- `E^k` is a union of intervals of generation `F_{k+1} - b ≥ F_k`.
  have hEk : LeftDeterminedAt (groupFirst b N i (k + 1) - b) (retainedSet b N i k) :=
    leftDeterminedAt_retainedSet fun hk1 => by
      have : groupFirst b N i k + b ≤ groupFirst b N i (k + 1) :=
        groupFirst_add_le hN i hk1 (Nat.lt_succ_self k) hk
      omega
  obtain ⟨m, hm⟩ : ∃ m, groupFirst b N i (k + 1) = m + b := ⟨_, (Nat.sub_add_cancel hbF).symm⟩
  rw [hm, Nat.add_sub_cancel] at hS hEk
  rw [retainedSet_succ, hm, Nat.add_sub_cancel]
  exact volume_inter_leftmost hS hEk

end Retained

/-- **Retained intervals**, the density lower bound for the Soria example. -/
theorem soriaRetainedDensity : SoriaRetainedDensity := by
  intro b N _hb hN i
  refine ⟨fun k hk => ?_, fun z q hQ => ?_⟩
  · -- Each step keeps a fraction `2^{-b}` of the whole set.
    have := volume_inter_retainedSet_succ (b := b) (i := i) hN hk (leftDeterminedAt_univ _)
    simpa only [Set.univ_inter] using this
  · have hk := soriaGroup_mem_Icc z i
    -- `Q ⊆ E^{kᵢ(z)}`: `E^{kᵢ(z)}` is a union of intervals of generation `F_{kᵢ(z)} ≤ nᵢ(z)`
    -- and contains `E^{N²}`, which meets `Q`.
    have hsub : leftCell (gen b N z i) q ⊆ retainedSet b N i (soriaGroup N z i) := by
      obtain ⟨x, hxQ, hxE⟩ := hQ
      have hEk : LeftDeterminedAt (gen b N z i) (retainedSet b N i (soriaGroup N z i)) :=
        leftDeterminedAt_retainedSet fun _ => groupFirst_le z i
      exact hEk.leftCell_subset hxQ (retainedSet_antitone hN hk.2 le_rfl hxE)
    refine ⟨hsub, fun l hkl hl => ?_⟩
    revert hl
    induction l, hkl using Nat.le_induction with
    | base =>
      intro _
      rw [Set.inter_eq_left.2 hsub, Nat.sub_self, mul_zero, pow_zero, one_mul]
    | succ l hkl ih =>
      intro hl
      -- For `l + 1 > kᵢ(z)`, `nᵢ(z) ≤ F_{l+1} - b`, so `Q` is a union of intervals of the
      -- generation of step `l + 1`.
      have hQdet : LeftDeterminedAt (groupFirst b N i (l + 1) - b) (leftCell (gen b N z i) q) :=
        leftDeterminedAt_leftCell (by
          have := gen_add_le_groupFirst (b := b) hN (z := z) (i := i) (g := l + 1)
            (by omega) hl
          omega) q
      have he : b * (l + 1 - soriaGroup N z i) = b + b * (l - soriaGroup N z i) := by
        rw [show l + 1 - soriaGroup N z i = (l - soriaGroup N z i) + 1 by omega, mul_add,
          mul_one, add_comm]
      rw [volume_inter_retainedSet_succ hN (by omega) hQdet, ih (by omega), ← mul_assoc,
        ← pow_add, he]

end

end Zygmund.DyadicFamilies.Soria
