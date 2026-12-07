module

public import Zygmund.DependentSides.Soria.DigitConstruction.LocalScales
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Binary digits and dyadic cells of the line

The dyadic cell of generation `n ≥ 0` and index `q ∈ ℤ` is the interval
`(q 2^{-n}, (q + 1) 2^{-n}]`. A point `x` lies in the cell of index `⌈2^n x⌉ - 1`; we use
the `(lower, upper]` convention of the rectangles of `Zygmund.RectangleGeometry`, so that
the cells of each generation partition `ℝ` and every cell of generation `n` is the
disjoint union of its two children of generation `n + 1`.

The binary digit of `x` at position `p ≥ 1` is the parity of its cell index at generation
`p`. For `x ∈ (0, 1]` these are the digits of the binary expansion of `x` that does not
terminate in zeros; they differ from the digits of the terminating expansion only at the
dyadic rationals, a null set.

A set `S` is *determined at generation `k`* when membership in `S` depends only on the cell
of generation `k` containing the point. Such a set is a union of cells of generation `k`.
The main estimate: if `S` is determined at generation `n` and every position of a finite
set `P` exceeds `n`, then the points of `S` whose digits vanish at all positions of `P`
form a set of measure `2^{-|P|} |S|`. Each new position halves the measure, since each
cell of the preceding generation contains one child with digit zero.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

noncomputable section

/-! ## Cells and their indices -/

/-- The dyadic cell `(q 2^{-n}, (q + 1) 2^{-n}]` of generation `n`. -/
def dyadicCell (n : ℕ) (q : ℤ) : Set ℝ :=
  Set.Ioc ((q : ℝ) / 2 ^ n) (((q : ℝ) + 1) / 2 ^ n)

/-- The index `⌈2^n x⌉ - 1` of the cell of generation `n` containing `x`. -/
def cellIndex (n : ℕ) (x : ℝ) : ℤ :=
  ⌈(2 : ℝ) ^ n * x⌉ - 1

/-- The binary digit of `x` at position `p`: the parity of its cell index at generation `p`. -/
def digit (p : ℕ) (x : ℝ) : ℤ :=
  cellIndex p x % 2

/-- The points whose binary digits vanish at all positions of `P`. -/
def digitZeroSet (P : Finset ℕ) : Set ℝ :=
  {x | ∀ p ∈ P, digit p x = 0}

/-- Membership in `S` depends only on the cell of generation `k` containing the point. -/
def DeterminedAt (k : ℕ) (S : Set ℝ) : Prop :=
  ∀ x y, cellIndex k x = cellIndex k y → (x ∈ S ↔ y ∈ S)

theorem two_pow_pos' (n : ℕ) : (0 : ℝ) < 2 ^ n := pow_pos two_pos n

theorem mem_dyadicCell_iff {n : ℕ} {q : ℤ} {x : ℝ} :
    x ∈ dyadicCell n q ↔ cellIndex n x = q := by
  have h := two_pow_pos' n
  rw [dyadicCell, Set.mem_Ioc, cellIndex, sub_eq_iff_eq_add, Int.ceil_eq_iff,
    div_lt_iff₀ h, le_div_iff₀ h]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

theorem mem_dyadicCell_cellIndex (n : ℕ) (x : ℝ) : x ∈ dyadicCell n (cellIndex n x) :=
  mem_dyadicCell_iff.2 rfl

theorem measurableSet_dyadicCell (n : ℕ) (q : ℤ) : MeasurableSet (dyadicCell n q) :=
  measurableSet_Ioc

/-- A cell of generation `n` has length `2^{-n}`. -/
theorem volume_dyadicCell (n : ℕ) (q : ℤ) : volume (dyadicCell n q) = (2⁻¹ : ℝ≥0∞) ^ n := by
  have h : ((q : ℝ) + 1) / 2 ^ n - (q : ℝ) / 2 ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    field_simp
    ring
  rw [dyadicCell, Real.volume_Ioc, h, ENNReal.ofReal_inv_of_pos (two_pow_pos' n),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.inv_pow]

theorem dyadicCell_disjoint {n : ℕ} {q r : ℤ} (h : q ≠ r) :
    Disjoint (dyadicCell n q) (dyadicCell n r) := by
  refine Set.disjoint_left.2 fun x hq hr => h ?_
  rw [mem_dyadicCell_iff] at hq hr
  rw [← hq, ← hr]

/-- The cell index at a coarser generation is obtained by integer division:
`⌈2^n x⌉ - 1 = ⌊(⌈2^{n+k} x⌉ - 1) / 2^k⌋`. -/
theorem cellIndex_eq_div (n k : ℕ) (x : ℝ) :
    cellIndex n x = cellIndex (n + k) x / 2 ^ k := by
  set c := cellIndex (n + k) x with hc
  have hmem := mem_dyadicCell_cellIndex (n + k) x
  rw [← hc, dyadicCell, Set.mem_Ioc, div_lt_iff₀ (two_pow_pos' _),
    le_div_iff₀ (two_pow_pos' _)] at hmem
  have hk : (0 : ℤ) < 2 ^ k := pow_pos two_pos k
  set e := c / 2 ^ k with he
  have h1 : e * 2 ^ k ≤ c := Int.ediv_mul_le c hk.ne'
  have h2 : c < (e + 1) * 2 ^ k := Int.lt_ediv_add_one_mul_self c hk
  have h1' : (e : ℝ) * 2 ^ k ≤ c := by exact_mod_cast h1
  have h2' : (c : ℝ) + 1 ≤ ((e : ℝ) + 1) * 2 ^ k := by
    have : c + 1 ≤ (e + 1) * 2 ^ k := h2
    exact_mod_cast this
  have hpow : x * (2 : ℝ) ^ (n + k) = (2 ^ n * x) * 2 ^ k := by rw [pow_add]; ring
  rw [hpow] at hmem
  have hkpos := two_pow_pos' k
  rw [cellIndex, sub_eq_iff_eq_add, Int.ceil_eq_iff]
  push_cast
  constructor
  · -- `e 2^k ≤ c < 2^{n+k} x`
    have hA : (e : ℝ) * 2 ^ k < (2 ^ n * x) * 2 ^ k := by linarith [hmem.1]
    have := lt_of_mul_lt_mul_right hA hkpos.le
    linarith
  · -- `2^{n+k} x ≤ c + 1 ≤ (e + 1) 2^k`
    have hB : (2 ^ n * x) * 2 ^ k ≤ ((e : ℝ) + 1) * 2 ^ k := by linarith [hmem.2]
    exact le_of_mul_le_mul_right hB hkpos

theorem cellIndex_eq_div_of_le {n k : ℕ} (h : n ≤ k) (x : ℝ) :
    cellIndex n x = cellIndex k x / 2 ^ (k - n) := by
  have := cellIndex_eq_div n (k - n) x
  rwa [Nat.add_sub_cancel' h] at this

/-- The digit at position `p ≤ k` is read off from the cell index at generation `k`. -/
theorem digit_eq_of_le {p k : ℕ} (h : p ≤ k) (x : ℝ) :
    digit p x = cellIndex k x / 2 ^ (k - p) % 2 := by
  rw [digit, cellIndex_eq_div_of_le h]

/-! ## Sets determined at a generation -/

theorem DeterminedAt.mono {k k' : ℕ} {S : Set ℝ} (hS : DeterminedAt k S) (h : k ≤ k') :
    DeterminedAt k' S := fun x y hxy =>
  hS x y (by rw [cellIndex_eq_div_of_le h x, cellIndex_eq_div_of_le h y, hxy])

theorem DeterminedAt.inter {k : ℕ} {S T : Set ℝ} (hS : DeterminedAt k S)
    (hT : DeterminedAt k T) : DeterminedAt k (S ∩ T) := fun x y hxy =>
  and_congr (hS x y hxy) (hT x y hxy)

theorem determinedAt_dyadicCell {n k : ℕ} (h : n ≤ k) (q : ℤ) :
    DeterminedAt k (dyadicCell n q) := fun x y hxy => by
  simp only [mem_dyadicCell_iff, cellIndex_eq_div_of_le h x, cellIndex_eq_div_of_le h y, hxy]

theorem determinedAt_digitZeroSet {k : ℕ} {P : Finset ℕ} (h : ∀ p ∈ P, p ≤ k) :
    DeterminedAt k (digitZeroSet P) := fun x y hxy => by
  simp only [digitZeroSet, Set.mem_ofPred_eq]
  refine forall₂_congr fun p hp => ?_
  rw [digit_eq_of_le (h p hp) x, digit_eq_of_le (h p hp) y, hxy]

/-- A set determined at generation `k` is the union of the cells of generation `k` that it
contains. -/
theorem DeterminedAt.eq_iUnion {k : ℕ} {S : Set ℝ} (hS : DeterminedAt k S) :
    S = ⋃ q ∈ {q : ℤ | dyadicCell k q ⊆ S}, dyadicCell k q := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro hx
    refine ⟨cellIndex k x, fun y hy => ?_, mem_dyadicCell_cellIndex k x⟩
    exact (hS x y (mem_dyadicCell_iff.1 hy).symm).1 hx
  · rintro ⟨q, hq, hx⟩
    exact hq hx

/-! ## Halving -/

/-- Within a cell of generation `k`, the points with digit zero at position `k + 1` form the
child of index `2q`. -/
theorem dyadicCell_inter_digit_zero (k : ℕ) (q : ℤ) :
    dyadicCell k q ∩ {x | digit (k + 1) x = 0} = dyadicCell (k + 1) (2 * q) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_dyadicCell_iff, digit]
  have hdiv := cellIndex_eq_div k 1 x
  rw [pow_one] at hdiv
  exact ⟨fun ⟨hq, h0⟩ => by omega, fun h => ⟨by omega, by omega⟩⟩

/-- **Halving.** If `S` is determined at generation `k`, the points of `S` with digit zero at
position `k + 1` form half of `S`. -/
theorem volume_inter_digit_zero {k : ℕ} {S : Set ℝ} (hS : DeterminedAt k S) :
    volume (S ∩ {x | digit (k + 1) x = 0}) = 2⁻¹ * volume S := by
  set R := {q : ℤ | dyadicCell k q ⊆ S}
  have hR : R.Countable := Set.to_countable R
  have hS' := hS.eq_iUnion
  have hdisj : R.PairwiseDisjoint (dyadicCell k) := fun q _ r _ h => dyadicCell_disjoint h
  have hdisj' : R.PairwiseDisjoint fun q => dyadicCell (k + 1) (2 * q) :=
    fun q _ r _ h => dyadicCell_disjoint (by omega)
  have hinter : S ∩ {x | digit (k + 1) x = 0} = ⋃ q ∈ R, dyadicCell (k + 1) (2 * q) := by
    conv_lhs => rw [hS']
    rw [Set.iUnion₂_inter]
    refine Set.iUnion₂_congr fun q _ => dyadicCell_inter_digit_zero k q
  rw [hinter, measure_biUnion hR hdisj' fun q _ => measurableSet_dyadicCell _ _]
  conv_rhs => rw [hS', measure_biUnion hR hdisj fun q _ => measurableSet_dyadicCell _ _]
  simp only [volume_dyadicCell, pow_succ]
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext q
  ring

/-! ## Measure of digit constraints -/

/-- **Digit constraints after a generation.** If `S` is determined at generation `n` and every
position of `P` exceeds `n`, then `|S ∩ {digits vanish on P}| = 2^{-|P|} |S|`. -/
theorem volume_inter_digitZeroSet {n : ℕ} {S : Set ℝ} (hS : DeterminedAt n S) :
    ∀ (P : Finset ℕ), (∀ p ∈ P, n < p) →
      volume (S ∩ digitZeroSet P) = (2⁻¹ : ℝ≥0∞) ^ P.card * volume S := by
  intro P
  induction P using Finset.induction_on_max with
  | empty => intro _; simp [digitZeroSet]
  | insert p P hlt ih =>
    intro hP
    have hp : n < p := hP p (Finset.mem_insert_self p P)
    have hPn : ∀ q ∈ P, n < q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hnotin : p ∉ P := fun h => lt_irrefl p (hlt p h)
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    have hdet : DeterminedAt k (S ∩ digitZeroSet P) :=
      (hS.mono (by omega)).inter (determinedAt_digitZeroSet fun q hq => by
        have := hlt q hq; omega)
    have hset : S ∩ digitZeroSet (insert (k + 1) P) =
        (S ∩ digitZeroSet P) ∩ {x | digit (k + 1) x = 0} := by
      ext x
      simp only [digitZeroSet, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert,
        forall_eq_or_imp]
      tauto
    rw [hset, volume_inter_digit_zero hdet, ih hPn, Finset.card_insert_of_notMem hnotin,
      pow_succ]
    ring

/-- Digits at positions up to the generation of a cell are constant on the cell. -/
theorem digit_eq_of_mem_dyadicCell {p n : ℕ} (h : p ≤ n) {q : ℤ} {x : ℝ}
    (hx : x ∈ dyadicCell n q) : digit p x = q / 2 ^ (n - p) % 2 := by
  rw [digit_eq_of_le h, mem_dyadicCell_iff.1 hx]

/-- The unit interval `(0, 1]` is the cell of generation `0` and index `0`. -/
theorem dyadicCell_zero_zero : dyadicCell 0 0 = Set.Ioc 0 1 := by
  simp [dyadicCell]

theorem measurable_cellIndex (n : ℕ) : Measurable (cellIndex n) :=
  (Int.measurable_ceil.comp (measurable_const.mul measurable_id)).sub_const 1

theorem measurableSet_digitZeroSet (P : Finset ℕ) : MeasurableSet (digitZeroSet P) := by
  have h : digitZeroSet P = ⋂ p ∈ P, (fun x => digit p x) ⁻¹' {0} := by
    ext x
    simp [digitZeroSet]
  rw [h]
  exact MeasurableSet.biInter P.countable_toSet fun p _ =>
    ((measurable_of_countable fun z : ℤ => z % 2).comp (measurable_cellIndex p))
      (measurableSet_singleton 0)

/-- A set of the line, viewed as a set of one-dimensional coordinate blocks, keeps its
measure. -/
theorem volume_preimage_eval_zero {S : Set ℝ} (hS : MeasurableSet S) :
    volume ((fun y : Fin 1 → ℝ => y 0) ⁻¹' S) = volume S :=
  (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage hS.nullMeasurableSet

/-! ## The marked digits of the construction

Fix `N ≥ 2` and `b ≥ 1`, and the scale tuples of `LocalScales`. In coordinate `i`, the
group of position `g ∈ {1, …, N²}` begins at the generation `F_i(g)`, the least generation
`nᵢ(z)` with `kᵢ(z) = g`. Its `b` marked digit positions are `F_i(g) - b + 1, …, F_i(g)`,
the positions ending at the first generation of the group. -/

/-- The generation `nᵢ(z)` as a natural number (it is at least `b ≥ 0`). -/
def gen (b N : ℕ) (z : ScaleIndex N) (i : Fin 4) : ℕ :=
  (soriaGen b N z i).toNat

/-- The first generation `F_i(g)` of the group of position `g` in coordinate `i`. -/
def groupFirst (b N : ℕ) (i : Fin 4) (g : ℕ) : ℕ :=
  sInf {n | ∃ z : ScaleIndex N, soriaGroup N z i = g ∧ gen b N z i = n}

/-- The `b` marked positions `F_i(g) - b + 1, …, F_i(g)` of the group `g`. -/
def markBlock (b N : ℕ) (i : Fin 4) (g : ℕ) : Finset ℕ :=
  Finset.Ioc (groupFirst b N i g - b) (groupFirst b N i g)

/-- All marked positions of coordinate `i`: the blocks of the `N²` groups. -/
def marks (b N : ℕ) (i : Fin 4) : Finset ℕ :=
  (Finset.Icc 1 (N ^ 2)).biUnion (markBlock b N i)

/-- The marked positions at most `nᵢ(z)`: those of the first `kᵢ(z)` groups. -/
def lowMarks (b N : ℕ) (z : ScaleIndex N) (i : Fin 4) : Finset ℕ :=
  (marks b N i).filter (· ≤ gen b N z i)

/-- The marked positions after `nᵢ(z)`: those of the later groups. -/
def highMarks (b N : ℕ) (z : ScaleIndex N) (i : Fin 4) : Finset ℕ :=
  (marks b N i).filter (gen b N z i < ·)

/-! ## Generations and first generations of groups

The generations `nᵢ(z) ≥ b` are natural numbers. By the separation of `LocalScales`, the
first generations of the groups increase by at least `b` from one group to the next.
A tuple `z` has its generation `nᵢ(z)` at least the first generation of
its own group, and at least `b` below the first generation of every later group. -/

section Marks

variable {b N : ℕ}

/-- The natural-number generation `gen b N z i` is the integer generation `nᵢ(z) ≥ b`. -/
theorem gen_cast (hN : 2 ≤ N) (z : ScaleIndex N) (i : Fin 4) :
    (gen b N z i : ℤ) = soriaGen b N z i :=
  Int.toNat_of_nonneg ((Int.natCast_nonneg b).trans (le_soriaGen b hN z i))

/-- Every generation is at least `b`. -/
theorem le_gen (hN : 2 ≤ N) (z : ScaleIndex N) (i : Fin 4) : b ≤ gen b N z i := by
  have h := le_soriaGen b hN z i
  rw [← gen_cast hN] at h
  exact_mod_cast h

/-- **Separation**: if `kᵢ(z) < kᵢ(z')` then `nᵢ(z) + b ≤ nᵢ(z')`. -/
theorem gen_add_le_of_soriaGroup_lt (hN : 2 ≤ N) {z z' : ScaleIndex N} {i : Fin 4}
    (h : soriaGroup N z i < soriaGroup N z' i) : gen b N z i + b ≤ gen b N z' i := by
  have := soriaGen_add_le_of_soriaGroup_lt b hN z z' i h
  rw [← gen_cast hN, ← gen_cast hN] at this
  exact_mod_cast this

/-- The `N³` scale tuples are distinct: distinct tuples have incomparable group positions, so
by separation some generation differs. -/
theorem gen_injective (hN : 2 ≤ N) (hb : 1 ≤ b) {z z' : ScaleIndex N}
    (h : ∀ i, gen b N z i = gen b N z' i) : z = z' := by
  by_contra hne
  obtain ⟨i, hi⟩ := exists_soriaGroup_lt hne
  have := gen_add_le_of_soriaGroup_lt (b := b) hN hi
  rw [h i] at this
  omega

/-- The first generation `F_i(g)` of a group `g ∈ {1, …, N²}` is attained by some tuple of
that group. -/
theorem groupFirst_spec (hN : 2 ≤ N) (i : Fin 4) {g : ℕ} (hg1 : 1 ≤ g) (hg2 : g ≤ N ^ 2) :
    ∃ z : ScaleIndex N, soriaGroup N z i = g ∧ gen b N z i = groupFirst b N i g := by
  obtain ⟨z, hz⟩ := soriaGroup_surjective N (by omega) i g hg1 hg2
  exact Nat.sInf_mem (s := {n | ∃ z : ScaleIndex N, soriaGroup N z i = g ∧ gen b N z i = n})
    ⟨gen b N z i, z, hz, rfl⟩

/-- The generation of a tuple is at least the first generation of its group. -/
theorem groupFirst_le (z : ScaleIndex N) (i : Fin 4) :
    groupFirst b N i (soriaGroup N z i) ≤ gen b N z i :=
  Nat.sInf_le ⟨z, rfl, rfl⟩

/-- Every first generation is at least `b`. -/
theorem le_groupFirst (hN : 2 ≤ N) (i : Fin 4) {g : ℕ} (hg1 : 1 ≤ g) (hg2 : g ≤ N ^ 2) :
    b ≤ groupFirst b N i g := by
  obtain ⟨z, -, hz⟩ := groupFirst_spec (b := b) hN i hg1 hg2
  rw [← hz]
  exact le_gen hN z i

/-- The groups up to `kᵢ(z)` begin at or before `nᵢ(z)`. -/
theorem groupFirst_le_gen (hN : 2 ≤ N) {z : ScaleIndex N} {i : Fin 4} {g : ℕ} (hg1 : 1 ≤ g)
    (hg : g ≤ soriaGroup N z i) : groupFirst b N i g ≤ gen b N z i := by
  obtain ⟨z₀, hz₀, hF⟩ :=
    groupFirst_spec (b := b) hN i hg1 (hg.trans (soriaGroup_mem_Icc z i).2)
  rcases hg.lt_or_eq with hlt | heq
  · rw [← hz₀] at hlt
    have := gen_add_le_of_soriaGroup_lt (b := b) hN hlt
    omega
  · rw [heq]
    exact groupFirst_le z i

/-- The groups after `kᵢ(z)` begin at least `b` generations after `nᵢ(z)`. -/
theorem gen_add_le_groupFirst (hN : 2 ≤ N) {z : ScaleIndex N} {i : Fin 4} {g : ℕ}
    (hg : soriaGroup N z i < g) (hg2 : g ≤ N ^ 2) : gen b N z i + b ≤ groupFirst b N i g := by
  obtain ⟨z', hz', hF⟩ := groupFirst_spec (b := b) hN i (by omega) hg2
  rw [← hF]
  exact gen_add_le_of_soriaGroup_lt hN (by rw [hz']; exact hg)

/-- Successive first generations: `F_i(g) + b ≤ F_i(g')` for `1 ≤ g < g' ≤ N²`. -/
theorem groupFirst_add_le (hN : 2 ≤ N) (i : Fin 4) {g g' : ℕ} (hg1 : 1 ≤ g) (hgg : g < g')
    (hg2 : g' ≤ N ^ 2) : groupFirst b N i g + b ≤ groupFirst b N i g' := by
  obtain ⟨z, hz, hF⟩ := groupFirst_spec (b := b) hN i hg1 (by omega)
  rw [← hF]
  exact gen_add_le_groupFirst hN (by rw [hz]; exact hgg) hg2

/-! ## The marked positions

The block of the group `g` consists of the positions `F_i(g) - b < p ≤ F_i(g)`. Blocks of
distinct groups are disjoint; the blocks of the groups up to `kᵢ(z)` lie at positions at most
`nᵢ(z)`, and those of the later groups lie after `nᵢ(z)`. -/

theorem mem_markBlock {i : Fin 4} {g p : ℕ} :
    p ∈ markBlock b N i g ↔ groupFirst b N i g - b < p ∧ p ≤ groupFirst b N i g :=
  Finset.mem_Ioc

/-- Marked positions are at least `1`. -/
theorem one_le_of_mem_marks (_hN : 2 ≤ N) (_hb : 1 ≤ b) {i : Fin 4} {p : ℕ}
    (hp : p ∈ marks b N i) : 1 ≤ p := by
  obtain ⟨g, -, hpg⟩ := Finset.mem_biUnion.1 hp
  rw [mem_markBlock] at hpg
  omega

/-- Each group has `b` marked positions. -/
theorem card_markBlock (hN : 2 ≤ N) (hb : 1 ≤ b) {i : Fin 4} {g : ℕ} (hg1 : 1 ≤ g)
    (hg2 : g ≤ N ^ 2) : (markBlock b N i g).card = b := by
  have := le_groupFirst (b := b) hN i hg1 hg2
  rw [markBlock, Nat.card_Ioc]
  omega

/-- Blocks of distinct groups are disjoint. -/
theorem disjoint_markBlock (hN : 2 ≤ N) (i : Fin 4) {g g' : ℕ} (hg1 : 1 ≤ g)
    (hg2 : g ≤ N ^ 2) (hg1' : 1 ≤ g') (hg2' : g' ≤ N ^ 2) (hne : g ≠ g') :
    Disjoint (markBlock b N i g) (markBlock b N i g') := by
  refine Finset.disjoint_left.2 fun p hp hp' => ?_
  rw [mem_markBlock] at hp hp'
  rcases lt_or_gt_of_ne hne with h | h
  · have := groupFirst_add_le (b := b) hN i hg1 h hg2'
    omega
  · have := groupFirst_add_le (b := b) hN i hg1' h hg2
    omega

/-- A union of blocks of groups in `{1, …, N²}` has `b` positions per group. -/
theorem card_biUnion_markBlock (hN : 2 ≤ N) (hb : 1 ≤ b) (i : Fin 4) {s : Finset ℕ}
    (hs : s ⊆ Finset.Icc 1 (N ^ 2)) : (s.biUnion (markBlock b N i)).card = b * s.card := by
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun g hg =>
      card_markBlock hN hb (Finset.mem_Icc.1 (hs hg)).1 (Finset.mem_Icc.1 (hs hg)).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  · intro g hg g' hg' hne
    have h1 := Finset.mem_Icc.1 (hs (Finset.mem_coe.1 hg))
    have h2 := Finset.mem_Icc.1 (hs (Finset.mem_coe.1 hg'))
    exact disjoint_markBlock hN i h1.1 h1.2 h2.1 h2.2 hne

/-- Each coordinate has `bN²` marked positions. -/
theorem card_marks (hN : 2 ≤ N) (hb : 1 ≤ b) (i : Fin 4) : (marks b N i).card = b * N ^ 2 := by
  rw [marks, card_biUnion_markBlock hN hb i subset_rfl, Nat.card_Icc, Nat.add_sub_cancel]

/-- The blocks of the groups up to `kᵢ(z)` consist of positions at most `nᵢ(z)`. -/
theorem markBlock_subset_lowMarks (hN : 2 ≤ N) (_hb : 1 ≤ b) {z : ScaleIndex N} {i : Fin 4}
    {g : ℕ} (hg1 : 1 ≤ g) (hg : g ≤ soriaGroup N z i) :
    markBlock b N i g ⊆ lowMarks b N z i := by
  have hk := (soriaGroup_mem_Icc z i).2
  have hF := groupFirst_le_gen (b := b) hN hg1 hg
  intro p hp
  refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨g, Finset.mem_Icc.2 ⟨hg1, hg.trans hk⟩, hp⟩, ?_⟩
  rw [mem_markBlock] at hp
  omega

/-- The blocks of the groups after `kᵢ(z)` consist of positions after `nᵢ(z)`. -/
theorem lt_of_mem_markBlock (hN : 2 ≤ N) (_hb : 1 ≤ b) {z : ScaleIndex N} {i : Fin 4} {g : ℕ}
    (hg : soriaGroup N z i < g) (hg2 : g ≤ N ^ 2) {p : ℕ} (hp : p ∈ markBlock b N i g) :
    gen b N z i < p := by
  have := gen_add_le_groupFirst (b := b) hN hg hg2
  rw [mem_markBlock] at hp
  omega

/-- The marked positions after `nᵢ(z)` are exactly those of the groups after `kᵢ(z)`. -/
theorem highMarks_eq (hN : 2 ≤ N) (hb : 1 ≤ b) (z : ScaleIndex N) (i : Fin 4) :
    highMarks b N z i = (Finset.Ioc (soriaGroup N z i) (N ^ 2)).biUnion (markBlock b N i) := by
  ext p
  simp only [highMarks, marks, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨g, ⟨hg1, hg2⟩, hp⟩, hlt⟩
    refine ⟨g, ⟨?_, hg2⟩, hp⟩
    by_contra hle
    have := groupFirst_le_gen (b := b) hN hg1 (not_lt.1 hle)
    rw [mem_markBlock] at hp
    omega
  · rintro ⟨g, ⟨hg1, hg2⟩, hp⟩
    exact ⟨⟨g, ⟨by omega, hg2⟩, hp⟩, lt_of_mem_markBlock hN hb hg1 hg2 hp⟩

/-- An interval of generation `nᵢ(z)` leaves the `b (N² - kᵢ(z))` marked digits of the later
groups free. -/
theorem card_highMarks (hN : 2 ≤ N) (hb : 1 ≤ b) (z : ScaleIndex N) (i : Fin 4) :
    (highMarks b N z i).card = b * (N ^ 2 - soriaGroup N z i) := by
  rw [highMarks_eq hN hb, card_biUnion_markBlock hN hb i, Nat.card_Ioc]
  intro g hg
  rw [Finset.mem_Ioc] at hg
  exact Finset.mem_Icc.2 ⟨by omega, hg.2⟩

/-- The marked positions split into those at most `nᵢ(z)` and those after it. -/
theorem lowMarks_union_highMarks (z : ScaleIndex N) (i : Fin 4) :
    lowMarks b N z i ∪ highMarks b N z i = marks b N i := by
  ext p
  simp only [lowMarks, highMarks, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    rcases le_or_gt p (gen b N z i) with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩

/-! ## Digit constraints on cells -/

/-- More constrained positions give a smaller set. -/
theorem digitZeroSet_antitone {P Q : Finset ℕ} (h : P ⊆ Q) :
    digitZeroSet Q ⊆ digitZeroSet P :=
  fun _ hx p hp => hx p (h hp)

/-- Constraints on `P ∪ Q` are the constraints on `P` together with those on `Q`. -/
theorem digitZeroSet_union (P Q : Finset ℕ) :
    digitZeroSet (P ∪ Q) = digitZeroSet P ∩ digitZeroSet Q :=
  Set.ext fun _ => ⟨fun hx => ⟨fun p hp => hx p (Finset.mem_union_left _ hp),
    fun p hp => hx p (Finset.mem_union_right _ hp)⟩,
    fun ⟨h1, h2⟩ p hp => (Finset.mem_union.1 hp).elim (h1 p) (h2 p)⟩

/-- A point of `(0, 1]` lies in a cell of index `0 ≤ q < 2^n`. -/
theorem cellIndex_mem_Ico {n : ℕ} {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 ≤ cellIndex n x ∧ cellIndex n x < 2 ^ n := by
  have hpos := two_pow_pos' n
  have h1 : 0 < (2 : ℝ) ^ n * x := mul_pos hpos hx.1
  have h2 : (2 : ℝ) ^ n * x ≤ ((2 ^ n : ℤ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_right hpos.le hx.2
  have c1 : 0 < ⌈(2 : ℝ) ^ n * x⌉ := Int.ceil_pos.2 h1
  have c2 : ⌈(2 : ℝ) ^ n * x⌉ ≤ 2 ^ n := Int.ceil_le.2 h2
  unfold cellIndex
  omega

/-- The cells of generation `n` and index `0 ≤ q < 2^n` lie in `(0, 1]`. -/
theorem dyadicCell_subset_unit {n : ℕ} {q : ℤ} (h0 : 0 ≤ q) (h1 : q < 2 ^ n) :
    dyadicCell n q ⊆ Set.Ioc 0 1 := by
  intro x hx
  have hpos := two_pow_pos' n
  have h0' : (0 : ℝ) ≤ q := by exact_mod_cast h0
  have h1' : (q : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast (show q + 1 ≤ 2 ^ n by omega)
  rw [dyadicCell, Set.mem_Ioc, div_lt_iff₀ hpos, le_div_iff₀ hpos] at hx
  constructor
  · nlinarith
  · nlinarith

/-- **The measure of the marked set in one coordinate**: the points of `(0, 1]`
whose `bN²` marked digits vanish form a set of measure `2^{-bN²}`. -/
theorem volume_unit_inter_marks (hN : 2 ≤ N) (hb : 1 ≤ b) (i : Fin 4) :
    volume (dyadicCell 0 0 ∩ digitZeroSet (marks b N i)) = (2⁻¹ : ℝ≥0∞) ^ (b * N ^ 2) := by
  rw [volume_inter_digitZeroSet (determinedAt_dyadicCell le_rfl 0) (marks b N i)
    fun p hp => one_le_of_mem_marks hN hb hp, card_marks hN hb, volume_dyadicCell, pow_zero,
    mul_one]

/-- **Density on a kept interval**: on an interval of generation
`nᵢ(z)` where the marked digits of the first `kᵢ(z)` groups vanish, the marked digits of the
later `N² - kᵢ(z)` groups vanish on a fraction `2^{-b(N² - kᵢ(z))}`. -/
theorem volume_keptCell_inter_marks (hN : 2 ≤ N) (hb : 1 ≤ b) (z : ScaleIndex N) (i : Fin 4)
    {q : ℤ} (hq : dyadicCell (gen b N z i) q ⊆ digitZeroSet (lowMarks b N z i)) :
    volume (dyadicCell (gen b N z i) q ∩ digitZeroSet (marks b N i)) =
      (2⁻¹ : ℝ≥0∞) ^ (b * (N ^ 2 - soriaGroup N z i)) * (2⁻¹ : ℝ≥0∞) ^ gen b N z i := by
  have hset : dyadicCell (gen b N z i) q ∩ digitZeroSet (marks b N i) =
      dyadicCell (gen b N z i) q ∩ digitZeroSet (highMarks b N z i) := by
    rw [← lowMarks_union_highMarks (b := b) z i, digitZeroSet_union, ← Set.inter_assoc,
      Set.inter_eq_left.2 hq]
  rw [hset, volume_inter_digitZeroSet (determinedAt_dyadicCell le_rfl q) (highMarks b N z i)
    fun p hp => (Finset.mem_filter.1 hp).2, card_highMarks hN hb, volume_dyadicCell]

/-- **The next block**: on any interval of generation `nᵢ(z)`, the `b`
marked digits of the group `kᵢ(z) + 1` vanish on a fraction `2^{-b}`. -/
theorem volume_cell_inter_nextBlock (hN : 2 ≤ N) (hb : 1 ≤ b) (z : ScaleIndex N) (i : Fin 4)
    (hk : soriaGroup N z i < N ^ 2) (q : ℤ) :
    volume (dyadicCell (gen b N z i) q ∩
        digitZeroSet (markBlock b N i (soriaGroup N z i + 1))) =
      (2⁻¹ : ℝ≥0∞) ^ b * (2⁻¹ : ℝ≥0∞) ^ gen b N z i := by
  rw [volume_inter_digitZeroSet (determinedAt_dyadicCell le_rfl q) _
    fun p hp => lt_of_mem_markBlock hN hb (Nat.lt_succ_self _) hk hp,
    card_markBlock hN hb (by omega) hk, volume_dyadicCell]

/-- **Each marked point lies in a kept interval**: the interval of
generation `nᵢ(z)` containing a point whose marked digits vanish has vanishing marked digits
in the first `kᵢ(z)` groups, since these digits are constant on the interval. -/
theorem cell_subset_lowMarks_of_mem (_hN : 2 ≤ N) (_hb : 1 ≤ b) (z : ScaleIndex N) (i : Fin 4)
    {x : ℝ} (hx : x ∈ digitZeroSet (marks b N i)) :
    dyadicCell (gen b N z i) (cellIndex (gen b N z i) x) ⊆ digitZeroSet (lowMarks b N z i) := by
  have hdet : DeterminedAt (gen b N z i) (digitZeroSet (lowMarks b N z i)) :=
    determinedAt_digitZeroSet fun p hp => (Finset.mem_filter.1 hp).2
  have hx' : x ∈ digitZeroSet (lowMarks b N z i) :=
    digitZeroSet_antitone (Finset.filter_subset _ _) hx
  intro y hy
  exact (hdet x y (mem_dyadicCell_iff.1 hy).symm).1 hx'

end Marks

end

end Zygmund.DyadicFamilies.Soria
