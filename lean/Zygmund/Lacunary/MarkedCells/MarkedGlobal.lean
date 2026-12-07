module

public import Zygmund.Lacunary.MarkedCells.MarkedLocal
import Mathlib.Tactic

namespace Zygmund.Lacunary.MarkedCells

/-- The zero-based insertion rank of a real number among the marks. -/
private noncomputable def markRank (Y : Finset ℝ) (x : ℝ) : ℕ :=
  (Y.filter fun u => u < x).card

/-- A mark strictly between two arguments separates their insertion ranks. -/
private theorem markRank_lt_of_between {Y : Finset ℝ} {x y z : ℝ}
    (hy : y ∈ Y) (hxy : x < y) (hyz : y < z) : markRank Y x < markRank Y z := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro u hu
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans (hxy.trans hyz)⟩
  · intro h
    have hm : y ∈ Y.filter (fun u => u < z) := Finset.mem_filter.mpr ⟨hy, hyz⟩
    rw [← h] at hm
    exact hxy.asymm (Finset.mem_filter.mp hm).2

/-- Any block of `K` consecutive natural numbers contains a multiple of `K`. -/
private theorem exists_multiple_in_consecutive_block (a K : ℕ) (hK : 0 < K) :
    ∃ m : ℕ, a ≤ m ∧ m < a + K ∧ K ∣ m := by
  let b := a + K - 1
  let m := b / K * K
  have hmod := Nat.mod_lt b hK
  have hdecomp := Nat.mod_add_div b K
  have he : b % K + m = b := by simpa only [m, Nat.mul_comm] using hdecomp
  refine ⟨m, ?_, ?_, ⟨b / K, Nat.mul_comm _ _⟩⟩
  · omega
  · omega

/-- If an interval contains at least `K` of the ordered points, one of their
one-based indices is divisible by `K`. -/
private theorem orderedMarkBlock_hits_multiple {n K : ℕ} (hK : 0 < K)
    (point : Fin n ↪o ℝ) (l r : ℝ)
    (hc : K ≤ ((Finset.univ : Finset (Fin n)).filter
      (fun i => l < point i ∧ point i < r)).card) :
    ∃ i : Fin n, l < point i ∧ point i < r ∧ K ∣ (i.val + 1) := by
  classical
  let B := (Finset.univ : Finset (Fin n)).filter (fun i => l < point i ∧ point i < r)
  change K ≤ B.card at hc
  have hB : B.Nonempty := Finset.card_pos.mp (hK.trans_le hc)
  let first := B.min' hB
  let last := B.max' hB
  have hf : first ∈ B := Finset.min'_mem B hB
  have hl : last ∈ B := Finset.max'_mem B hB
  have hlen : B.card ≤ last.val + 1 - first.val := by
    calc
      B.card ≤ (Finset.Icc first.val last.val).card := by
        apply Finset.card_le_card_of_injOn (fun i : Fin n => i.val)
        · intro i hi
          exact Finset.mem_Icc.mpr ⟨B.min'_le _ hi, B.le_max' _ hi⟩
        · intro i _ j _ hij
          exact Fin.ext hij
      _ = last.val + 1 - first.val := Nat.card_Icc _ _
  obtain ⟨m, hfm, hml, hm⟩ :=
    exists_multiple_in_consecutive_block (first.val + 1) K hK
  have hmlast : m ≤ last.val + 1 := by omega
  let i : Fin n := ⟨m - 1, by have := last.isLt; omega⟩
  have hfi : first ≤ i := by change first.val ≤ m - 1; omega
  have hil : i ≤ last := by change m - 1 ≤ last.val; omega
  have hi : i.val + 1 = m := by change m - 1 + 1 = m; omega
  exact ⟨i,
    (Finset.mem_filter.mp hf).2.1.trans_le (point.monotone hfi),
    (point.monotone hil).trans_lt (Finset.mem_filter.mp hl).2.2,
    hi.symm ▸ hm⟩

/-- Among the indices from `1` to `n`, at most `n/K` are divisible by `K`. -/
private theorem card_multipleMarkIndices_le (n K : ℕ) (hK : 0 < K) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => K ∣ (i.val + 1))).card ≤ n / K := by
  classical
  let B := (Finset.univ : Finset (Fin n)).filter (fun i => K ∣ (i.val + 1))
  change B.card ≤ n / K
  calc
    B.card ≤ (Finset.Icc 1 (n / K)).card := by
      apply Finset.card_le_card_of_injOn (fun i : Fin n => (i.val + 1) / K)
      · intro i hi
        have hk := (Finset.mem_filter.mp hi).2
        obtain ⟨t, ht⟩ := hk
        apply Finset.mem_Icc.mpr
        change 1 ≤ (i.val + 1) / K ∧ (i.val + 1) / K ≤ n / K
        refine ⟨?_, Nat.div_le_div_right (by have := i.isLt; omega)⟩
        have ht' : 0 < t := by
          by_contra! hn
          have hzero : t = 0 := by omega
          simp [hzero] at ht
        rw [ht, Nat.mul_comm, Nat.mul_div_cancel _ hK]
        exact ht'
      · intro i hi j hj hij
        change (i.val + 1) / K = (j.val + 1) / K at hij
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        have hei := Nat.div_mul_cancel hi'
        have hej := Nat.div_mul_cancel hj'
        rw [hij, hej] at hei
        apply Fin.ext
        omega
    _ = n / K := by simp [Nat.card_Icc]

/-- The global count from marks separating different coordinate labels.
Group the intervals by their number of interior marks. -/
public theorem markedGlobalWidth {T : ℕ} (U : Finset (ℝ × ℤ))
    (Y : Finset ℝ) (label : (ℝ × ℤ) → Fin 3 → Fin (T + 1))
    (hlabel : Set.InjOn label (↑U : Set (ℝ × ℤ)))
    (hanti : IsAntichain (· ≤ ·) (label '' (↑U : Set (ℝ × ℤ))))
    (havoid : ∀ a ∈ U, ∀ i, markArgument i a ∉ Y)
    (hsep : ∀ a ∈ U, ∀ b ∈ U, ∀ i, label a i ≠ label b i →
      ∃ y ∈ Y, min (markArgument i a) (markArgument i b) < y ∧
        y < max (markArgument i a) (markArgument i b)) :
    U.card ≤ Y.card + 1 + 228 * Y.card *
      (if Y.card = 0 then 0 else Nat.log 2 Y.card + 1) := by
  classical
  let number (a : ℝ × ℤ) := (interiorMarks Y a).card
  let gaps := U.filter (fun a => number a = 0)
  let positive := U.filter (fun a => number a ≠ 0)
  have hnumber_le (a : ℝ × ℤ) : number a ≤ Y.card :=
    Finset.card_filter_le _ _
  -- The centre lies between the two endpoints of the interval.
  have hshadow (a : ℝ × ℤ) (i : Fin 3) :
      markArgument 1 a ≤ markArgument i a ∧ markArgument i a ≤ markArgument 0 a := by
    have hδ : 0 < (2 : ℝ) ^ a.2 := by positivity
    fin_cases i
    · change a.1 - (2 : ℝ) ^ a.2 ≤ a.1 + (2 : ℝ) ^ a.2 ∧ _ ≤ _
      exact ⟨by linarith, le_rfl⟩
    · change _ ≤ _ ∧ a.1 - (2 : ℝ) ^ a.2 ≤ a.1 + (2 : ℝ) ^ a.2
      exact ⟨le_rfl, by linarith⟩
    · change a.1 - (2 : ℝ) ^ a.2 ≤ a.1 ∧ a.1 ≤ a.1 + (2 : ℝ) ^ a.2
      exact ⟨by linarith, by linarith⟩
  -- A cell with no interior mark has its three arguments in one component of
  -- the complement of the marks, so they have equal insertion ranks.
  have hgap_rank {a : ℝ × ℤ} (ha : a ∈ gaps) (i : Fin 3) :
      markRank Y (markArgument i a) = markRank Y (markArgument 1 a) := by
    obtain ⟨haU, hzero⟩ := Finset.mem_filter.mp ha
    suffices hfilter : Y.filter (fun y => y < markArgument i a) =
        Y.filter (fun y => y < markArgument 1 a) from congrArg Finset.card hfilter
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨hyY, hyi⟩ := Finset.mem_filter.mp hy
      apply Finset.mem_filter.mpr
      refine ⟨hyY, ?_⟩
      by_contra! hly
      have hl : markArgument 1 a < y :=
        lt_of_le_of_ne hly (fun h => (havoid a haU 1) (h ▸ hyY))
      have hr : y < markArgument 0 a := hyi.trans_le (hshadow a i).2
      have hy' : y ∈ interiorMarks Y a := Finset.mem_filter.mpr ⟨hyY, hl, hr⟩
      have hpos : 0 < number a := Finset.card_pos.mpr ⟨y, hy'⟩
      omega
    · intro y hy
      obtain ⟨hyY, hyl⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyY, hyl.trans_le (hshadow a i).1⟩
  -- Zero-mark cells: different labels give different ranks, so at most `n + 1`.
  have hno : gaps.card ≤ Y.card + 1 := by
    calc
      gaps.card ≤ (Finset.range (Y.card + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun a => markRank Y (markArgument 1 a))
        · intro a _
          exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
        · intro a ha b hb hab
          have haU := (Finset.mem_filter.mp ha).1
          have hbU := (Finset.mem_filter.mp hb).1
          apply hlabel haU hbU
          funext i
          by_contra hne
          obtain ⟨y, hyY, hlo, hhi⟩ := hsep a haU b hbU i hne
          have heq : markRank Y (markArgument i a) = markRank Y (markArgument i b) :=
            (hgap_rank ha i).trans (hab.trans (hgap_rank hb i).symm)
          rcases le_total (markArgument i a) (markArgument i b) with hle | hle
          · rw [min_eq_left hle] at hlo
            rw [max_eq_right hle] at hhi
            exact (markRank_lt_of_between hyY hlo hhi).ne heq
          · rw [min_eq_right hle] at hlo
            rw [max_eq_left hle] at hhi
            exact (markRank_lt_of_between hyY hlo hhi).ne heq.symm
      _ = Y.card + 1 := Finset.card_range _
  let levels := if Y.card = 0 then 0 else Nat.log 2 Y.card + 1
  let atLevel (q : ℕ) := U.filter
    (fun a => 2 ^ q ≤ number a ∧ number a < 2 ^ (q + 1))
  -- The marks in increasing order `y_1 < ⋯ < y_n` (zero-based indices here).
  let mark := Y.orderEmbOfFin rfl
  have hmark (a : ℝ × ℤ) :
      ((Finset.univ : Finset (Fin Y.card)).filter
        (fun i => markArgument 1 a < mark i ∧ mark i < markArgument 0 a)).card =
      number a := by
    change _ = (interiorMarks Y a).card
    rw [← Finset.card_map mark.toEmbedding]
    congr 1
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_filter.mpr ⟨Y.orderEmbOfFin_mem rfl i, (Finset.mem_filter.mp hi).2⟩
    · intro hy
      obtain ⟨hyY, hyy⟩ := Finset.mem_filter.mp hy
      obtain ⟨i, rfl⟩ : y ∈ Set.range mark := by
        simpa only [mark, Finset.range_orderEmbOfFin] using (show y ∈ (Y : Set ℝ) from hyY)
      exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyy⟩, rfl⟩
  -- The level `q`: each such interval contains a mark `y_h` with `2^q ∣ h`; there
  -- are at most `n / 2^q` such marks, each in at most `228 * 2^q` intervals.
  have hlevel (q : ℕ) : (atLevel q).card ≤ 228 * Y.card := by
    let sampled := (Finset.univ : Finset (Fin Y.card)).filter (fun i => 2 ^ q ∣ (i.val + 1))
    let fibres (i : Fin Y.card) := U.filter (fun a => 2 ^ q ≤ number a ∧
      number a < 2 ^ (q + 1) ∧ mark i ∈ interiorMarks Y a)
    have hcover : atLevel q ⊆ sampled.biUnion fibres := by
      intro a ha
      obtain ⟨haU, hal, har⟩ := Finset.mem_filter.mp ha
      obtain ⟨i, hil, hir, hid⟩ :=
        orderedMarkBlock_hits_multiple (K := 2 ^ q) (by positivity) mark
          (markArgument 1 a) (markArgument 0 a) (by rw [hmark]; exact hal)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hid⟩,
        Finset.mem_filter.mpr ⟨haU, hal, har, Finset.mem_filter.mpr
          ⟨Y.orderEmbOfFin_mem rfl i, hil, hir⟩⟩⟩
    calc
      (atLevel q).card ≤ (sampled.biUnion fibres).card := Finset.card_le_card hcover
      _ ≤ sampled.card * (228 * 2 ^ q) :=
        Finset.card_biUnion_le_card_mul sampled fibres _ (fun i _ =>
          markedLocalWidth U Y label hlabel hanti havoid hsep q (mark i)
            (Y.orderEmbOfFin_mem rfl i))
      _ ≤ Y.card / 2 ^ q * (228 * 2 ^ q) :=
        Nat.mul_le_mul_right _ (card_multipleMarkIndices_le _ _ (by positivity))
      _ = 228 * (Y.card / 2 ^ q * 2 ^ q) := by ac_rfl
      _ ≤ 228 * Y.card := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  -- Every cell with a positive number of marks lies at some level `q ≤ log₂ n`.
  have hlevels : positive ⊆ (Finset.range levels).biUnion atLevel := by
    intro a ha
    obtain ⟨haU, hapos⟩ := Finset.mem_filter.mp ha
    change number a ≠ 0 at hapos
    have hYpos : Y.card ≠ 0 := by have := hnumber_le a; omega
    let q := Nat.log 2 (number a)
    have hql : 2 ^ q ≤ number a := Nat.pow_log_le_self _ hapos
    have hqr : number a < 2 ^ (q + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hq : q < levels := by
      have hq' : q ≤ Nat.log 2 Y.card := Nat.log_monotone (hnumber_le a)
      simp only [levels, hYpos, ite_false]
      omega
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr hq,
      Finset.mem_filter.mpr ⟨haU, hql, hqr⟩⟩
  have hpositive : positive.card ≤ levels * (228 * Y.card) := by
    calc
      positive.card ≤ ((Finset.range levels).biUnion atLevel).card :=
        Finset.card_le_card hlevels
      _ ≤ (Finset.range levels).card * (228 * Y.card) :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun q _ => hlevel q)
      _ = levels * (228 * Y.card) := by rw [Finset.card_range]
  change U.card ≤ Y.card + 1 + 228 * Y.card * levels
  have hsplit : gaps.card + positive.card = U.card :=
    Finset.card_filter_add_card_filter_not (s := U) (fun a => number a = 0)
  rw [mul_comm (228 * Y.card) levels, ← hsplit]
  exact Nat.add_le_add hno hpositive

end Zygmund.Lacunary.MarkedCells
