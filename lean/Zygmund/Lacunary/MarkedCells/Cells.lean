module

public import Zygmund.Lacunary.MarkedCells.MarkedGlobal
import Mathlib.Tactic

namespace Zygmund.Lacunary.MarkedCells

open Classical

/-- The incomparable cells for a lacunary log-ratio for three ordered interval partitions. -/
public theorem lacunaryIncomparableCellCount :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ) (I : Fin 3 → Fin (T + 1) → Set ℝ)
        (A : Finset (Fin 3 → Fin (T + 1))),
        (∀ i j, (I i j).Nonempty) →
        (∀ i j, Set.OrdConnected (I i j)) →
        (∀ i x, ∃ j, x ∈ I i j) →
        (∀ i j k, j < k → ∀ x ∈ I i j, ∀ y ∈ I i k, x < y) →
        IsAntichain (· ≤ ·) (↑A : Set (Fin 3 → Fin (T + 1))) →
        ((A.filter (fun (u : Fin 3 → Fin (T + 1)) => ∃ (z : ℝ) (k : ℤ), ∀ i,
          Zygmund.Lacunary.lacunaryScaleTuple z k i ∈ I i (u i))).card : ℝ) ≤
          C * (1 + (T : ℝ)) * Real.log (Real.exp 1 + (T : ℝ)) := by
  classical
  /- A common finite set of marks separates unequal labels in the three ordered
  coordinates. Each mark is `ε` below the minimum of one label group, where `ε`
  is smaller than every positive distance between attained arguments. -/
  have exists_cellSeparatorMarks {T : ℕ} (U : Finset (ℝ × ℤ))
      (arg : Fin 3 → ℝ × ℤ → ℝ) (rank : Fin 3 → ℝ × ℤ → Fin (T + 1))
      (hmono : ∀ i a, a ∈ U → ∀ b, b ∈ U →
        arg i a ≤ arg i b → rank i a ≤ rank i b) :
      ∃ Y : Finset ℝ, Y.card ≤ 3 * (T + 1) ∧
        (∀ a ∈ U, ∀ i, arg i a ∉ Y) ∧
        ∀ a ∈ U, ∀ b ∈ U, ∀ i, rank i a ≠ rank i b →
          ∃ y ∈ Y, min (arg i a) (arg i b) < y ∧ y < max (arg i a) (arg i b) := by
    let X := ((Finset.univ : Finset (Fin 3)).product U).image
      (fun p => arg p.1 p.2)
    have hX (i : Fin 3) {a : ℝ × ℤ} (ha : a ∈ U) : arg i a ∈ X :=
      Finset.mem_image.mpr ⟨(i, a), Finset.mem_product.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
    let distances := ((X.product X).filter (fun p => p.1 ≠ p.2)).image
      (fun p => |p.1 - p.2|)
    have hexists : ∃ ε > (0 : ℝ), ∀ x ∈ X, ∀ z ∈ X, x ≠ z → ε < |x - z| := by
      by_cases hn : distances.Nonempty
      · let d := distances.min' hn
        have hdpos : 0 < d := by
          obtain ⟨⟨x, z⟩, hxz, he⟩ := Finset.mem_image.mp (Finset.min'_mem distances hn)
          have hne : x ≠ z := (Finset.mem_filter.mp hxz).2
          dsimp only [d]
          rw [← he]
          exact abs_pos.mpr (sub_ne_zero.mpr hne)
        refine ⟨d / 2, by positivity, ?_⟩
        intro x hx z hz hne
        have hmem : |x - z| ∈ distances := Finset.mem_image.mpr
          ⟨(x, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hz⟩, hne⟩, rfl⟩
        exact (show d / 2 < d by linarith).trans_le (Finset.min'_le _ _ hmem)
      · refine ⟨1, zero_lt_one, ?_⟩
        intro x hx z hz hne
        exact (hn ⟨|x - z|, Finset.mem_image.mpr
          ⟨(x, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hz⟩, hne⟩, rfl⟩⟩).elim
    obtain ⟨ε, hε, hsmall⟩ := hexists
    let group (i : Fin 3) (j : Fin (T + 1)) := (U.filter fun a => rank i a = j).image (arg i)
    let active := ((Finset.univ : Finset (Fin 3)).product
      (Finset.univ : Finset (Fin (T + 1)))).filter (fun p => (group p.1 p.2).Nonempty)
    have hnonempty (p : active) : (group p.val.1 p.val.2).Nonempty :=
      (Finset.mem_filter.mp p.property).2
    let groupMin (p : active) : ℝ := (group p.val.1 p.val.2).min' (hnonempty p)
    let Y := active.attach.image (fun p => groupMin p - ε)
    have hminRep (p : active) : ∃ a ∈ U,
        rank p.val.1 a = p.val.2 ∧ arg p.val.1 a = groupMin p := by
      obtain ⟨a, ha, h⟩ := Finset.mem_image.mp
        (Finset.min'_mem (group p.val.1 p.val.2) (hnonempty p))
      exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, h⟩
    have hminX (p : active) : groupMin p ∈ X := by
      obtain ⟨a, ha, _, h⟩ := hminRep p
      rw [← h]
      exact hX p.val.1 ha
    have hY : Y.card ≤ 3 * (T + 1) := by
      calc
        Y.card ≤ active.attach.card := Finset.card_image_le
        _ = active.card := Finset.card_attach
        _ ≤ (((Finset.univ : Finset (Fin 3)).product
            (Finset.univ : Finset (Fin (T + 1)))).card) := Finset.card_filter_le _ _
        _ = 3 * (T + 1) := by simp
    refine ⟨Y, hY, ?_, ?_⟩
    · -- A mark lies strictly below the attained minimum it was built from, by less
      -- than any positive distance between attained arguments.
      intro a ha i hmem
      obtain ⟨p, _, h⟩ := Finset.mem_image.mp hmem
      change groupMin p - ε = arg i a at h
      have hlt : arg i a < groupMin p := by linarith
      have hε' := hsmall (groupMin p) (hminX p) (arg i a) (hX i ha) hlt.ne'
      rw [abs_of_pos (sub_pos.mpr hlt)] at hε'
      linarith
    · -- If `arg i a ≤ arg i b` with different ranks, then `rank i a < rank i b`; the
      -- mark below the minimum of the group of `b` lies strictly between them.
      have hsepOrdered (a : ℝ × ℤ) (ha : a ∈ U) (b : ℝ × ℤ) (hb : b ∈ U)
          (i : Fin 3) (hab : arg i a ≤ arg i b) (hne : rank i a ≠ rank i b) :
          ∃ y ∈ Y, arg i a < y ∧ y < arg i b := by
        have hlt : rank i a < rank i b := lt_of_le_of_ne (hmono i a ha b hb hab) hne
        have hbGroup : arg i b ∈ group i (rank i b) :=
          Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩, rfl⟩
        let p : active := ⟨(i, rank i b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            ⟨arg i b, hbGroup⟩⟩⟩
        have hminb : groupMin p ≤ arg i b := Finset.min'_le _ _ hbGroup
        obtain ⟨c, hc, hrank, harg⟩ := hminRep p
        change rank i c = rank i b at hrank
        change arg i c = groupMin p at harg
        have hamin : arg i a < groupMin p := by
          by_contra! hca
          rw [← harg] at hca
          have hle := hmono i c hc a ha hca
          rw [hrank] at hle
          exact hlt.not_ge hle
        have hε' := hsmall (groupMin p) (hminX p) (arg i a) (hX i ha) hamin.ne'
        rw [abs_of_pos (sub_pos.mpr hamin)] at hε'
        exact ⟨groupMin p - ε, Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩,
          by linarith, by linarith⟩
      intro a ha b hb i hne
      rcases le_total (arg i a) (arg i b) with hab | hba
      · simpa [min_eq_left hab, max_eq_right hab] using hsepOrdered a ha b hb i hab hne
      · simpa [min_eq_right hba, max_eq_left hba] using hsepOrdered b hb a ha i hba hne.symm
  refine ⟨5000, by norm_num, ?_⟩
  intro T I A hne hoc hcov hord hanti
  -- A point determines its interval in each coordinate.
  have labelUnique : ∀ (i : Fin 3) (j k : Fin (T + 1)) (x : ℝ),
      x ∈ I i j → x ∈ I i k → j = k := by
    intro i j k x hj hk
    rcases lt_trichotomy j k with h | h | h
    · exact absurd (hord i j k h x hj x hk) (lt_irrefl x)
    · exact h
    · exact absurd (hord i k j h x hk x hj) (lt_irrefl x)
  -- Discard the cells missing `Γ`.
  let F := A.filter (fun (u : Fin 3 → Fin (T + 1)) => ∃ (z : ℝ) (k : ℤ), ∀ i,
    Zygmund.Lacunary.lacunaryScaleTuple z k i ∈ I i (u i))
  -- For each remaining cell `u` choose `(z_u, k_u)` with `δ_u = 2 ^ k_u`.
  let w : (Fin 3 → Fin (T + 1)) → ℝ × ℤ := fun u =>
    if h : ∃ (z : ℝ) (k : ℤ), ∀ i,
        Zygmund.Lacunary.lacunaryScaleTuple z k i ∈ I i (u i) then
      (h.choose, h.choose_spec.choose) else (0, 0)
  have hw : ∀ u ∈ F, ∀ i,
      Zygmund.Lacunary.lacunaryScaleTuple (w u).1 (w u).2 i ∈ I i (u i) := by
    intro u hu i
    have h := (Finset.mem_filter.mp hu).2
    have hwu : w u = (h.choose, h.choose_spec.choose) := dite_eq_left h
    rw [hwu]
    exact h.choose_spec.choose_spec i
  -- The chosen point determines the cell, since the intervals are disjoint.
  have hwinj : Set.InjOn w (↑F : Set (Fin 3 → Fin (T + 1))) := by
    intro u hu v hv huv
    funext i
    have hu' := hw u hu i
    have hv' := hw v hv i
    rw [huv] at hu'
    exact labelUnique i _ _ _ hu' hv'
  let U := F.image w
  -- The label of a chosen point is its cell.
  let label : ℝ × ℤ → Fin 3 → Fin (T + 1) := Function.invFunOn w (↑F : Set _)
  have hleft : Set.LeftInvOn label w (↑F : Set (Fin 3 → Fin (T + 1))) :=
    hwinj.leftInvOn_invFunOn
  have hlabel_w : ∀ u ∈ F, label (w u) = u := fun u hu => hleft hu
  have hUmem : ∀ a ∈ U, ∃ u ∈ F, w u = a := fun a ha => Finset.mem_image.mp ha
  have hmemU : ∀ a ∈ U, ∀ i,
      Zygmund.Lacunary.lacunaryScaleTuple a.1 a.2 i ∈ I i (label a i) := by
    intro a ha i
    obtain ⟨u, hu, rfl⟩ := hUmem a ha
    rw [hlabel_w u hu]
    exact hw u hu i
  have hcardU : U.card = F.card := Finset.card_image_of_injOn hwinj
  have hlabelInj : Set.InjOn label (↑U : Set (ℝ × ℤ)) := by
    intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := hUmem a ha
    obtain ⟨v, hv, rfl⟩ := hUmem b hb
    rw [hlabel_w u hu, hlabel_w v hv] at hab
    rw [hab]
  have himage : label '' (↑U : Set (ℝ × ℤ)) = (↑F : Set (Fin 3 → Fin (T + 1))) := by
    rw [Finset.coe_image]
    exact hleft.image_image
  have hantiU : IsAntichain (· ≤ ·) (label '' (↑U : Set (ℝ × ℤ))) := by
    rw [himage]
    exact hanti.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  -- The third log-side length is `-2 z`, so the centres reverse the third order.
  have hthird : ∀ c : ℝ × ℤ,
      Zygmund.Lacunary.lacunaryScaleTuple c.1 c.2 2 = -2 * c.1 := by
    intro c
    simp [Zygmund.Lacunary.lacunaryScaleTuple]
  let rank : Fin 3 → ℝ × ℤ → Fin (T + 1) := fun i a =>
    if i = 2 then (label a i).rev else label a i
  have hrank_ne : ∀ a b i, label a i ≠ label b i → rank i a ≠ rank i b := by
    intro a b i h
    by_cases hi : i = 2
    · subst hi
      simpa [rank] using h
    · simpa [rank, hi] using h
  -- The marked arguments are ordered as the ranks: `S^1_j`, `S^2_j` increase in `j`,
  -- and the centres `S^3_j` decrease in `j`.
  have hmono : ∀ i a, a ∈ U → ∀ b, b ∈ U →
      markArgument i a ≤ markArgument i b → rank i a ≤ rank i b := by
    intro i a ha b hb hab
    have hA := hmemU a ha i
    have hB := hmemU b hb i
    by_cases hi : i = 2
    · subst hi
      unfold markArgument at hab
      rw [ite_eq_left rfl, ite_eq_left rfl] at hab
      show (if (2 : Fin 3) = 2 then (label a 2).rev else label a 2) ≤
        (if (2 : Fin 3) = 2 then (label b 2).rev else label b 2)
      rw [ite_eq_left rfl, ite_eq_left rfl, Fin.rev_le_rev]
      by_contra hlt
      have h := hord 2 _ _ (not_le.mp hlt) _ hA _ hB
      rw [hthird a, hthird b] at h
      linarith
    · unfold markArgument at hab
      rw [ite_eq_right hi, ite_eq_right hi] at hab
      show (if i = 2 then (label a i).rev else label a i) ≤
        (if i = 2 then (label b i).rev else label b i)
      rw [ite_eq_right hi, ite_eq_right hi]
      by_contra hlt
      have h := hord i _ _ (not_le.mp hlt) _ hB _ hA
      linarith
  obtain ⟨Y, hYcard, hYavoid, hYsep⟩ := exists_cellSeparatorMarks U markArgument rank hmono
  -- The count in a single lacunary component: a label change in a coordinate is separated by a mark.
  have hsep : ∀ a ∈ U, ∀ b ∈ U, ∀ i, label a i ≠ label b i →
      ∃ y ∈ Y, min (markArgument i a) (markArgument i b) < y ∧
        y < max (markArgument i a) (markArgument i b) :=
    fun a ha b hb i h => hYsep a ha b hb i (hrank_ne a b i h)
  have hglob := markedGlobalWidth U Y label hlabelInj hantiU hYavoid hsep
  -- Convert `n + 1 + 228 n (log₂ n + 1)`, with `n ≤ 3 (T + 1)`, to `(1 + T) log (e + T)`.
  set n := Y.card with hn
  set ℓ := Real.log (Real.exp 1 + (T : ℝ)) with hℓ
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hℓ1 : 1 ≤ ℓ := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ ℓ := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hn3 : (n : ℝ) ≤ 3 * ((T : ℝ) + 1) := by exact_mod_cast hYcard
  generalize hLdef : (if n = 0 then 0 else Nat.log 2 n + 1) = L at hglob
  have hL : (L : ℝ) ≤ 7 * ℓ := by
    rw [← hLdef]
    split_ifs with h0
    · simp only [Nat.cast_zero]
      linarith
    · have hpow : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by
        exact_mod_cast Nat.pow_log_le_self 2 h0
      have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h0
      -- `2 ^ m ≤ n` gives `m log 2 ≤ log n ≤ log 3 + log (T + 1)`.
      have hlogn : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow
      have hlog3T : Real.log n ≤ Real.log 3 + Real.log ((T : ℝ) + 1) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]
        exact Real.log_le_log hnpos hn3
      have hlog3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
      have hT1 : Real.log ((T : ℝ) + 1) ≤ ℓ :=
        Real.log_le_log (by positivity) (by linarith)
      -- `log (1/2) ≤ 1/2 - 1` gives `1/2 ≤ log 2`.
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
        rw [Real.log_inv] at h
        norm_num at h
        linarith
      have hm0 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
      have hhalf : (Nat.log 2 n : ℝ) * (1 / 2) ≤ (Nat.log 2 n : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2 hm0
      push_cast
      linarith
  have hglobR : (U.card : ℝ) ≤ n + 1 + 228 * n * (L : ℝ) := by exact_mod_cast hglob
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hprod : (n : ℝ) * L ≤ (3 * ((T : ℝ) + 1)) * (7 * ℓ) :=
    mul_le_mul hn3 hL hL0 (by positivity)
  have hlin : 4 * (1 + (T : ℝ)) * 1 ≤ 4 * (1 + (T : ℝ)) * ℓ :=
    mul_le_mul_of_nonneg_left hℓ1 (by positivity)
  have hpos : 0 ≤ (1 + (T : ℝ)) * ℓ := mul_nonneg (by linarith) (by linarith)
  show ((F.card : ℕ) : ℝ) ≤ 5000 * (1 + (T : ℝ)) * ℓ
  rw [← hcardU]
  linarith

end Zygmund.Lacunary.MarkedCells
