module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Zygmund.Lacunary.MarkedCells

/-- A point at distance `d` can be crossed at most seven times in a list ordered
by scale, with the distances monotone within each scale. -/
public theorem orderedDyadicCrossings_le {M : ℕ} (k : Fin (M + 1) → ℤ)
    (r : Fin (M + 1) → ℝ) (d : ℝ) (hd : 0 < d)
    (hk : Monotone k)
    (hr : ∀ i, (2 : ℝ) ^ (k i) / 2 ≤ r i ∧ r i ≤ 2 * (2 : ℝ) ^ (k i))
    (hwithin :
      (∀ i j, i ≤ j → k i = k j → r i ≤ r j) ∨
      (∀ i j, i ≤ j → k i = k j → r j ≤ r i)) :
    ((Finset.univ : Finset (Fin M)).filter
      (fun i => (r i.castSucc - d) * (r i.succ - d) < 0)).card ≤ 7 := by
  classical
  obtain ⟨j, hj₀, hj₁⟩ := exists_mem_Ioc_zpow (x := d / 2) (y := (2 : ℝ))
    (by positivity) one_lt_two
  let group (i : Fin (M + 1)) := min 4 (k i - j).toNat
  have hgroup : Monotone group := by
    intro a b hab
    have h := hk hab
    dsimp [group]
    omega
  have hgroup_le (i : Fin (M + 1)) : group i ≤ 4 := min_le_left _ _
  have hgroup_low (i : Fin (M + 1)) (hi : group i = 0) : r i < d := by
    have hki : k i ≤ j := by
      dsimp [group] at hi
      omega
    have hp : (2 : ℝ) ^ (k i) ≤ (2 : ℝ) ^ j :=
      zpow_le_zpow_right₀ (by norm_num) hki
    exact (hr i).2.trans_lt (by linarith)
  have hgroup_high (i : Fin (M + 1)) (hi : group i = 4) : d < r i := by
    have hki : j + 4 ≤ k i := by
      dsimp [group] at hi
      omega
    have hp : (2 : ℝ) ^ (j + 4) ≤ (2 : ℝ) ^ (k i) :=
      zpow_le_zpow_right₀ (by norm_num) hki
    have hj₄ : (2 : ℝ) ^ (j + 4) = 8 * (2 : ℝ) ^ (j + 1) := by
      rw [show j + 4 = (j + 1) + 3 by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num [mul_comm]
    rw [hj₄] at hp
    exact lt_of_lt_of_le (by linarith) (hr i).1
  have hgroup_mid (a b : Fin (M + 1)) (heq : group a = group b)
      (hlo : 0 < group a) (hhi : group a < 4) : k a = k b := by
    dsimp [group] at heq hlo hhi
    omega
  let crossing := (Finset.univ : Finset (Fin M)).filter
    (fun i => (r i.castSucc - d) * (r i.succ - d) < 0)
  let inside := crossing.filter (fun i => group i.castSucc = group i.succ)
  let between := crossing.filter (fun i => group i.castSucc ≠ group i.succ)
  have hstep (i : Fin M) : group i.castSucc ≤ group i.succ :=
    hgroup i.castSucc_le_succ
  have hbetween (i : Fin M) (hi : i ∈ between) : group i.castSucc < group i.succ :=
    lt_of_le_of_ne (hstep i) (Finset.mem_filter.mp hi).2
  have hbetween_lt {a b : Fin M} (ha : a ∈ between) (hab : a < b) :
      group a.castSucc < group b.castSucc :=
    (hbetween a ha).trans_le (hgroup (Fin.succ_le_castSucc_iff.mpr hab))
  have hbetween_card : between.card ≤ 4 := by
    calc
      between.card ≤ (Finset.range 4).card := by
        apply Finset.card_le_card_of_injOn (fun i => group i.castSucc)
        · intro i hi
          exact Finset.mem_range.mpr ((hbetween i hi).trans_le (hgroup_le i.succ))
        · intro a ha b hb h
          rcases lt_trichotomy a b with hab | hab | hab
          · exact ((hbetween_lt ha hab).ne h).elim
          · exact hab
          · exact ((hbetween_lt hb hab).ne h.symm).elim
      _ = 4 := Finset.card_range 4
  have hinside {i : Fin M} (hi : i ∈ inside) :
      0 < group i.castSucc ∧ group i.castSucc < 4 := by
    obtain ⟨hc, hg⟩ := Finset.mem_filter.mp hi
    have hneg := (Finset.mem_filter.mp hc).2
    have hlow : group i.castSucc ≠ 0 := by
      intro h0
      have ha := hgroup_low i.castSucc h0
      have hb := hgroup_low i.succ (hg.symm.trans h0)
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr ha.le) (sub_nonpos.mpr hb.le))) hneg
    have hhigh : group i.castSucc ≠ 4 := by
      intro h4
      have ha := hgroup_high i.castSucc h4
      have hb := hgroup_high i.succ (hg.symm.trans h4)
      exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hb.le))) hneg
    exact ⟨Nat.pos_of_ne_zero hlow, lt_of_le_of_ne (hgroup_le i.castSucc) hhigh⟩
  have hinside_ne {a b : Fin M} (ha : a ∈ inside) (hb : b ∈ inside) (hab : a < b) :
      group a.castSucc ≠ group b.castSucc := by
    intro h
    obtain ⟨hlo, hhi⟩ := hinside ha
    obtain ⟨hlo', hhi'⟩ := hinside hb
    obtain ⟨hca, hga⟩ := Finset.mem_filter.mp ha
    obtain ⟨hcb, hgb⟩ := Finset.mem_filter.mp hb
    have hka := hgroup_mid _ _ hga hlo hhi
    have hkb := hgroup_mid _ _ hgb hlo' hhi'
    have hk' := hgroup_mid _ _ h hlo hhi
    have horder := Fin.succ_le_castSucc_iff.mpr hab
    have hγ := (mul_neg_iff.mp (Finset.mem_filter.mp hca).2)
    have hδ := (mul_neg_iff.mp (Finset.mem_filter.mp hcb).2)
    rcases hwithin with hm | hm
    · have ha' := hm _ _ a.castSucc_le_succ hka
      have hb' := hm _ _ b.castSucc_le_succ hkb
      have hab' := hm _ _ horder (hka.symm.trans hk')
      rcases hγ with hγ | hγ <;> rcases hδ with hδ | hδ <;> linarith
    · have ha' := hm _ _ a.castSucc_le_succ hka
      have hb' := hm _ _ b.castSucc_le_succ hkb
      have hab' := hm _ _ horder (hka.symm.trans hk')
      rcases hγ with hγ | hγ <;> rcases hδ with hδ | hδ <;> linarith
  have hinside_card : inside.card ≤ 3 := by
    calc
      inside.card ≤ (Finset.range 3).card := by
        apply Finset.card_le_card_of_injOn (fun i => group i.castSucc - 1)
        · intro i hi
          apply Finset.mem_range.mpr
          change group i.castSucc - 1 < 3
          have h := hinside hi
          omega
        · intro a ha b hb h
          have ha' := hinside ha
          have hb' := hinside hb
          have heq : group a.castSucc = group b.castSucc := by
            change group a.castSucc - 1 = group b.castSucc - 1 at h
            omega
          rcases lt_trichotomy a b with hab | hab | hab
          · exact (hinside_ne ha hb hab heq).elim
          · exact hab
          · exact (hinside_ne hb ha hab heq.symm).elim
      _ = 3 := Finset.card_range 3
  change crossing.card ≤ 7
  have hsub : crossing ⊆ inside ∪ between := by
    intro i hi
    by_cases h : group i.castSucc = group i.succ
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h⟩)
  calc
    crossing.card ≤ (inside ∪ between).card := Finset.card_le_card hsub
    _ ≤ inside.card + between.card := Finset.card_union_le _ _
    _ ≤ 7 := by omega

end Zygmund.Lacunary.MarkedCells
