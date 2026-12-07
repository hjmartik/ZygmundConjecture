module

public import Zygmund.Lacunary.MarkedCells.Cells
import Mathlib.Tactic

namespace Zygmund.Lacunary.MarkedCells

open Zygmund.Lacunary (lacunaryScaleTuple)

/-- Incomparable labels for a lacunary log-ratio (the incomparable cells for a lacunary log-ratio). -/
public theorem lacunaryIncomparableLabelCountByCells :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ) (Γ : Set (Fin 3 → ℝ)) (label : Fin 3 → ℝ → Fin (T + 1))
        (A : Finset (Fin 3 → Fin (T + 1))),
        (∀ v ∈ Γ, ∃ (center : ℝ) (k : ℤ), v = lacunaryScaleTuple center k) →
        (∀ i, MonotoneOn (label i) ((fun v : Fin 3 → ℝ => v i) '' Γ)) →
        (↑A : Set (Fin 3 → Fin (T + 1))) ⊆ (fun v i => label i (v i)) '' Γ →
        IsAntichain (· ≤ ·) (↑A : Set (Fin 3 → Fin (T + 1))) →
        (A.card : ℝ) ≤ C * (1 + (T : ℝ)) * Real.log (Real.exp 1 + (T : ℝ)) := by
  classical
  obtain ⟨C, hC, hCells⟩ := lacunaryIncomparableCellCount
  refine ⟨C, hC, ?_⟩
  intro T Γ label A hΓ hmono hA hanti
  /- Interval completion in one coordinate. For finitely many points `P` carrying
  a monotone label, choose `T` strictly increasing endpoints `c 0 < ⋯ < c (T - 1)`
  so that a point lies above the `k`-th endpoint exactly when its label exceeds `k`.
  The `k`-th endpoint lies strictly between the points of label `≤ k` and those of
  label `> k`; unused endpoints lie above all the points. -/
  have cuts : ∀ (P : Finset ℝ) (lab : ℝ → Fin (T + 1)),
      (∀ p ∈ P, ∀ q ∈ P, p ≤ q → lab p ≤ lab q) →
      ∃ c : Fin T → ℝ, StrictMono c ∧
        ∀ p ∈ P, ∀ k : Fin T, c k ≤ p ↔ k.val < (lab p).val := by
    intro P lab hlab
    obtain ⟨N, hN0, hNp⟩ : ∃ N : ℝ, 0 < N ∧ ∀ p ∈ P, -N < p ∧ p < N := by
      refine ⟨1 + ∑ p ∈ P, |p|,
        add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _),
        fun p hp => ?_⟩
      have h1 : |p| ≤ ∑ q ∈ P, |q| :=
        Finset.single_le_sum (f := fun q => |q|) (fun q _ => abs_nonneg q) hp
      have h2 := neg_abs_le p
      have h3 := le_abs_self p
      constructor <;> linarith
    -- Points with a smaller label lie strictly below points with a larger label.
    have hsep : ∀ p ∈ P, ∀ q ∈ P, lab p < lab q → p < q := by
      intro p hp q hq h
      by_contra hqp
      exact absurd (hlab q hq p hp (not_lt.mp hqp)) (not_le.mpr h)
    -- The points of label `≤ k` and of label `> k`, with the sentinels `∓ N`.
    let L : Fin T → Finset ℝ := fun k =>
      insert (-N) (P.filter (fun p => (lab p).val ≤ k.val))
    let G : Fin T → Finset ℝ := fun k =>
      insert N (P.filter (fun p => k.val < (lab p).val))
    have hLG : ∀ k, ∀ y ∈ L k, ∀ z ∈ G k, y < z := by
      intro k y hy z hz
      rcases Finset.mem_insert.mp hy with hy1 | hy1 <;>
        rcases Finset.mem_insert.mp hz with hz1 | hz1
      · rw [hy1, hz1]
        linarith
      · rw [hy1]
        exact (hNp z (Finset.mem_filter.mp hz1).1).1
      · rw [hz1]
        exact (hNp y (Finset.mem_filter.mp hy1).1).2
      · have hy' := Finset.mem_filter.mp hy1
        have hz' := Finset.mem_filter.mp hz1
        exact hsep y hy'.1 z hz'.1 (Fin.lt_def.mpr (lt_of_le_of_lt hy'.2 hz'.2))
    let lo : Fin T → ℝ := fun k => (L k).max' (Finset.insert_nonempty _ _)
    let hi : Fin T → ℝ := fun k => (G k).min' (Finset.insert_nonempty _ _)
    have hlohi : ∀ k, lo k < hi k := fun k =>
      hLG k _ (Finset.max'_mem _ _) _ (Finset.min'_mem _ _)
    -- The `k`-th endpoint is the point at relative height `(k + 1) / (T + 1)`
    -- between `lo k` and `hi k`.
    obtain ⟨t, ht0, ht1, htmono⟩ : ∃ t : Fin T → ℝ,
        (∀ k, 0 < t k) ∧ (∀ k, t k < 1) ∧ StrictMono t := by
      refine ⟨fun k => ((k.val : ℝ) + 1) / ((T : ℝ) + 1), fun k => by positivity,
        fun k => ?_, fun a b hab => ?_⟩
      · rw [div_lt_one (by positivity)]
        have : (k.val : ℝ) < T := by exact_mod_cast k.isLt
        linarith
      · have hab' : (a.val : ℝ) < b.val := by exact_mod_cast Fin.lt_def.mp hab
        exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
    obtain ⟨c, hc⟩ : ∃ c : Fin T → ℝ, ∀ k, c k = lo k + t k * (hi k - lo k) :=
      ⟨_, fun _ => rfl⟩
    have hclo : ∀ k, lo k < c k := by
      intro k
      rw [hc k]
      have := mul_pos (ht0 k) (sub_pos.mpr (hlohi k))
      linarith
    have hchi : ∀ k, c k < hi k := by
      intro k
      rw [hc k]
      have := mul_lt_mul_of_pos_right (ht1 k) (sub_pos.mpr (hlohi k))
      linarith
    refine ⟨c, fun k k' hkk' => ?_, fun p hp k => ?_⟩
    · by_cases hmid : ∃ p ∈ P, k.val < (lab p).val ∧ (lab p).val ≤ k'.val
      · -- A point with label in `(k, k']` lies between the two endpoints.
        obtain ⟨p, hp, h1, h2⟩ := hmid
        have hpG : hi k ≤ p :=
          Finset.min'_le (G k) p (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, h1⟩))
        have hpL : p ≤ lo k' :=
          Finset.le_max' (L k') p (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, h2⟩))
        linarith [hchi k, hclo k']
      · -- Otherwise both endpoints separate the same two groups of points.
        push Not at hmid
        have hk : k.val < k'.val := Fin.lt_def.mp hkk'
        have hLeq : L k = L k' := by
          refine congrArg (insert (-N)) (Finset.filter_congr fun p hp => ?_)
          constructor
          · intro h
            omega
          · intro h
            by_contra h'
            have := hmid p hp (by omega)
            omega
        have hGeq : G k = G k' := by
          refine congrArg (insert N) (Finset.filter_congr fun p hp => ?_)
          constructor
          · exact hmid p hp
          · intro h
            omega
        have hlo : lo k = lo k' := le_antisymm
          (Finset.max'_le _ _ _ fun y hy => Finset.le_max' _ y (hLeq ▸ hy))
          (Finset.max'_le _ _ _ fun y hy => Finset.le_max' _ y (hLeq.symm ▸ hy))
        have hhi : hi k = hi k' := le_antisymm
          (Finset.le_min' _ _ _ fun y hy => Finset.min'_le _ y (hGeq.symm ▸ hy))
          (Finset.le_min' _ _ _ fun y hy => Finset.min'_le _ y (hGeq ▸ hy))
        rw [hc k, hc k', hlo, hhi]
        have := mul_lt_mul_of_pos_right (htmono hkk') (sub_pos.mpr (hlohi k'))
        linarith
    · constructor
      · intro hcp
        by_contra hk
        have hpL : p ≤ lo k :=
          Finset.le_max' (L k) p
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, not_lt.mp hk⟩))
        linarith [hclo k]
      · intro hk
        have hpG : hi k ≤ p :=
          Finset.min'_le (G k) p (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp, hk⟩))
        linarith [hchi k]
  -- For each label vector `u ∈ A` choose `v(u) ∈ Γ` realizing it.
  have hA' : ∀ u : Fin 3 → Fin (T + 1), ∃ v : Fin 3 → ℝ,
      u ∈ A → v ∈ Γ ∧ ∀ i, label i (v i) = u i := by
    intro u
    by_cases hu : u ∈ A
    · obtain ⟨v, hv, hvu⟩ := hA (Finset.mem_coe.mpr hu)
      exact ⟨v, fun _ => ⟨hv, fun i => congrFun hvu i⟩⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose rep hrep using hA'
  -- In each coordinate the labels are monotone on the values `v_i(u)`, so interval
  -- completion applies to them.
  have hcut : ∀ i : Fin 3, ∃ c : Fin T → ℝ, StrictMono c ∧
      ∀ u ∈ A, ∀ k : Fin T, c k ≤ rep u i ↔ k.val < (u i).val := by
    intro i
    obtain ⟨c, hcm, hcR⟩ := cuts (A.image (fun u => rep u i)) (label i) (by
      intro p hp q hq hpq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      exact hmono i ⟨rep u, (hrep u hu).1, rfl⟩ ⟨rep w, (hrep w hw).1, rfl⟩ hpq)
    refine ⟨c, hcm, fun u hu k => ?_⟩
    have h := hcR (rep u i) (Finset.mem_image_of_mem (fun u => rep u i) hu) k
    rwa [(hrep u hu).2 i] at h
  choose c hcmono hcR using hcut
  -- The `j`-th interval in coordinate `i` lies above exactly the first `j` endpoints.
  let I : Fin 3 → Fin (T + 1) → Set ℝ := fun i j =>
    {x | ∀ k : Fin T, c i k ≤ x ↔ k.val < j.val}
  have hmemI : ∀ i j x, x ∈ I i j ↔ ∀ k : Fin T, (c i k ≤ x ↔ k.val < j.val) :=
    fun _ _ _ => Iff.rfl
  have hne : ∀ i j, (I i j).Nonempty := by
    intro i j
    by_cases hj : j.val = 0
    · refine ⟨-(∑ k, |c i k|) - 1, (hmemI _ _ _).mpr fun k => ?_⟩
      have h1 : |c i k| ≤ ∑ k, |c i k| :=
        Finset.single_le_sum (f := fun k => |c i k|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)
      have h2 := neg_abs_le (c i k)
      constructor
      · intro h
        exfalso
        linarith
      · intro h
        omega
    · have hjT : j.val - 1 < T := by have := j.isLt; omega
      refine ⟨c i ⟨j.val - 1, hjT⟩, (hmemI _ _ _).mpr fun k => ?_⟩
      rw [(hcmono i).le_iff_le, Fin.le_iff_val_le_val]
      change k.val ≤ j.val - 1 ↔ k.val < j.val
      constructor <;> intro h <;> omega
  have hoc : ∀ i j, Set.OrdConnected (I i j) := by
    intro i j
    refine ⟨fun x hx z hz y hy => (hmemI _ _ _).mpr fun k => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact ((hmemI _ _ _).mp hz k).mp (h.trans hy.2)
    · exact (((hmemI _ _ _).mp hx k).mpr h).trans hy.1
  have hcov : ∀ i x, ∃ j, x ∈ I i j := by
    intro i x
    let F := (Finset.univ : Finset (Fin T)).filter (fun k => c i k ≤ x)
    have hFT : F.card < T + 1 := by
      have h0 : F.card ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_filter_le _ _
      rw [Finset.card_univ, Fintype.card_fin] at h0
      omega
    refine ⟨⟨F.card, hFT⟩, (hmemI _ _ _).mpr fun k => ⟨fun h => ?_, fun h => ?_⟩⟩
    · -- All endpoints up to the `k`-th lie below `x`.
      have hsub : Finset.Iic k ⊆ F := by
        intro k' hk'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((hcmono i).monotone (Finset.mem_Iic.mp hk')).trans h⟩
      have := Finset.card_le_card hsub
      rw [Fin.card_Iic] at this
      change k.val < F.card
      omega
    · -- Otherwise only endpoints before the `k`-th lie below `x`.
      by_contra hk
      have hsub : F ⊆ Finset.Iio k := by
        intro k' hk'
        have h' := (Finset.mem_filter.mp hk').2
        exact Finset.mem_Iio.mpr ((hcmono i).lt_iff_lt.mp (lt_of_le_of_lt h' (not_le.mp hk)))
      have := Finset.card_le_card hsub
      rw [Fin.card_Iio] at this
      change k.val < F.card at h
      omega
  have hord : ∀ i j k, j < k → ∀ x ∈ I i j, ∀ y ∈ I i k, x < y := by
    intro i j j' hjj' x hx y hy
    have hlt : j.val < j'.val := Fin.lt_def.mp hjj'
    have hjT : j.val < T := by have := j'.isLt; omega
    have h1 : c i ⟨j.val, hjT⟩ ≤ y := ((hmemI _ _ _).mp hy ⟨j.val, hjT⟩).mpr hlt
    have h2 : ¬ c i ⟨j.val, hjT⟩ ≤ x := fun h =>
      lt_irrefl j.val (((hmemI _ _ _).mp hx ⟨j.val, hjT⟩).mp h)
    linarith [not_le.mp h2]
  -- Each `u ∈ A` is a cell meeting `Γ` at `v(u)`; apply the incomparable cells for a lacunary log-ratio.
  have hbound := hCells T I A hne hoc hcov hord hanti
  refine le_trans (le_of_eq ?_) hbound
  rw [Finset.filter_true_of_mem]
  intro u hu
  obtain ⟨z, k, hzk⟩ := hΓ (rep u) (hrep u hu).1
  refine ⟨z, k, fun i => ?_⟩
  rw [← hzk]
  exact (hmemI i (u i) (rep u i)).mpr (hcR i u hu)

end Zygmund.Lacunary.MarkedCells
