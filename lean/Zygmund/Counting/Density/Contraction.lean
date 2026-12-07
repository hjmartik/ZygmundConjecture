module

public import Zygmund.Counting.Density.StoppingCubes

namespace Zygmund.HalfOpen.Density

open MeasureTheory
open scoped Classical

/-- The geometric mass summed over the stopping children contracts by
`2 √2 / 3`. Each child obeys the strict halving or doubling test, and the
estimate includes parents with zero intersection mass. -/
public theorem stoppingChildren_contraction {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (F : Set α) (A : Finset (Set α))
    (hA : NestedFamily A) (hF : NullMeasurableSet F ν)
    (hMeas : ∀ P ∈ A, MeasurableSet P)
    (hMass : ∀ P ∈ A, ν P ≠ 0 ∧ ν P ≠ ⊤)
    {S : Set α} (hS : S ∈ A) :
    (∑ V ∈ stoppingChildren A (setDensity ν F) S, geometricMass ν F V) ≤
      κ * geometricMass ν F S := by
  set B := A.filter fun V => V ⊂ S ∧
    (setDensity ν F V < setDensity ν F S / 2 ∨ 2 * setDensity ν F S < setDensity ν F V) with hB_def
  set C := stoppingChildren A (setDensity ν F) S with hC_def
  have hCB : C = maximalMembers B := rfl
  have hC_props : ∀ V ∈ C, V ∈ A ∧ V ⊂ S ∧
      (setDensity ν F V < setDensity ν F S / 2 ∨ 2 * setDensity ν F S < setDensity ν F V) := by
    intro V hV
    rw [hCB] at hV
    exact Finset.mem_filter.1 (Finset.mem_filter.1 hV).1
  have hC_memA : ∀ V ∈ C, V ∈ A := fun V hV => (hC_props V hV).1
  have hC_ssubset : ∀ V ∈ C, V ⊂ S := fun V hV => (hC_props V hV).2.1
  -- Maximality in the nested family `A` makes the stopping children pairwise disjoint.
  have hdisj : (C : Set (Set α)).PairwiseDisjoint id := by
    intro V hV W hW hVW
    have hVm : V ∈ B ∧ ¬ ∃ R ∈ B, V ⊂ R :=
      Finset.mem_filter.1 (hCB ▸ Finset.mem_coe.1 hV)
    have hWm : W ∈ B ∧ ¬ ∃ R ∈ B, W ⊂ R :=
      Finset.mem_filter.1 (hCB ▸ Finset.mem_coe.1 hW)
    have hVA : V ∈ A := (Finset.mem_filter.1 hVm.1).1
    have hWA : W ∈ A := (Finset.mem_filter.1 hWm.1).1
    rcases hA V hVA W hWA with hd | hsub | hsub
    · exact hd
    · exact absurd ⟨W, hWm.1, ssubset_iff_subset_ne.2 ⟨hsub, hVW⟩⟩ hVm.2
    · exact absurd ⟨V, hVm.1, ssubset_iff_subset_ne.2 ⟨hsub, hVW.symm⟩⟩ hWm.2
  -- Zero intersection mass on the parent forces zero mass on every child.
  by_cases hFS0 : ν (F ∩ S) = 0
  · have hzero : ∀ V ∈ C, geometricMass ν F V = 0 := by
      intro V hV
      have hFV0 : ν (F ∩ V) = 0 :=
        measure_mono_null (Set.inter_subset_inter_right F (hC_ssubset V hV).subset) hFS0
      simp [geometricMass, Measure.real_def, hFV0]
    rw [Finset.sum_eq_zero hzero]
    simp [geometricMass, Measure.real_def, hFS0]
  -- Displayed scalar contraction for ratios outside `[1/2, 2]`:
  -- `|a - b| ≥ (a + b) / 3` gives `4ab / (a + b)² = 1 - ((a - b) / (a + b))² ≤ 1 - 1 / 9 = κ²`.
  have hscalar : ∀ {a b : ℝ}, 0 < a → 0 ≤ b → (b / a < 1 / 2 ∨ 2 < b / a) →
      Real.sqrt (a * b) ≤ (κ / 2) * (a + b) := by
    intro a b ha hb hratio
    have hab_pos : 0 < a + b := by linarith
    have hκ_nonneg : 0 ≤ κ := by
      unfold κ
      positivity
    have hκ_sq : κ ^ 2 = 8 / 9 := by
      unfold κ
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (2 * Real.sqrt 2 / 3) ^ 2 = 4 * (Real.sqrt 2) ^ 2 / 9 := by ring
        _ = 8 / 9 := by rw [h2]; norm_num
    have hsep : (a + b) / 3 ≤ |a - b| := by
      rcases hratio with h | h
      · have hba : b < 1 / 2 * a := (div_lt_iff₀ ha).1 h
        exact le_trans (by linarith) (le_abs_self (a - b))
      · have hba : 2 * a < b := (lt_div_iff₀ ha).1 h
        exact le_trans (by linarith) (neg_le_abs (a - b))
    have hratio_ge : (1 / 3 : ℝ) ≤ |a - b| / (a + b) := by
      rw [le_div_iff₀ hab_pos]
      linarith
    have hratio_sq : (1 / 9 : ℝ) ≤ ((a - b) / (a + b)) ^ 2 := by
      calc (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 := by norm_num
        _ ≤ (|a - b| / (a + b)) ^ 2 := pow_le_pow_left₀ (by norm_num) hratio_ge 2
        _ = ((a - b) / (a + b)) ^ 2 := by rw [div_pow, div_pow, sq_abs]
    have hquad : 4 * a * b / (a + b) ^ 2 ≤ κ ^ 2 := by
      calc 4 * a * b / (a + b) ^ 2
          = 1 - ((a - b) / (a + b)) ^ 2 := by
            field_simp [hab_pos.ne']
            ring
        _ ≤ 1 - 1 / 9 := by linarith
        _ = κ ^ 2 := by rw [hκ_sq]; norm_num
    have htwo : 2 * Real.sqrt (a * b) ≤ κ * (a + b) := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      have hmul : 4 * a * b ≤ κ ^ 2 * (a + b) ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hab_pos)).1 hquad
      rw [mul_pow, Real.sq_sqrt (mul_nonneg ha.le hb), mul_pow]
      linarith
    linarith
  -- Positive intersection mass on the parent: normalize masses by `S`.
  have hνP_pos : ∀ P ∈ A, 0 < ν.real P := fun P hP => by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos (hMass P hP).1 (hMass P hP).2
  have hνFP_ne_top : ∀ P ∈ A, ν (F ∩ P) ≠ ⊤ := fun P hP =>
    measure_ne_top_of_subset Set.inter_subset_right (hMass P hP).2
  have hνS_pos : 0 < ν.real S := hνP_pos S hS
  have hνFS_pos : 0 < ν.real (F ∩ S) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hFS0 (hνFP_ne_top S hS)
  have hdenS_pos : 0 < setDensity ν F S := div_pos hνFS_pos hνS_pos
  set a : Set α → ℝ := fun V => ν.real V / ν.real S
  set b : Set α → ℝ := fun V => ν.real (F ∩ V) / ν.real (F ∩ S)
  -- Pointwise scalar contraction on each stopping child.
  have hpt : ∀ V ∈ C, Real.sqrt (a V * b V) ≤ (κ / 2) * (a V + b V) := by
    intro V hV
    have hVA := hC_memA V hV
    have haV : 0 < a V := div_pos (hνP_pos V hVA) hνS_pos
    have hbV : 0 ≤ b V :=
      div_nonneg (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg) hνFS_pos.le
    have hba_eq : b V / a V = setDensity ν F V / setDensity ν F S := by
      simp only [a, b, setDensity]
      have hVne : ν.real V ≠ 0 := (hνP_pos V hVA).ne'
      have hSne : ν.real S ≠ 0 := hνS_pos.ne'
      have hFSne : ν.real (F ∩ S) ≠ 0 := hνFS_pos.ne'
      field_simp
    have hratio : b V / a V < 1 / 2 ∨ 2 < b V / a V := by
      rw [hba_eq]
      rcases (hC_props V hV).2.2 with h | h
      · left
        rw [div_lt_iff₀ hdenS_pos]
        linarith
      · right
        rw [lt_div_iff₀ hdenS_pos]
        linarith
    exact hscalar haV hbV hratio
  -- Disjointness bounds the normalized sums of both `ν(V)` and `ν(F ∩ V)` by `1`.
  have hsum_V : ∑ V ∈ C, ν.real V ≤ ν.real S := by
    have hunion : ν (⋃ V ∈ C, V) = ∑ V ∈ C, ν V :=
      measure_biUnion_finset hdisj fun V hV => hMeas V (hC_memA V hV)
    have hle : ∑ V ∈ C, ν V ≤ ν S := by
      rw [← hunion]
      exact measure_mono (Set.iUnion₂_subset fun V hV => (hC_ssubset V hV).subset)
    simp only [Measure.real_def]
    rw [← ENNReal.toReal_sum fun V hV => (hMass V (hC_memA V hV)).2]
    exact ENNReal.toReal_mono (hMass S hS).2 hle
  have hsum_a : ∑ V ∈ C, a V ≤ 1 := by
    calc ∑ V ∈ C, a V
        = (∑ V ∈ C, ν.real V) / ν.real S := by
          simp only [a, div_eq_mul_inv, ← Finset.sum_mul]
      _ ≤ ν.real S / ν.real S := by gcongr
      _ = 1 := div_self hνS_pos.ne'
  have hsum_FV : ∑ V ∈ C, ν.real (F ∩ V) ≤ ν.real (F ∩ S) := by
    have hdisjF : (C : Set (Set α)).Pairwise fun V W => AEDisjoint ν (F ∩ V) (F ∩ W) := by
      intro V hV W hW hVW
      exact ((hdisj hV hW hVW).mono Set.inter_subset_right Set.inter_subset_right).aedisjoint
    have hunion : ν (⋃ V ∈ C, F ∩ V) = ∑ V ∈ C, ν (F ∩ V) :=
      measure_biUnion_finset₀ hdisjF fun V hV =>
        hF.inter (hMeas V (hC_memA V hV)).nullMeasurableSet
    have hle : ∑ V ∈ C, ν (F ∩ V) ≤ ν (F ∩ S) := by
      rw [← hunion]
      exact measure_mono (Set.iUnion₂_subset fun V hV =>
        Set.inter_subset_inter_right F (hC_ssubset V hV).subset)
    simp only [Measure.real_def]
    rw [← ENNReal.toReal_sum fun V hV => hνFP_ne_top V (hC_memA V hV)]
    exact ENNReal.toReal_mono (hνFP_ne_top S hS) hle
  have hsum_b : ∑ V ∈ C, b V ≤ 1 := by
    calc ∑ V ∈ C, b V
        = (∑ V ∈ C, ν.real (F ∩ V)) / ν.real (F ∩ S) := by
          simp only [b, div_eq_mul_inv, ← Finset.sum_mul]
      _ ≤ ν.real (F ∩ S) / ν.real (F ∩ S) := by gcongr
      _ = 1 := div_self hνFS_pos.ne'
  have hsum_norm : ∑ V ∈ C, Real.sqrt (a V * b V) ≤ κ := by
    have hκ_nonneg : 0 ≤ κ := by
      unfold κ
      positivity
    calc ∑ V ∈ C, Real.sqrt (a V * b V)
        ≤ ∑ V ∈ C, (κ / 2) * (a V + b V) := Finset.sum_le_sum hpt
      _ = (κ / 2) * ((∑ V ∈ C, a V) + (∑ V ∈ C, b V)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (κ / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum_a hsum_b) (by positivity)
      _ = κ := by ring
  -- Rescale by `√(ν(S) ν(F ∩ S))`.
  have hrescale : ∀ V ∈ C,
      Real.sqrt (a V * b V) * geometricMass ν F S = geometricMass ν F V := by
    intro V hV
    have hVA := hC_memA V hV
    have haV : 0 ≤ a V := (div_pos (hνP_pos V hVA) hνS_pos).le
    have hbV : 0 ≤ b V :=
      div_nonneg (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg) hνFS_pos.le
    rw [geometricMass, geometricMass, ← Real.sqrt_mul (mul_nonneg haV hbV)]
    congr 1
    simp only [a, b]
    have hSne : ν.real S ≠ 0 := hνS_pos.ne'
    have hFSne : ν.real (F ∩ S) ≠ 0 := hνFS_pos.ne'
    field_simp
  calc ∑ V ∈ C, geometricMass ν F V
      = ∑ V ∈ C, Real.sqrt (a V * b V) * geometricMass ν F S :=
        Finset.sum_congr rfl fun V hV => (hrescale V hV).symm
    _ = (∑ V ∈ C, Real.sqrt (a V * b V)) * geometricMass ν F S := by
        rw [Finset.sum_mul]
    _ ≤ κ * geometricMass ν F S :=
        mul_le_mul_of_nonneg_right hsum_norm (Real.sqrt_nonneg _)

end Zygmund.HalfOpen.Density
