module

public import Zygmund.Counting.Fibre.Statement
import Mathlib.Tactic

/-! A common integer budget for the coordinate stopping labels bounds the union
of the exceptional sets over the coordinates. -/

open MeasureTheory
open scoped ENNReal Classical BigOperators

@[expose] public section

namespace Zygmund.HalfOpen.Fibre

noncomputable section

private theorem contraction_sixteen : Density.κ ^ 16 ≤ (1 / 2 : ℝ) := by
  have hs : Density.κ ^ 2 = (8 / 9 : ℝ) := by
    unfold Density.κ
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [show (16 : ℕ) = 2 * 8 by decide, pow_mul, hs]
  norm_num

/-- The contraction factor admits an integer budget linear in the real density threshold. -/
theorem commonBudget (m : ℕ) : CommonBudget m := by
  refine ⟨16 * ((m : ℝ) + 2), by positivity, ?_⟩
  intro K hK
  let k := ⌈K⌉₊
  let T := 16 * (m + k + 1)
  refine ⟨T, ?_, ?_⟩
  · have hk : (k : ℝ) ≤ K + 1 := (Nat.ceil_lt_add_one hK).le
    have hlin : (m : ℝ) + (k : ℝ) + 1 ≤ ((m : ℝ) + 2) * (K + 1) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hK]
    rw [show T = 16 * (m + k + 1) by rfl, Nat.cast_mul, Nat.cast_add, Nat.cast_add,
      Nat.cast_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlin (by norm_num)
  · have hk : K / 2 ≤ (k : ℝ) := by
      linarith [Nat.le_ceil K]
    have htwo : (2 : ℝ) ^ (K / 2) ≤ (2 : ℝ) ^ k := by
      simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hk
    have hpow : Density.κ ^ T ≤ (1 / 2 : ℝ) ^ (m + k + 1) := by
      rw [show T = 16 * (m + k + 1) by rfl, pow_mul]
      exact pow_le_pow_left₀ (by unfold Density.κ; positivity) contraction_sixteen _
    have hm : (m : ℝ) * (1 / 2 : ℝ) ^ m ≤ 1 := by
      have hmPow : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      rw [div_pow, one_pow, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
      simpa using hmPow
    calc
      (m : ℝ) * Density.κ ^ T * (2 : ℝ) ^ (K / 2) ≤
          (m : ℝ) * (1 / 2 : ℝ) ^ (m + k + 1) * (2 : ℝ) ^ k := by gcongr
      _ = ((m : ℝ) * (1 / 2 : ℝ) ^ m) * (1 / 2) := by
        rw [pow_add, pow_add, pow_one]
        calc
          (m : ℝ) * ((1 / 2) ^ m * (1 / 2) ^ k * (1 / 2)) * 2 ^ k =
              ((m : ℝ) * (1 / 2) ^ m) * (1 / 2) * ((1 / 2) ^ k * 2 ^ k) := by ring
          _ = _ := by rw [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, mul_one]
      _ ≤ 1 / 2 := by simpa using mul_le_mul_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- The points with an over-budget coordinate are the union of the individual tails. -/
theorem measure_overBudget_le {X : Type*} [MeasurableSpace X] {m T : ℕ}
    (μ : Measure X) (B : Set X) (labels : Fin m → X → ℕ) {c : ℝ≥0∞}
    (htail : ∀ i, μ (B ∩ {x | T < labels i x}) ≤ c * μ B) :
    μ (overBudget labels B T) ≤ (m : ℝ≥0∞) * c * μ B := by
  have hset : overBudget labels B T = ⋃ i, B ∩ {x | T < labels i x} := by
    ext x
    simp only [overBudget, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨hB, i, hi⟩ => ⟨i, hB, hi⟩, fun ⟨i, hB, hi⟩ => ⟨hB, i, hi⟩⟩
  rw [hset]
  calc
    μ (⋃ i, B ∩ {x | T < labels i x}) ≤
        ∑ i : Fin m, μ (B ∩ {x | T < labels i x}) := by
      simpa only [tsum_fintype] using measure_iUnion_le (μ := μ)
        (fun i : Fin m => B ∩ {x | T < labels i x})
    _ ≤ ∑ _i : Fin m, c * μ B := Finset.sum_le_sum fun i _ => htail i
    _ = (m : ℝ≥0∞) * c * μ B := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- One budget works for all rectangles and any choice of their coordinate labels
for which the integrated tail estimate holds. -/
theorem commonBudgetLoss (m : ℕ) : CommonBudgetLoss m := by
  obtain ⟨C, hC, hbudget⟩ := commonBudget m
  refine ⟨C, hC, fun K hK => ?_⟩
  obtain ⟨T, hT, hsmall⟩ := hbudget K hK
  refine ⟨T, hT, hsmall, fun X _ μ B labels htail => ?_⟩
  have hle : (m : ℝ≥0∞) * ENNReal.ofReal (Density.κ ^ T * (2 : ℝ) ^ (K / 2)) ≤
      ENNReal.ofReal (1 / 2) := by
    have step := ENNReal.ofReal_le_ofReal
      (show (m : ℝ) * (Density.κ ^ T * (2 : ℝ) ^ (K / 2)) ≤ 1 / 2 by
        rwa [← mul_assoc])
    rwa [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast] at step
  refine (measure_overBudget_le μ B labels (fun i => ?_)).trans
    (mul_le_mul_left hle (μ B))
  simpa only [Nat.succ_le_iff, Nat.add_sub_cancel] using htail i (T + 1) (by omega)

end
end Zygmund.HalfOpen.Fibre
