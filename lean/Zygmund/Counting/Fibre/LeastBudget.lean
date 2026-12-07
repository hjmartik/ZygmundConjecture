module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Zygmund.Counting.Fibre.CompletionStatement
import Mathlib.Tactic
import Zygmund.Counting.Density.Measurability
import Zygmund.Counting.Fibre.Budget
import Zygmund.Counting.Fibre.Completion
import Zygmund.Counting.Fibre.Rectangles

/-! The least common label budget, with summable stopping tails across the coordinate fibres.
-/

open MeasureTheory
open scoped ENNReal

namespace Zygmund.HalfOpen.Fibre

private theorem contraction_pos : 0 < Density.κ := by
  unfold Density.κ
  positivity

private theorem contraction_lt_one : Density.κ < 1 := by
  have hs : Real.sqrt 2 < 3 / 2 :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold Density.κ
  linarith

private theorem budget_iff_log_quotient_le {m : ℕ} (hm : 0 < (m : ℝ)) (K T : ℝ) :
    (m : ℝ) * Density.κ ^ T * (2 : ℝ) ^ (K / 2) ≤ 1 / 2 ↔
      (K / 2 + Real.logb 2 (2 * (m : ℝ))) / Real.logb 2 (1 / Density.κ) ≤ T := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hlog : 0 < Real.logb 2 (1 / Density.κ) :=
    Real.logb_pos htwo ((one_lt_div contraction_pos).2 contraction_lt_one)
  have hlogTwo : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one htwo
  have hlogHalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [Real.logb_div one_ne_zero (by norm_num), Real.logb_one, hlogTwo, zero_sub]
  have hlogInv : Real.logb 2 (1 / Density.κ) = -Real.logb 2 Density.κ := by
    rw [Real.logb_div one_ne_zero contraction_pos.ne', Real.logb_one, zero_sub]
  have hlogTwoM : Real.logb 2 (2 * (m : ℝ)) = 1 + Real.logb 2 (m : ℝ) := by
    rw [Real.logb_mul (by norm_num) hm.ne', hlogTwo]
  have hκPow : 0 < Density.κ ^ T := Real.rpow_pos_of_pos contraction_pos T
  have htwoPow : 0 < (2 : ℝ) ^ (K / 2) := by positivity
  rw [← Real.logb_le_logb htwo (mul_pos (mul_pos hm hκPow) htwoPow) (by norm_num),
    Real.logb_mul (mul_pos hm hκPow).ne' htwoPow.ne',
    Real.logb_mul hm.ne' hκPow.ne', Real.logb_rpow_eq_mul_logb_of_pos contraction_pos,
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 2),
    hlogTwo, mul_one, hlogHalf, div_le_iff₀ hlog, hlogTwoM, hlogInv]
  constructor <;> intro h <;> linarith

/-- A feasible integer exponent is nonnegative, so the least natural-number
budget is also the least integer budget. -/
public theorem leastBudget_int {m T : ℕ} {K : ℝ} (hm : 1 ≤ m) (hK : 0 ≤ K)
    (hT : IsLeast {S : ℕ | (m : ℝ) * Density.κ ^ S * (2 : ℝ) ^ (K / 2) ≤ 1 / 2} T) :
    IsLeast {S : ℤ | (m : ℝ) * Density.κ ^ S * (2 : ℝ) ^ (K / 2) ≤ 1 / 2} (T : ℤ) := by
  refine ⟨?_, ?_⟩
  · simpa only [Set.mem_ofPred_eq, zpow_natCast] using hT.1
  · intro S hS
    have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hb : 0 < Real.logb 2 (2 * (m : ℝ)) := Real.logb_pos (by norm_num) (by linarith)
    have hd : 0 < Real.logb 2 (1 / Density.κ) :=
      Real.logb_pos (by norm_num) ((one_lt_div contraction_pos).2 contraction_lt_one)
    have hq : 0 ≤ (K / 2 + Real.logb 2 (2 * (m : ℝ))) / Real.logb 2 (1 / Density.κ) := by
      positivity
    have hSreal := (budget_iff_log_quotient_le (m := m) (by linarith) K (S : ℝ)).1
      (by rwa [Real.rpow_intCast])
    have hSnonneg : 0 ≤ S := by exact_mod_cast hq.trans hSreal
    have hcast : (S.toNat : ℤ) = S := Int.toNat_of_nonneg hSnonneg
    have hS_nat : S.toNat ∈ {U : ℕ | (m : ℝ) * Density.κ ^ U * (2 : ℝ) ^ (K / 2) ≤ 1 / 2} := by
      change (m : ℝ) * Density.κ ^ S.toNat * (2 : ℝ) ^ (K / 2) ≤ 1 / 2
      rwa [← zpow_natCast, hcast]
    have hle : T ≤ S.toNat := hT.2 hS_nat
    calc
      (T : ℤ) ≤ (S.toNat : ℤ) := by exact_mod_cast hle
      _ = S := hcast

/-- The same least budget satisfies the logarithmic bounds and loses at most
half the measure of a set once the bounds for its coordinate tails hold. -/
public theorem leastCommonBudgetLoss (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K → ∃ T : ℕ,
      let q := (K / 2 + Real.logb 2 (2 * (m : ℝ))) / Real.logb 2 (1 / Density.κ)
      IsLeast {S : ℕ | (m : ℝ) * Density.κ ^ S * (2 : ℝ) ^ (K / 2) ≤ 1 / 2} T ∧
      q ≤ (T : ℝ) ∧ (T : ℝ) < 1 + q ∧ 1 + q ≤ C * (K + 1) ∧
      ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) (B : Set X)
        (labels : Fin m → X → ℕ),
        (∀ i n, 1 ≤ n → μ (B ∩ {x | n ≤ labels i x}) ≤
          ENNReal.ofReal (Density.κ ^ (n - 1) * (2 : ℝ) ^ (K / 2)) * μ B) →
        μ (overBudget labels B T) ≤ ENNReal.ofReal (1 / 2) * μ B := by
  let b := Real.logb 2 (2 * (m : ℝ))
  let d := Real.logb 2 (1 / Density.κ)
  have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < b := Real.logb_pos (by norm_num) (by linarith)
  have hd : 0 < d :=
    Real.logb_pos (by norm_num) ((one_lt_div contraction_pos).2 contraction_lt_one)
  refine ⟨1 + (1 / 2 + b) / d, by positivity, ?_⟩
  intro K hK
  let q := (K / 2 + b) / d
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hadmissible (S : ℕ) :
      (m : ℝ) * Density.κ ^ S * (2 : ℝ) ^ (K / 2) ≤ 1 / 2 ↔ q ≤ (S : ℝ) :=
    by simpa only [Real.rpow_natCast] using
      budget_iff_log_quotient_le (m := m) (by linarith) K (S : ℝ)
  -- The admissible integers begin at the ceiling of the logarithmic quotient.
  let T := ⌈q⌉₊
  have hsmall := (hadmissible T).2 (Nat.le_ceil q)
  have hleast :
      IsLeast {S : ℕ | (m : ℝ) * Density.κ ^ S * (2 : ℝ) ^ (K / 2) ≤ 1 / 2} T :=
    ⟨hsmall, fun S hS => Nat.ceil_le.2 ((hadmissible S).1 hS)⟩
  refine ⟨T, hleast, Nat.le_ceil q, ?_, ?_, ?_⟩
  · simpa only [add_comm q 1] using Nat.ceil_lt_add_one hq
  · have hnum : K / 2 + b ≤ (1 / 2 + b) * (K + 1) := by
      nlinarith [mul_nonneg hb.le hK]
    change 1 + q ≤ (1 + (1 / 2 + b) / d) * (K + 1)
    calc
      1 + q ≤ 1 + ((1 / 2 + b) * (K + 1)) / d :=
        add_le_add_right (div_le_div_of_nonneg_right hnum hd.le) 1
      _ = 1 + ((1 / 2 + b) / d) * (K + 1) := by ring
      _ ≤ (1 + (1 / 2 + b) / d) * (K + 1) := by linarith
  · intro X _ μ B labels htail
    have hsum : (m : ℝ≥0∞) * ENNReal.ofReal (Density.κ ^ T * (2 : ℝ) ^ (K / 2)) ≤
        ENNReal.ofReal (1 / 2) := by
      have h := ENNReal.ofReal_le_ofReal (show
        (m : ℝ) * (Density.κ ^ T * (2 : ℝ) ^ (K / 2)) ≤ 1 / 2 by
        rwa [← mul_assoc])
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast] at h
    refine (measure_overBudget_le μ B labels (fun i => ?_)).trans
      (mul_le_mul_left hsum (μ B))
    simpa only [Nat.succ_le_iff, Nat.add_sub_cancel] using htail i (T + 1) (by omega)

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)

/-- The least budget loses at most half the weighted mass of the part of each
half-open rectangle inside `E`. The coordinate stopping estimates supply the
tail bounds used for that same budget. -/
public theorem leastRectangleBudget (hmeas : StoppingOverlapMeasurability)
    (hstop : HalfOpenStoppingTail) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K → ∃ T : ℕ,
      let q := (K / 2 + Real.logb 2 (2 * (↑(m + 1) : ℝ))) / Real.logb 2 (1 / Density.κ)
      IsLeast {S : ℕ | (↑(m + 1) : ℝ) * Density.κ ^ S * (2 : ℝ) ^ (K / 2) ≤ 1 / 2} T ∧
      q ≤ (T : ℝ) ∧ (T : ℝ) < 1 + q ∧ 1 + q ≤ C * (K + 1) ∧
      ∀ (d : Fin (m + 1) → ℕ) (w : Point d → ℝ), Measurable w → IsWeight w →
      ∀ (E : Set (Point d)), MeasurableSet E →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Finset (Rectangle d)),
        (↑G ⊆ halfOpenGridRectangles D) →
        (∀ I ∈ G, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * weightedMeasure w (rectangleIco I) ≤
          weightedMeasure w (E ∩ rectangleIco I)) →
      ∀ I ∈ G, weightedMeasure w
        (overBudget (fun i => rectangleLabel w E G i (I i)) (E ∩ rectangleIco I) T) ≤
        ENNReal.ofReal (1 / 2) * weightedMeasure w (E ∩ rectangleIco I) := by
  obtain ⟨C, hC, hbudget⟩ := leastCommonBudgetLoss (m + 1) (by omega)
  refine ⟨C, hC, fun K hK => ?_⟩
  obtain ⟨T, hleast, hlow, hhigh, hlin, hloss⟩ := hbudget K hK
  refine ⟨T, hleast, hlow, hhigh, hlin, fun d w hw hweight E hE D G hG hdensity I hI => ?_⟩
  apply hloss (Point d) (weightedMeasure w) (E ∩ rectangleIco I)
    (fun i => rectangleLabel w E G i (I i))
  intro i n hn
  have htail := rectangleCoordinateTail hmeas hstop i hw hweight hE hG hI hn
  rw [ENNReal.ofReal_mul (pow_nonneg contraction_pos.le _), mul_assoc]
  exact htail.trans (mul_le_mul_right (geometricMean_le_of_density (hdensity I hI)) _)

/-- The least integer budget for Lebesgue-measurable data uses the original
density and set to compute the stopping labels. -/
public theorem leastRectangleBudget_for_nullMeasurableSets (hstop : HalfOpenStoppingTail) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K → ∃ T : ℕ,
      let q := (K / 2 + Real.logb 2 (2 * (↑(m + 1) : ℝ))) / Real.logb 2 (1 / Density.κ)
      IsLeast {S : ℤ | (↑(m + 1) : ℝ) * Density.κ ^ S * (2 : ℝ) ^ (K / 2) ≤ 1 / 2} (T : ℤ) ∧
      q ≤ (T : ℝ) ∧ (T : ℝ) < 1 + q ∧ 1 + q ≤ C * (K + 1) ∧
      ∀ (d : Fin (m + 1) → ℕ) (w : Point d → ℝ),
        LocallyIntegrable w volume → (∀ᵐ x ∂volume, 0 < w x) →
      ∀ (E : Set (Point d)), NullMeasurableSet E volume →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Finset (Rectangle d)),
        (↑G ⊆ halfOpenGridRectangles D) →
        (∀ I ∈ G, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * weightedMeasure w (rectangleIco I) ≤
          weightedMeasure w (E ∩ rectangleIco I)) →
      ∀ I ∈ G, weightedMeasure w
        (overBudget (fun i => rectangleLabel w E G i (I i)) (E ∩ rectangleIco I) T) ≤
        ENNReal.ofReal (1 / 2) * weightedMeasure w (E ∩ rectangleIco I) := by
  have hmeas : StoppingOverlapMeasurability :=
    fun A ρ hA hρ => (Density.measurable_stops_and_overlap A ρ hA hρ).2
  obtain ⟨C, hC, hbudget⟩ := leastRectangleBudget hmeas hstop m
  refine ⟨C, hC, fun K hK => ?_⟩
  obtain ⟨T, hleast, hlow, hhigh, hlin, hloss⟩ := hbudget K hK
  exact ⟨T, leastBudget_int (by omega) hK hleast, hlow, hhigh, hlin,
    rectangleBudgetLoss_for_nullMeasurableSets hloss⟩

end Zygmund.HalfOpen.Fibre
