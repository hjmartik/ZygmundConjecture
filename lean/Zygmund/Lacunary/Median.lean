module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

namespace Zygmund.Lacunary

/-- The median-split estimate in the incomparable cells for a lacunary log-ratio. For an interval `J`,
`marks J` is the number of marked points and `count J` is the number of pairs
whose two endpoints lie in `J`. A split removes one marked point and puts at
most half of the marked points in each child. -/
public theorem medianSplit_count_le
    {Interval : Type*} (marks count : Interval → ℕ)
    (K : ℕ) (hK : 1 ≤ K)
    (terminal : ∀ J, marks J = 0 → count J ≤ 1)
    (split : ∀ J, 0 < marks J → ∃ lower upper,
      marks lower + marks upper + 1 ≤ marks J ∧
      2 * marks lower ≤ marks J ∧ 2 * marks upper ≤ marks J ∧
      count J ≤ count lower + count upper + K * (marks J + 1))
    (J : Interval) :
    (count J : ℝ) ≤ 4 * (K : ℝ) * ((marks J : ℝ) + 1) * Real.log (Real.exp 1 + marks J) := by
  -- The sum over levels is bounded by the number of levels times the initial mass.
  have terminalBound (q : ℕ) (I : Interval) (hI : marks I = 0) :
      count I ≤ K * (q + 1) * (marks I + 1) := by
    have hq : 1 ≤ q + 1 := by omega
    have hmul : K * 1 ≤ K * (q + 1) := Nat.mul_le_mul_left K hq
    have hcost : K ≤ K * (q + 1) * (marks I + 1) := by
      simpa [hI] using hmul
    exact (terminal I hI).trans (hK.trans hcost)
  have depthBound : ∀ (q : ℕ) (I : Interval), marks I < 2 ^ q →
      count I ≤ K * (q + 1) * (marks I + 1) := by
    intro q
    induction q with
    | zero =>
        intro I hI
        have hzero : marks I = 0 := by
          simp only [pow_zero] at hI
          omega
        exact terminalBound 0 I hzero
    | succ q ih =>
        intro I hI
        by_cases hzero : marks I = 0
        · exact terminalBound q.succ I hzero
        obtain ⟨lower, upper, hsum, hlower, hupper, hcount⟩ :=
          split I (Nat.pos_of_ne_zero hzero)
        rw [pow_succ] at hI
        have hL : marks lower < 2 ^ q := by omega
        have hU : marks upper < 2 ^ q := by omega
        have hmass : (marks lower + 1) + (marks upper + 1) ≤ marks I + 1 := by omega
        calc
          count I ≤ count lower + count upper + K * (marks I + 1) := hcount
          _ ≤ K * (q + 1) * (marks lower + 1) + K * (q + 1) * (marks upper + 1) +
              K * (marks I + 1) :=
            Nat.add_le_add_right (Nat.add_le_add (ih lower hL) (ih upper hU)) _
          _ = K * (q + 1) * ((marks lower + 1) + (marks upper + 1)) +
              K * (marks I + 1) := by ring
          _ ≤ K * (q + 1) * (marks I + 1) + K * (marks I + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hmass) _
          _ = K * (q.succ + 1) * (marks I + 1) := by
            rw [Nat.succ_eq_add_one]
            ring
  -- Convert the dyadic depth to a natural logarithm. The two extra levels in
  -- the bound are absorbed using log(e + n) ≥ 1.
  have hlogtwo : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hinv : 0 < (2 : ℝ)⁻¹ := by norm_num
    have h := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv, show (2 : ℝ)⁻¹ - 1 = -(1 / 2 : ℝ) by norm_num] at h
    linarith only [h]
  have levelsBound (n : ℕ) :
      (Nat.log2 n : ℝ) + 1 + 1 ≤ 4 * Real.log (Real.exp 1 + (n : ℝ)) := by
    by_cases hn : n = 0
    · subst n
      norm_num [Nat.log2_zero, Real.log_exp]
    have hlog : 1 ≤ Real.log (Real.exp 1 + (n : ℝ)) := calc
      1 = Real.log (Real.exp 1) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.exp 1 + (n : ℝ)) :=
        Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right (Nat.cast_nonneg n))
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hlogb : (Nat.log2 n : ℝ) ≤ Real.logb 2 (Real.exp 1 + (n : ℝ)) :=
      (Real.log2_le_logb n).trans
        (Real.logb_le_logb_of_le (by norm_num) hn' (le_add_of_nonneg_left (Real.exp_pos _).le))
    have hmul : (Nat.log2 n : ℝ) * Real.log 2 ≤ Real.log (Real.exp 1 + (n : ℝ)) := by
      rw [Real.logb] at hlogb
      exact (le_div_iff₀ (show 0 < Real.log 2 by linarith only [hlogtwo])).mp hlogb
    have hhalf : (Nat.log2 n : ℝ) * (1 / 2) ≤ Real.log (Real.exp 1 + (n : ℝ)) :=
      (mul_le_mul_of_nonneg_left hlogtwo (Nat.cast_nonneg _)).trans hmul
    linarith only [hhalf, hlog]
  have hpow : marks J < 2 ^ (Nat.log2 (marks J) + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (marks J)
  calc
    (count J : ℝ) ≤ (K : ℝ) * ((Nat.log2 (marks J) : ℝ) + 1 + 1) *
        ((marks J : ℝ) + 1) := by
      exact_mod_cast depthBound (Nat.log2 (marks J) + 1) J hpow
    _ = (K : ℝ) * ((marks J : ℝ) + 1) * ((Nat.log2 (marks J) : ℝ) + 1 + 1) := by ring
    _ ≤ (K : ℝ) * ((marks J : ℝ) + 1) * (4 * Real.log (Real.exp 1 + marks J)) :=
      mul_le_mul_of_nonneg_left (levelsBound (marks J)) (by positivity)
    _ = _ := by ring

end Zygmund.Lacunary
