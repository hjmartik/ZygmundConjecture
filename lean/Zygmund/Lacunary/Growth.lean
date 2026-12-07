module

public import Zygmund.Lacunary.GrowthFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

namespace Zygmund.Lacunary

/-- The analytic last step of the cube test. A nondecreasing function satisfying the
discrete tests at the exact corner multiplicities dominates the endpoint growth at infinity. -/
public theorem sharpGrowth_of_cubeTests (Θ : ℝ → ℝ) (hΘ : MonotoneOn Θ (Set.Ici 0))
    (B : ℝ) (hB : 0 < B)
    (test : ∀ N : ℕ, 16 ≤ N →
      (((N / 4 + 1) * Nat.log 2 (N / 4) : ℕ) : ℝ) / 8 ≤
        B * ((2 : ℝ) ^ (3 * N))⁻¹ * Θ ((2 : ℝ) ^ (3 * N + 1))) :
    ∃ c > (0 : ℝ), ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → c * iteratedLogGrowth t ≤ Θ t := by
  let T (n : ℕ) : ℝ := (2 : ℝ) ^ (3 * n + 1)
  have hTpos (n : ℕ) : 0 < T n := by
    dsimp only [T]
    positivity
  have hupper (n : ℕ) : T (n + 1) = 16 * (2 : ℝ) ^ (3 * n) := by
    change (2 : ℝ) ^ (3 * (n + 1) + 1) = _
    rw [show 3 * (n + 1) + 1 = 3 * n + 4 by omega, pow_add (2 : ℝ) (3 * n) 4]
    norm_num; ring
  have hnext (n : ℕ) : T (n + 1) = 8 * T n := by
    rw [hupper n]
    change 16 * (2 : ℝ) ^ (3 * n) = 8 * (2 : ℝ) ^ (3 * n + 1)
    rw [pow_succ (2 : ℝ) (3 * n)]
    ring
  -- Consecutive test arguments partition the range above the first test.
  have hbracket : ∀ t ≥ T 16, ∃ N : ℕ, 16 ≤ N ∧ T N ≤ t ∧ t < T (N + 1) := by
    have hscale (n : ℕ) : T (16 + n) = (8 : ℝ) ^ n * T 16 := by
      induction n with
      | zero => simp
      | succ n ih =>
        change T ((16 + n) + 1) = (8 : ℝ) ^ (n + 1) * T 16
        rw [hnext (16 + n), ih, pow_succ (8 : ℝ) n]
        ring
    refine Real.induction_Ico_mul (T 16) 8 (by norm_num) (hTpos 16) ?_ ?_
    · intro t ht
      refine ⟨16, le_rfl, ht.1, ?_⟩
      rw [hnext 16]
      exact ht.2
    · intro n _ _ t ht
      refine ⟨16 + n, by omega, ?_, ?_⟩
      · rw [hscale n]
        exact ht.1
      · change t < T (16 + (n + 1))
        rw [hscale (n + 1)]
        exact ht.2
  have hE : 1 < Real.exp 1 := by
    simpa only [Real.exp_zero] using
      (Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num))
  have hC : 0 < (12288 : ℝ) * B := by positivity
  refine ⟨1 / (12288 * B), div_pos one_pos hC, max (T 16) (Real.exp (Real.exp 1)), ?_⟩
  intro t ht
  have htStart : T 16 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := (hTpos 16).le.trans htStart
  obtain ⟨N, hN, hlow, hu⟩ := hbracket t htStart
  let m := N / 4
  let k := Nat.log 2 m
  let P : ℝ := (2 : ℝ) ^ (3 * N)
  let W : ℝ := (((m + 1) * k : ℕ) : ℝ)
  have hW : W = ((m : ℝ) + 1) * (k : ℝ) := by
    simp only [W, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hP : 0 < P := by
    dsimp only [P]
    positivity
  have htP : t ≤ 16 * P := by
    change t ≤ 16 * (2 : ℝ) ^ (3 * N)
    rw [← hupper N]
    exact hu.le
  have hlarge : Real.exp (Real.exp 1) ≤ t := (le_max_right _ _).trans ht
  have heSmall : Real.exp 1 ≤ t :=
    (Real.exp_le_exp.mpr hE.le).trans hlarge
  have harg (a : ℝ) (ha : a ≤ t) : a + t ≤ 2 * T (N + 1) := by
    linarith only [ha, hu]
  have hlogPow (n : ℕ) : Real.log ((2 : ℝ) ^ n) ≤ (n : ℝ) := by
    have hlogTwo : Real.log 2 ≤ 1 := by
      calc
        Real.log 2 ≤ (2 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        _ = 1 := by norm_num
    rw [Real.log_pow]
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hlogTwo (show (0 : ℝ) ≤ (n : ℝ) by positivity))
  -- The logarithms at the upper end of the interval are controlled by the
  -- two factors of the corner multiplicity at its lower end.
  have hlogUpper : Real.log (2 * T (N + 1)) ≤ 16 * ((m : ℝ) + 1) := by
    have hpow : 2 * T (N + 1) = (2 : ℝ) ^ (3 * N + 5) := by
      rw [hupper N, pow_add (2 : ℝ) (3 * N) 5]
      norm_num; ring
    calc
      Real.log (2 * T (N + 1)) ≤ ((3 * N + 5 : ℕ) : ℝ) := by
        rw [hpow]
        exact hlogPow _
      _ ≤ 16 * ((m : ℝ) + 1) := by
        have hNat : 3 * N + 5 ≤ 16 * (m + 1) := by
          dsimp only [m]
          omega
        exact_mod_cast hNat
  have hfirst : Real.log (Real.exp 1 + t) ≤ 16 * ((m : ℝ) + 1) :=
    (Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos _) ht0)
      (harg _ heSmall)).trans hlogUpper
  have hinner : Real.log (Real.exp (Real.exp 1) + t) ≤ 16 * ((m : ℝ) + 1) :=
    (Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos _) ht0)
      (harg _ hlarge)).trans hlogUpper
  have hinnerLower : Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + t) := by
    calc
      Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right ht0)
  have hk : 1 ≤ k := by
    have hm : 2 ≤ m := by dsimp only [m]; omega
    exact Nat.log_pos (by decide : 1 < (2 : ℕ)) hm
  have hmPow : m + 1 ≤ 2 ^ (k + 1) :=
    Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) m)
  have hmPowR : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hmPow
  have hlogArg : 16 * ((m : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 5) := by
    calc
      _ ≤ 16 * (2 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_left hmPowR (by norm_num)
      _ = (2 : ℝ) ^ (k + 5) := by
        rw [show k + 5 = 4 + (k + 1) by omega, pow_add (2 : ℝ) 4 (k + 1)]
        norm_num
  have hsecond : Real.log (Real.log (Real.exp (Real.exp 1) + t)) ≤ 6 * (k : ℝ) := by
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (k + 5)) :=
        Real.log_le_log ((Real.exp_pos _).trans_le hinnerLower) (hinner.trans hlogArg)
      _ ≤ ((k + 5 : ℕ) : ℝ) := hlogPow _
      _ ≤ 6 * (k : ℝ) := by
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast
        linarith only [hkR]
  have hfirstNonneg : 0 ≤ Real.log (Real.exp 1 + t) := by
    apply Real.log_nonneg
    linarith only [hE, ht0]
  have hsecondNonneg : 0 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + t)) :=
    Real.log_nonneg (hE.le.trans hinnerLower)
  have hgrowth : iteratedLogGrowth t ≤ 1536 * P * W := by
    calc
      iteratedLogGrowth t ≤ (16 * P * (16 * ((m : ℝ) + 1))) * (6 * (k : ℝ)) := by
        unfold iteratedLogGrowth
        exact mul_le_mul (mul_le_mul htP hfirst hfirstNonneg (by positivity))
          hsecond hsecondNonneg (by positivity)
      _ = 1536 * P * W := by rw [hW]; ring
  have htest : W / 8 ≤ B * P⁻¹ * Θ (T N) := test N hN
  have htest' : P * (W / 8) ≤ B * Θ (T N) := by
    calc
      _ ≤ P * (B * P⁻¹ * Θ (T N)) := mul_le_mul_of_nonneg_left htest hP.le
      _ = B * Θ (T N) := by
        rw [show P * (B * P⁻¹ * Θ (T N)) = (P * P⁻¹) * (B * Θ (T N)) by ring,
          mul_inv_cancel₀ hP.ne', one_mul]
  have htheta : Θ (T N) ≤ Θ t :=
    hΘ (show T N ∈ Set.Ici 0 from (hTpos N).le)
      (show t ∈ Set.Ici 0 from ht0) hlow
  have hbound : iteratedLogGrowth t ≤ (12288 * B) * Θ t := by
    calc
      _ ≤ 1536 * P * W := hgrowth
      _ = 12288 * (P * (W / 8)) := by ring
      _ ≤ 12288 * (B * Θ (T N)) := mul_le_mul_of_nonneg_left htest' (by norm_num)
      _ = (12288 * B) * Θ (T N) := by ring
      _ ≤ (12288 * B) * Θ t := mul_le_mul_of_nonneg_left htheta hC.le
  calc
    (1 / (12288 * B)) * iteratedLogGrowth t = iteratedLogGrowth t / (12288 * B) := by ring
    _ ≤ Θ t := (div_le_iff₀ hC).2 (by rwa [mul_comm (Θ t)])

end Zygmund.Lacunary
