module

public import Zygmund.Statements.MainStatements
public import Zygmund.Lacunary.GrowthFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
public import Zygmund.Lacunary.Specification
public import Zygmund.Lacunary.Corner
public import Zygmund.Lacunary.Sharpness

/-! # Growth forced by the lacunary cube tests -/

namespace Zygmund.Lacunary

/-- The analytic last step of the cube test. A nondecreasing function satisfying the
discrete tests at the exact corner multiplicities dominates the endpoint growth at infinity. -/
public theorem quantitativeSharpGrowth_of_cubeTests (Θ : ℝ → ℝ) (hΘ : MonotoneOn Θ (Set.Ici 0))
    (B : ℝ) (hB : 0 < B)
    (test : ∀ N : ℕ, 16 ≤ N →
      (((N / 4 + 1) * Nat.log 2 (N / 4) : ℕ) : ℝ) / 8 ≤
        B * ((2 : ℝ) ^ (3 * N))⁻¹ * Θ ((2 : ℝ) ^ (3 * N + 1))) :
    ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → iteratedLogGrowth t ≤ 12288 * B * Θ t := by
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
  refine ⟨max (T 16) (Real.exp (Real.exp 1)), ?_⟩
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
  calc
      _ ≤ 1536 * P * W := hgrowth
      _ = 12288 * (P * (W / 8)) := by ring
      _ ≤ 12288 * (B * Θ (T N)) := mul_le_mul_of_nonneg_left htest' (by norm_num)
      _ = (12288 * B) * Θ (T N) := by ring
      _ ≤ (12288 * B) * Θ t := mul_le_mul_of_nonneg_left htheta hC.le

end Zygmund.Lacunary

open MeasureTheory
open scoped ENNReal

namespace Zygmund.Lacunary

open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies.Continuous
open Zygmund.Endpoint.Specification

private theorem measurableSet_testCube (N : ℕ) : MeasurableSet (testCube N) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

private theorem ofReal_inv_two_pow (n : ℕ) :
    ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem lintegral_testCube (Θ : ℝ → ℝ) (hΘ₀ : Θ 0 = 0) (N : ℕ) (lam : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Θ (|(testCube N).indicator (fun _ => (1 : ℝ)) x| / lam)) =
      ENNReal.ofReal (Θ (1 / lam)) * volume (testCube N) := by
  have hfun : (fun x => ENNReal.ofReal (Θ (|(testCube N).indicator (fun _ => (1 : ℝ)) x| / lam))) =
      (testCube N).indicator (fun _ => ENNReal.ofReal (Θ (1 / lam))) := by
    funext x
    by_cases hx : x ∈ testCube N <;> simp [hx, hΘ₀]
  rw [hfun, lintegral_indicator_const (measurableSet_testCube N)]

/-- A Lebesgue weak endpoint bound for the translated lacunary family with a Young
function forces eventual domination of the iterated-logarithmic endpoint. The
proof uses monotonicity on the nonnegative axis and the value at zero. -/
public theorem lacunaryEndpoint_quantitativeSharpGrowth (Θ : ℝ → ℝ) (hΘ₀ : Θ 0 = 0)
    (hΘ : MonotoneOn Θ (Set.Ici 0)) (B : ℝ) (hB : 0 < B) (hbound : LacunaryEndpointBound volume Θ B) :
    ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → iteratedLogGrowth t ≤ 12288 * B * Θ t := by
  apply quantitativeSharpGrowth_of_cubeTests Θ hΘ B hB
  intro N hN
  let lam : ℝ := ((2 : ℝ) ^ (3 * N + 1))⁻¹
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hinv : 1 / lam = (2 : ℝ) ^ (3 * N + 1) := by simp [lam]
  have hΘN : 0 ≤ Θ ((2 : ℝ) ^ (3 * N + 1)) := by
    have ht : 0 ≤ (2 : ℝ) ^ (3 * N + 1) := by positivity
    calc
      0 = Θ 0 := hΘ₀.symm
      _ ≤ Θ ((2 : ℝ) ^ (3 * N + 1)) := hΘ le_rfl ht ht
  have hvol : volume (testCube N) = ENNReal.ofReal (((2 : ℝ) ^ (3 * N))⁻¹) :=
    (corner_geometry N hN).2.2.2.trans (ofReal_inv_two_pow _).symm
  have hloc : LocallyIntegrable ((testCube N).indicator fun _ => (1 : ℝ)) volume :=
    (locallyIntegrable_const 1).indicator (measurableSet_testCube N)
  have h := (lacunaryCube_levelSet_lower N hN).trans (hbound _ hloc lam hlam)
  change _ ≤ ENNReal.ofReal B * ∫⁻ x : Fin 3 → ℝ,
    ENNReal.ofReal (Θ (|(testCube N).indicator (fun _ => (1 : ℝ)) x| / lam)) at h
  have hcount : ENNReal.ofReal
      ((((N / 4 + 1) * Nat.log 2 (N / 4) : ℕ) : ℝ) / 8) =
        (((N / 4 + 1) * Nat.log 2 (N / 4) : ℕ) : ℝ≥0∞) / 8 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  rw [lintegral_testCube Θ hΘ₀ N lam, hinv, hvol, ← hcount, ← ENNReal.ofReal_mul hΘN,
    ← ENNReal.ofReal_mul hB.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB.le (mul_nonneg hΘN (by positivity)))] at h
  calc
    _ ≤ B * (Θ ((2 : ℝ) ^ (3 * N + 1)) * ((2 : ℝ) ^ (3 * N))⁻¹) := h
    _ = _ := by ring

end Zygmund.Lacunary

namespace Zygmund.Proofs

open Zygmund.Specification MeasureTheory

/-- Quantitative Young-function necessity at the original endpoint constant. -/
public theorem lacunaryYoungFunctionLowerBound :
    ∃ c > (0 : ℝ), ∀ Θ : ℝ → ℝ, YoungFunction Θ → ∀ B : ℝ, 0 < B →
      WeakEndpoint volume openRectangle lacunaryFamily Θ B →
        ∀ᶠ t : ℝ in Filter.atTop, iteratedLogGrowth t ≤ c * B * Θ t := by
  refine ⟨12288, by norm_num, fun Θ hΘ B hB h => ?_⟩
  obtain ⟨t₀, ht₀⟩ := Zygmund.Lacunary.lacunaryEndpoint_quantitativeSharpGrowth Θ hΘ.1 hΘ.2.1 B hB h
  exact Filter.eventually_atTop.2 ⟨t₀, ht₀⟩

end Zygmund.Proofs
