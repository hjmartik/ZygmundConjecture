module

public import Zygmund.DependentSides.Soria.RectangleCounts
public import Zygmund.Counting.FiniteFamilies.FixedFamily

/-!
# The dyadic Soria estimate

For a coupled weakly incomparable family in four parameters, the incomparable vectors with two distinguished coordinates gives
`W_ℰ(T) ≤ 2T + 1 + T √(2T + 1) ≤ 4 (T + 1)^{3/2}`, and the triple exclusions give
`N_ℰ(T) ≤ 1 + 4T + 6T² ≤ 6 (T + 1)²`. The two parts of the counting principle for geometric maximal operators then give the
endpoint estimate with logarithmic power `3/2`, the strong estimate with power `2` and the
sparse exponential estimate with power `1/2` (the endpoint with two distinguished coordinates).
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

open Zygmund.RectangleGeometry Zygmund.Weighted LabelCounting

/-- `2T + 1 + T √(2T + 1) ≤ 4 (T + 1)^{3/2}`. -/
theorem soria_width_le (T : ℕ) :
    2 * (T : ℝ) + 1 + T * Real.sqrt (2 * T + 1) ≤ 4 * ((T : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hpow : ((T : ℝ) + 1) ^ (3 / 2 : ℝ) = ((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hpow]
  have hs : Real.sqrt ((T : ℝ) + 1) ^ 2 = (T : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt ((T : ℝ) + 1) := by
    have h1 := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ (T : ℝ) + 1)
    rwa [Real.sqrt_one] at h1
  have hs2 : Real.sqrt (2 * T + 1) ≤ 2 * Real.sqrt ((T : ℝ) + 1) := by
    calc Real.sqrt (2 * T + 1) ≤ Real.sqrt ((2 * Real.sqrt ((T : ℝ) + 1)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [hs])
      _ = 2 * Real.sqrt ((T : ℝ) + 1) := Real.sqrt_sq (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hs2 hT, hs1, hT]

/-- `1 + 4T + 6T² ≤ 6 (T + 1)²`. -/
theorem soria_distinct_le (T : ℕ) :
    ((1 + 4 * T + 6 * T ^ 2 : ℕ) : ℝ) ≤ 6 * ((T : ℝ) + 1) ^ (2 : ℝ) := by
  rw [Real.rpow_two]
  push_cast
  nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]

/-- **The dyadic Soria estimate.** The bound for incomparable vectors with two
distinguished coordinates gives `W(T) ≤ 4 (T + 1)^{3/2}`. Exclusions on triples give
`N(T) ≤ 6 (T + 1)²`. The width part of the counting principle gives the endpoint
estimate with power `3/2`; the distinct-label part gives the strong estimate with power `2`
and the sparse exponential estimate with power `1/2`. The weight `w` is the
everywhere-positive representative required by `IsWeight`. -/
theorem dyadicSoria : DyadicSoria := by
  intro d hd s hs A
  obtain ⟨Ce, hCe⟩ := labelCountEndpoint d (by norm_num) hd s hs A 4 (3 / 2) (by norm_num)
  obtain ⟨Cs, hCs⟩ := labelCountStrong d (by norm_num) hd s hs A 6 2 (by norm_num)
  obtain ⟨c, Cx, hc, hCx⟩ := labelCountExponential d (by norm_num) hd s hs A 6 2 (by norm_num)
  refine ⟨c, max Ce (max Cs Cx), hc, fun w hw hchar D E hE hC => ⟨?_, ?_, ?_⟩⟩
  · intro f hf lam hlam
    refine (hCe w hw hchar D E hE (fun T => ?_) f hf lam hlam).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
    exact (soriaCount d D E hE hC T).trans (soria_width_le T)
  · intro p hp1 hp2 f hf
    refine (hCs w hw hchar D E hE (fun T => ?_) p hp1 hp2 f hf).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    · exact (Nat.cast_le.2 (soriaDistinctCount d D E hE hC T)).trans (soria_distinct_le T)
    · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _)
  · intro eta G hGE heta hsp
    refine (hCx w hw hchar D E hE (fun T => ?_) eta G hGE heta hsp).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))
        le_rfl)
    exact (Nat.cast_le.2 (soriaDistinctCount d D E hE hC T)).trans (soria_distinct_le T)

end Zygmund.DyadicFamilies.Soria
