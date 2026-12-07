module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Exponential tail from moment bounds

If `∫_S H^q dμ ≤ (A q^k)^q μ(S)` for every `q ≥ 1`, then
`μ{x ∈ S : H(x) > t} ≤ C₀ exp(-c₀ t^{1/k}) μ(S)` for every `t ≥ 0`, with
`c₀ = 2 (e² A)^{-1/k}` and `C₀ = e⁴`. This is the optimized Chebyshev inequality in the
proof of the sparse exponential overlap bound (the sparse overlap): for `t ≥ e² A 2^k` choose
`q = (t / (e² A))^{1/k} ≥ 2`, so that `(A q^k / t)^q = e^{-2q} = exp(-c₀ t^{1/k})`;
for smaller `t` use the trivial bound `μ(S)`, since then `c₀ t^{1/k} ≤ 4`.

`H` takes values in `[0, ∞]`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

variable {X : Type*} [MeasurableSpace X]

noncomputable section

/-- The exponential rate `c₀(A, k) = 2 (e² A)^{-1/k}` of the tail bound. -/
def tailRate (A k : ℝ) : ℝ := 2 / (Real.exp 2 * A) ^ (1 / k)

/-- The constant `C₀ = e⁴` of the tail bound. -/
def tailConst : ℝ := Real.exp 4

theorem tailRate_pos {A : ℝ} (hA : 0 < A) (k : ℝ) : 0 < tailRate A k :=
  div_pos two_pos (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos 2) hA) _)

theorem tailConst_pos : 0 < tailConst := Real.exp_pos 4

theorem one_le_tailConst : 1 ≤ tailConst := Real.one_le_exp (by norm_num)

/-- `c₀ t^{1/k} = 2 (t / (e² A))^{1/k}`. -/
theorem tailRate_mul_rpow {A k t : ℝ} (hA : 0 < A) (ht : 0 ≤ t) :
    tailRate A k * t ^ (1 / k) = 2 * (t / (Real.exp 2 * A)) ^ (1 / k) := by
  rw [Real.div_rpow ht (mul_pos (Real.exp_pos 2) hA).le, tailRate]
  ring

/-- **Exponential tail from moments.** If `∫_S H^q dμ ≤ (A q^k)^q μ(S)` for all `q ≥ 1`,
then `μ({H > t} ∩ S) ≤ C₀ exp(-c₀ t^{1/k}) μ(S)` for all `t ≥ 0`, with `c₀ = tailRate A k`
and `C₀ = tailConst`. -/
theorem measure_lt_inter_le_exp {μ : Measure X} {S : Set X} (hS : MeasurableSet S)
    {H : X → ℝ≥0∞} (hH : AEMeasurable H μ) {A k : ℝ} (hA : 0 < A) (hk : 0 < k)
    (hmom : ∀ q : ℝ, 1 ≤ q →
      ∫⁻ x in S, H x ^ q ∂μ ≤ ENNReal.ofReal ((A * q ^ k) ^ q) * μ S)
    {t : ℝ} (ht : 0 ≤ t) :
    μ ({x | ENNReal.ofReal t < H x} ∩ S) ≤
      ENNReal.ofReal (tailConst * Real.exp (-(tailRate A k * t ^ (1 / k)))) * μ S := by
  have hEA : 0 < Real.exp 2 * A := mul_pos (Real.exp_pos 2) hA
  have hk' : 0 ≤ 1 / k := (one_div_pos.2 hk).le
  have hrate := tailRate_mul_rpow (k := k) hA ht
  rcases lt_or_ge t (Real.exp 2 * A * 2 ^ k) with hsmall | hlarge
  · -- Small `t`: the trivial bound, since `c₀ t^{1/k} ≤ 4`.
    have hmS : μ ({x | ENNReal.ofReal t < H x} ∩ S) ≤ μ S :=
      measure_mono Set.inter_subset_right
    have h2 : (t / (Real.exp 2 * A)) ^ (1 / k) ≤ 2 :=
      calc (t / (Real.exp 2 * A)) ^ (1 / k) ≤ ((2 : ℝ) ^ k) ^ (1 / k) := by
            refine Real.rpow_le_rpow (div_nonneg ht hEA.le) ?_ hk'
            rw [div_le_iff₀ hEA]
            linarith
        _ = 2 := by rw [one_div, Real.rpow_rpow_inv (by norm_num) hk.ne']
    have h4 : tailRate A k * t ^ (1 / k) ≤ 4 := by
      rw [hrate]
      linarith
    have hone : (1 : ℝ) ≤ tailConst * Real.exp (-(tailRate A k * t ^ (1 / k))) :=
      calc (1 : ℝ) = Real.exp 4 * Real.exp (-4) := by
            rw [← Real.exp_add]
            norm_num
        _ ≤ tailConst * Real.exp (-(tailRate A k * t ^ (1 / k))) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos 4).le
    calc μ ({x | ENNReal.ofReal t < H x} ∩ S) ≤ 1 * μ S := by rw [one_mul]; exact hmS
      _ ≤ _ := mul_le_mul' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hone)
          le_rfl
  · -- Large `t`: Chebyshev's inequality with `q = (t / (e² A))^{1/k} ≥ 2`.
    have ht0 : 0 < t :=
      lt_of_lt_of_le (mul_pos hEA (Real.rpow_pos_of_pos two_pos k)) hlarge
    obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = (t / (Real.exp 2 * A)) ^ (1 / k) := ⟨_, rfl⟩
    have hbase : (2 : ℝ) ^ k ≤ t / (Real.exp 2 * A) := by
      rw [le_div_iff₀ hEA]
      linarith
    have hq2 : 2 ≤ q :=
      calc (2 : ℝ) = ((2 : ℝ) ^ k) ^ (1 / k) := by
            rw [one_div, Real.rpow_rpow_inv (by norm_num) hk.ne']
        _ ≤ q := hq_def ▸ Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) k) hbase hk'
    have hq1 : 1 ≤ q := by linarith
    have hq0 : 0 < q := by linarith
    have hqk : q ^ k = t / (Real.exp 2 * A) := by
      rw [hq_def, one_div, Real.rpow_inv_rpow (div_nonneg ht hEA.le) hk.ne']
    have hAq : A * q ^ k = t / Real.exp 2 := by
      rw [hqk]
      field_simp
    -- The moment bound at this `q` is `t^q e^{-2q} μ(S)`.
    have hmoment : (A * q ^ k) ^ q = t ^ q * Real.exp (-(tailRate A k * t ^ (1 / k))) := by
      rw [hAq, hrate, ← hq_def, Real.div_rpow ht (Real.exp_pos 2).le, ← Real.exp_mul,
        Real.exp_neg, div_eq_mul_inv]
    have hHq : AEMeasurable (fun x => H x ^ q) (μ.restrict S) := hH.restrict.pow_const q
    have htq0 : ENNReal.ofReal t ^ q ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht0) ENNReal.ofReal_ne_top).ne'
    have htqt : ENNReal.ofReal t ^ q ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
    have hcheb : ENNReal.ofReal t ^ q * μ ({x | ENNReal.ofReal t < H x} ∩ S) ≤
        ENNReal.ofReal t ^ q *
          (ENNReal.ofReal (Real.exp (-(tailRate A k * t ^ (1 / k)))) * μ S) :=
      calc ENNReal.ofReal t ^ q * μ ({x | ENNReal.ofReal t < H x} ∩ S)
          ≤ ENNReal.ofReal t ^ q *
              (μ.restrict S) {x | ENNReal.ofReal t ^ q ≤ H x ^ q} := by
            refine mul_le_mul' le_rfl ?_
            rw [Measure.restrict_apply' hS]
            exact measure_mono (Set.inter_subset_inter_left _ fun x hx =>
              ENNReal.rpow_le_rpow (le_of_lt hx) hq0.le)
        _ ≤ ∫⁻ x in S, H x ^ q ∂μ := mul_meas_ge_le_lintegral₀ hHq _
        _ ≤ ENNReal.ofReal ((A * q ^ k) ^ q) * μ S := hmom q hq1
        _ = ENNReal.ofReal t ^ q *
              (ENNReal.ofReal (Real.exp (-(tailRate A k * t ^ (1 / k)))) * μ S) := by
            rw [hmoment, ENNReal.ofReal_mul (Real.rpow_nonneg ht q),
              ← ENNReal.ofReal_rpow_of_nonneg ht hq0.le, mul_assoc]
    refine ((ENNReal.mul_le_mul_iff_right htq0 htqt).1 hcheb).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact le_mul_of_one_le_left (Real.exp_pos _).le one_le_tailConst

end

end Zygmund.Weighted
