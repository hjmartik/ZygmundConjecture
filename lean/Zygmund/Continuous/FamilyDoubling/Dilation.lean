module

public import Zygmund.Continuous.FamilyDoubling.DilationStatements
public import Zygmund.Continuous.Comparison

/-!
# Dilation of the log-power and iterated-log growth functions

Proofs of `LogPowerGrowth` and `IteratedLogGrowth` (`DilationStatements`).

The log-power function `Θ(t) = t [log(e + t)]^α` satisfies `Θ(Kt) ≤ K (1 + log K)^α Θ(t)`
for `K ≥ 1`, by `log(e + Kt) ≤ (1 + log K) log(e + t)`, as at the end of the proof of
the transfer of dyadic maximal estimates.

For `Ψ(t) = t log(e + t) log log(e^e + t)`, the first logarithm is handled in the same way.
For the second, `log(e^e + Kt) ≤ log K + log(e^e + t)` and `log(e^e + t) ≥ e` give

  `log log(e^e + Kt) ≤ log log(e^e + t) + log(1 + log K / e)`,

and the additive term is absorbed using `log log(e^e + t) ≥ 1`. Hence
`Ψ(Kt) ≤ K (1 + log K)(1 + log(1 + log K / e)) Ψ(t)`, which is the bound `Ψ(Kt) ≲_K Ψ(t)`
used in the proof of the sharp endpoint for a lacunary ratio.
-/

namespace Zygmund.FamilyDoubling

open Zygmund.DyadicFamilies.Continuous Zygmund.Endpoint

/-! ## The second logarithm under dilation -/

/-- For `K ≥ 1` and `t ≥ 0`, `log(e^e + Kt) ≤ log K + log(e^e + t)`, since
`e^e + Kt ≤ K (e^e + t)`. -/
public theorem log_exp_exp_add_mul_le {K t : ℝ} (hK : 1 ≤ K) (ht : 0 ≤ t) :
    Real.log (Real.exp (Real.exp 1) + K * t) ≤
      Real.log K + Real.log (Real.exp (Real.exp 1) + t) := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hE : 0 < Real.exp (Real.exp 1) := Real.exp_pos _
  have hpos : 0 < Real.exp (Real.exp 1) + K * t := by positivity
  rw [← Real.log_mul hK0.ne' (by positivity)]
  apply Real.log_le_log hpos
  have h1 : 1 * Real.exp (Real.exp 1) ≤ K * Real.exp (Real.exp 1) :=
    mul_le_mul_of_nonneg_right hK hE.le
  nlinarith

/-- For `t ≥ 0`, `e ≤ log(e^e + t)`. -/
public theorem exp_one_le_log_exp_exp_add {t : ℝ} (ht : 0 ≤ t) :
    Real.exp 1 ≤ Real.log (Real.exp (Real.exp 1) + t) := by
  calc Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
    _ ≤ Real.log (Real.exp (Real.exp 1) + t) :=
      Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right ht)

/-- For `t ≥ 0`, `1 ≤ log log(e^e + t)`. -/
public theorem one_le_log_log_exp_exp_add {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + t)) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (exp_one_le_log_exp_exp_add ht)

/-- The second logarithm under dilation by `K ≥ 1`: with `L = log(e^e + t) ≥ e`,
`log log(e^e + Kt) ≤ log(log K + L) = log L + log(1 + log K / L)
  ≤ log L + log(1 + log K / e) ≤ (1 + log(1 + log K / e)) log L`,
where the last step uses `log L ≥ 1`. -/
public theorem log_log_exp_exp_add_mul_le {K t : ℝ} (hK : 1 ≤ K) (ht : 0 ≤ t) :
    Real.log (Real.log (Real.exp (Real.exp 1) + K * t)) ≤
      (1 + Real.log (1 + Real.log K / Real.exp 1)) *
        Real.log (Real.log (Real.exp (Real.exp 1) + t)) := by
  set L := Real.log (Real.exp (Real.exp 1) + t) with hL
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hLe : Real.exp 1 ≤ L := exp_one_le_log_exp_exp_add ht
  have hL0 : 0 < L := lt_of_lt_of_le he hLe
  have hKt : 0 ≤ K * t := mul_nonneg hK0.le ht
  have hL'0 : 0 < Real.log (Real.exp (Real.exp 1) + K * t) :=
    lt_of_lt_of_le he (exp_one_le_log_exp_exp_add hKt)
  have hq0 : 0 ≤ Real.log K / L := div_nonneg hlogK hL0.le
  have h1 : Real.log (Real.log (Real.exp (Real.exp 1) + K * t)) ≤
      Real.log (Real.log K + L) :=
    Real.log_le_log hL'0 (log_exp_exp_add_mul_le hK ht)
  have h2 : Real.log (Real.log K + L) = Real.log L + Real.log (1 + Real.log K / L) := by
    rw [← Real.log_mul hL0.ne' (by linarith)]
    congr 1
    field_simp
    ring
  have h3 : Real.log (1 + Real.log K / L) ≤ Real.log (1 + Real.log K / Real.exp 1) := by
    apply Real.log_le_log (by linarith)
    have : Real.log K / L ≤ Real.log K / Real.exp 1 := div_le_div_of_nonneg_left hlogK he hLe
    linarith
  have h4 : 0 ≤ Real.log (1 + Real.log K / Real.exp 1) :=
    Real.log_nonneg (by have : 0 ≤ Real.log K / Real.exp 1 := div_nonneg hlogK he.le; linarith)
  have h5 : 1 ≤ Real.log L := one_le_log_log_exp_exp_add ht
  have h6 : Real.log (1 + Real.log K / Real.exp 1) * 1 ≤
      Real.log (1 + Real.log K / Real.exp 1) * Real.log L :=
    mul_le_mul_of_nonneg_left h5 h4
  nlinarith

/-! ## The log-power growth function -/

/-- `t [log(e + t)]^α ≥ 0` for `t ≥ 0`. -/
public theorem logOrliczReal_nonneg {α t : ℝ} (ht : 0 ≤ t) : 0 ≤ logOrliczReal α t :=
  mul_nonneg ht (Real.rpow_nonneg (zero_le_one.trans (one_le_log_exp_one_add ht)) _)

/-- `t [log(e + t)]^α` is nondecreasing on `[0, ∞)` for `α ≥ 0`. -/
public theorem logOrliczReal_monotoneOn {α : ℝ} (hα : 0 ≤ α) :
    MonotoneOn (logOrliczReal α) (Set.Ici 0) := by
  intro s hs t ht hst
  have hs0 : (0 : ℝ) ≤ s := hs
  have ht0 : (0 : ℝ) ≤ t := ht
  have hls : 0 ≤ Real.log (Real.exp 1 + s) := zero_le_one.trans (one_le_log_exp_one_add hs0)
  have hlog : Real.log (Real.exp 1 + s) ≤ Real.log (Real.exp 1 + t) :=
    Real.log_le_log (by linarith [Real.exp_pos 1]) (by linarith)
  exact mul_le_mul hst (Real.rpow_le_rpow hls hlog hα) (Real.rpow_nonneg hls _) ht0

/-- `t [log(e + t)]^α` is measurable. -/
public theorem measurable_logOrliczReal (α : ℝ) : Measurable (logOrliczReal α) := by
  unfold logOrliczReal
  fun_prop

/-- `LogPowerGrowth`: nonnegativity, monotonicity, measurability and the dilation bound
`Θ(Kt) ≤ K (1 + log K)^α Θ(t)` for `Θ(t) = t [log(e + t)]^α`. -/
public theorem logPowerGrowth : LogPowerGrowth := fun _ hα =>
  ⟨fun _ ht => logOrliczReal_nonneg ht, logOrliczReal_monotoneOn hα, measurable_logOrliczReal _,
    fun _ hK _ ht => logOrliczReal_mul_le hα hK ht⟩

/-! ## The iterated-log growth function -/

/-- `Ψ(t) ≥ 0` for `t ≥ 0`. -/
public theorem iteratedLogOrlicz_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ _root_.Zygmund.Lacunary.iteratedLogGrowth t :=
  mul_nonneg (mul_nonneg ht (zero_le_one.trans (one_le_log_exp_one_add ht)))
    (zero_le_one.trans (one_le_log_log_exp_exp_add ht))

/-- `Ψ` is nondecreasing on `[0, ∞)`: each of its three factors is nonnegative and
nondecreasing there. -/
public theorem iteratedLogOrlicz_monotoneOn : MonotoneOn _root_.Zygmund.Lacunary.iteratedLogGrowth (Set.Ici 0) := by
  intro s hs t ht hst
  have hs0 : (0 : ℝ) ≤ s := hs
  have ht0 : (0 : ℝ) ≤ t := ht
  have hE : 0 < Real.exp (Real.exp 1) := Real.exp_pos _
  have h1 : Real.log (Real.exp 1 + s) ≤ Real.log (Real.exp 1 + t) :=
    Real.log_le_log (by linarith [Real.exp_pos 1]) (by linarith)
  have h2 : Real.log (Real.log (Real.exp (Real.exp 1) + s)) ≤
      Real.log (Real.log (Real.exp (Real.exp 1) + t)) :=
    Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (exp_one_le_log_exp_exp_add hs0))
      (Real.log_le_log (by linarith) (by linarith))
  have hl1 : 0 ≤ Real.log (Real.exp 1 + s) := zero_le_one.trans (one_le_log_exp_one_add hs0)
  have hl2 : 0 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + s)) :=
    zero_le_one.trans (one_le_log_log_exp_exp_add hs0)
  unfold _root_.Zygmund.Lacunary.iteratedLogGrowth
  exact mul_le_mul (mul_le_mul hst h1 hl1 ht0) h2 hl2
    (mul_nonneg ht0 (zero_le_one.trans (one_le_log_exp_one_add ht0)))

/-- `Ψ` is measurable. -/
public theorem measurable_iteratedLogOrlicz : Measurable _root_.Zygmund.Lacunary.iteratedLogGrowth := by
  unfold _root_.Zygmund.Lacunary.iteratedLogGrowth
  fun_prop

/-- `C_Ψ(K) ≥ 1` for `K ≥ 1`: each of its three factors is at least one. -/
public theorem one_le_iteratedLogDilationConstant {K : ℝ} (hK : 1 ≤ K) :
    1 ≤ iteratedLogDilationConstant K := by
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hq : 0 ≤ Real.log (1 + Real.log K / Real.exp 1) :=
    Real.log_nonneg (by
      have : 0 ≤ Real.log K / Real.exp 1 := div_nonneg hlogK (Real.exp_pos 1).le
      linarith)
  unfold iteratedLogDilationConstant
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK (by linarith))
    (by linarith)

/-- The dilation bound `Ψ(Kt) ≤ K (1 + log K)(1 + log(1 + log K / e)) Ψ(t)` for `K ≥ 1` and
`t ≥ 0`. -/
public theorem iteratedLogOrlicz_mul_le {K t : ℝ} (hK : 1 ≤ K) (ht : 0 ≤ t) :
    _root_.Zygmund.Lacunary.iteratedLogGrowth (K * t) ≤ iteratedLogDilationConstant K * _root_.Zygmund.Lacunary.iteratedLogGrowth t := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hKt : 0 ≤ K * t := mul_nonneg hK0.le ht
  have ha := log_exp_one_add_mul_le hK ht
  have hb := log_log_exp_exp_add_mul_le hK ht
  have hA0 : 0 ≤ Real.log (Real.exp 1 + K * t) :=
    zero_le_one.trans (one_le_log_exp_one_add hKt)
  have hB0 : 0 ≤ Real.log (Real.log (Real.exp (Real.exp 1) + K * t)) :=
    zero_le_one.trans (one_le_log_log_exp_exp_add hKt)
  have hL0 : 0 ≤ Real.log (Real.exp 1 + t) := zero_le_one.trans (one_le_log_exp_one_add ht)
  have hlogK : 0 ≤ 1 + Real.log K := by linarith [Real.log_nonneg hK]
  unfold _root_.Zygmund.Lacunary.iteratedLogGrowth iteratedLogDilationConstant
  calc K * t * Real.log (Real.exp 1 + K * t) * Real.log (Real.log (Real.exp (Real.exp 1) + K * t))
      ≤ K * t * ((1 + Real.log K) * Real.log (Real.exp 1 + t)) *
          ((1 + Real.log (1 + Real.log K / Real.exp 1)) *
            Real.log (Real.log (Real.exp (Real.exp 1) + t))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha hKt) hb hB0
          (mul_nonneg hKt (mul_nonneg hlogK hL0))
    _ = K * (1 + Real.log K) * (1 + Real.log (1 + Real.log K / Real.exp 1)) *
          (t * Real.log (Real.exp 1 + t) * Real.log (Real.log (Real.exp (Real.exp 1) + t))) := by
        ring

/-- `IteratedLogGrowth`: nonnegativity, monotonicity, measurability, `Ψ(0) = 0`,
`C_Ψ(1) = 1`, `C_Ψ(K) ≥ 1` and `Ψ(Kt) ≤ C_Ψ(K) Ψ(t)` for `K ≥ 1`. -/
public theorem iteratedLogGrowth : IteratedLogGrowth :=
  ⟨fun _ ht => iteratedLogOrlicz_nonneg ht, iteratedLogOrlicz_monotoneOn,
    measurable_iteratedLogOrlicz, by simp [_root_.Zygmund.Lacunary.iteratedLogGrowth],
    by simp [iteratedLogDilationConstant],
    fun _ hK => ⟨one_le_iteratedLogDilationConstant hK,
      fun _ ht => iteratedLogOrlicz_mul_le hK ht⟩⟩

end Zygmund.FamilyDoubling
