module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Zygmund.FixedFamily.HalfOpen.Moments

/-! The logarithmic comparisons in the power and logarithmic consequences of the
label-count estimates. The comparisons involve real arguments and real powers. -/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.HalfOpen

private theorem one_le_log_exp_add {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ Real.log (Real.exp 1 + u) := by
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + u) :=
      Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right hu)

/-- At the modular endpoint, substituting the base-two logarithm of `e + u` in the
count bound gives the two logarithms occurring in the Orlicz integrand. -/
theorem countGrowth_at_log₂ {α θ u : ℝ} (hα : 0 ≤ α) (hθ : 0 ≤ θ) (hu : 0 ≤ u) :
    (1 + Real.log (Real.exp 1 + u) / Real.log 2) ^ α *
        Real.log (Real.exp 1 + Real.log (Real.exp 1 + u) / Real.log 2) ^ θ ≤
      (1 + (Real.log 2)⁻¹) ^ α * (1 + Real.log (1 + (Real.log 2)⁻¹)) ^ θ *
        (Real.log (Real.exp 1 + u) ^ α *
          Real.log (Real.log (Real.exp (Real.exp 1) + u)) ^ θ) := by
  let L := Real.log (Real.exp 1 + u)
  let R := Real.log (Real.exp (Real.exp 1) + u)
  let c := 1 + (Real.log 2)⁻¹
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 1 ≤ L := one_le_log_exp_add hu
  have he : 1 ≤ Real.exp 1 := by
    exact Real.one_le_exp (by norm_num)
  have heR : Real.exp 1 ≤ R := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_le_log (Real.exp_pos _) (le_add_of_nonneg_right hu)
  have hLR : L ≤ R := Real.log_le_log (by positivity) (add_le_add_left (Real.exp_monotone he) _)
  have hR : 0 < R := (Real.exp_pos 1).trans_le heR
  have hlogR : 1 ≤ Real.log R := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) heR
  have hc : 1 ≤ c := by
    change 1 ≤ 1 + (Real.log 2)⁻¹
    exact le_add_of_nonneg_right (inv_nonneg.mpr hlog2.le)
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hfirst : 1 + L / Real.log 2 ≤ c * L := by
    change 1 + L / Real.log 2 ≤ (1 + (Real.log 2)⁻¹) * L
    rw [add_mul, one_mul, div_eq_mul_inv, mul_comm (Real.log 2)⁻¹]
    exact add_le_add_left hL _
  have hsecond : Real.log (Real.exp 1 + L / Real.log 2) ≤ (1 + Real.log c) * Real.log R := by
    calc
      Real.log (Real.exp 1 + L / Real.log 2) ≤ Real.log (c * R) := by
        have hdiv : 0 ≤ L / Real.log 2 := div_nonneg (zero_le_one.trans hL) hlog2.le
        apply Real.log_le_log ((Real.exp_pos 1).trans_le (le_add_of_nonneg_right hdiv))
        change Real.exp 1 + L / Real.log 2 ≤ (1 + (Real.log 2)⁻¹) * R
        rw [add_mul, one_mul, mul_comm (Real.log 2)⁻¹, ← div_eq_mul_inv]
        exact add_le_add heR (div_le_div_of_nonneg_right hLR hlog2.le)
      _ = Real.log c + Real.log R := Real.log_mul hcpos.ne' hR.ne'
      _ ≤ (1 + Real.log c) * Real.log R := by
        rw [add_mul, one_mul, add_comm (Real.log c)]
        exact add_le_add_right (le_mul_of_one_le_right hlogc hlogR) _
  have hdiv : 0 ≤ L / Real.log 2 := div_nonneg (zero_le_one.trans hL) hlog2.le
  calc
    (1 + L / Real.log 2) ^ α * Real.log (Real.exp 1 + L / Real.log 2) ^ θ ≤
        (c * L) ^ α * ((1 + Real.log c) * Real.log R) ^ θ :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) hfirst hα)
        (Real.rpow_le_rpow (zero_le_one.trans (one_le_log_exp_add hdiv)) hsecond hθ)
        (Real.rpow_nonneg (zero_le_one.trans (one_le_log_exp_add hdiv)) _)
        (Real.rpow_nonneg (mul_nonneg hcpos.le (zero_le_one.trans hL)) _)
    _ = c ^ α * (1 + Real.log c) ^ θ * (L ^ α * Real.log R ^ θ) := by
      rw [Real.mul_rpow hcpos.le (zero_le_one.trans hL),
        Real.mul_rpow (by positivity : 0 ≤ 1 + Real.log c) (zero_le_one.trans hlogR)]
      ring

/-- For `q ≥ 1`, the logarithm at `q` is bounded by a constant depending on
`β > 0` times the logarithm at `q ^ β`. -/
theorem log_exp_add_le_log_exp_add_rpow {β q : ℝ} (hβ : 0 < β) (hq : 1 ≤ q) :
    Real.log (Real.exp 1 + q) ≤
      (Real.log (Real.exp 1 + 1) + β⁻¹) * Real.log (Real.exp 1 + q ^ β) := by
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hqpow : 0 < q ^ β := Real.rpow_pos_of_pos hqpos _
  have hc : 0 ≤ Real.log (Real.exp 1 + 1) :=
    zero_le_one.trans (one_le_log_exp_add zero_le_one)
  have hlogqpow : Real.log (q ^ β) ≤ Real.log (Real.exp 1 + q ^ β) :=
    Real.log_le_log hqpow (le_add_of_nonneg_left (Real.exp_pos 1).le)
  calc
    Real.log (Real.exp 1 + q) ≤ Real.log ((Real.exp 1 + 1) * q) := by
      apply Real.log_le_log (by positivity)
      rw [add_mul, one_mul]
      exact add_le_add_left (le_mul_of_one_le_right (Real.exp_pos 1).le hq) _
    _ = Real.log (Real.exp 1 + 1) + Real.log q :=
      Real.log_mul (by positivity) hqpos.ne'
    _ ≤ Real.log (Real.exp 1 + 1) * Real.log (Real.exp 1 + q ^ β) +
        β⁻¹ * Real.log (Real.exp 1 + q ^ β) := by
      apply add_le_add (le_mul_of_one_le_right hc (one_le_log_exp_add hqpow.le))
      have h := mul_le_mul_of_nonneg_left hlogqpow (inv_nonneg.mpr hβ.le)
      rw [Real.log_rpow hqpos, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at h
      exact h
    _ = _ := (add_mul _ _ _).symm

/-- Splitting at `q ^ β` removes the logarithmic loss from the normalized
overlap. This pointwise bound is used before taking the `L^q` norm. -/
theorem normalized_overlap_le {β θ q u : ℝ} (hβ : 0 < β) (hθ : 0 ≤ θ)
    (hq : 1 ≤ q) (hu : 0 ≤ u) :
    u / Real.log (Real.exp 1 + u) ^ θ ≤
      q ^ β + ((Real.log (Real.exp 1 + 1) + β⁻¹) / Real.log (Real.exp 1 + q)) ^ θ * u := by
  have hL := one_le_log_exp_add hu
  have hqL := one_le_log_exp_add (zero_le_one.trans hq)
  have hqβ : 0 < q ^ β := Real.rpow_pos_of_pos (zero_lt_one.trans_le hq) _
  have hcpos : 0 < Real.log (Real.exp 1 + 1) + β⁻¹ :=
    add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (one_le_log_exp_add zero_le_one))
      (inv_nonneg.mpr hβ.le)
  have hqden : 0 < Real.log (Real.exp 1 + q) := zero_lt_one.trans_le hqL
  have hden : 0 < Real.log (Real.exp 1 + u) := zero_lt_one.trans_le hL
  by_cases hsmall : u ≤ q ^ β
  · have hquot : u / Real.log (Real.exp 1 + u) ^ θ ≤ u :=
      div_le_self hu (Real.one_le_rpow hL hθ)
    exact hquot.trans (hsmall.trans (le_add_of_nonneg_right (by positivity)))
  · have hlogq : Real.log (Real.exp 1 + q) ≤
        (Real.log (Real.exp 1 + 1) + β⁻¹) * Real.log (Real.exp 1 + u) := by
      refine (log_exp_add_le_log_exp_add_rpow hβ hq).trans ?_
      apply mul_le_mul_of_nonneg_left _ hcpos.le
      exact Real.log_le_log (by positivity) (add_le_add_right (le_of_lt (lt_of_not_ge hsmall)) _)
    have hratio : (Real.log (Real.exp 1 + u))⁻¹ ≤
        (Real.log (Real.exp 1 + 1) + β⁻¹) / Real.log (Real.exp 1 + q) := by
      rw [inv_eq_one_div]
      exact (div_le_div_iff₀ hden hqden).2 (by simpa using hlogq)
    have hterm := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (inv_nonneg.mpr hden.le) hratio hθ) hu
    rw [Real.inv_rpow hden.le] at hterm
    rw [div_eq_mul_inv, mul_comm u]
    exact hterm.trans (le_add_of_nonneg_left hqβ.le)

/-- A polynomial-logarithmic moment bound gives the exponential estimate for
the overlap divided by its logarithmic factor. The threshold in the moment
argument is `q ^ β`. -/
theorem exponential_of_logarithmic_moments {β θ B : ℝ}
    (hβ : 0 < β) (hθ : 0 ≤ θ) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ (X : Type*) [MeasurableSpace X] (ν : Measure X)
      [IsFiniteMeasure ν] (H : X → ℝ), Measurable H → (∀ x, 0 ≤ H x) →
      (∀ q : ℝ, 2 ≤ q →
        eLpNorm H (ENNReal.ofReal q) ν ≤
          ENNReal.ofReal (B * q ^ β * Real.log (Real.exp 1 + q) ^ θ) * ν Set.univ ^ (1 / q)) →
      ∫⁻ x, ENNReal.ofReal
          (Real.exp (c * (H x / Real.log (Real.exp 1 + H x) ^ θ) ^ (1 / β))) ∂ν ≤
        ENNReal.ofReal (Real.exp 1 + 1) * ν Set.univ := by
  let C := Real.log (Real.exp 1 + 1) + β⁻¹
  have hC : 0 < C := add_pos_of_pos_of_nonneg
    (zero_lt_one.trans_le (one_le_log_exp_add zero_le_one)) (inv_nonneg.mpr hβ.le)
  let A := 1 + B * C ^ θ
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨1 / 2 * (Real.exp 1 * A) ^ (-1 / β), by positivity, ?_⟩
  intro X _ ν _ H hH hH0 hmom
  let F : X → ℝ := fun x => H x / Real.log (Real.exp 1 + H x) ^ θ
  have hF : Measurable F := by
    exact hH.div ((measurable_const.add hH).log.pow_const _)
  have hF0 : ∀ x, 0 ≤ F x := fun x =>
    div_nonneg (hH0 x) (Real.rpow_nonneg (zero_le_one.trans (one_le_log_exp_add (hH0 x))) _)
  apply Zygmund.DyadicFamilies.FixedFamily.momentsToExponentialSharp β A hβ hA X ν
    inferInstance F hF hF0
  intro q hq
  have hq1 : 1 ≤ q := by linarith
  let L := Real.log (Real.exp 1 + q)
  have hL : 0 < L := zero_lt_one.trans_le (one_le_log_exp_add (zero_le_one.trans hq1))
  let D := (C / L) ^ θ
  have hD : 0 ≤ D := Real.rpow_nonneg (div_nonneg hC.le hL.le) _
  have hqβ : 0 ≤ q ^ β := Real.rpow_nonneg (zero_le_one.trans hq1) _
  have hp : 1 ≤ ENNReal.ofReal q := by exact_mod_cast (ENNReal.ofReal_le_ofReal hq1)
  have hnormconst : eLpNorm (fun _ : X => q ^ β) (ENNReal.ofReal q) ν =
      ENNReal.ofReal (q ^ β) * ν Set.univ ^ (1 / q) := by
    rw [eLpNorm_const' _ (ne_of_gt (zero_lt_one.trans_le hp)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (zero_le_one.trans hq1), Real.eNorm_eq_ofReal_abs, abs_of_nonneg hqβ]
  have hnormmul : eLpNorm (fun x => D * H x) (ENNReal.ofReal q) ν =
      ENNReal.ofReal D * eLpNorm H (ENNReal.ofReal q) ν := by
    change eLpNorm (D • H) (ENNReal.ofReal q) ν = _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hD]
  have hcancel : D * (B * q ^ β * L ^ θ) = B * C ^ θ * q ^ β := by
    have hpow : L ^ θ ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
    dsimp [D]
    rw [Real.div_rpow hC.le hL.le]
    field_simp
  calc
    eLpNorm F (ENNReal.ofReal q) ν ≤ eLpNorm
        ((fun _ : X => q ^ β) + (fun x => D * H x)) (ENNReal.ofReal q) ν := by
      refine eLpNorm_mono_real hF.aestronglyMeasurable fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]
      exact normalized_overlap_le hβ hθ hq1 (hH0 x)
    _ ≤ ENNReal.ofReal (q ^ β) * ν Set.univ ^ (1 / q) +
        ENNReal.ofReal D * eLpNorm H (ENNReal.ofReal q) ν := by
      rw [← hnormconst, ← hnormmul]
      exact eLpNorm_add_le hp
    _ ≤ ENNReal.ofReal (q ^ β) * ν Set.univ ^ (1 / q) +
        ENNReal.ofReal D * (ENNReal.ofReal (B * q ^ β * L ^ θ) * ν Set.univ ^ (1 / q)) := by
      exact add_le_add_right (mul_le_mul' le_rfl (hmom q hq)) _
    _ = ENNReal.ofReal (A * q ^ β) * ν Set.univ ^ (1 / q) := by
      rw [← mul_assoc (ENNReal.ofReal D), ← ENNReal.ofReal_mul hD, hcancel, ← add_mul,
        ← ENNReal.ofReal_add hqβ (by positivity)]
      congr 2
      dsimp [A]
      ring

/-- Insert the width growth bound in the endpoint modular integral. The two
logarithmic factors have the shifts from the power and logarithmic bounds for the counts. -/
theorem modular_integral_le_of_width_growth {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) (W : ℝ → ℝ)
    {B α θ : ℝ} (hB : 0 < B) (hα : 0 ≤ α) (hθ : 0 ≤ θ)
    (hW : ∀ T : ℝ, 0 ≤ T → W T ≤ B * (1 + T) ^ α * Real.log (Real.exp 1 + T) ^ θ) :
    (∫⁻ x, ENNReal.ofReal (u x * W (Real.log (Real.exp 1 + u x) / Real.log 2)) ∂μ) ≤
      ENNReal.ofReal (B * ((1 + (Real.log 2)⁻¹) ^ α *
        (1 + Real.log (1 + (Real.log 2)⁻¹)) ^ θ)) *
        ∫⁻ x, ENNReal.ofReal (u x * (Real.log (Real.exp 1 + u x) ^ α *
          Real.log (Real.log (Real.exp (Real.exp 1) + u x)) ^ θ)) ∂μ := by
  let C := (1 + (Real.log 2)⁻¹) ^ α * (1 + Real.log (1 + (Real.log 2)⁻¹)) ^ θ
  have hc : 0 ≤ C := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc0 : 1 ≤ 1 + (Real.log 2)⁻¹ := le_add_of_nonneg_right (by positivity)
    have hc1 : 0 ≤ Real.log (1 + (Real.log 2)⁻¹) := Real.log_nonneg hc0
    dsimp [C]
    positivity
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  let T := Real.log (Real.exp 1 + u x) / Real.log 2
  have ht : 0 ≤ T := div_nonneg (zero_le_one.trans (one_le_log_exp_add (hu x)))
    (Real.log_pos (by norm_num)).le
  change ENNReal.ofReal (u x * W T) ≤ ENNReal.ofReal (B * C) *
    ENNReal.ofReal (u x * (Real.log (Real.exp 1 + u x) ^ α *
      Real.log (Real.log (Real.exp (Real.exp 1) + u x)) ^ θ))
  rw [← ENNReal.ofReal_mul (mul_nonneg hB.le hc)]
  apply ENNReal.ofReal_le_ofReal
  calc
    u x * W T ≤ u x * (B * (1 + T) ^ α * Real.log (Real.exp 1 + T) ^ θ) :=
      mul_le_mul_of_nonneg_left (hW T ht) (hu x)
    _ = (u x * B) * ((1 + T) ^ α * Real.log (Real.exp 1 + T) ^ θ) := by ring
    _ ≤ (u x * B) * (C * (Real.log (Real.exp 1 + u x) ^ α *
          Real.log (Real.log (Real.exp (Real.exp 1) + u x)) ^ θ)) :=
      mul_le_mul_of_nonneg_left (countGrowth_at_log₂ hα hθ (hu x)) (mul_nonneg (hu x) hB.le)
    _ = _ := by ring

end Zygmund.HalfOpen
