module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # The quantitative scalar remainder inequality

Restrict `Ψ_p(a,b) = a²/b^(2-p)` to the segment
`s ↦ (a+s h,b+s η)` for `0 ≤ s ≤ 1`, and call the result `q(s)`.
Completing the square gives
`q''(s) ≥ [2(p-1)/(3-p)] h²/max{b,b+η}^(2-p)`. Applying the
fundamental theorem of calculus to `q` and then to `q'` gives
`q(1)-q(0)-q'(0) = ∫₀¹ ∫₀ˢ q''(t) dt ds`. The triangular integral of
the constant lower bound contributes a factor `1/2`.

The same second-derivative bound also gives the inequality by applying
the supporting-line inequality to `q(s)-C s²`.
-/

@[expose] public section

namespace Zygmund.Dyadic

open Set

/-- The scalar function `Ψ_p(a,b) = a² / b^(2-p)` in the weighted square estimate. -/
noncomputable def scalarPsi (p a b : ℝ) : ℝ :=
  a ^ (2 : ℕ) / Real.rpow b (2 - p)

private lemma scalar_segment_pos {b η s : ℝ} (hb : 0 < b) (hbη : 0 < b + η)
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 < b + s * η := by
  by_cases hs1 : s = 1
  · simpa [hs1] using hbη
  have hslt : s < 1 := lt_of_le_of_ne hs.2 hs1
  have hleft := mul_pos (sub_pos.mpr hslt) hb
  have hright := mul_nonneg hs.1 hbη.le
  nlinarith

private lemma scalar_segment_le_max {b η s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    b + s * η ≤ max b (b + η) := by
  calc
    b + s * η = (1 - s) * b + s * (b + η) := by ring
    _ ≤ (1 - s) * max b (b + η) + s * max b (b + η) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hs.2))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1)
    _ = max b (b + η) := by ring

/-- A second-derivative lower bound `2C ≤ f''` on `[0,1]` gives `C ≤ f(1) - f(0) - f'(0)`,
by integrating `f''` twice: `f(1) - f(0) - f'(0) = ∫₀¹ ∫₀ˢ f''(t) dt ds ≥ 2C ∫₀¹ s ds = C`. -/
private lemma scalar_remainder_of_second_derivative
    {f f' f'' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' s) s)
    (hf''c : ContinuousOn f'' (Icc (0 : ℝ) 1))
    (hlower : ∀ s ∈ Icc (0 : ℝ) 1, 2 * C ≤ f'' s) :
    C ≤ f 1 - f 0 - f' 0 := by
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hf'c : ContinuousOn f' (Icc (0 : ℝ) 1) :=
    fun s hs => (hf' s hs).continuousAt.continuousWithinAt
  -- The first integration: `∫₀¹ q' = q(1) - q(0)`.
  have houter : (∫ s in (0 : ℝ)..1, f' s) = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hf s (huIcc ▸ hs)) (ContinuousOn.intervalIntegrable (huIcc ▸ hf'c))
  -- The second integration: `∫₀ˢ q'' = q'(s) - q'(0)`, hence `q'(s) - q'(0) ≥ 2Cs`.
  have hinner : ∀ s ∈ Icc (0 : ℝ) 1, 2 * C * s ≤ f' s - f' 0 := by
    intro s hs
    have hsub : uIcc (0 : ℝ) s ⊆ Icc 0 1 := by
      rw [uIcc_of_le hs.1]
      exact Icc_subset_Icc le_rfl hs.2
    have hftc : (∫ t in (0 : ℝ)..s, f'' t) = f' s - f' 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hf' t (hsub ht)) ((hf''c.mono hsub).intervalIntegrable)
    have hmono : (∫ _ in (0 : ℝ)..s, 2 * C) ≤ ∫ t in (0 : ℝ)..s, f'' t :=
      intervalIntegral.integral_mono_on hs.1 intervalIntegrable_const
        ((hf''c.mono hsub).intervalIntegrable)
        (fun t ht => hlower t ⟨ht.1, ht.2.trans hs.2⟩)
    rw [intervalIntegral.integral_const, hftc, smul_eq_mul, sub_zero] at hmono
    linarith
  have hlin : ContinuousOn (fun s : ℝ => 2 * C * s) (uIcc (0 : ℝ) 1) := by fun_prop
  have hdiff : ContinuousOn (fun s => f' s - f' 0) (uIcc (0 : ℝ) 1) :=
    huIcc ▸ (hf'c.sub continuousOn_const)
  have hint : (∫ s in (0 : ℝ)..1, 2 * C * s) ≤ ∫ s in (0 : ℝ)..1, (f' s - f' 0) :=
    intervalIntegral.integral_mono_on zero_le_one hlin.intervalIntegrable
      hdiff.intervalIntegrable (fun s hs => hinner s hs)
  have hleft : (∫ s in (0 : ℝ)..1, 2 * C * s) = C := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hright : (∫ s in (0 : ℝ)..1, (f' s - f' 0)) = f 1 - f 0 - f' 0 := by
    rw [intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (huIcc ▸ hf'c))
      intervalIntegrable_const, houter, intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

/-- The same conclusion by convexity: `f(s) - C s²` is convex on `[0,1]`, and its
supporting line at `0` lies below its value at `1`. Used only by
`scalar_estimate_convexity_variant`. -/
private lemma scalar_remainder_of_second_derivative_convex
    {f f' f'' : ℝ → ℝ} {C : ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' s) s)
    (hlower : ∀ s ∈ Icc (0 : ℝ) 1, 2 * C ≤ f'' s) :
    C ≤ f 1 - f 0 - f' 0 := by
  let F : ℝ → ℝ := fun s => f s - C * s ^ 2
  have hF : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt F (f' s - 2 * C * s) s := by
    intro s hs
    convert (hf s hs).sub (((hasDerivAt_id s).pow 2).const_mul C) using 1
    · rfl
    · dsimp
      ring
  have hF' : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => f' t - 2 * C * t) (f'' s - 2 * C) s := by
    intro s hs
    convert (hf' s hs).sub ((hasDerivAt_id s).const_mul (2 * C)) using 1
    · rfl
    · ring
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) F :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hF s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => (hF' s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => sub_nonneg.mpr (hlower s (interior_subset hs)))
  have hslope := hconv.le_slope_of_hasDerivAt
    (show (0 : ℝ) ∈ Icc 0 1 by simp)
    (show (1 : ℝ) ∈ Icc 0 1 by simp)
    (show (0 : ℝ) < 1 by norm_num)
    (hF 0 (by simp))
  simp only [F, slope_def_field, sub_zero, one_pow, mul_one, zero_pow (by decide : 2 ≠ 0),
    mul_zero, div_one] at hslope
  linarith

/-- The energy along the segment, `q(s) = a_s² b_s^(-r)` with `r = 2 - p`. -/
private noncomputable def scalarPath (r a h b η s : ℝ) : ℝ :=
  (a + s * h) ^ 2 * (b + s * η) ^ (-r)

/-- The first derivative `q'(s) = 2 a_s h b_s^(-r) - r a_s² η b_s^(-r-1)`. -/
private noncomputable def scalarPathDeriv (r a h b η s : ℝ) : ℝ :=
  2 * (a + s * h) * h * (b + s * η) ^ (-r) -
    r * (a + s * h) ^ 2 * η * (b + s * η) ^ (-r - 1)

/-- The second derivative
`q''(s) = 2 h² b_s^(-r) - 4 r a_s h η b_s^(-r-1) + r(r+1) a_s² η² b_s^(-r-2)`. -/
private noncomputable def scalarPathDeriv2 (r a h b η s : ℝ) : ℝ :=
  2 * h ^ 2 * (b + s * η) ^ (-r) -
    4 * r * (a + s * h) * h * η * (b + s * η) ^ (-r - 1) +
    r * (r + 1) * (a + s * h) ^ 2 * η ^ 2 * (b + s * η) ^ (-r - 2)

private lemma scalarPath_hasDerivAt (r a h b η s : ℝ) (hbs : 0 < b + s * η) :
    HasDerivAt (scalarPath r a h b η) (scalarPathDeriv r a h b η s) s := by
  have ha : HasDerivAt (fun t : ℝ => a + t * h) h s := by
    simpa using ((hasDerivAt_id s).mul_const h).const_add a
  have hb : HasDerivAt (fun t : ℝ => b + t * η) η s := by
    simpa using ((hasDerivAt_id s).mul_const η).const_add b
  have hp : HasDerivAt (fun t : ℝ => (b + t * η) ^ (-r))
      (η * (-r) * (b + s * η) ^ (-r - 1)) s :=
    hb.rpow_const (Or.inl (ne_of_gt hbs))
  convert (ha.pow 2).mul hp using 1
  · rfl
  · dsimp [scalarPathDeriv]
    ring

private lemma scalarPathDeriv_hasDerivAt (r a h b η s : ℝ)
    (hbs : 0 < b + s * η) :
    HasDerivAt (scalarPathDeriv r a h b η) (scalarPathDeriv2 r a h b η s) s := by
  have ha : HasDerivAt (fun t : ℝ => a + t * h) h s := by
    simpa using ((hasDerivAt_id s).mul_const h).const_add a
  have hb : HasDerivAt (fun t : ℝ => b + t * η) η s := by
    simpa using ((hasDerivAt_id s).mul_const η).const_add b
  have hp : HasDerivAt (fun t : ℝ => (b + t * η) ^ (-r))
      (η * (-r) * (b + s * η) ^ (-r - 1)) s :=
    hb.rpow_const (Or.inl (ne_of_gt hbs))
  have hp' : HasDerivAt (fun t : ℝ => (b + t * η) ^ (-r - 1))
      (η * (-r - 1) * (b + s * η) ^ (-r - 2)) s := by
    simpa only [show -r - 1 - 1 = -r - 2 by ring] using
      hb.rpow_const (p := -r - 1) (Or.inl (ne_of_gt hbs))
  have hfirst := ((ha.const_mul 2).mul_const h).mul hp
  have hsecond := (((ha.pow 2).const_mul r).mul_const η).mul hp'
  convert hfirst.sub hsecond using 1
  · rfl
  · dsimp [scalarPathDeriv2]
    ring

/-- The second derivative along the segment is continuous on `[0,1]`, where `b_s > 0`. -/
private lemma scalarPathDeriv2_continuousOn (r a h b η : ℝ) (hb : 0 < b) (hbη : 0 < b + η) :
    ContinuousOn (scalarPathDeriv2 r a h b η) (Icc (0 : ℝ) 1) := by
  intro s hs
  have hne : b + s * η ≠ 0 := ne_of_gt (scalar_segment_pos hb hbη hs)
  apply ContinuousAt.continuousWithinAt
  unfold scalarPathDeriv2
  fun_prop (disch := exact Or.inl hne)

/-- The completed square and the endpoint bound on the positive denominator:
`q'' = r(r+1) b_s^(-r-2) (a_s η - 2 b_s h/(r+1))² + 2(1-r)/(1+r) b_s^(-r) h²`,
and `b_s ≤ max{b, b+η}`. -/
private lemma scalar_second_derivative_bound
    (r x h y η B : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hy : 0 < y) (hyB : y ≤ B) :
    2 * ((1 - r) / (r + 1) * B ^ (-r) * h ^ 2) ≤
      2 * h ^ 2 * y ^ (-r) - 4 * r * x * h * η * y ^ (-r - 1) +
        r * (r + 1) * x ^ 2 * η ^ 2 * y ^ (-r - 2) := by
  have hrpos : 0 < r + 1 := by linarith
  have hy1 : y ^ (-r - 1) = y ^ (-r - 2) * y := by
    calc
      y ^ (-r - 1) = y ^ ((-r - 2) + 1) := by congr 1; ring
      _ = y ^ (-r - 2) * y := Real.rpow_add_one (ne_of_gt hy) _
  have hy0 : y ^ (-r) = y ^ (-r - 2) * y ^ 2 := by
    calc
      y ^ (-r) = y ^ ((-r - 1) + 1) := by congr 1; ring
      _ = y ^ (-r - 1) * y := Real.rpow_add_one (ne_of_gt hy) _
      _ = y ^ (-r - 2) * y ^ 2 := by rw [hy1]; ring
  have hcomplete :
      2 * h ^ 2 * y ^ (-r) - 4 * r * x * h * η * y ^ (-r - 1) +
          r * (r + 1) * x ^ 2 * η ^ 2 * y ^ (-r - 2) =
        r * (r + 1) * y ^ (-r - 2) * (x * η - 2 * y * h / (r + 1)) ^ 2 +
          2 * (1 - r) / (r + 1) * y ^ (-r) * h ^ 2 := by
    rw [hy0, hy1]
    field_simp [ne_of_gt hrpos]
    ring
  have hterm :
      0 ≤ r * (r + 1) * y ^ (-r - 2) * (x * η - 2 * y * h / (r + 1)) ^ 2 :=
    mul_nonneg
      (mul_nonneg (mul_nonneg hr0 hrpos.le) (Real.rpow_nonneg hy.le _))
      (sq_nonneg _)
  have hcoeff : 0 ≤ 2 * (1 - r) / (r + 1) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr1.le)) hrpos.le
  have hpow := Real.rpow_le_rpow_of_nonpos hy hyB (neg_nonpos.mpr hr0)
  calc
    2 * ((1 - r) / (r + 1) * B ^ (-r) * h ^ 2) =
        (2 * (1 - r) / (r + 1) * B ^ (-r)) * h ^ 2 := by ring
    _ ≤ (2 * (1 - r) / (r + 1) * y ^ (-r)) * h ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hcoeff) (sq_nonneg h)
    _ ≤ 2 * h ^ 2 * y ^ (-r) - 4 * r * x * h * η * y ^ (-r - 1) +
        r * (r + 1) * x ^ 2 * η ^ 2 * y ^ (-r - 2) := by
      rw [hcomplete]
      linarith

/-- Identification of `q(0)`, `q(1)`, `q'(0)` and the constant: from the remainder bound
`C ≤ q(1) - q(0) - q'(0)` for the segment, the scalar estimate follows. -/
private lemma scalar_estimate_of_remainder
    (p a h b η : ℝ) (hb : 0 < b) (hbη : 0 < b + η)
    (hrem : (1 - (2 - p)) / ((2 - p) + 1) * (max b (b + η)) ^ (-(2 - p)) * h ^ 2 ≤
      scalarPath (2 - p) a h b η 1 - scalarPath (2 - p) a h b η 0 -
        scalarPathDeriv (2 - p) a h b η 0) :
    (p - 1) / (3 - p) *
        (h ^ (2 : ℕ) / Real.rpow (max b (b + η)) (2 - p)) ≤
      scalarPsi p (a + h) (b + η) - scalarPsi p a b -
        2 * a * h / Real.rpow b (2 - p) +
        (2 - p) * a ^ (2 : ℕ) * η / Real.rpow b (3 - p) := by
  let r : ℝ := 2 - p
  let B : ℝ := max b (b + η)
  have hBpos : 0 < B := lt_of_lt_of_le hb (le_max_left _ _)
  have hq0 : scalarPath r a h b η 0 = scalarPsi p a b := by
    simp only [scalarPath, zero_mul, add_zero, scalarPsi, div_eq_mul_inv]
    rw [Real.rpow_neg hb.le]
    rfl
  have hq1 : scalarPath r a h b η 1 = scalarPsi p (a + h) (b + η) := by
    simp only [scalarPath, one_mul, scalarPsi, div_eq_mul_inv]
    rw [Real.rpow_neg hbη.le]
    rfl
  have hC : (1 - r) / (r + 1) * B ^ (-r) * h ^ 2 = (p - 1) / (3 - p) *
      (h ^ 2 / Real.rpow (max b (b + η)) (2 - p)) := by
    have hnum : 1 - r = p - 1 := by dsimp [r]; ring
    have hden : r + 1 = 3 - p := by dsimp [r]; ring
    rw [Real.rpow_neg hBpos.le, hnum, hden]
    dsimp [r, B]
    ring
  have hd0 : scalarPathDeriv r a h b η 0 =
      2 * a * h / Real.rpow b (2 - p) -
        (2 - p) * a ^ 2 * η / Real.rpow b (3 - p) := by
    simp only [scalarPathDeriv, zero_mul, add_zero]
    have hexp : -r - 1 = -(3 - p) := by dsimp [r]; ring
    rw [hexp, Real.rpow_neg hb.le r, Real.rpow_neg hb.le (3 - p)]
    dsimp [r]
    ring
  change (1 - r) / (r + 1) * B ^ (-r) * h ^ 2 ≤
    scalarPath r a h b η 1 - scalarPath r a h b η 0 - scalarPathDeriv r a h b η 0 at hrem
  rw [hC, hq1, hq0, hd0] at hrem
  linarith

/-- The quantitative remainder for signed increments and positive denominator endpoints, by two integrations. -/
theorem scalar_estimate
    (p a h b η : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hb : 0 < b) (hbη : 0 < b + η) :
    (p - 1) / (3 - p) *
        (h ^ (2 : ℕ) / Real.rpow (max b (b + η)) (2 - p)) ≤
      scalarPsi p (a + h) (b + η) - scalarPsi p a b -
        2 * a * h / Real.rpow b (2 - p) +
        (2 - p) * a ^ (2 : ℕ) * η / Real.rpow b (3 - p) := by
  have hr0 : 0 ≤ 2 - p := by linarith
  have hr1 : 2 - p < 1 := by linarith
  exact scalar_estimate_of_remainder p a h b η hb hbη
    (scalar_remainder_of_second_derivative
      (fun s hs => scalarPath_hasDerivAt _ a h b η s (scalar_segment_pos hb hbη hs))
      (fun s hs => scalarPathDeriv_hasDerivAt _ a h b η s (scalar_segment_pos hb hbη hs))
      (scalarPathDeriv2_continuousOn _ a h b η hb hbη)
      (fun s hs => scalar_second_derivative_bound _ (a + s * h) h (b + s * η) η _
        hr0 hr1 (scalar_segment_pos hb hbη hs) (scalar_segment_le_max hs)))

/-- The quantitative scalar remainder from convexity and the supporting line. -/
theorem scalar_estimate_convexity_variant
    (p a h b η : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hb : 0 < b) (hbη : 0 < b + η) :
    (p - 1) / (3 - p) *
        (h ^ (2 : ℕ) / Real.rpow (max b (b + η)) (2 - p)) ≤
      scalarPsi p (a + h) (b + η) - scalarPsi p a b -
        2 * a * h / Real.rpow b (2 - p) +
        (2 - p) * a ^ (2 : ℕ) * η / Real.rpow b (3 - p) := by
  have hr0 : 0 ≤ 2 - p := by linarith
  have hr1 : 2 - p < 1 := by linarith
  exact scalar_estimate_of_remainder p a h b η hb hbη
    (scalar_remainder_of_second_derivative_convex
      (fun s hs => scalarPath_hasDerivAt _ a h b η s (scalar_segment_pos hb hbη hs))
      (fun s hs => scalarPathDeriv_hasDerivAt _ a h b η s (scalar_segment_pos hb hbη hs))
      (fun s hs => scalar_second_derivative_bound _ (a + s * h) h (b + s * η) η _
        hr0 hr1 (scalar_segment_pos hb hbη hs) (scalar_segment_le_max hs)))

end Zygmund.Dyadic
