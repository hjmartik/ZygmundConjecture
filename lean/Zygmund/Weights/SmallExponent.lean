module

public import Zygmund.Weights.SetDensity
public import Zygmund.Weights.HolderFactorization

/-!
# Change of measure for small exponents

Let `1 < q < r ≤ 2`. Suppose the Lebesgue maximal function `M_G`
satisfies `‖M_G f‖_{p₀} ≤ C₀ (p₀')^k ‖f‖_{p₀}` for `1 < p₀ ≤ 2`
and has bound `B` on `L^q(w^{1-r})`. For `1 < p ≤ q` the bound on
`L^p(w^{1-p})` is `K(p')^k`, where
`K = max(C₀,0)((r-1)/(r-q))^k + max(B,0)`.

Choose `p₀ = 1 + (r-q)(p-1)/(r-p)` and
`θ = q(p-1)/((r-1)p)`. Then `1/p = (1-θ)/p₀ + θ/q` and
`(w^{1-r})^{θp/q} = w^{1-p}`. With
`g₀ = (|g|^p w^{1-p})^{1/p₀}` and `g₁ = (|g|^p w^{r-p})^{1/q}`,
one has `|g| = g₀^{1-θ} g₁^θ`. Hölder on each rectangle gives
`M_G g ≤ (M_G g₀)^{1-θ}(M_G g₁)^θ`. Apply Hölder to the norm and
use `p₀' ≤ ((r-1)/(r-q))p'` to conclude.

The norm for `L^p(v)` uses the measure `weightedMeasure v`, or `v dx`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

variable {m : ℕ} {d : Fin m → ℕ}

noncomputable section

/-! ## `L^p` norms as integrals -/

/-- For `0 < p < ∞`, `‖f‖_{L^p(ν)} = (∫ |f|^p dν)^{1/p}`. -/
theorem eLpNorm_ofReal_eq_lintegral_rpow_eNorm {X ε : Type*} [MeasurableSpace X] [ENorm ε]
    [TopologicalSpace ε] {ν : Measure X} {f : X → ε} (hf : AEStronglyMeasurable f ν) {p : ℝ}
    (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) ν = (∫⁻ x, ‖f x‖ₑ ^ p ∂ν) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]

/-- `v dx` is absolutely continuous with respect to Lebesgue measure. -/
theorem weightedMeasure_absolutelyContinuous (v : Point d → ℝ) : weightedMeasure v ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- Integrals against `v dx`: `∫ F d(v dx) = ∫ F v dx`. -/
theorem lintegral_weightedMeasure {v : Point d → ℝ} (hv : AEMeasurable v volume)
    (F : Point d → ℝ≥0∞) :
    ∫⁻ x, F x ∂(weightedMeasure v) = ∫⁻ x, F x * ENNReal.ofReal (v x) := by
  rw [weightedMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    hv.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, mul_comm]

/-- `‖F‖_{L^p(v)} = (∫ F^p v dx)^{1/p}` for `F ≥ 0`. -/
theorem eLpNorm_weightedMeasure_ennreal {v : Point d → ℝ} (hv : AEMeasurable v volume)
    {F : Point d → ℝ≥0∞} (hF : AEMeasurable F volume) {p : ℝ} (hp : 0 < p) :
    eLpNorm F (ENNReal.ofReal p) (weightedMeasure v) =
      (∫⁻ x, F x ^ p * ENNReal.ofReal (v x)) ^ (1 / p) := by
  rw [eLpNorm_ofReal_eq_lintegral_rpow_eNorm
    (hF.mono_ac (weightedMeasure_absolutelyContinuous v)).aestronglyMeasurable hp,
    lintegral_weightedMeasure hv]
  simp only [eNorm_eq_self]

/-- `‖g‖_{L^p(v)} = (∫ |g|^p v dx)^{1/p}` for real `g`. -/
theorem eLpNorm_weightedMeasure_real {v : Point d → ℝ} (hv : AEMeasurable v volume)
    {g : Point d → ℝ} (hg : AEMeasurable g volume) {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) (weightedMeasure v) =
      (∫⁻ x, ENNReal.ofReal |g x| ^ p * ENNReal.ofReal (v x)) ^ (1 / p) := by
  rw [eLpNorm_ofReal_eq_lintegral_rpow_eNorm
    (hg.mono_ac (weightedMeasure_absolutelyContinuous v)).aestronglyMeasurable hp,
    lintegral_weightedMeasure hv]
  simp only [Real.eNorm_eq_ofReal_abs]

/-! ## The parameters `p₀` and `θ` -/

/-- The unweighted exponent `p₀ = 1 + (r-q)(p-1)/(r-p)` of the interpolation exponents for the change of measure. -/
def unweightedExponent (r q p : ℝ) : ℝ := 1 + (r - q) * (p - 1) / (r - p)

/-- The interpolation parameter `θ = q(p-1)/((r-1)p)` of the interpolation exponents for the change of measure. -/
def interpolationParameter (r q p : ℝ) : ℝ := q * (p - 1) / ((r - 1) * p)

section Parameters

variable {r q p : ℝ} (hq : 1 < q) (hqr : q < r) (hp : 1 < p) (hpq : p ≤ q)
include hq hqr hp hpq

omit hq in
theorem one_lt_unweightedExponent : 1 < unweightedExponent r q p := by
  unfold unweightedExponent
  have h : 0 < (r - q) * (p - 1) / (r - p) :=
    div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  linarith

omit hq in
theorem unweightedExponent_le : unweightedExponent r q p ≤ p := by
  unfold unweightedExponent
  have h : (r - q) * (p - 1) / (r - p) ≤ p - 1 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

omit hpq in
theorem interpolationParameter_pos : 0 < interpolationParameter r q p :=
  div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

theorem interpolationParameter_lt_one : interpolationParameter r q p < 1 := by
  unfold interpolationParameter
  rw [div_lt_one (mul_pos (by linarith) (by linarith))]
  nlinarith

omit hq hp in
/-- `p₀ (r - p) = (r - p) + (r - q)(p - 1)`. -/
theorem unweightedExponent_mul :
    unweightedExponent r q p * (r - p) = (r - p) + (r - q) * (p - 1) := by
  unfold unweightedExponent
  have hrp : r - p ≠ 0 := by linarith
  rw [add_mul, one_mul, div_mul_cancel₀ _ hrp]

omit hpq in
/-- `θ (r - 1) p = q (p - 1)`. -/
theorem interpolationParameter_mul :
    interpolationParameter r q p * ((r - 1) * p) = q * (p - 1) := by
  unfold interpolationParameter
  exact div_mul_cancel₀ _ (mul_pos (by linarith) (by linarith)).ne'

/-- The conjugate exponents: `p₀' ≤ (r-1)/(r-q) · p'`. -/
theorem unweightedExponent_conj_le :
    unweightedExponent r q p / (unweightedExponent r q p - 1) ≤
      (r - 1) / (r - q) * (p / (p - 1)) := by
  have hP := unweightedExponent_mul hqr hpq
  have hP1 := one_lt_unweightedExponent hqr hp hpq
  set P := unweightedExponent r q p
  have hrq : 0 < r - q := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hrp : 0 < r - p := by linarith
  rw [div_le_iff₀ (by linarith), div_mul_div_comm, div_mul_eq_mul_div, le_div_iff₀
    (mul_pos hrq hp1)]
  -- `(r-1) p (P-1) - P (r-q)(p-1) = (P-1) q (p-1)`, by `P (r-p) = (r-p) + (r-q)(p-1)`.
  have h : (r - 1) * p * (P - 1) - P * ((r - q) * (p - 1)) = (P - 1) * q * (p - 1) := by
    linear_combination hP
  have hpos : 0 < (P - 1) * q * (p - 1) :=
    mul_pos (mul_pos (by linarith) (by linarith)) hp1
  nlinarith [h, hpos, hrp]

/-- The norm exponents match: `1/p = (1-θ)/p₀ + θ/q` (the interpolation exponents for the change of measure). -/
theorem one_div_eq_interpolation :
    1 / p = (1 - interpolationParameter r q p) / unweightedExponent r q p +
      interpolationParameter r q p / q := by
  have hP := unweightedExponent_mul hqr hpq
  have hθ := interpolationParameter_mul hq hqr hp
  have hP0 : unweightedExponent r q p ≠ 0 := by
    linarith [one_lt_unweightedExponent hqr hp hpq]
  set P := unweightedExponent r q p
  set θ := interpolationParameter r q p
  have hp0 : p ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hr0 : r - 1 ≠ 0 := by linarith
  rw [div_add_div _ _ hP0 hq0, div_eq_div_iff hp0 (mul_ne_zero hP0 hq0)]
  -- After multiplication by `r - 1`, this is a combination of the two defining relations.
  have key : (1 * (P * q) - ((1 - θ) * q + P * θ) * p) * (r - 1) = 0 := by
    linear_combination q * hP + (q - P) * hθ
  have := (mul_eq_zero.1 key).resolve_right hr0
  linarith

omit hpq in
/-- The weights match: `(w^{1-r})^{θp/q} = w^{1-p}` (the interpolation exponents for the change of measure). -/
theorem weight_exponent_eq :
    (1 - r) * (interpolationParameter r q p * p / q) = 1 - p := by
  unfold interpolationParameter
  have hp0 : p ≠ 0 := by linarith
  have hq0 : q ≠ 0 := by linarith
  have hr0 : r - 1 ≠ 0 := by linarith
  first
    | (field_simp; done)
    | (field_simp; ring)

end Parameters

/-! ## The factorization `|g| = g₀^{1-θ} g₁^θ` -/

/-- The exponent identities behind the factorization: if `1/p = (1-θ)/p₀ + θ/q` and
`(1-r) θp/q = 1-p`, then for `a ≥ 0` and `c > 0`,
`((a^p c^{1-p})^{1/p₀})^{1-θ} ((a^p c^{r-p})^{1/q})^θ = a`. -/
theorem rpow_factor_mul_rpow_factor {a c p p₀ q r θ : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < p)
    (hexp : 1 / p = (1 - θ) / p₀ + θ / q) (hwt : (1 - r) * (θ * p / q) = 1 - p) :
    ((a ^ p * c ^ (1 - p)) ^ (1 / p₀)) ^ (1 - θ) * ((a ^ p * c ^ (r - p)) ^ (1 / q)) ^ θ = a := by
  have hp0 : p ≠ 0 := hp.ne'
  -- The total exponent of `a` is `p (1/p) = 1`.
  have ea : p * (1 / p₀) * (1 - θ) + p * (1 / q) * θ = 1 := by
    have h : p * (1 / p₀) * (1 - θ) + p * (1 / q) * θ = p * ((1 - θ) / p₀ + θ / q) := by ring
    rw [h, ← hexp, mul_one_div_cancel hp0]
  -- The total exponent of `c` is `(1-p)/p + (r-1)θ/q = (1-p)/p + (p-1)/p = 0`.
  have ec : (1 - p) * (1 / p₀) * (1 - θ) + (r - p) * (1 / q) * θ = 0 := by
    have h1 : (1 - p) * (1 / p₀) * (1 - θ) + (r - p) * (1 / q) * θ =
        (1 - p) * ((1 - θ) / p₀ + θ / q) + (r - 1) * (θ / q) := by ring
    have h2 : (r - 1) * (θ / q) = (p - 1) / p := by
      rw [eq_div_iff hp0]
      linear_combination -hwt
    rw [h1, ← hexp, h2]
    ring
  have hap := Real.rpow_nonneg ha p
  rw [Real.mul_rpow hap (Real.rpow_nonneg hc.le _), Real.mul_rpow hap (Real.rpow_nonneg hc.le _),
    ← Real.rpow_mul ha, ← Real.rpow_mul hc.le, ← Real.rpow_mul ha, ← Real.rpow_mul hc.le,
    Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hc.le _),
    Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hc.le _),
    ← Real.rpow_mul ha, ← Real.rpow_mul hc.le, ← Real.rpow_mul ha, ← Real.rpow_mul hc.le]
  calc a ^ (p * (1 / p₀) * (1 - θ)) * c ^ ((1 - p) * (1 / p₀) * (1 - θ)) *
        (a ^ (p * (1 / q) * θ) * c ^ ((r - p) * (1 / q) * θ))
      = a ^ (p * (1 / p₀) * (1 - θ) + p * (1 / q) * θ) *
          c ^ ((1 - p) * (1 / p₀) * (1 - θ) + (r - p) * (1 / q) * θ) := by
        rw [Real.rpow_add' ha (by rw [ea]; norm_num), Real.rpow_add hc]
        ring
    _ = a := by rw [ea, ec, Real.rpow_one, Real.rpow_zero, mul_one]

/-- The factorization `|g| = g₀^{1-θ} g₁^θ` at one point, in `[0, ∞]`, with
`g₀ = (|g|^p w^{1-p})^{1/p₀}` and `g₁ = (|g|^p w^{r-p})^{1/q}`. -/
theorem ofReal_abs_eq_factor {a c p p₀ q r θ : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hexp : 1 / p = (1 - θ) / p₀ + θ / q) (hwt : (1 - r) * (θ * p / q) = 1 - p)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ENNReal.ofReal |a| =
      ENNReal.ofReal |(|a| ^ p * c ^ (1 - p)) ^ (1 / p₀)| ^ (1 - θ) *
        ENNReal.ofReal |(|a| ^ p * c ^ (r - p)) ^ (1 / q)| ^ θ := by
  have hx : 0 ≤ (|a| ^ p * c ^ (1 - p)) ^ (1 / p₀) :=
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg a) _)
      (Real.rpow_nonneg hc.le _)) _
  have hy : 0 ≤ (|a| ^ p * c ^ (r - p)) ^ (1 / q) :=
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg a) _)
      (Real.rpow_nonneg hc.le _)) _
  rw [abs_of_nonneg hx, abs_of_nonneg hy, ENNReal.ofReal_rpow_of_nonneg hx (by linarith),
    ENNReal.ofReal_rpow_of_nonneg hy hθ0, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx _),
    rpow_factor_mul_rpow_factor (abs_nonneg a) hc hp hexp hwt]

/-! ## Hölder's inequality on each rectangle -/

theorem aemeasurable_ofReal_abs {X : Type*} [MeasurableSpace X] {ν : Measure X} {g : X → ℝ}
    (hg : AEMeasurable g ν) : AEMeasurable (fun x => ENNReal.ofReal |g x|) ν :=
  (continuous_abs.measurable.comp_aemeasurable hg).ennreal_ofReal

/-- **Hölder's inequality for the maximal function.** If `|g| = g₀^{1-θ} g₁^θ` with
`0 ≤ θ ≤ 1`, then `M_G g ≤ (M_G g₀)^{1-θ} (M_G g₁)^θ`: on each rectangle,
`⟨|g|⟩_R ≤ ⟨|g₀|⟩_R^{1-θ} ⟨|g₁|⟩_R^θ`. -/
theorem maximal_le_rpow_mul_rpow (G : Set (Rectangle d)) {g g₀ g₁ : Point d → ℝ}
    (h₀ : AEMeasurable g₀ volume) (h₁ : AEMeasurable g₁ volume) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1)
    (hg : ∀ x, ENNReal.ofReal |g x| =
      ENNReal.ofReal |g₀ x| ^ (1 - θ) * ENNReal.ofReal |g₁ x| ^ θ) (x : Point d) :
    maximal G g x ≤ maximal G g₀ x ^ (1 - θ) * maximal G g₁ x ^ θ := by
  refine iSup₂_le fun R hR => iSup_le fun hx => ?_
  calc (∫⁻ y in rectangle R, ENNReal.ofReal |g y|) / volume (rectangle R)
      = (∫⁻ y in rectangle R, ENNReal.ofReal |g₀ y| ^ (1 - θ) * ENNReal.ofReal |g₁ y| ^ θ) /
          volume (rectangle R) := by simp only [hg]
    _ ≤ ((∫⁻ y in rectangle R, ENNReal.ofReal |g₀ y|) / volume (rectangle R)) ^ (1 - θ) *
          ((∫⁻ y in rectangle R, ENNReal.ofReal |g₁ y|) / volume (rectangle R)) ^ θ :=
        setAverage_rpow_mul_rpow_le (aemeasurable_ofReal_abs h₀) (aemeasurable_ofReal_abs h₁)
          hθ0 hθ1
    _ ≤ maximal G g₀ x ^ (1 - θ) * maximal G g₁ x ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow (average_le_maximal hR hx g₀) (by linarith))
          (ENNReal.rpow_le_rpow (average_le_maximal hR hx g₁) hθ0)

/-- A weighted geometric mean is at most the sum: `a^{1-θ} b^θ ≤ a + b` for `0 ≤ θ ≤ 1`. -/
theorem rpow_mul_rpow_le_add (a b : ℝ≥0∞) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    a ^ (1 - θ) * b ^ θ ≤ a + b :=
  calc a ^ (1 - θ) * b ^ θ ≤ (a + b) ^ (1 - θ) * (a + b) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow le_self_add (by linarith))
          (ENNReal.rpow_le_rpow le_add_self hθ0)
    _ = a + b := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hθ0, sub_add_cancel, ENNReal.rpow_one]

/-! ## The interpolated estimate -/

/-- **The interpolated estimate** (the estimate after interpolation). Let `1 < q < r ≤ 2` and let
`w` be a weight. Suppose that `M_G` satisfies the unweighted bounds
`‖M_G f‖_{p₀} ≤ C₀ (p₀')^k ‖f‖_{p₀}` for `1 < p₀ ≤ 2` and the fixed weighted bound
`‖M_G g‖_{L^q(w^{1-r})} ≤ B ‖g‖_{L^q(w^{1-r})}` (the fixed-family weighted estimate). Then for
`1 < p ≤ q`,
`‖M_G g‖_{L^p(w^{1-p})} ≤ (max(C₀,0) ((r-1)/(r-q))^k + max(B,0)) (p')^k ‖g‖_{L^p(w^{1-p})}`. -/
theorem eLpNorm_maximal_le_interpolation {w : Point d → ℝ} (hw : IsWeight w)
    {G : Set (Rectangle d)} (hG : G.Countable) {r q : ℝ} (hq : 1 < q) (hqr : q < r)
    (hr : r ≤ 2) {C₀ k B : ℝ} (hk : 0 ≤ k)
    (hM : ∀ p₀ : ℝ, 1 < p₀ → p₀ ≤ 2 → MaximalBound volume G p₀ (C₀ * (p₀ / (p₀ - 1)) ^ k))
    (hfix : ∀ g : Point d → ℝ, AEMeasurable g volume →
      eLpNorm (maximal G g) (ENNReal.ofReal q) (weightedMeasure fun x => w x ^ (1 - r)) ≤
        ENNReal.ofReal B * eLpNorm g (ENNReal.ofReal q) (weightedMeasure fun x => w x ^ (1 - r)))
    {p : ℝ} (hp : 1 < p) (hpq : p ≤ q) {g : Point d → ℝ} (hg : AEMeasurable g volume) :
    eLpNorm (maximal G g) (ENNReal.ofReal p) (weightedMeasure fun x => w x ^ (1 - p)) ≤
      ENNReal.ofReal ((max C₀ 0 * ((r - 1) / (r - q)) ^ k + max B 0) * (p / (p - 1)) ^ k) *
        eLpNorm g (ENNReal.ofReal p) (weightedMeasure fun x => w x ^ (1 - p)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  -- The parameters `p₀, θ` of the interpolation exponents for the change of measure.
  have hP1 := one_lt_unweightedExponent hqr hp hpq
  have hPp := unweightedExponent_le hqr hp hpq
  have hθ0 := interpolationParameter_pos hq hqr hp
  have hθ1 := interpolationParameter_lt_one hq hqr hp hpq
  have hconj := unweightedExponent_conj_le hq hqr hp hpq
  have hexp := one_div_eq_interpolation hq hqr hp hpq
  have hwt := weight_exponent_eq hq hqr hp
  set p₀ := unweightedExponent r q p with hp₀def
  set θ := interpolationParameter r q p with hθdef
  have hp₀0 : 0 < p₀ := by linarith
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hwm : AEMeasurable w volume := hw.2.aestronglyMeasurable.aemeasurable
  -- The factors `g₀ = (|g|^p w^{1-p})^{1/p₀}` and `g₁ = (|g|^p w^{r-p})^{1/q}`.
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : Point d → ℝ, ∀ x, g₀ x = (|g x| ^ p * w x ^ (1 - p)) ^ (1 / p₀) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : Point d → ℝ, ∀ x, g₁ x = (|g x| ^ p * w x ^ (r - p)) ^ (1 / q) :=
    ⟨_, fun _ => rfl⟩
  have hgm : AEMeasurable (fun x => |g x|) volume :=
    continuous_abs.measurable.comp_aemeasurable hg
  have hg₀m : AEMeasurable g₀ volume := by
    rw [show g₀ = _ from funext hg₀]
    exact ((hgm.pow_const p).mul (hwm.pow_const _)).pow_const _
  have hg₁m : AEMeasurable g₁ volume := by
    rw [show g₁ = _ from funext hg₁]
    exact ((hgm.pow_const p).mul (hwm.pow_const _)).pow_const _
  have hfac : ∀ x, ENNReal.ofReal |g x| =
      ENNReal.ofReal |g₀ x| ^ (1 - θ) * ENNReal.ofReal |g₁ x| ^ θ := fun x => by
    rw [hg₀, hg₁]
    exact ofReal_abs_eq_factor (hw.1 x) hp0 hexp hwt hθ0.le hθ1.le
  -- `‖g₀‖_{p₀}^{p₀} = ‖g₁‖_{L^q(w^{1-r})}^q = ‖g‖_{L^p(w^{1-p})}^p` (pointwise integrands).
  have hI₀ : ∀ x, ENNReal.ofReal |g₀ x| ^ p₀ =
      ENNReal.ofReal |g x| ^ p * ENNReal.ofReal (w x ^ (1 - p)) := fun x => by
    have hnn : 0 ≤ |g x| ^ p * w x ^ (1 - p) :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hw.1 x).le _)
    rw [hg₀, abs_of_nonneg (Real.rpow_nonneg hnn _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn _) hp₀0.le, ← Real.rpow_mul hnn,
      one_div_mul_cancel hp₀0.ne', Real.rpow_one,
      ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hI₁ : ∀ x, ENNReal.ofReal |g₁ x| ^ q * ENNReal.ofReal (w x ^ (1 - r)) =
      ENNReal.ofReal |g x| ^ p * ENNReal.ofReal (w x ^ (1 - p)) := fun x => by
    have hnn : 0 ≤ |g x| ^ p * w x ^ (r - p) :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hw.1 x).le _)
    rw [hg₁, abs_of_nonneg (Real.rpow_nonneg hnn _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn _) hq0.le, ← Real.rpow_mul hnn,
      one_div_mul_cancel hq0.ne', Real.rpow_one,
      ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (hw.1 x).le _), ← Real.rpow_add (hw.1 x),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, show r - p + (1 - r) = 1 - p by ring]
  set I := ∫⁻ x, ENNReal.ofReal |g x| ^ p * ENNReal.ofReal (w x ^ (1 - p)) with hI
  -- The assumed unweighted bound at `p₀ ∈ (1, 2]`, applied to `g₀`.
  have hbound₀ : (∫⁻ x, maximal G g₀ x ^ p₀) ^ (1 / p₀) ≤
      ENNReal.ofReal (C₀ * (p₀ / (p₀ - 1)) ^ k) * I ^ (1 / p₀) := by
    have h := hM p₀ hP1 (by linarith) g₀ hg₀m
    rw [measureMaximal_volume,
      eLpNorm_ofReal_eq_lintegral_rpow_eNorm (measurable_maximal hG g₀).aestronglyMeasurable hp₀0,
      eLpNorm_ofReal_eq_lintegral_rpow_eNorm hg₀m.aestronglyMeasurable hp₀0] at h
    simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs, hI₀] at h
    exact h
  -- The weighted estimate for the fixed family, applied to `g₁`; the factor
  -- `(w^{1-r})^{1/q}` moves the weight into the integrand.
  have hbound₁ : (∫⁻ x, (maximal G g₁ x * ENNReal.ofReal (w x ^ (1 - r)) ^ (1 / q)) ^ q) ^
      (1 / q) ≤ ENNReal.ofReal B * I ^ (1 / q) := by
    have h := hfix g₁ hg₁m
    rw [eLpNorm_weightedMeasure_ennreal (hwm.pow_const _) (measurable_maximal hG g₁).aemeasurable
      hq0, eLpNorm_weightedMeasure_real (hwm.pow_const _) hg₁m hq0] at h
    simp only [hI₁] at h
    have hVT : ∀ x, (maximal G g₁ x * ENNReal.ofReal (w x ^ (1 - r)) ^ (1 / q)) ^ q =
        maximal G g₁ x ^ q * ENNReal.ofReal (w x ^ (1 - r)) := fun x => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
        ENNReal.rpow_one]
    simp only [hVT]
    exact h
  -- Pointwise: `(M_G g)^p w^{1-p} ≤ ((M_G g₀)^{1-θ} (M_G g₁ (w^{1-r})^{1/q})^θ)^p`, using
  -- Hölder on each rectangle and `(w^{1-r})^{θp/q} = w^{1-p}`.
  have hpt : ∀ x, maximal G g x ^ p * ENNReal.ofReal (w x ^ (1 - p)) ≤
      (maximal G g₀ x ^ (1 - θ) *
        (maximal G g₁ x * ENNReal.ofReal (w x ^ (1 - r)) ^ (1 / q)) ^ θ) ^ p := fun x => by
    have hT : ((ENNReal.ofReal (w x ^ (1 - r)) ^ (1 / q)) ^ θ) ^ p =
        ENNReal.ofReal (w x ^ (1 - p)) := by
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (hw.1 x) _), ← Real.rpow_mul (hw.1 x).le]
      congr 2
      linear_combination hwt
    calc maximal G g x ^ p * ENNReal.ofReal (w x ^ (1 - p))
        ≤ (maximal G g₀ x ^ (1 - θ) * maximal G g₁ x ^ θ) ^ p *
            ((ENNReal.ofReal (w x ^ (1 - r)) ^ (1 / q)) ^ θ) ^ p := by
          rw [hT]
          exact mul_le_mul'
            (ENNReal.rpow_le_rpow (maximal_le_rpow_mul_rpow G hg₀m hg₁m hθ0.le hθ1.le hfac x)
              hp0.le) le_rfl
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
            mul_assoc]
  -- `I^{1/p} = (I^{1/p₀})^{1-θ} (I^{1/q})^θ`, since `1/p = (1-θ)/p₀ + θ/q`.
  have hIsplit : I ^ (1 / p) = (I ^ (1 / p₀)) ^ (1 - θ) * (I ^ (1 / q)) ^ θ := by
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg (by positivity) h1θ)
        (mul_nonneg (by positivity) hθ0.le), hexp]
    congr 1
    ring
  -- The constant: `(C₀ (p₀')^k)^{1-θ} B^θ ≤ C₀ (p₀')^k + B ≤ K (p')^k`.
  have hconst : ENNReal.ofReal (C₀ * (p₀ / (p₀ - 1)) ^ k) ^ (1 - θ) * ENNReal.ofReal B ^ θ ≤
      ENNReal.ofReal ((max C₀ 0 * ((r - 1) / (r - q)) ^ k + max B 0) * (p / (p - 1)) ^ k) := by
    have hL : 0 ≤ (r - 1) / (r - q) := div_nonneg (by linarith) (by linarith)
    have hp' : 1 ≤ p / (p - 1) := (one_le_div (by linarith)).2 (by linarith)
    have hp₀' : 0 ≤ p₀ / (p₀ - 1) := div_nonneg (by linarith) (by linarith)
    have hpk : 1 ≤ (p / (p - 1)) ^ k := Real.one_le_rpow hp' hk
    have hmono : (p₀ / (p₀ - 1)) ^ k ≤ ((r - 1) / (r - q)) ^ k * (p / (p - 1)) ^ k := by
      rw [← Real.mul_rpow hL (by linarith)]
      exact Real.rpow_le_rpow hp₀' hconj hk
    have h1 : C₀ * (p₀ / (p₀ - 1)) ^ k ≤ max C₀ 0 * ((r - 1) / (r - q)) ^ k * (p / (p - 1)) ^ k :=
      calc C₀ * (p₀ / (p₀ - 1)) ^ k ≤ max C₀ 0 * (p₀ / (p₀ - 1)) ^ k :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hp₀' _)
        _ ≤ max C₀ 0 * (((r - 1) / (r - q)) ^ k * (p / (p - 1)) ^ k) :=
            mul_le_mul_of_nonneg_left hmono (le_max_right _ _)
        _ = _ := by ring
    have h2 : B ≤ max B 0 * (p / (p - 1)) ^ k :=
      (le_max_left B 0).trans (le_mul_of_one_le_right (le_max_right _ _) hpk)
    have hn1 : 0 ≤ max C₀ 0 * ((r - 1) / (r - q)) ^ k * (p / (p - 1)) ^ k :=
      mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hL _)) (by linarith)
    have hn2 : 0 ≤ max B 0 * (p / (p - 1)) ^ k := mul_nonneg (le_max_right _ _) (by linarith)
    calc ENNReal.ofReal (C₀ * (p₀ / (p₀ - 1)) ^ k) ^ (1 - θ) * ENNReal.ofReal B ^ θ
        ≤ ENNReal.ofReal (C₀ * (p₀ / (p₀ - 1)) ^ k) + ENNReal.ofReal B :=
          rpow_mul_rpow_le_add _ _ hθ0.le hθ1.le
      _ ≤ ENNReal.ofReal (max C₀ 0 * ((r - 1) / (r - q)) ^ k * (p / (p - 1)) ^ k) +
            ENNReal.ofReal (max B 0 * (p / (p - 1)) ^ k) :=
          add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
      _ = _ := by
          rw [← ENNReal.ofReal_add hn1 hn2]
          congr 1
          ring
  -- Hölder once more, with the unweighted bound at `p₀` and the fixed bound.
  rw [eLpNorm_weightedMeasure_ennreal (hwm.pow_const _) (measurable_maximal hG g).aemeasurable hp0,
    eLpNorm_weightedMeasure_real (hwm.pow_const _) hg hp0]
  calc (∫⁻ x, maximal G g x ^ p * ENNReal.ofReal (w x ^ (1 - p))) ^ (1 / p)
      ≤ (∫⁻ x, (maximal G g₀ x ^ (1 - θ) *
          (maximal G g₁ x * ENNReal.ofReal (w x ^ (1 - r)) ^ (1 / q)) ^ θ) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (one_div_pos.2 hp0).le
    _ ≤ (∫⁻ x, maximal G g₀ x ^ p₀) ^ ((1 - θ) / p₀) *
          (∫⁻ x, (maximal G g₁ x * ENNReal.ofReal (w x ^ (1 - r)) ^ (1 / q)) ^ q) ^ (θ / q) :=
        lintegral_rpow_mul_rpow_le (u := maximal G g₀)
          (v := fun x => maximal G g₁ x * ENNReal.ofReal (w x ^ (1 - r)) ^ (1 / q))
          (measurable_maximal hG g₀).aemeasurable
          ((measurable_maximal hG g₁).aemeasurable.mul
            ((hwm.pow_const _).ennreal_ofReal.pow_const _))
          hθ0 hθ1 hp₀0 hq0 hexp
    _ = ((∫⁻ x, maximal G g₀ x ^ p₀) ^ (1 / p₀)) ^ (1 - θ) *
          ((∫⁻ x, (maximal G g₁ x * ENNReal.ofReal (w x ^ (1 - r)) ^ (1 / q)) ^ q) ^
            (1 / q)) ^ θ := by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_eq_div, one_div_mul_eq_div]
    _ ≤ (ENNReal.ofReal (C₀ * (p₀ / (p₀ - 1)) ^ k) * I ^ (1 / p₀)) ^ (1 - θ) *
          (ENNReal.ofReal B * I ^ (1 / q)) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow hbound₀ h1θ) (ENNReal.rpow_le_rpow hbound₁ hθ0.le)
    _ = (ENNReal.ofReal (C₀ * (p₀ / (p₀ - 1)) ^ k) ^ (1 - θ) * ENNReal.ofReal B ^ θ) *
          I ^ (1 / p) := by
        rw [hIsplit, ENNReal.mul_rpow_of_nonneg _ _ h1θ, ENNReal.mul_rpow_of_nonneg _ _ hθ0.le]
        ring
    _ ≤ _ := mul_le_mul' hconst le_rfl

end

end Zygmund.Weighted
