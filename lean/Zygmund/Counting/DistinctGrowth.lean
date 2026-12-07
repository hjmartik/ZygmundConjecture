module

public import Zygmund.Counting.DistinctBounds
public import Zygmund.Weights.ExponentialIntegral
import Zygmund.Counting.LogarithmicConsequences
import Zygmund.FixedFamily.Exhaustion.Measurability
import Zygmund.FixedFamily.Exhaustion.StrongRange
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

open MeasureTheory Set
open scoped Classical ENNReal

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Measurability (measurable_setOverlap_of_countable)
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange (strongBound_const_mono)

variable {m : ℕ} {d : Fin (m + 1) → ℕ}

private theorem distinctGrowth_at_ge_one {𝓔 : Set (Rectangle d)} {B β θ q : ℝ}
    (hB : 0 < B) (hβ : 0 ≤ β) (hq : 1 ≤ q)
    (hN : ∀ T : ℝ, 0 ≤ T →
      (pairwiseDistinctCount 𝓔 ⌊T⌋₊ : ℝ) ≤ B * (1 + T) ^ β * Real.log (Real.exp 1 + T) ^ θ) :
    (pairwiseDistinctCount 𝓔 ⌊q⌋₊ : ℝ) ≤
      (2 : ℝ) ^ β * B * q ^ β * Real.log (Real.exp 1 + q) ^ θ := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hlog : 0 ≤ Real.log (Real.exp 1 + q) :=
    Real.log_nonneg ((Real.one_le_exp zero_le_one).trans (le_add_of_nonneg_right hq0))
  calc
    _ ≤ B * (1 + q) ^ β * Real.log (Real.exp 1 + q) ^ θ := hN q hq0
    _ ≤ B * (2 * q) ^ β * Real.log (Real.exp 1 + q) ^ θ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hβ) hB.le)
        (Real.rpow_nonneg hlog _)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq0]; ring

/-- The strong bound from the distinct-label count at the conjugate exponent,
with the logarithmic factor explicit. -/
public theorem labelCountLogarithmicStrong (d : Fin (m + 1) → ℕ) (hm : 2 ≤ m + 1)
    (hd : ∀ i, 0 < d i) {s A β : ℝ} (hs : 1 < s) (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ B θ : ℝ, 0 < B → 0 ≤ θ →
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)), 𝓔 ⊆ halfOpenGridRectangles D →
      (∀ T : ℝ, 0 ≤ T →
        (pairwiseDistinctCount 𝓔 ⌊T⌋₊ : ℝ) ≤ B * (1 + T) ^ β * Real.log (Real.exp 1 + T) ^ θ) →
      ∀ p : ℝ, 1 < p →
        let q := p / (p - 1)
        StrongBound (weightedMeasure w) rectangleIco 𝓔 p
          (C * B * q ^ β * Real.log (Real.exp 1 + q) ^ θ) := by
  obtain ⟨C, hC, hstrong⟩ := strongDistinctBound d hm hd (A := A) hs
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C * 2 ^ β, by positivity, ?_⟩
  intro B θ hB _ w hw hchar D 𝓔 h𝓔 hN p hp q
  have hq : 1 ≤ q := (one_lt_div_sub_one hp).le
  refine strongBound_const_mono ?_ (hstrong w hw hchar D 𝓔 h𝓔 p hp)
  calc
    _ ≤ C * (2 ^ β * B * q ^ β * Real.log (Real.exp 1 + q) ^ θ) :=
      mul_le_mul_of_nonneg_left (distinctGrowth_at_ge_one hB hβ hq hN) hC0.le
    _ = _ := by ring

/-- The exponential of the overlap divided by its logarithmic factor, with
value `⊤` at infinite overlap. -/
@[expose] public noncomputable def normalizedOverlapExponential (c β θ : ℝ)
    (h : ℝ≥0∞) : ℝ≥0∞ :=
  if h = ⊤ then ⊤
  else ENNReal.ofReal (Real.exp (c *
    (h.toReal / Real.log (Real.exp 1 + h.toReal) ^ θ) ^ (1 / β)))

/-- With no logarithmic factor the normalized exponential is the usual sparse
overlap integrand, including at infinite overlap. -/
public theorem normalizedOverlapExponential_zero_log {c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β) (H : ℝ≥0∞) :
    normalizedOverlapExponential c β 0 H = exp (ENNReal.ofReal c * H ^ (1 / β)) := by
  by_cases hH : H = ⊤
  · rw [normalizedOverlapExponential, ite_eq_left hH, hH,
      ENNReal.top_rpow_of_pos (one_div_pos.mpr hβ),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne', exp_top]
  · simp only [normalizedOverlapExponential, hH, ite_false, Real.rpow_zero, div_one]
    conv_rhs => rw [← ENNReal.ofReal_toReal hH]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_nonneg.mpr hβ.le),
      ← ENNReal.ofReal_mul hc.le, Weighted.exp_ofReal (by positivity)]

/-- The normalized exponential estimate in the strong and sparse estimates from distinct-count growth has factor
`e + 1` and one positive exponential parameter for all sparse families. -/
public theorem labelCountLogarithmicSparseExponential (d : Fin (m + 1) → ℕ)
    (hm : 2 ≤ m + 1) (hd : ∀ i, 0 < d i) {s A B β θ : ℝ}
    (hs : 1 < s) (hB : 0 < B) (hβ : 0 < β) (hθ : 0 ≤ θ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)), 𝓔 ⊆ halfOpenGridRectangles D →
      (∀ T : ℝ, 0 ≤ T →
        (pairwiseDistinctCount 𝓔 ⌊T⌋₊ : ℝ) ≤ B * (1 + T) ^ β * Real.log (Real.exp 1 + T) ^ θ) →
      ∀ G ⊆ 𝓔, ∀ η : ℝ, 0 < η → η ≤ 1 →
        SetSparse (weightedMeasure w) rectangleIco η G →
        let μ := weightedMeasure w
        (∫⁻ x in setShadow rectangleIco G,
          normalizedOverlapExponential c β θ (ENNReal.ofReal η * setOverlap rectangleIco G x) ∂μ)
          ≤ ENNReal.ofReal (Real.exp 1 + 1) * μ (setShadow rectangleIco G) := by
  obtain ⟨C, hC, hsparse⟩ := sparseDistinctMoments d hm hd (A := A) hs
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  let M := C * 2 ^ β * B
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨c, hc, hexp⟩ := exponential_of_logarithmic_moments (B := M) hβ hθ hM
  refine ⟨c, hc, ?_⟩
  intro w hw hchar D 𝓔 h𝓔 hN G hG η hη hη1 hsp μ
  let Ω := setShadow rectangleIco G
  rcases eq_or_ne (μ Ω) ⊤ with hΩ | hΩ
  · change _ ≤ ENNReal.ofReal (Real.exp 1 + 1) * μ Ω
    rw [hΩ, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  let D' := fun i => (D i).toCubeGrid
  have h𝓔' : 𝓔 ⊆ gridRectangles D' := h𝓔
  have hGct := (Weighted.gridRectangles_countable D').mono (hG.trans h𝓔')
  let J : Point d → ℝ≥0∞ := fun x => ENNReal.ofReal η * setOverlap rectangleIco G x
  have hJ : Measurable J :=
    (measurable_setOverlap_of_countable hGct fun I _ => measurableSet_rectangleIco I).const_mul _
  have hmom : ∀ q : ℝ, 2 ≤ q →
      eLpNorm J (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (M * q ^ β * Real.log (Real.exp 1 + q) ^ θ) * μ Ω ^ (1 / q) := by
    intro q hq
    have hq1 : 1 ≤ q := by linarith
    refine (hsparse w hw hchar D 𝓔 h𝓔 G hG η hη hη1 hsp q hq1).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ C * (2 ^ β * B * q ^ β * Real.log (Real.exp 1 + q) ^ θ) :=
        mul_le_mul_of_nonneg_left (distinctGrowth_at_ge_one hB hβ.le hq1 hN) hC0.le
      _ = _ := by dsimp [M]; ring
  -- The second moment makes the overlap finite almost everywhere on a
  -- finite shadow, so passage to a real-valued representative is exact.
  have hJ₂ : eLpNorm J (ENNReal.ofReal 2) μ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hΩ)) (hmom 2 le_rfl)
  have hInt : ∫⁻ x, J x ^ (2 : ℝ) ∂μ ≠ ⊤ := by
    intro hi
    apply hJ₂
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top
      hJ.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [eNorm_eq_self, hi, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hfinite : ∀ᵐ x ∂μ, J x ≠ ⊤ := by
    filter_upwards [ae_lt_top (hJ.pow_const (2 : ℝ)) hInt] with x hx
    intro h
    rw [h, ENNReal.top_rpow_of_pos two_pos] at hx
    exact (lt_irrefl _ hx)
  let H : Point d → ℝ := fun x => (J x).toReal
  have hH : Measurable H := hJ.ennreal_toReal
  let ν := μ.restrict Ω
  have hν : ν univ = μ Ω := Measure.restrict_apply_univ Ω
  let _ : IsFiniteMeasure ν := ⟨by rw [hν]; exact hΩ.lt_top⟩
  have hHmom : ∀ q : ℝ, 2 ≤ q →
      eLpNorm H (ENNReal.ofReal q) ν ≤
        ENNReal.ofReal (M * q ^ β * Real.log (Real.exp 1 + q) ^ θ) * ν univ ^ (1 / q) := by
    intro q hq
    rw [hν]
    refine (eLpNorm_mono_measure H Measure.restrict_le_self).trans ?_
    refine (eLpNorm_mono_eNorm hH.aestronglyMeasurable fun x => ?_).trans (hmom q hq)
    rw [eNorm_eq_self, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  change (∫⁻ x, normalizedOverlapExponential c β θ (J x) ∂ν) ≤
    ENNReal.ofReal (Real.exp 1 + 1) * μ Ω
  rw [← hν]
  refine (lintegral_congr_ae ?_).le.trans
    (hexp (Point d) ν H hH (fun _ => ENNReal.toReal_nonneg) hHmom)
  filter_upwards [ae_restrict_of_ae hfinite (s := Ω)] with x hx
  simp [normalizedOverlapExponential, hx, H]

end Zygmund.HalfOpen.Density
