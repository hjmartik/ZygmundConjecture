module

public import Zygmund.DependentSides.Dyadic.SmallOverlap
public import Zygmund.FixedFamily.Exhaustion.StrongRange
public import Zygmund.Weights.Specification.Statements
import Zygmund.Continuous.Comparison
import Zygmund.FixedFamily.Exhaustion.FixedFamily
import Zygmund.DyadicFamilies.Estimates.Selection
import Zygmund.Counting.SignedCounts.Polynomial
import Zygmund.Counting.WidthEndpoint
import Zygmund.Counting.DistinctGrowth
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-! The maximal and overlap estimates for a four-parameter dyadic family
with at most one sign change in some order. -/

open MeasureTheory Set
open scoped Classical ENNReal

namespace Zygmund.WeightedFamilies.Dyadic

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.HalfOpen.Counts.Polynomial
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange
open Zygmund.HalfOpen

variable {d : Fin 4 → ℕ}

/-- The four conclusions of the bounds for families with two distinguished coordinates on the half-open rectangles, with
endpoint power `3/2`, strong power `2`, and exponential powers `1/2` and `2/3`. -/
@[expose] public def SoriaEstimates (μ : Measure (Point d)) (E : Set (Rectangle d))
    (ρ c C : ℝ) : Prop :=
  EndpointEstimate μ rectangleIco E (3 / 2) C ∧
  FullStrongEstimate μ rectangleIco E 2 C ∧
  (∀ G ⊆ E, ∀ η : ℝ, 0 < η → η ≤ 1 → SetSparse μ rectangleIco η G →
    ∫⁻ x in setShadow rectangleIco G,
      exp (ENNReal.ofReal c * (ENNReal.ofReal η * setOverlap rectangleIco G x) ^ (1 / 2 : ℝ)) ∂μ ≤
        ENNReal.ofReal C * μ (setShadow rectangleIco G)) ∧
  (∀ G ⊆ E, Density.SmallOverlapIco ρ G →
    ∫⁻ x in setShadow rectangleIco G,
      exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (2 / 3 : ℝ)) ∂μ ≤
        ENNReal.ofReal C * μ (setShadow rectangleIco G))

private theorem oneSignChange_distinctCount_growth {D : ∀ i, HalfOpenGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ halfOpenGridRectangles D)
    (horder : OneSignChangeSomeOrder E) (T : ℕ) :
    (pairwiseDistinctCount E T : ℝ) ≤ 11 * ((T : ℝ) + 1) ^ (2 : ℝ) := by
  have hgrid : E ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hE
  obtain ⟨σ, hσ⟩ := horder
  have hp := pairwiseDistinctCount_real_le_projectionCount (k := 2) hgrid
    (by decide) (by decide) (fun _ => excludesOnSubsets_two_of_excludesAlternatingTriples σ hσ) T
  norm_num [Finset.sum_range_succ, Nat.choose] at hp ⊢
  exact hp

/-- Bounds for families with two distinguished coordinates, uniformly for a bound on the rectangular
`A_s` characteristic and for every common order of the four coordinates. -/
public theorem dyadicSoria_uniform (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i)
    {s A : ℝ} (hs : 1 < s) :
    ∃ ρ c C : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)),
      E ⊆ halfOpenGridRectangles D → OneSignChangeSomeOrder E →
      SoriaEstimates (weightedMeasure w) E ρ c C := by
  obtain ⟨Ce, hCe, hEndpoint⟩ := labelCountLogarithmicEndpoint (m := 3) d (by decide) hd
    (A := A) (α := 3 / 2) (θ := 0) hs (by norm_num) le_rfl
  obtain ⟨Cs, hCs, hStrong⟩ := Density.labelCountLogarithmicStrong (m := 3) d (by decide) hd
    (A := A) (β := 2) hs (by norm_num)
  obtain ⟨_, ρ, cx, Cx, _, hρ, hρhalf, hcx, _, hSmall⟩ :=
    oneSignChange_smallOverlapExponential d hd (A := A) hs
  let cSparse : ℝ := 1 / 2 * (Real.exp 1 * (Cs * 11)) ^ (-1 / (2 : ℝ))
  have hcSparse : 0 < cSparse := by dsimp [cSparse]; positivity
  let c := min cSparse cx
  let C := max (Ce * 4) (max (Cs * 11) (max (Real.exp 1 + 1) Cx))
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < Ce * 4) (le_max_left _ _)
  refine ⟨ρ, c, C, hρ, hρhalf, lt_min hcSparse hcx, hC, fun w hw hA D E hE horder => ?_⟩
  have hwidth (T : ℝ) (hT : 0 ≤ T) : (pairwiseWidthCount E ⌊T⌋₊ : ℝ) ≤
      4 * (1 + T) ^ (3 / 2 : ℝ) * Real.log (Real.exp 1 + T) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one]
    refine (oneSignChangeWidth_growth hE horder ⌊T⌋₊).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have := Nat.floor_le hT
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hdistinct (T : ℝ) (hT : 0 ≤ T) : (pairwiseDistinctCount E ⌊T⌋₊ : ℝ) ≤
      11 * (1 + T) ^ (2 : ℝ) * Real.log (Real.exp 1 + T) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one]
    refine (oneSignChange_distinctCount_growth hE horder ⌊T⌋₊).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have := Nat.floor_le hT
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  let μ := weightedMeasure w
  have hbound : FullStrongEstimate μ rectangleIco E 2 (Cs * 11) := by
    intro p hp
    simpa only [Real.rpow_zero, mul_one] using
      hStrong 11 0 (by norm_num) le_rfl w hw hA D E hE hdistinct p hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf lam hlam
    have he := hEndpoint w hw hA D E hE 4 (by norm_num) hwidth f hf lam hlam
    simp only [Real.rpow_zero, mul_one] at he
    exact he.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  · intro p hp
    refine strongBound_const_mono ?_ (hbound p hp)
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  · intro G hGE η hη _ hsp
    let _ : IsLocallyFiniteMeasure μ := _root_.Zygmund.DyadicFamilies.Continuous.isLocallyFiniteMeasure_weightedMeasure hw.2
    have hsparse := (Exhaustion.FixedFamily.fixedStrongOverlap_dyadicOrOpenFamily
      (dyadicOrOpenFamily_of_halfOpenGrid D hE) (β := 2) (by norm_num) (by positivity)
        hbound hGE hη hsp).2
    refine le_trans (lintegral_mono fun x => ?_) (hsparse.trans (mul_le_mul' ?_ le_rfl))
    · exact exp_monotone_ennreal (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl)
    · exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
  · intro G hGE hsmall
    have hx := (hSmall w hw hA D E hE).2 horder G hGE hsmall
    refine le_trans (lintegral_mono fun x => ?_) (hx.trans (mul_le_mul' ?_ le_rfl))
    · exact exp_monotone_ennreal (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) le_rfl)
    · exact ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))

/-- The bounds for families with two distinguished coordinates for a rectangular `A_∞` density. -/
public theorem dyadicSoria (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i)
    {w : Point d → ℝ} (hw : RectangularAInfty w) :
    ∃ ρ c C : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ 0 < c ∧ 0 < C ∧
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)),
      E ⊆ halfOpenGridRectangles D → OneSignChangeSomeOrder E →
      SoriaEstimates (weightedMeasure w) E ρ c C := by
  obtain ⟨s, hws⟩ := hw
  obtain ⟨ρ, c, C, hρ, hρhalf, hc, hC, h⟩ := dyadicSoria_uniform d hd
    (A := (rectangularCharacteristic s w).toReal) hws.1
  exact ⟨ρ, c, C, hρ, hρhalf, hc, hC, h w hws.2.1 (characteristic_le_ofReal_toReal hws)⟩

end Zygmund.WeightedFamilies.Dyadic
