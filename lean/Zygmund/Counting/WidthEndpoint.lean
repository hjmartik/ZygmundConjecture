module

public import Zygmund.Counting.Comparable.LocalWidth
import Zygmund.Counting.Counts.Rescaling
import Zygmund.Counting.LogarithmicConsequences
import Zygmund.Counting.FiniteFamilies.Maximal
import Zygmund.Counting.FiniteFamilies.Selection
import Zygmund.ChangeOfMeasure.MeasureBoundary
import Zygmund.Continuous.GridTransport

/-! The modular endpoint in the counting principle, with the actual width count
evaluated at the logarithm of the normalized input. -/

open MeasureTheory Set
open scoped Classical ENNReal

namespace Zygmund.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.Endpoint.Specification (setAverageMaximal)
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.LabelCounting
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

variable {m : ℕ} {d : Fin (m + 1) → ℕ}

/-- Small mutual overlap is unchanged by the boundary convention for countable families. -/
public theorem smallOverlapIco_of_smallOverlap {ρ : ℝ} {G : Set (Rectangle d)}
    (hGc : G.Countable) (hG : SmallOverlap ρ G) : Density.SmallOverlapIco ρ G := by
  intro I hI
  have hIR := Zygmund.Endpoint.rectangleIco_ae_eq_rectangle
    (Measure.AbsolutelyContinuous.rfl : (volume : Measure (Point d)) ≪ volume) I
  have hSh := Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.setShadow_rectangleIco_ae_eq
    (Measure.AbsolutelyContinuous.rfl : (volume : Measure (Point d)) ≪ volume)
    (hGc.mono (show G \ {I} ⊆ G from sdiff_subset))
  rw [measure_congr (ae_eq_set_inter hIR hSh), measure_congr hIR]
  exact hG I hI

/-- The selection with small mutual overlap and the dyadic testing layers give
the modular bound in the counting principle (1). The constant is uniform over the grids,
families, functions, and levels. -/
public theorem labelCountModularEndpoint (d : Fin (m + 1) → ℕ) (hm : 2 ≤ m + 1)
    (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)),
      𝓔 ⊆ halfOpenGridRectangles D →
    ∀ (f : Point d → ℝ), LocallyIntegrable f (weightedMeasure w) → ∀ lam : ℝ, 0 < lam →
      let μ := weightedMeasure w
      μ {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco 𝓔 f x} ≤
        ENNReal.ofReal C * ∫⁻ x,
        ENNReal.ofReal (|f x| / lam) *
          (pairwiseWidthCount 𝓔 ⌊Real.logb 2 (Real.exp 1 + |f x| / lam)⌋₊ : ℝ≥0∞) ∂μ := by
  obtain ⟨T, hT, ρ, hρ, hρhalf, hlocal⟩ := Density.localWidth d hd (A := A) hs
  obtain ⟨R, hR, hscale⟩ := labelCountRescaling (m + 1) hm
  let R' := max R 1
  obtain ⟨Cₛ, hsel⟩ := labelSelection hd s hs A ρ hρ (by linarith)
  let B := R' * (1 + 8 * T) ^ (m + 1)
  have hB : 0 < B := mul_pos (zero_lt_one.trans_le (le_max_right _ _)) (pow_pos (by linarith) _)
  refine ⟨max Cₛ 1 * (32 * B), by positivity, ?_⟩
  intro w hw hchar D 𝓔 h𝓔 f hf lam hlam μ
  let D' := fun i => (D i).toCubeGrid
  have h𝓔' : 𝓔 ⊆ gridRectangles D' := h𝓔
  have h𝓔c := (Weighted.gridRectangles_countable D').mono h𝓔'
  have hac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hmax := Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq_measureMaximal hac h𝓔c f
  have hlevel :
      {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco 𝓔 f x} =ᵐ[μ]
        {x | ENNReal.ofReal lam < measureMaximal μ 𝓔 f x} :=
    hmax.mono fun _ h => by simp only [mem_ofPred_eq, h]
  rw [measure_congr hlevel]
  apply Zygmund.DyadicFamilies.LabelCounting.Endpoint.measure_level_le_of_finset h𝓔c f lam
  intro F hF hFavg
  obtain ⟨G, hGF, hsmall, hsh⟩ := hsel w hw hchar D' F (hF.trans h𝓔')
  have hGE : (G : Set (Rectangle d)) ⊆ 𝓔 := fun I hI => hF (hGF hI)
  have hsmallIco := smallOverlapIco_of_smallOverlap G.countable_toSet hsmall
  have hfin (I : Rectangle d) : μ (rectangleIco I) ≠ ⊤ := by
    rw [Zygmund.Endpoint.measure_rectangleIco hac I]
    exact weightedMeasure_rectangle_ne_top hw.2 I
  let g : Point d → ℝ := fun x => |f x| / lam
  have hfabs : AEMeasurable (fun x => |f x|) μ := by
    simpa only [Real.norm_eq_abs] using hf.aestronglyMeasurable.norm.aemeasurable
  have hg : AEMeasurable g μ := hfabs.div_const _
  let g₀ := hg.mk g
  have havg : ∀ I ∈ G, μ (rectangleIco I) ≤ ∫⁻ x in rectangleIco I, ENNReal.ofReal (g₀ x) ∂μ := by
    intro I hI
    rw [lintegral_congr_ae (ae_restrict_of_ae (hg.ae_eq_mk.symm.mono fun _ h => congrArg ENNReal.ofReal h))]
    have h := Zygmund.DyadicFamilies.LabelCounting.Endpoint.ofReal_mul_le_of_lt_average
      (μ := μ) (weightedMeasure_rectangle_ne_top hw.2 I) (hFavg I (hGF hI))
    rw [← Zygmund.Endpoint.measure_rectangleIco hac I,
      ← setLIntegral_congr (Zygmund.Endpoint.rectangleIco_ae_eq_rectangle hac I)] at h
    have hlam_ne : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
    have hg_eq : ∀ x, ENNReal.ofReal (g x) = (ENNReal.ofReal lam)⁻¹ * ENNReal.ofReal |f x| := by
      intro x
      rw [show g x = |f x| / lam from rfl, ENNReal.ofReal_div_of_pos hlam, ENNReal.div_eq_inv_mul]
    simp_rw [hg_eq]
    rw [lintegral_const_mul'' _ (hfabs.ennreal_ofReal.mono_measure
      Measure.restrict_le_self)]
    calc
      μ (rectangleIco I) = (ENNReal.ofReal lam)⁻¹ * (ENNReal.ofReal lam * μ (rectangleIco I)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hlam_ne ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := mul_le_mul' le_rfl h
  have htesting := endpoint_modular_of_local_width G hg.measurable_mk (fun I _ => hfin I) havg
    (C := 4) (Cₘ := T) (A := R') hT.le (le_max_right _ _)
    (fun E hE _ K hK => by
      simpa only [ENNReal.ofReal_ofNat] using
        hlocal w hw hchar D 𝓔 h𝓔 G hGE hsmallIco E hE.nullMeasurableSet K hK)
    (fun t l ht htl =>
      ((hscale d hd D' 𝓔 h𝓔' t l ht htl).2).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)) (by positivity)))
  let J : (Point d → ℝ) → Point d → ℝ≥0∞ := fun v x =>
    ENNReal.ofReal (v x) *
      (pairwiseWidthCount 𝓔 ⌊Real.logb 2 (Real.exp 1 + v x)⌋₊ : ℝ≥0∞)
  have hlin : (∫⁻ x in setShadow rectangleIco (G : Set (Rectangle d)), J g₀ x ∂μ) ≤
      ∫⁻ x, J g x ∂μ :=
    (setLIntegral_le_lintegral _ _).trans
      (le_of_eq (lintegral_congr_ae (hg.ae_eq_mk.symm.mono fun x h => show J g₀ x = J g x by simp only [J, g₀, h])))
  have hGsh := Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.setShadow_rectangleIco_ae_eq hac G.countable_toSet
  have hmass : μ (shadow (G : Set (Rectangle d))) ≤ ∑ I ∈ G, μ (rectangleIco I) := by
    rw [← measure_congr hGsh]
    apply (measure_iUnion_le (μ := μ) _).trans
    rw [Finset.tsum_subtype' G (fun I => μ (rectangleIco I))]
  change μ (shadow (F : Set (Rectangle d))) ≤ ENNReal.ofReal (max Cₛ 1 * (32 * B)) * ∫⁻ x, J g x ∂μ
  calc
    _ ≤ ENNReal.ofReal Cₛ * μ (shadow (G : Set (Rectangle d))) := hsh
    _ ≤ ENNReal.ofReal (max Cₛ 1) * ∑ I ∈ G, μ (rectangleIco I) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hmass
    _ ≤ ENNReal.ofReal (max Cₛ 1) *
        ((8 * ENNReal.ofReal 4 * ENNReal.ofReal B) * ∫⁻ x, J g x ∂μ) :=
      mul_le_mul' le_rfl (htesting.trans (mul_le_mul' le_rfl hlin))
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat (n := 8), ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (8 : ℝ)),
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (8 * 4 : ℝ)), ← mul_assoc,
        ← ENNReal.ofReal_mul (zero_le_one.trans (le_max_right _ _))]
      norm_num

/-- The power and logarithmic width estimate gives the endpoint in the power and logarithmic bounds for the counts. -/
public theorem labelCountLogarithmicEndpoint (d : Fin (m + 1) → ℕ) (hm : 2 ≤ m + 1)
    (hd : ∀ i, 0 < d i) {s A α θ : ℝ} (hs : 1 < s) (hα : 0 ≤ α) (hθ : 0 ≤ θ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)),
      𝓔 ⊆ halfOpenGridRectangles D →
    ∀ B : ℝ, 0 < B →
      (∀ T : ℝ, 0 ≤ T → (pairwiseWidthCount 𝓔 ⌊T⌋₊ : ℝ) ≤
        B * (1 + T) ^ α * Real.log (Real.exp 1 + T) ^ θ) →
    ∀ (f : Point d → ℝ), LocallyIntegrable f (weightedMeasure w) → ∀ lam : ℝ, 0 < lam →
      let μ := weightedMeasure w
      let u := fun x => |f x| / lam
      μ {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco 𝓔 f x} ≤
        ENNReal.ofReal (C * B) * ∫⁻ x, ENNReal.ofReal
          (u x * (Real.log (Real.exp 1 + u x) ^ α *
            Real.log (Real.log (Real.exp (Real.exp 1) + u x)) ^ θ)) ∂μ := by
  obtain ⟨C, hC, hmod⟩ := labelCountModularEndpoint d hm hd (A := A) hs
  let L := (1 + (Real.log 2)⁻¹) ^ α * (1 + Real.log (1 + (Real.log 2)⁻¹)) ^ θ
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < L := by
    have hbase : 1 ≤ 1 + (Real.log 2)⁻¹ := le_add_of_nonneg_right (by positivity)
    have hlogbase := Real.log_nonneg hbase
    dsimp [L]
    positivity
  refine ⟨C * L, mul_pos hC hL, ?_⟩
  intro w hw hchar D 𝓔 h𝓔 B hB hW f hf lam hlam μ u
  have hm := hmod w hw hchar D 𝓔 h𝓔 f hf lam hlam
  have hu (x : Point d) : 0 ≤ u x := div_nonneg (abs_nonneg _) hlam.le
  have hgrowth := modular_integral_le_of_width_growth μ u hu
    (fun T => (pairwiseWidthCount 𝓔 ⌊T⌋₊ : ℝ)) hB hα hθ hW
  have hchange (x : Point d) : ENNReal.ofReal (u x) *
      (pairwiseWidthCount 𝓔 ⌊Real.logb 2 (Real.exp 1 + u x)⌋₊ : ℝ≥0∞) =
        ENNReal.ofReal (u x * (pairwiseWidthCount 𝓔
          ⌊Real.log (Real.exp 1 + u x) / Real.log 2⌋₊ : ℝ)) := by
    rw [Real.logb, ENNReal.ofReal_mul (hu x), ENNReal.ofReal_natCast]
  change μ {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco 𝓔 f x} ≤ _
  have hmod' : μ {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco 𝓔 f x} ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (u x) *
        (pairwiseWidthCount 𝓔 ⌊Real.logb 2 (Real.exp 1 + u x)⌋₊ : ℝ≥0∞) ∂μ := hm
  simp_rw [hchange] at hmod'
  refine hmod'.trans ((mul_le_mul' le_rfl hgrowth).trans_eq ?_)
  change ENNReal.ofReal C * (ENNReal.ofReal (B * L) * _) = _
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, show C * (B * L) = C * L * B by ring]

end Zygmund.HalfOpen
