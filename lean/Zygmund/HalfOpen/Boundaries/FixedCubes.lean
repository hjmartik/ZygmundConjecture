module

public import Zygmund.MaximalEstimates.Sharpness.ProductLower
public import Zygmund.Continuous.FreeScaleLower
import Zygmund.FixedFamily.Implications.FullGridStrong
import Zygmund.Continuous.GridTransport
import Zygmund.FixedFamily.Forward

open MeasureTheory
open scoped ENNReal

namespace Zygmund.HalfOpen.Boundaries

open _root_.Zygmund.RectangleGeometry _root_.Zygmund.DyadicFamilies
open _root_.Zygmund.DyadicFamilies.Continuous (firstDims lastDims splitPoint joinRect NormLowerBound fixedFactorLower)
open _root_.Zygmund.DyadicFamilies.HalfOpen.Witnesses (average_mul_indicator_splitPoint)
open _root_.Zygmund.DyadicFamilies.FixedFamily (measurableSet_rectangleIco)
open Endpoint.Specification (setAverageMaximal)

/-- Fixing the final cube factors leaves the maximal operator on the first
factors unchanged on tensor inputs, with zero value outside the fixed product. -/
public theorem fixedCubes_maximal {k n : ℕ} {d : Fin (k + n) → ℕ}
    (G : Set (Rectangle (firstDims d))) (Q : Rectangle (lastDims d))
    (f : Point (firstDims d) → ℝ) (hf : AEMeasurable f volume) (x : Point d) :
    let B := rectangleIco Q
    setAverageMaximal volume rectangleIco ((fun R => joinRect d R Q) '' G)
      (fun y => f (splitPoint d y).1 * B.indicator (fun _ => (1 : ℝ)) (splitPoint d y).2) x =
      B.indicator (fun _ => setAverageMaximal volume rectangleIco G f (splitPoint d x).1)
        (splitPoint d x).2 := by
  intro B
  have hBm : MeasurableSet B := measurableSet_rectangleIco Q
  have hB0 : volume B ≠ 0 := by
    rw [show B = rectangleIco Q from rfl, Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_zero Q
  have hBt : volume B ≠ ⊤ := by
    rw [show B = rectangleIco Q from rfl, Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_top Q
  by_cases hx : (splitPoint d x).2 ∈ B
  · rw [Set.indicator_of_mem hx]
    apply le_antisymm
    · refine iSup_le fun R => iSup_le fun hR => iSup_le fun hxR => ?_
      obtain ⟨R', hR', rfl⟩ := hR
      rw [_root_.Zygmund.DyadicFamilies.EstimateImplications.rectangleIco_joinRect] at hxR ⊢
      rw [average_mul_indicator_splitPoint hBm hB0 hBt hf]
      exact le_iSup₂_of_le R' hR' (le_iSup_of_le hxR.1 (by rfl))
    · refine iSup_le fun R => iSup_le fun hR => iSup_le fun hxR => ?_
      refine le_iSup₂_of_le (joinRect d R Q) ⟨R, hR, rfl⟩ (le_iSup_of_le ?_ (le_of_eq ?_))
      · rw [_root_.Zygmund.DyadicFamilies.EstimateImplications.rectangleIco_joinRect]
        exact ⟨hxR, hx⟩
      · rw [_root_.Zygmund.DyadicFamilies.EstimateImplications.rectangleIco_joinRect, average_mul_indicator_splitPoint hBm hB0 hBt hf]
  · rw [Set.indicator_of_notMem hx]
    refine bot_unique (iSup_le fun R => iSup_le fun hR => iSup_le fun hxR => ?_)
    obtain ⟨R', _, rfl⟩ := hR
    rw [_root_.Zygmund.DyadicFamilies.EstimateImplications.rectangleIco_joinRect] at hxR
    exact absurd hxR.2 hx

/-- The fixed-cube families give the stated strong norm lower bound over
the whole range `1 < p < ∞`. -/
public theorem fixedCubes_strongLower {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ∀ i, HalfOpenGrid (d i)) (Q : Rectangle d),
      (∀ i : Fin m, k ≤ (i : ℕ) → ∃ l : ℤ, Q i ∈ (D i).cubes l) →
      ∀ p : ℝ, 1 < p → NormLowerBound volume rectangleIco
        {R | R ∈ halfOpenGridRectangles D ∧ ∀ i : Fin m, k ≤ (i : ℕ) → R i = Q i}
        p (c * (p / (p - 1)) ^ k) := by
  classical
  obtain ⟨c, hc, h⟩ := fixedFactorLower m d hd k hk hkm
  let C := min c ((2 : ℝ) ^ k)⁻¹
  refine ⟨C, lt_min hc (inv_pos.2 (by positivity)), fun D Q hQ p hp => ?_⟩
  let D' := fun i => (D i).toCubeGrid
  let G : Set (Rectangle d) := {R | R ∈ gridRectangles D' ∧ ∀ i : Fin m, k ≤ (i : ℕ) → R i = Q i}
  have hGct : G.Countable := (Weighted.gridRectangles_countable D').mono fun _ hR => hR.1
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 ≤ p / (p - 1) := div_nonneg hp0.le (sub_pos.2 hp).le
  intro B hB
  by_cases hp2 : p ≤ 2
  · have h' := h D' Q hQ p hp hp2 B (fun f hf => ?_)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg hq0 _)).trans h'
    · rw [← eLpNorm_congr_ae (_root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq
        Measure.AbsolutelyContinuous.rfl hGct f)]
      exact hB f hf
  · choose U hU _ using fun i => (D' i).covers 0 0
    let R : Rectangle d := fun i => if k ≤ (i : ℕ) then Q i else U i
    have hR : R ∈ G := by
      refine ⟨fun i => ?_, fun i hi => by simp [R, hi]⟩
      by_cases hi : k ≤ (i : ℕ)
      · change ∃ l : ℤ, R i ∈ (D i).cubes l
        simpa only [R, hi, ite_true] using hQ i hi
      · exact ⟨0, by simpa only [R, hi, ite_false] using hU i⟩
    let S := rectangleIco R
    let f : Point d → ℝ := S.indicator (fun _ => 1)
    have hS : MeasurableSet S := measurableSet_rectangleIco R
    have hV : volume S = volume (rectangle R) :=
      Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl R
    have h0 : volume S ≠ 0 := hV ▸ Weighted.volume_rectangle_ne_zero R
    have ht : volume S ≠ ⊤ := hV ▸ Weighted.volume_rectangle_ne_top R
    have hflp : MemLp f (ENNReal.ofReal p) volume :=
      memLp_indicator_const (ENNReal.ofReal p) hS.nullMeasurableSet _ (Or.inr ht)
    have hpt (x : Point d) : ‖f x‖ₑ ≤ ‖setAverageMaximal volume rectangleIco G f x‖ₑ := by
      by_cases hx : x ∈ S
      · have h₁ : (1 : ℝ≥0∞) ≤ setAverageMaximal volume rectangleIco G f x := by
          refine le_iSup₂_of_le R hR (le_iSup_of_le hx (le_of_eq ?_))
          change _ = (∫⁻ y in S, ENNReal.ofReal |f y|) / volume S
          rw [_root_.Zygmund.DyadicFamilies.EstimateImplications.setLIntegral_abs_indicator_one _ hS,
            Set.inter_self, ENNReal.div_self h0 ht]
        simpa [f, hx] using h₁
      · simp [f, hx]
    have hcancel := (eLpNorm_mono_eNorm (measurable_const.indicator hS).aestronglyMeasurable
      hpt).trans (hB f hflp)
    have hp' : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    rw [show f = S.indicator (fun _ => (1 : ℝ)) from rfl,
      eLpNorm_indicator_const hS.nullMeasurableSet hp' ENNReal.ofReal_ne_top, eNorm_one, one_mul]
      at hcancel
    let t := volume S ^ (1 / (ENNReal.ofReal p).toReal)
    have ht0 : t ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) ht).ne'
    have htt : t ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ht
    have hB1 : 1 ≤ B := by
      have hineq : t * 1 ≤ t * ENNReal.ofReal B := by
        simpa only [t, mul_one, mul_comm t, one_mul] using hcancel
      have hh := (ENNReal.mul_le_mul_iff_right ht0 htt).1 hineq
      simpa using hh
    have hq2 : p / (p - 1) ≤ 2 := (div_le_iff₀ (sub_pos.2 hp)).2 (by linarith)
    calc
      C * (p / (p - 1)) ^ k ≤ ((2 : ℝ) ^ k)⁻¹ * 2 ^ k :=
        mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ hq0 hq2 _) (pow_nonneg hq0 _) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
      _ ≤ B := hB1

end Zygmund.HalfOpen.Boundaries
