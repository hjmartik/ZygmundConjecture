module

public import Zygmund.Counting.Fibre.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! Weighted Tonelli and the Córdoba–Fefferman estimate for the fibre densities.
-/

open MeasureTheory
open scoped ENNReal Classical BigOperators

@[expose] public section

namespace Zygmund.HalfOpen.Fibre

noncomputable section

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
variable {η : Measure Z} {ν : Measure Y} [SFinite ν] {ρ : Z × Y → ℝ}

theorem measurableSet_sectionAt {B : Set (Z × Y)} (hB : MeasurableSet B) (z : Z) :
    MeasurableSet (sectionAt B z) :=
  hB.preimage (measurable_const.prodMk measurable_id)

/-- The fibre masses in the weighted Tonelli formula are measurable in the base. -/
theorem measurable_sectionMass (hρ : Measurable ρ)
    {B : Set (Z × Y)} (hB : MeasurableSet B) :
    Measurable fun z => sectionMeasure ν ρ z (sectionAt B z) := by
  have hstep (z : Z) :
      sectionMeasure ν ρ z (sectionAt B z) =
        ∫⁻ y, B.indicator (fun p => ENNReal.ofReal (ρ p)) (z, y) ∂ν := by
    rw [sectionMeasure, withDensity_apply _ (measurableSet_sectionAt hB z),
      ← lintegral_indicator (measurableSet_sectionAt hB z)]
    apply lintegral_congr
    intro y
    by_cases hy : (z, y) ∈ B <;> simp [sectionAt, hy]
  simp_rw [hstep]
  exact (hρ.ennreal_ofReal.indicator hB).lintegral_prod_right'

/-- Weighted Tonelli in the coordinate fibres with their induced densities. -/
theorem weightedFubini (hρ : Measurable ρ) : WeightedFubini η ν ρ := by
  intro B hB
  rw [weightedProduct, withDensity_apply _ hB, ← lintegral_indicator hB,
    lintegral_prod _ (hρ.ennreal_ofReal.indicator hB).aemeasurable]
  apply lintegral_congr
  intro z
  rw [sectionMeasure, withDensity_apply _ (measurableSet_sectionAt hB z),
    ← lintegral_indicator (measurableSet_sectionAt hB z)]
  apply lintegral_congr
  intro y
  by_cases hy : (z, y) ∈ B <;> simp [sectionAt, hy]

/-- The fibre of a restricted product is empty outside the base of the product. -/
theorem weightedFubini_restrict (hρ : Measurable ρ)
    {B : Set (Z × Y)} (hB : MeasurableSet B) {U : Set Z} (hU : MeasurableSet U) :
    weightedProduct η ν ρ (B ∩ U ×ˢ Set.univ) =
      ∫⁻ z in U, sectionMeasure ν ρ z (sectionAt B z) ∂η := by
  rw [weightedFubini hρ _ (hB.inter (hU.prod MeasurableSet.univ)), ← lintegral_indicator hU]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ U
  · have hsec : sectionAt (B ∩ U ×ˢ Set.univ) z = sectionAt B z := by
      ext y
      simp [sectionAt, hz]
    rw [hsec, Set.indicator_of_mem hz]
  · have hsec : sectionAt (B ∩ U ×ˢ Set.univ) z = ∅ := by
      ext y
      simp [sectionAt, hz]
    rw [hsec, Set.indicator_of_notMem hz, measure_empty]

omit [MeasurableSpace Z] [MeasurableSpace Y] in
@[simp] theorem sectionAt_univ_prod (P : Set Y) (z : Z) :
    sectionAt (Set.univ ×ˢ P) z = P := by
  ext y
  simp [sectionAt]

omit [MeasurableSpace Z] [MeasurableSpace Y] in
@[simp] theorem sectionAt_inter_univ_prod (E : Set (Z × Y)) (P : Set Y) (z : Z) :
    sectionAt (E ∩ Set.univ ×ˢ P) z = sectionAt E z ∩ P := by
  ext y
  simp [sectionAt]

theorem weightedFubini_rectangle (hρ : Measurable ρ) {U : Set Z} (hU : MeasurableSet U)
    {P : Set Y} (hP : MeasurableSet P) :
    weightedProduct η ν ρ (U ×ˢ P) =
      ∫⁻ z in U, sectionMeasure ν ρ z P ∂η := by
  have hprod : U ×ˢ P = (Set.univ ×ˢ P) ∩ U ×ˢ Set.univ := by
    ext p
    simp [and_comm]
  rw [hprod, weightedFubini_restrict hρ (MeasurableSet.univ.prod hP) hU]
  simp

theorem weightedFubini_inter_rectangle (hρ : Measurable ρ)
    {E : Set (Z × Y)} (hE : MeasurableSet E) {U : Set Z} (hU : MeasurableSet U)
    {P : Set Y} (hP : MeasurableSet P) :
    weightedProduct η ν ρ (E ∩ U ×ˢ P) =
      ∫⁻ z in U, sectionMeasure ν ρ z (sectionAt E z ∩ P) ∂η := by
  have hprod : E ∩ U ×ˢ P = (E ∩ Set.univ ×ˢ P) ∩ U ×ˢ Set.univ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and, and_true]
    tauto
  rw [hprod, weightedFubini_restrict hρ (hE.inter (MeasurableSet.univ.prod hP)) hU]
  simp

theorem measurable_sectionMass_inter (hρ : Measurable ρ)
    {B : Set (Z × Y)} (hB : MeasurableSet B) {P : Set Y} (hP : MeasurableSet P) :
    Measurable fun z => sectionMeasure ν ρ z (sectionAt B z ∩ P) :=
  by simpa only [sectionAt_inter_univ_prod] using
    measurable_sectionMass (ν := ν) hρ (hB.inter (MeasurableSet.univ.prod hP))

theorem measurable_sectionMass_cube (hρ : Measurable ρ) {P : Set Y} (hP : MeasurableSet P) :
    Measurable fun z => sectionMeasure ν ρ z P :=
  by simpa only [sectionAt_univ_prod] using
    measurable_sectionMass (ν := ν) hρ (MeasurableSet.univ.prod hP)

/-- Cauchy–Schwarz for the integral of geometric means of two fibre masses. -/
theorem lintegral_geometricMean_le {f g : Z → ℝ≥0∞} (hf : AEMeasurable f η)
    (hg : AEMeasurable g η) :
    (∫⁻ z, geometricMean (f z) (g z) ∂η) ≤
      geometricMean (∫⁻ z, f z ∂η) (∫⁻ z, g z ∂η) := by
  have hp : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hrpow : Measurable fun u : ℝ≥0∞ => u ^ (2⁻¹ : ℝ) :=
    (ENNReal.continuous_rpow_const (y := (2⁻¹ : ℝ))).measurable
  have hs := ENNReal.lintegral_mul_le_Lp_mul_Lq η hp
    (hrpow.comp_aemeasurable hf) (hrpow.comp_aemeasurable hg)
  have hsq (a : ℝ≥0∞) : (a ^ (2⁻¹ : ℝ)) ^ (2 : ℝ) = a := by
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  simpa only [geometricMean, one_div, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2⁻¹),
    Pi.mul_apply, Function.comp_apply, hsq] using hs

theorem ofReal_geometricMass (μ : Measure Y) {F P : Set Y} (hP : μ P ≠ ⊤) :
    ENNReal.ofReal (Density.geometricMass μ F P) = geometricMean (μ P) (μ (F ∩ P)) := by
  have hFP : μ (F ∩ P) ≠ ⊤ :=
    ne_top_of_le_ne_top hP (measure_mono Set.inter_subset_right)
  rw [Density.geometricMass, Real.sqrt_eq_rpow, geometricMean,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_mul (by positivity)]
  simp only [Measure.real_def, ENNReal.ofReal_toReal hP, ENNReal.ofReal_toReal hFP]

theorem κ_nonneg : 0 ≤ Density.κ := by unfold Density.κ; positivity

/-- The density threshold converts the geometric mean into
`2 ^ (K / 2)` times the mass of the intersection. -/
theorem geometricMean_le_of_density {a b : ℝ≥0∞} {K : ℝ}
    (h : ENNReal.ofReal ((2 : ℝ) ^ (-K)) * a ≤ b) :
    geometricMean a b ≤ ENNReal.ofReal ((2 : ℝ) ^ (K / 2)) * b := by
  have hpos : 0 < (2 : ℝ) ^ K := by positivity
  have hmul : ENNReal.ofReal ((2 : ℝ) ^ K) * ENNReal.ofReal ((2 : ℝ) ^ (-K)) = 1 := by
    rw [← ENNReal.ofReal_mul hpos.le, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hab : a ≤ ENNReal.ofReal ((2 : ℝ) ^ K) * b := by
    calc
      a = ENNReal.ofReal ((2 : ℝ) ^ K) * (ENNReal.ofReal ((2 : ℝ) ^ (-K)) * a) := by
        rw [← mul_assoc, hmul, one_mul]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ K) * b := by gcongr
  calc
    geometricMean a b ≤ geometricMean (ENNReal.ofReal ((2 : ℝ) ^ K) * b) b := by
      exact ENNReal.rpow_le_rpow (by gcongr) (by norm_num)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (K / 2)) * b := by
      unfold geometricMean
      rw [mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← pow_two,
        ← ENNReal.rpow_natCast_mul, show (↑(2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num,
        ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hpos.le (by norm_num),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 3
      ring

end
end Zygmund.HalfOpen.Fibre
