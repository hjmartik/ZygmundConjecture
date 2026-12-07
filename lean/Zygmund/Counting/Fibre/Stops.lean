module

public import Zygmund.Counting.Fibre.Integration
import Mathlib.Tactic

/-! The measurable stop membership and the integrated tail for the halving
and doubling labels of the construction of the stopping labels. -/

open MeasureTheory
open scoped ENNReal Classical BigOperators

@[expose] public section

namespace Zygmund.HalfOpen.Fibre

noncomputable section

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]

variable {η : Measure Z} {ν : Measure Y} [SFinite ν] {ρ : Z × Y → ℝ}

theorem measurable_setDensity_section (hρ : Measurable ρ)
    {E : Set (Z × Y)} (hE : MeasurableSet E) {P : Set Y} (hP : MeasurableSet P) :
    Measurable fun z => Density.setDensity (sectionMeasure ν ρ z) (sectionAt E z) P :=
  (measurable_sectionMass_inter hρ hE hP).ennreal_toReal.div
    (measurable_sectionMass_cube hρ hP).ennreal_toReal

omit [SFinite ν] in
theorem measurableSet_coordinateTail {E : Set (Z × Y)} (hE : MeasurableSet E) {A : Finset (Set Y)}
    {U : Set Z} (hU : MeasurableSet U) {P : Set Y} (hP : MeasurableSet P)
    (hlabel : Measurable (coordinateLabel ν ρ E A P)) (n : ℕ) :
    MeasurableSet (coordinateTail ν ρ E A U P n) :=
  (hE.inter (hU.prod hP)).inter (measurableSet_le measurable_const hlabel)

/-- Weighted Fubini for the stopping-count tail in one coordinate. -/
theorem coordinateTailFubini (hρ : Measurable ρ)
    {E : Set (Z × Y)} (hE : MeasurableSet E) {A : Finset (Set Y)}
    {U : Set Z} (hU : MeasurableSet U) {P : Set Y} (hP : MeasurableSet P)
    (hlabel : Measurable (coordinateLabel ν ρ E A P)) (n : ℕ) :
    CoordinateTailFubini η ν ρ E A U P n := by
  have hset : coordinateTail ν ρ E A U P n =
      coordinateTail ν ρ E A Set.univ P n ∩ U ×ˢ Set.univ := by
    ext p
    simp only [coordinateTail, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq,
      Set.mem_univ, true_and, and_true]
    tauto
  unfold CoordinateTailFubini
  rw [hset, weightedFubini_restrict hρ
    (measurableSet_coordinateTail hE MeasurableSet.univ hP hlabel n) hU]
  apply lintegral_congr
  intro z
  congr 1
  ext y
  simp [sectionAt, sectionTail, coordinateTail, coordinateLabel]

/-- Integration of the overlap of stopping cubes over the other coordinate cubes. -/
theorem integratedCoordinateTail (hρ : Measurable ρ)
    {E : Set (Z × Y)} (hE : MeasurableSet E) {A : Finset (Set Y)}
    {U : Set Z} (hU : MeasurableSet U) {P : Set Y} (hP : MeasurableSet P)
    (hlabel : Measurable (coordinateLabel ν ρ E A P))
    (hfin : weightedProduct η ν ρ (U ×ˢ P) ≠ ⊤)
    {n : ℕ} (htail : SectionTailBound η ν ρ E A U P n) :
    IntegratedCoordinateTail η ν ρ E A U P n := by
  let C := ENNReal.ofReal (Density.κ ^ (n - 1))
  have hm := measurable_sectionMass_cube (ν := ν) hρ hP
  have hmE := measurable_sectionMass_inter (ν := ν) hρ hE hP
  have hrect := weightedFubini_rectangle (η := η) (ν := ν) hρ hU hP
  have hrectE := weightedFubini_inter_rectangle (η := η) (ν := ν) hρ hE hU hP
  have hfinite : ∀ᵐ z ∂(η.restrict U), sectionMeasure ν ρ z P < ⊤ :=
    ae_lt_top hm (hrect ▸ hfin)
  have ht : ∀ᵐ z ∂(η.restrict U), (sectionMeasure ν ρ z) (sectionTail ν ρ E A P n z) ≤
      C * geometricMean (sectionMeasure ν ρ z P) (sectionMeasure ν ρ z (sectionAt E z ∩ P)) := by
    filter_upwards [hfinite, htail] with z hz ht
    have htfin : sectionMeasure ν ρ z (sectionTail ν ρ E A P n z) ≠ ⊤ :=
      ne_top_of_le_ne_top hz.ne (measure_mono fun _ hy => hy.1.2)
    have h := ENNReal.ofReal_le_ofReal ht
    rwa [Measure.real_def, ENNReal.ofReal_toReal htfin, ENNReal.ofReal_mul
      (pow_nonneg κ_nonneg _), ofReal_geometricMass _ hz.ne] at h
  dsimp only [IntegratedCoordinateTail]
  rw [coordinateTailFubini hρ hE hU hP hlabel, hrect, hrectE]
  calc
    (∫⁻ z in U, sectionMeasure ν ρ z (sectionTail ν ρ E A P n z) ∂η) ≤
        ∫⁻ z in U, C * geometricMean (sectionMeasure ν ρ z P)
          (sectionMeasure ν ρ z (sectionAt E z ∩ P)) ∂η := lintegral_mono_ae ht
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (lintegral_geometricMean_le hm.aemeasurable hmE.aemeasurable) C

omit [SFinite ν] in
/-- The integrated coordinate tail with the density-subfamily multiplier. -/
theorem densityCoordinateTail {E : Set (Z × Y)} {A : Finset (Set Y)} {U : Set Z}
    {P : Set Y} {n : ℕ} {K : ℝ}
    (h : IntegratedCoordinateTail η ν ρ E A U P n)
    (hdensity : ENNReal.ofReal ((2 : ℝ) ^ (-K)) * weightedProduct η ν ρ (U ×ˢ P) ≤
      weightedProduct η ν ρ (E ∩ U ×ˢ P)) :
    weightedProduct η ν ρ (coordinateTail ν ρ E A U P n) ≤
      ENNReal.ofReal (Density.κ ^ (n - 1) * (2 : ℝ) ^ (K / 2)) *
        weightedProduct η ν ρ (E ∩ U ×ˢ P) := by
  rw [ENNReal.ofReal_mul (pow_nonneg κ_nonneg _), mul_assoc]
  exact h.trans (mul_le_mul_right (geometricMean_le_of_density hdensity) _)

end
end Zygmund.HalfOpen.Fibre
