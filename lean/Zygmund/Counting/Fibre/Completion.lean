module

public import Zygmund.Counting.Fibre.CompletionStatement
public import Zygmund.Counting.Fibre.Rectangles
import Zygmund.Counting.FiniteFamilies.Density
import Zygmund.Weights.Definitions
import Mathlib.Tactic

/-! Passage to Borel representatives preserves the original stopping labels
almost everywhere and the weighted measures in the half-open budget. -/

open BoxIntegral MeasureTheory
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.HalfOpen.Fibre

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.LabelCounting

noncomputable section

variable {m : ℕ} {d : Fin (m + 1) → ℕ}

private theorem eventually_fibreSet_ae_eq {E F : Set (Point d)}
    (hEF : E =ᵐ[volume] F) (i : Fin (m + 1)) :
    ∀ᵐ x ∂volume, fibreSet E i x =ᵐ[volume] fibreSet F i x := by
  let N := toMeasurable volume {x : Point d | ¬ (x ∈ E ↔ x ∈ F)}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hEF
  have hgood : ∀ᵐ x ∂volume, volume {y : Fin (d i) → ℝ | updateBlock x i y ∈ N} = 0 := by
    exact ae_iff.2 (nullFibres d N hN hN0 i)
  filter_upwards [hgood] with x hx
  have hfiber : ∀ᵐ y ∂volume, updateBlock x i y ∉ N := by
    apply ae_iff.2
    simpa only [not_not] using hx
  filter_upwards [hfiber] with y hy
  change updateBlock x i y ∈ E ↔ updateBlock x i y ∈ F
  by_contra h
  exact hy (subset_toMeasurable _ _ h)

/-- Replacing the density or the set almost everywhere preserves the actual stopping labels. -/
theorem rectangleLabel_congr_ae {w v : Point d → ℝ} {E F : Set (Point d)}
    (hwv : w =ᵐ[volume] v) (hEF : E =ᵐ[volume] F)
    (G : Finset (Rectangle d)) (i : Fin (m + 1)) (P : Box (Fin (d i))) :
    rectangleLabel w E G i P =ᵐ[volume] rectangleLabel v F G i P := by
  filter_upwards [ae_fibreMeasure_eq hwv i, eventually_fibreSet_ae_eq hEF i] with x hwx hEx
  have hExν := hEx.filter_mono (withDensity_absolutelyContinuous volume
    (fun y => ENNReal.ofReal (v (updateBlock x i y)))).ae_le
  have hD : Density.setDensity (fibreMeasure v i x) (fibreSet E i x) =
      Density.setDensity (fibreMeasure v i x) (fibreSet F i x) := by
    funext Q
    have hmass : fibreMeasure v i x (fibreSet E i x ∩ Q) =
        fibreMeasure v i x (fibreSet F i x ∩ Q) :=
      measure_congr (ae_eq_set_inter hExν (ae_of_all _ fun _ => Iff.rfl))
    simp only [Density.setDensity, Measure.real_def, hmass]
  simp only [rectangleLabel, hwx, hD]

private theorem exists_weight_rep {w : Point d → ℝ} (hloc : LocallyIntegrable w volume)
    (hpos : ∀ᵐ x ∂volume, 0 < w x) :
    ∃ v : Point d → ℝ, Measurable v ∧ IsWeight v ∧ w =ᵐ[volume] v := by
  have hw := hloc.aestronglyMeasurable.aemeasurable
  let v := positiveRepresentative (hw.mk w)
  have hvm : Measurable v := by
    unfold v positiveRepresentative
    exact Measurable.ite (measurableSet_lt measurable_const hw.measurable_mk)
      hw.measurable_mk measurable_const
  have heq : w =ᵐ[volume] v := by
    filter_upwards [hw.ae_eq_mk, hpos] with x hx hpx
    simp [v, positiveRepresentative, ← hx, hpx]
  exact ⟨v, hvm, ⟨positiveRepresentative_pos _,
    (locallyIntegrable_iff).2 (fun S hS =>
      (hloc.integrableOn_isCompact hS).congr (ae_restrict_of_ae heq))⟩, heq⟩

/-- Almost everywhere equal representatives give the same label tails for a
fixed budget, so its loss estimate extends to Lebesgue-measurable data. -/
theorem rectangleBudgetLoss_for_nullMeasurableSets {K : ℝ} {T : ℕ}
    (huse : ∀ (d : Fin (m + 1) → ℕ) (w : Point d → ℝ), Measurable w → IsWeight w →
      ∀ (E : Set (Point d)), MeasurableSet E →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Finset (Rectangle d)),
        (↑G ⊆ halfOpenGridRectangles D) →
        (∀ I ∈ G, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * weightedMeasure w (rectangleIco I) ≤
          weightedMeasure w (E ∩ rectangleIco I)) →
      ∀ I ∈ G, weightedMeasure w
        (overBudget (fun i => rectangleLabel w E G i (I i)) (E ∩ rectangleIco I) T) ≤
        ENNReal.ofReal (1 / 2) * weightedMeasure w (E ∩ rectangleIco I)) :
    ∀ (d : Fin (m + 1) → ℕ) (w : Point d → ℝ),
      LocallyIntegrable w volume → (∀ᵐ x ∂volume, 0 < w x) →
    ∀ (E : Set (Point d)), NullMeasurableSet E volume →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Finset (Rectangle d)),
      (↑G ⊆ halfOpenGridRectangles D) →
      (∀ I ∈ G, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * weightedMeasure w (rectangleIco I) ≤
        weightedMeasure w (E ∩ rectangleIco I)) →
    ∀ I ∈ G, weightedMeasure w
      (overBudget (fun i => rectangleLabel w E G i (I i)) (E ∩ rectangleIco I) T) ≤
      ENNReal.ofReal (1 / 2) * weightedMeasure w (E ∩ rectangleIco I) := by
  intro d w hloc hpos E hE D G hG hdensity I hI
  obtain ⟨v, hv, hweight, hwv⟩ := exists_weight_rep hloc hpos
  let F := toMeasurable volume E
  have hF : MeasurableSet F := measurableSet_toMeasurable _ _
  have hEF : E =ᵐ[volume] F := hE.toMeasurable_ae_eq.symm
  have hμ : weightedMeasure w = weightedMeasure v := weightedMeasure_congr_ae hwv
  have hac : weightedMeasure v ≪ volume := withDensity_absolutelyContinuous _ _
  have hEFv := hEF.filter_mono hac.ae_le
  have hIeq (J : Rectangle d) : E ∩ rectangleIco J =ᵐ[weightedMeasure v] F ∩ rectangleIco J :=
    ae_eq_set_inter hEFv (ae_of_all _ fun _ => Iff.rfl)
  have hGv : ∀ J ∈ G, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * weightedMeasure v (rectangleIco J) ≤
      weightedMeasure v (F ∩ rectangleIco J) := by
    intro J hJ
    rw [← measure_congr (hIeq J), ← hμ]
    exact hdensity J hJ
  have hLabels : ∀ᵐ x ∂(weightedMeasure v), ∀ i,
      rectangleLabel w E G i (I i) x = rectangleLabel v F G i (I i) x :=
    ae_all_iff.2 fun i => (rectangleLabel_congr_ae hwv hEF G i (I i)).filter_mono hac.ae_le
  have hBadEq : overBudget (fun i => rectangleLabel w E G i (I i)) (E ∩ rectangleIco I) T =ᵐ[
      weightedMeasure v] overBudget (fun i => rectangleLabel v F G i (I i)) (F ∩ rectangleIco I) T := by
    filter_upwards [hIeq I, hLabels] with x hx hlabel
    change ((x ∈ E ∩ rectangleIco I) ∧ ∃ i, T < rectangleLabel w E G i (I i) x) ↔
      ((x ∈ F ∩ rectangleIco I) ∧ ∃ i, T < rectangleLabel v F G i (I i) x)
    simp only [hx, hlabel]
  rw [hμ, measure_congr hBadEq, measure_congr (hIeq I)]
  exact huse d v hv hweight F hF D G hG hGv I hI

/-- The common budget uses the original sections and density for Lebesgue-measurable
data, because almost everywhere equal representatives give the same label tails. -/
theorem rectangleBudget_for_nullMeasurableSets (hmeas : StoppingOverlapMeasurability)
    (hstop : HalfOpenStoppingTail) (m : ℕ) : RectangleBudgetForNullMeasurableSets m := by
  obtain ⟨C, hC, hBudget⟩ := rectangleBudget hmeas hstop m
  refine ⟨C, hC, fun K hK => ?_⟩
  obtain ⟨T, hT, hsmall, huse⟩ := hBudget K hK
  exact ⟨T, hT, hsmall, rectangleBudgetLoss_for_nullMeasurableSets huse⟩

end
end Zygmund.HalfOpen.Fibre
