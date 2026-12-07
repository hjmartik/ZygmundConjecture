module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.CountingOverlap
import Zygmund.Proofs.LabelCounting.StoppingLabels
import Zygmund.Proofs.LabelCounting.DensityLevels
import Zygmund.Counting.Comparable.SmallOverlapMoments
import Zygmund.Counting.Fibre.LeastBudget
import Zygmund.Counting.Comparable.Lebesgue
import Zygmund.Counting.Fibre.DensitySupply
import Zygmund.FixedFamily.Exhaustion.SparseLimits

/-! # Local overlap bounds from width for Lebesgue measure -/

open MeasureTheory Set
open scoped ENNReal Classical BigOperators

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.LabelCounting
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.SparseLimits (setShadow_mono)
open Zygmund.HalfOpen
open Zygmund.HalfOpen.Density

private theorem localWidth_volume_uniform (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin (m + 1) → ℕ) (_hd : ∀ i, 0 < d i), ∀ (D : ∀ i, HalfOpenGrid (d i)) (𝓔 : Set (Rectangle d)),
      𝓔 ⊆ halfOpenGridRectangles D →
    ∀ (G : Finset (Rectangle d)), (G : Set (Rectangle d)) ⊆ 𝓔 →
      SmallOverlapIco (((16 * (↑(m + 1) : ℝ)) ^ (m + 1))⁻¹) (G : Set (Rectangle d)) →
    ∀ (E : Set (Point d)), NullMeasurableSet E volume → ∀ K : ℝ, 0 ≤ K →
      ∑ I ∈ endpointDensityFamily volume rectangleIco E K G, volume (E ∩ rectangleIco I) ≤
        4 * (pairwiseWidthCount 𝓔 ⌊C * (K + 1)⌋₊ : ℝ≥0∞) * volume E := by
  obtain ⟨C, hC, hT⟩ := Fibre.leastRectangleBudget_for_nullMeasurableSets halfOpenStoppingTail m
  refine ⟨C, hC, fun d hd D 𝓔 h𝓔 G hG hsmall E hE K hK => ?_⟩
  obtain ⟨T, _, _, hhi, hlin, hbudget⟩ := hT K hK
  let F := endpointDensityFamily volume rectangleIco E K G
  have hFG : F ⊆ G := Finset.filter_subset _ _
  have hFE : (F : Set (Rectangle d)) ⊆ 𝓔 := fun I hI => hG (hFG hI)
  have hFD := hFE.trans h𝓔
  let w : Point d → ℝ := fun _ => 1
  have hweight : IsWeight w := isWeight_one
  have hμ : weightedMeasure w = volume := weightedMeasure_one
  have hden : ∀ I ∈ F, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * weightedMeasure w (rectangleIco I) ≤
      weightedMeasure w (E ∩ rectangleIco I) := by
    rw [hμ]
    exact fun I hI => (Finset.mem_filter.mp hI).2
  have hbudgetF := hbudget d w hweight.2 (ae_of_all _ hweight.1) E hE D F hFD hden
  have hquarter : ∀ I ∈ F, weightedMeasure w (comparableLabelSet w E F (F.erase I) I 1) ≤
      ENNReal.ofReal (1 / 4) * weightedMeasure w (E ∩ rectangleIco I) := by
    intro I hI
    have hforest : ∀ᵐ x ∂volume, x ∈ rectangleIco I → ∀ i : Fin (m + 1),
        StoppingForest ((F.image fun P => P i).image cubeIco) (setDensity volume (fibreSet E i x)) := by
      apply ae_of_all
      intro x _ i
      have hf := Fibre.rectangleStoppingForest hFD w E x i
      have hν : fibreMeasure w i x = volume := by simp [w, fibreMeasure]
      rwa [hν] at hf
    rw [hμ]
    apply labelDomination_volume_quarter (by omega) hd D F (F.erase I) I E 1 (by omega)
      hE hFD hI (fun _ h => h) hforest
    have hsub : (F.erase I : Set (Rectangle d)) ⊆ G \ {I} := by
      intro J hJ
      obtain ⟨hne, hJF⟩ := Finset.mem_erase.1 hJ
      exact ⟨hFG hJF, fun he => hne (mem_singleton_iff.1 he)⟩
    refine (measure_mono (inter_subset_inter_right _ ?_)).trans (hsmall I (hFG hI))
    intro x hx
    apply setShadow_mono hsub
    by_contra hn
    have hz := setOverlap_eq_zero_of_notMem hn
    have hc : (1 : ℝ≥0∞) ≤ setOverlap rectangleIco (F.erase I : Set (Rectangle d)) x := by
      simpa only [mem_ofPred_eq, Nat.cast_one] using hx
    exact (by norm_num : ¬ (1 : ℝ≥0∞) ≤ 0) (hz ▸ hc)
  have hFin := sum_density_le_width_of_losses hweight.2 E hE F hFE T hbudgetF hquarter
  rw [hμ] at hFin
  have hright : 𝓔 ⊆ gridRectangles (fun i => (D i).toCubeGrid) := h𝓔
  have hwidth : widthCount 𝓔 T ≤ pairwiseWidthCount 𝓔 ⌊C * (K + 1)⌋₊ := by
    rw [← pairwiseWidthCount_eq_widthCount hright]
    exact pairwiseWidthCount_budget_mono 𝓔 (Nat.le_floor (hhi.le.trans hlin))
  exact hFin.trans (mul_le_mul' (mul_le_mul' le_rfl (by exact_mod_cast hwidth)) le_rfl)

end Zygmund.HalfOpen.Density

namespace Zygmund.Proofs.Supporting
open _root_.Zygmund.Specification
/-- The Lebesgue threshold is the explicit value from the quarter-loss estimate. -/
public theorem lebesgueLocalWidthOverlap : LebesgueLocalWidthOverlap := by
  intro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨B, hB, hb⟩ := Zygmund.HalfOpen.Density.localWidth_volume_uniform n
  refine ⟨B, hB, fun _ => ⟨4, by norm_num, ?_⟩⟩
  intro d hd _ D E G hE hGE hG hsmall F hF _ K hK
  let Gf := hG.toFinset
  have hGf : (Gf : Set (Rectangle d)) = G := Set.Finite.coe_toFinset hG
  have hρ : (16 * (↑(n + 1) : ℝ)) ^ (-(↑(n + 1) : ℝ)) =
      ((16 * (↑(n + 1) : ℝ)) ^ (n + 1))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hρ] at hsmall
  have h := hb d hd (fun i => (D i).toProofGrid) E hE Gf (hGf.symm ▸ hGE)
    (hGf.symm ▸ hsmall) F hF K hK
  rw [← hGf, densityMassSum_finset]
  simpa only [ENNReal.ofReal_ofNat] using! h

end Zygmund.Proofs.Supporting
