module

public import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.DensityFibres
public import Zygmund.DyadicFamilies.EstimateImplications
import Zygmund.Counting.FiniteFamilies.Definitions
import Zygmund.Counting.Density.StoppingForest
import Zygmund.Counting.Fibre.LeastBudget
import Zygmund.Counting.Fibre.Rectangles
import Zygmund.Counting.Fibre.Completion
import Zygmund.Counting.Fibre.Integration
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-! # Halving and doubling stops on the coordinate fibres -/

namespace Zygmund.Proofs.Supporting
open _root_.Zygmund.Specification
open MeasureTheory BoxIntegral
open scoped ENNReal Classical

open Zygmund.Specification.Density

private theorem stoppingGeneration_eq {α : Type*} (A : Finset (Set α))
    (ρ : Set α → ℝ) (j : ℕ) :
    generation A ρ j = Zygmund.HalfOpen.Density.generation A ρ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [generation, Zygmund.HalfOpen.Density.generation, ih]
    rfl

private theorem stops_eq {α : Type*} (A : Finset (Set α)) (ρ : Set α → ℝ) :
    stops A ρ = Zygmund.HalfOpen.Density.stops A ρ := by
  simp only [stops, Zygmund.HalfOpen.Density.stops, stoppingGeneration_eq]

private theorem stoppingParent_eq {α : Type*} (A : Finset (Set α)) (ρ : Set α → ℝ)
    (P : Set α) :
    stoppingParent A ρ P = Zygmund.HalfOpen.Density.stoppingParent A ρ P := by
  simp only [stoppingParent, stoppingParents, stops_eq,
    Zygmund.HalfOpen.Density.stoppingParent, Zygmund.HalfOpen.Density.stoppingParents]
  rfl

private theorem stoppingOverlap_eq {α : Type*} (A : Finset (Set α)) (ρ : Set α → ℝ)
    (P : Set α) (y : α) :
    stoppingOverlap A ρ P y = Zygmund.HalfOpen.Density.stoppingOverlap A ρ P y := by
  simp only [stoppingOverlap, Zygmund.HalfOpen.Density.stoppingOverlap, stops_eq]

private theorem generationInside_eq {α : Type*} (A : Finset (Set α)) (ρ : Set α → ℝ)
    (n : ℕ) (P : Set α) :
    generationInside A ρ n P = Zygmund.HalfOpen.Density.generationInside A ρ n P := by
  simp only [generationInside, Zygmund.HalfOpen.Density.generationInside,
    stoppingGeneration_eq]

private theorem stoppingForest_onGrid {k : ℕ} (D : HalfOpenGrid k) (A : Finset (Box (Fin k)))
    (ν : Measure (Fin k → ℝ)) (F : Set (Fin k → ℝ))
    (hA : ∀ P ∈ A, ∃ j, P ∈ D.cubes j) :
    StoppingForest (A.image cubeIco) (setDensity ν F) := by
  have h := Zygmund.HalfOpen.Density.halfOpenStoppingForest D.toProofGrid A hA ν F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [stoppingGeneration_eq] using! h.generation_subset
  · simpa only [stoppingGeneration_eq] using! h.generation_pairwise_disjoint
  · simpa only [stoppingParent_eq, stops_eq] using! h.parent_mem
  · simpa only [stoppingParent_eq] using! h.subset_parent
  · simpa only [stoppingParent_eq, stops_eq] using! h.parent_minimal
  · simpa only [stoppingParent_eq] using! h.density_comparison
  · simpa only [stoppingParent_eq] using! h.density_le_four_of_parent_eq
  · simpa only [stoppingOverlap_eq, stops_eq] using! h.overlap_add_count
  · simpa only [stoppingOverlap_eq, stoppingParent_eq] using! h.label_le_iff_parent_subset
  · simpa only [stoppingParent_eq, stoppingGeneration_eq, stoppingOverlap_eq,
      generationInside_eq] using! h.overlap_level
  · simpa only [stoppingParent_eq, stoppingGeneration_eq, generationInside_eq]
      using! h.generationInside_succ

/-- The stopping construction has disjoint generations and smallest parents. -/
public theorem stoppingForestProperties : StoppingForestProperties := by
  intro k D A ν _ F _ hA _
  exact stoppingForest_onGrid D A ν F hA

/-- The contraction of the stopping generations bounds the mass of the overlap level set. -/
public theorem stoppingOverlapTail : StoppingOverlapTail := by
  intro k D ν _ F hF A hA hpos P hP n hn
  rw [show ({y ∈ F ∩ cubeIco P |
      n ≤ stoppingOverlap (A.image cubeIco) (setDensity ν F) (cubeIco P) y}) =
      {y ∈ F ∩ cubeIco P | n ≤ Zygmund.HalfOpen.Density.stoppingOverlap
        (A.image cubeIco) (setDensity ν F) (cubeIco P) y} by
    simp only [stoppingOverlap_eq]]
  have htail := Zygmund.HalfOpen.Density.densityStopTail
    D.toProofGrid ν F hF A hA (fun Q hQ => (hpos Q hQ).ne') hP n hn
  have hPtop : ν (cubeIco P) ≠ ⊤ :=
    measure_ne_top_of_subset
      (show cubeIco P ⊆ Set.univ.pi fun j => Set.Icc (P.lower j) (P.upper j) from
        fun x hx j _ => ⟨(hx j).1, (hx j).2.le⟩)
      (isCompact_univ_pi (fun _ => isCompact_Icc)).measure_lt_top.ne
  have hsetfin : ν {y ∈ F ∩ Zygmund.RectangleGeometry.cubeIco P |
      n ≤ Zygmund.HalfOpen.Density.stoppingOverlap
        (A.image Zygmund.RectangleGeometry.cubeIco) (Zygmund.HalfOpen.Density.setDensity ν F)
        (Zygmund.RectangleGeometry.cubeIco P) y} ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hx => hx.1.2) hPtop
  have hh := ENNReal.ofReal_le_ofReal htail
  rw [Measure.real_def, ENNReal.ofReal_toReal hsetfin,
    ENNReal.ofReal_mul (pow_nonneg (by unfold Zygmund.HalfOpen.Density.κ; positivity) _),
    Zygmund.HalfOpen.Fibre.ofReal_geometricMass ν
      (P := Zygmund.RectangleGeometry.cubeIco P) hPtop] at hh
  exact hh

/-- Comparing two labels through a common point compares the corresponding smallest stops. -/
public theorem fibreLabelsAndParents : FibreLabelsAndParents := by
  intro m d D G hG w F _ _
  refine ae_of_all _ fun x I hI J hJ hx => ?_
  change (∀ i, rectangleLabel w F G i (I i) x ≤ rectangleLabel w F G i (J i) x) ↔ _
  apply forall_congr' fun i => ?_
  let A : Finset (Box (Fin (d i))) := G.image fun R => R i
  have hA : ∀ P ∈ A, ∃ j, P ∈ (D i).cubes j := by
    intro P hP
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hP
    exact hG hR i
  have hf := stoppingForest_onGrid (D i) A (fibreMeasure w i x) (fibreSet F i x) hA
  exact hf.label_le_iff_parent_subset _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hI))
    _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hJ)) (block x i) ⟨hx.1 i, hx.2 i⟩

private theorem rectangleLabel_eq_library {m : ℕ} {d : Fin (m + 1) → ℕ}
    (w : Point d → ℝ) (F : Set (Point d)) (G : Finset (Rectangle d))
    (i : Fin (m + 1)) (P : Box (Fin (d i))) :
    rectangleLabel w F G i P = Zygmund.HalfOpen.Fibre.rectangleLabel w F G i P := by
  funext x
  unfold rectangleLabel Zygmund.HalfOpen.Fibre.rectangleLabel
  rw [stoppingOverlap_eq]
  rfl

/-- The label function is measurable when the density and test set are measurable. -/
public theorem fibreLabelsMeasurable : FibreLabelsMeasurable := by
  intro m d G w F hw hF i P
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := i.isLt; omega⟩
  rw [rectangleLabel_eq_library]
  exact Zygmund.HalfOpen.Fibre.measurable_rectangleLabel
    Zygmund.HalfOpen.Density.stoppingOverlapMeasurability i hw hF G P

/-- Integrate the coordinate tail by Fubini, then apply the density cutoff.
Almost everywhere changes to the density leave the fibre labels unchanged
almost everywhere. -/
public theorem integratedFibreLabelTail : IntegratedFibreLabelTail := by
  intro m d D G hG w F hw hF K _ hden I hI i n hn
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i.isLt; omega⟩
  let f := hw.1.aestronglyMeasurable.aemeasurable
  let v := Zygmund.Weighted.positiveRepresentative (f.mk w)
  have hv : Measurable v := by
    unfold v Zygmund.Weighted.positiveRepresentative
    exact Measurable.ite (measurableSet_lt measurable_const f.measurable_mk)
      f.measurable_mk measurable_const
  have hwv : w =ᵐ[volume] v := by
    filter_upwards [f.ae_eq_mk, hw.2] with x hx hp
    simp only [v, Zygmund.Weighted.positiveRepresentative, ← hx, hp, ite_true]
  have hvw : Zygmund.Weighted.IsWeight v :=
    ⟨Zygmund.Weighted.positiveRepresentative_pos _, hw.1.congr hwv⟩
  have hμ : weightedMeasure w = weightedMeasure v :=
    Zygmund.Weighted.weightedMeasure_congr_ae hwv
  have htail := Zygmund.HalfOpen.Fibre.rectangleCoordinateTail
    Zygmund.HalfOpen.Density.stoppingOverlapMeasurability
    Zygmund.HalfOpen.Density.halfOpenStoppingTail i hv hvw hF
    (D := fun j => (D j).toProofGrid) hG hI hn
  have hl := Zygmund.HalfOpen.Fibre.rectangleLabel_congr_ae
    hwv (E := F) (F := F) (ae_of_all _ fun _ => Iff.rfl) G i (I i)
  have hset : {x ∈ F ∩ rectangleIco I | n ≤ rectangleLabel w F G i (I i) x} =ᵐ[weightedMeasure w]
      ((F ∩ rectangleIco I) ∩ {x | n ≤ Zygmund.HalfOpen.Fibre.rectangleLabel v F G i (I i) x}) := by
    filter_upwards [hl.filter_mono (withDensity_absolutelyContinuous volume
      (fun x => ENNReal.ofReal (w x))).ae_le] with x hx
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, rectangleLabel_eq_library, hx]
  dsimp only
  have hb : weightedMeasure w {x ∈ F ∩ rectangleIco I | n ≤ rectangleLabel w F G i (I i) x} ≤
      ENNReal.ofReal (κ ^ (n - 1)) *
        Zygmund.HalfOpen.Fibre.geometricMean (weightedMeasure w (rectangleIco I))
          (weightedMeasure w (F ∩ rectangleIco I)) := by
    rw [measure_congr hset, hμ]
    exact htail
  refine ⟨hb, hb.trans ?_⟩
  rw [ENNReal.ofReal_mul (pow_nonneg (by unfold κ; positivity) _), mul_assoc]
  exact mul_le_mul_right (Zygmund.HalfOpen.Fibre.geometricMean_le_of_density (hden hI).2) _

/-- Choose the least integer budget from the stopping-tail bound and sum
the resulting losses over the coordinates. -/
public theorem fibreLabelBudget :
  ∀ m : ℕ, 2 ≤ m → ∃ C > (0 : ℝ), ∀ K : ℝ, 0 ≤ K → ∃ T : ℕ,
    IsLeast {U : ℕ | m * κ ^ U * (2 : ℝ) ^ (K / 2) ≤ 1 / 2} T ∧
    (K / 2 + Real.logb 2 (2 * m)) / Real.logb 2 (1 / κ) ≤ (T : ℝ) ∧
    (T : ℝ) < 1 + (K / 2 + Real.logb 2 (2 * m)) / Real.logb 2 (1 / κ) ∧
    (T : ℝ) ≤ C * (K + 1) ∧
    ∀ {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i)) (G : Finset (Rectangle d)),
      (G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D →
      ∀ (w : Point d → ℝ) (F : Set (Point d)), IsWeight w → MeasurableSet F →
      (G : Set (Rectangle d)) ⊆ densitySubfamily (weightedMeasure w) G F K →
      ∀ I ∈ G,
        let μ := weightedMeasure w
        μ {x ∈ F ∩ rectangleIco I | ∃ i, T < rectangleLabel w F G i (I i) x} ≤
          (1 / 2 : ℝ≥0∞) * μ (F ∩ rectangleIco I) := by
  intro m hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C, hC, hbudget⟩ := Zygmund.HalfOpen.Fibre.leastRectangleBudget
    Zygmund.HalfOpen.Density.stoppingOverlapMeasurability
    Zygmund.HalfOpen.Density.halfOpenStoppingTail n
  refine ⟨C, hC, ?_⟩
  intro K hK
  obtain ⟨T, hleast, hlower, hupper, hlin, htail⟩ := hbudget K hK
  refine ⟨T, hleast, hlower, hupper, hupper.le.trans hlin, ?_⟩
  intro d D G hG w F hw hF hden R hR
  have h := Zygmund.HalfOpen.Fibre.rectangleBudgetLoss_for_nullMeasurableSets
    (K := K) (T := T) htail d w hw.1 hw.2 F hF.nullMeasurableSet
    (fun i => (D i).toProofGrid) G hG (fun I hI => (hden hI).2) R hR
  simpa only [rectangleLabel_eq_library, Zygmund.HalfOpen.Fibre.overBudget,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_one] using! h

end Zygmund.Proofs.Supporting
