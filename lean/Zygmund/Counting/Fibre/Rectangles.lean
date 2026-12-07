module

public import Zygmund.Counting.Fibre.RectangleStatement
public import Zygmund.Counting.Fibre.Stops
public import Zygmund.Counting.Fibre.Budget
import Zygmund.Counting.FiniteFamilies.LocalOverlap
import Zygmund.Continuous.Comparison
import Mathlib.Tactic

/-! Coordinate integration over half-open rectangles
and a common label budget for the finite density subfamily. -/

open BoxIntegral MeasureTheory
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.HalfOpen.Fibre

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.LabelCounting
open Zygmund.Dyadic.Geometry

noncomputable section

variable {m : ℕ} {d : Fin (m + 1) → ℕ}

private theorem measurePreserving_insertCoordinate (i : Fin (m + 1)) :
    MeasurePreserving (insertCoordinate (d := d) i) (volume.prod volume) volume := by
  rw [← Measure.volume_eq_prod]
  exact (Maximal.measurePreserving_insertBlock (d := d) i).trans
    (volume_preserving_flattenCoordinates d)

private theorem block_insertCoordinate (i : Fin (m + 1))
    (z : ∀ k : Fin m, Fin (d (i.succAbove k)) → ℝ) (y : Fin (d i) → ℝ) :
    block (insertCoordinate i (z, y)) = Fin.insertNth i y z := by
  funext j k
  exact flattenCoordinates_apply d (Maximal.insertBlock i (z, y)) j k

private theorem updateBlock_insertCoordinate (i : Fin (m + 1))
    (z : ∀ k : Fin m, Fin (d (i.succAbove k)) → ℝ) (y₀ y : Fin (d i) → ℝ) :
    updateBlock (insertCoordinate i (z, y₀)) i y = insertCoordinate i (z, y) := by
  rw [updateBlock, block_insertCoordinate]
  have hupdate :
      Function.update (Fin.insertNth (α := fun j => Fin (d j) → ℝ) i y₀ z) i y =
        Fin.insertNth i y z :=
    funext ((Fin.forall_iff_succAbove i).2
      ⟨by simp, fun _ => by simp⟩)
  rw [hupdate]
  funext t
  obtain ⟨⟨j, k⟩, rfl⟩ := (finSigmaFinEquiv (n := d)).surjective t
  have h := congrFun (congrFun (block_insertCoordinate i z y) j) k
  have hindex : (finSigmaFinEquiv (n := d)).symm (finSigmaFinEquiv ⟨j, k⟩) =
      ⟨j, k⟩ := Equiv.symm_apply_apply _ _
  unfold ofBlocks
  rw [hindex]
  exact h.symm

private theorem insertCoordinate_preimage_rectangleIco (I : Rectangle d) (i : Fin (m + 1)) :
    insertCoordinate i ⁻¹' rectangleIco I = otherBlocksIco I i ×ˢ cubeIco (I i) := by
  ext ⟨z, y⟩
  have hmem (x : Point d) : x ∈ rectangleIco I ↔ ∀ j, block x j ∈ cubeIco (I j) := Iff.rfl
  rw [Set.mem_preimage, hmem, block_insertCoordinate, Set.mem_prod, Fin.forall_iff_succAbove i]
  simp only [otherBlocksIco, Set.mem_univ_pi, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact and_comm

private theorem measurableSet_cubeIco (P : Box (Fin m)) : MeasurableSet (cubeIco P) := by
  rw [cubeIco_eq_pi]
  exact MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico

private theorem measurableSet_otherBlocksIco (I : Rectangle d) (i : Fin (m + 1)) :
    MeasurableSet (otherBlocksIco I i) :=
  MeasurableSet.pi Set.countable_univ fun k _ => measurableSet_cubeIco (I (i.succAbove k))

private theorem measurableSet_rectangleIco (I : Rectangle d) : MeasurableSet (rectangleIco I) := by
  rw [Zygmund.DyadicFamilies.Continuous.rectangleIco_eq_pi]
  exact MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico

private theorem weightedProduct_preimage (i : Fin (m + 1)) (w : Point d → ℝ)
    {B : Set (Point d)} (hB : MeasurableSet B) :
    weightedProduct volume volume (w ∘ insertCoordinate i) (insertCoordinate i ⁻¹' B) =
      weightedMeasure w B := by
  let e := insertCoordinate (d := d) i
  rw [weightedProduct, weightedMeasure, withDensity_apply _ (hB.preimage e.measurable),
    withDensity_apply _ hB]
  have hm := (measurePreserving_insertCoordinate i).restrict_preimage_emb e.measurableEmbedding B
  exact hm.lintegral_comp_emb e.measurableEmbedding (fun x : Point d => ENNReal.ofReal (w x))

private theorem sectionMeasure_insertCoordinate (i : Fin (m + 1)) (w : Point d → ℝ)
    (z : ∀ k : Fin m, Fin (d (i.succAbove k)) → ℝ) (y₀ : Fin (d i) → ℝ) :
    sectionMeasure volume (w ∘ insertCoordinate i) z =
      fibreMeasure w i (insertCoordinate i (z, y₀)) := by
  unfold sectionMeasure fibreMeasure
  congr 1
  funext y
  rw [updateBlock_insertCoordinate]
  rfl

private theorem sectionAt_insertCoordinate (i : Fin (m + 1)) (E : Set (Point d))
    (z : ∀ k : Fin m, Fin (d (i.succAbove k)) → ℝ) (y₀ : Fin (d i) → ℝ) :
    sectionAt (insertCoordinate i ⁻¹' E) z = fibreSet E i (insertCoordinate i (z, y₀)) := by
  ext y
  simp [sectionAt, fibreSet, updateBlock_insertCoordinate]

private theorem coordinateLabel_insertCoordinate (i : Fin (m + 1)) (w : Point d → ℝ)
    (E : Set (Point d)) (G : Finset (Rectangle d)) (P : Box (Fin (d i)))
    (z : ∀ k : Fin m, Fin (d (i.succAbove k)) → ℝ) (y : Fin (d i) → ℝ) :
    coordinateLabel volume (w ∘ insertCoordinate i) (insertCoordinate i ⁻¹' E)
      ((G.image fun J => J i).image cubeIco) (cubeIco P) (z, y) =
      rectangleLabel w E G i P (insertCoordinate i (z, y)) := by
  simp only [coordinateLabel, rectangleLabel, sectionMeasure_insertCoordinate i w z y,
    sectionAt_insertCoordinate i E z y, block_insertCoordinate, Fin.insertNth_apply_same]

private theorem coordinateTail_insertCoordinate (i : Fin (m + 1)) (w : Point d → ℝ)
    (E : Set (Point d)) (G : Finset (Rectangle d)) (I : Rectangle d) (n : ℕ) :
    coordinateTail volume (w ∘ insertCoordinate i) (insertCoordinate i ⁻¹' E)
      ((G.image fun J => J i).image cubeIco) (otherBlocksIco I i) (cubeIco (I i)) n =
      insertCoordinate i ⁻¹' ((E ∩ rectangleIco I) ∩
        {x | n ≤ rectangleLabel w E G i (I i) x}) := by
  rw [Set.preimage_inter, Set.preimage_inter, insertCoordinate_preimage_rectangleIco]
  ext ⟨z, y⟩
  simp only [coordinateTail, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    coordinateLabel_insertCoordinate]

private theorem measurable_coordinateLabel_insertCoordinate
    (hmeas : StoppingOverlapMeasurability) (i : Fin (m + 1)) {w : Point d → ℝ}
    (hw : Measurable w) {E : Set (Point d)} (hE : MeasurableSet E)
    (G : Finset (Rectangle d)) (P : Box (Fin (d i))) :
    Measurable (coordinateLabel volume (w ∘ insertCoordinate i) (insertCoordinate i ⁻¹' E)
      ((G.image fun J => J i).image cubeIco) (cubeIco P)) := by
  have hA : ∀ S ∈ (G.image fun J => J i).image cubeIco, MeasurableSet S := by
    intro S hS
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hS
    exact measurableSet_cubeIco Q
  exact hmeas _ _ hA (fun S hS =>
    measurable_setDensity_section (hw.comp (insertCoordinate i).measurable)
      (hE.preimage (insertCoordinate i).measurable) (hA S hS)) _

/-- Weighted Fubini on a half-open rectangle with the induced fibre densities. -/
theorem rectangleTailFubini (hmeas : StoppingOverlapMeasurability) (i : Fin (m + 1))
    {w : Point d → ℝ} (hw : Measurable w) {E : Set (Point d)} (hE : MeasurableSet E)
    (G : Finset (Rectangle d)) (I : Rectangle d) (n : ℕ) :
    weightedMeasure w ((E ∩ rectangleIco I) ∩ {x | n ≤ rectangleLabel w E G i (I i) x}) =
      ∫⁻ z in otherBlocksIco I i, sectionMeasure volume (w ∘ insertCoordinate i) z
        (sectionTail volume (w ∘ insertCoordinate i) (insertCoordinate i ⁻¹' E)
          ((G.image fun J => J i).image cubeIco) (cubeIco (I i)) n z) := by
  have hm := measurable_coordinateLabel_insertCoordinate hmeas i hw hE G (I i)
  have hlabel : Measurable (rectangleLabel w E G i (I i)) := by
    have hcomp : (rectangleLabel w E G i (I i) ∘ insertCoordinate i) =
        coordinateLabel volume (w ∘ insertCoordinate i) (insertCoordinate i ⁻¹' E)
          ((G.image fun J => J i).image cubeIco) (cubeIco (I i)) :=
      funext fun ⟨z, y⟩ => (coordinateLabel_insertCoordinate i w E G (I i) z y).symm
    rw [← hcomp] at hm
    exact (insertCoordinate i).measurable_comp_iff.1 hm
  exact (weightedProduct_preimage i w ((hE.inter (measurableSet_rectangleIco I)).inter
      (measurableSet_le measurable_const hlabel))).symm.trans
    (by rw [← coordinateTail_insertCoordinate]
        exact coordinateTailFubini (hw.comp (insertCoordinate i).measurable)
          (hE.preimage (insertCoordinate i).measurable) (measurableSet_otherBlocksIco I i)
          (measurableSet_cubeIco (I i)) hm n)

private theorem ae_sectionMeasure_isDensityMeasure (i : Fin (m + 1))
    {w : Point d → ℝ} (hw : Measurable w) (hweight : IsWeight w) :
    ∀ᵐ z ∂volume, IsDensityMeasure (sectionMeasure volume (w ∘ insertCoordinate i) z) := by
  have hf := (measurePreserving_insertCoordinate i).quasiMeasurePreserving.ae
    (ae_isDensityMeasure_fibreMeasure hw hweight i)
  filter_upwards [Measure.ae_ae_of_ae_prod hf] with z hz
  let _ : (ae (volume : Measure (Fin (d i) → ℝ))).NeBot := ae_neBot.2 (by
    intro hzero
    have hpos : 0 < volume (Set.univ : Set (Fin (d i) → ℝ)) :=
      isOpen_univ.measure_pos _ Set.univ_nonempty
    rw [hzero] at hpos
    simp at hpos)
  obtain ⟨y, hy⟩ := hz.exists
  simpa only [sectionMeasure_insertCoordinate i w z y] using hy

private theorem isLocallyFiniteMeasure_of_densityMeasure {k : ℕ}
    {ν : Measure (Fin k → ℝ)} (hν : IsDensityMeasure ν) : IsLocallyFiniteMeasure ν := by
  obtain ⟨v, -, hl, rfl⟩ := hν
  let _ : IsFiniteMeasureOnCompacts (volume.withDensity fun y => ENNReal.ofReal (v y)) :=
    ⟨fun S hS => by
      rw [withDensity_apply _ hS.measurableSet]
      exact (hl.integrableOn_isCompact hS).lintegral_lt_top⟩
  infer_instance

private theorem cubeIco_pos_of_densityMeasure {k : ℕ} {ν : Measure (Fin k → ℝ)}
    (hν : IsDensityMeasure ν) (P : Box (Fin k)) : 0 < ν (cubeIco P) := by
  have hac : ν ≪ volume := by
    obtain ⟨v, -, -, rfl⟩ := hν
    exact withDensity_absolutelyContinuous _ _
  have hae : cubeIco P =ᵐ[(volume : Measure (Fin k → ℝ))] (P : Set (Fin k → ℝ)) := by
    rw [cubeIco_eq_pi, Box.coe_eq_pi, volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm
  rw [measure_congr (hae.filter_mono hac.ae_le)]
  exact hν.box_pos P

private theorem sectionTailBound_rectangle (hstop : HalfOpenStoppingTail)
    (i : Fin (m + 1)) {w : Point d → ℝ} (hw : Measurable w) (hweight : IsWeight w)
    {E : Set (Point d)} (hE : MeasurableSet E)
    {D : ∀ j, HalfOpenGrid (d j)} {G : Finset (Rectangle d)}
    (hG : (↑G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D)
    {I : Rectangle d} (hI : I ∈ G) {n : ℕ} (hn : 1 ≤ n) :
    SectionTailBound volume volume (w ∘ insertCoordinate i) (insertCoordinate i ⁻¹' E)
      ((G.image fun J => J i).image cubeIco) (otherBlocksIco I i) (cubeIco (I i)) n := by
  have hA : ∀ P ∈ G.image (fun J => J i), ∃ l, P ∈ (D i).cubes l := by
    intro P hP
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hP
    exact hG hJ i
  have hP : I i ∈ G.image (fun J => J i) := Finset.mem_image_of_mem _ hI
  have hEm : MeasurableSet (insertCoordinate i ⁻¹' E) := hE.preimage (insertCoordinate i).measurable
  filter_upwards [ae_restrict_of_ae (ae_sectionMeasure_isDensityMeasure i hw hweight)] with z hz
  let _ := isLocallyFiniteMeasure_of_densityMeasure hz
  exact hstop (D i) _ _ (measurableSet_sectionAt hEm z).nullMeasurableSet _ hA
    (fun P _ => (cubeIco_pos_of_densityMeasure hz P).ne') hP n hn

/-- The stopping label on a half-open coordinate cube is measurable in the full point. -/
theorem measurable_rectangleLabel (hmeas : StoppingOverlapMeasurability)
    (i : Fin (m + 1)) {w : Point d → ℝ} (hw : Measurable w)
    {E : Set (Point d)} (hE : MeasurableSet E) (G : Finset (Rectangle d))
    (P : Box (Fin (d i))) :
    Measurable (rectangleLabel w E G i P) := by
  have h := measurable_coordinateLabel_insertCoordinate hmeas i hw hE G P
  apply (insertCoordinate i).measurable_comp_iff.1
  convert h using 1
  funext p
  exact (coordinateLabel_insertCoordinate i w E G P p.1 p.2).symm

/-- The two bounds for the integrated coordinate tail on the half-open rectangles. -/
theorem rectangleCoordinateTail (hmeas : StoppingOverlapMeasurability)
    (hstop : HalfOpenStoppingTail) (i : Fin (m + 1))
    {w : Point d → ℝ} (hw : Measurable w) (hweight : IsWeight w)
    {E : Set (Point d)} (hE : MeasurableSet E)
    {D : ∀ j, HalfOpenGrid (d j)} {G : Finset (Rectangle d)}
    (hG : (↑G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D)
    {I : Rectangle d} (hI : I ∈ G) {n : ℕ} (hn : 1 ≤ n) :
    weightedMeasure w ((E ∩ rectangleIco I) ∩ {x | n ≤ rectangleLabel w E G i (I i) x}) ≤
      ENNReal.ofReal (Density.κ ^ (n - 1)) *
        geometricMean (weightedMeasure w (rectangleIco I)) (weightedMeasure w (E ∩ rectangleIco I)) := by
  let e := insertCoordinate (d := d) i
  have hIco := measurableSet_rectangleIco I
  have hrect : weightedProduct volume volume (w ∘ e)
      (otherBlocksIco I i ×ˢ cubeIco (I i)) = weightedMeasure w (rectangleIco I) := by
    rw [← insertCoordinate_preimage_rectangleIco]
    exact weightedProduct_preimage i w hIco
  have hinter : weightedProduct volume volume (w ∘ e)
      (e ⁻¹' E ∩ otherBlocksIco I i ×ˢ cubeIco (I i)) = weightedMeasure w (E ∩ rectangleIco I) := by
    rw [← insertCoordinate_preimage_rectangleIco, ← Set.preimage_inter]
    exact weightedProduct_preimage i w (hE.inter hIco)
  have hfin : weightedMeasure w (rectangleIco I) ≠ ⊤ := by
    rw [Continuous.weightedMeasure_rectangleIco]
    exact weightedMeasure_rectangle_ne_top hweight.2 I
  have h := integratedCoordinateTail (hw.comp e.measurable) (hE.preimage e.measurable)
    (measurableSet_otherBlocksIco I i) (measurableSet_cubeIco (I i))
    (measurable_coordinateLabel_insertCoordinate hmeas i hw hE G (I i))
    (hrect.symm ▸ hfin) (sectionTailBound_rectangle hstop i hw hweight hE hG hI hn)
  dsimp only [IntegratedCoordinateTail] at h
  rw [hrect, hinter, coordinateTail_insertCoordinate] at h
  rwa [weightedProduct_preimage i w ((hE.inter hIco).inter (measurableSet_le measurable_const
    (measurable_rectangleLabel hmeas i hw hE G (I i))))] at h

/-- The common dimensional budget for every rectangle in the finite density subfamily. -/
theorem rectangleBudget (hmeas : StoppingOverlapMeasurability) (hstop : HalfOpenStoppingTail)
    (m : ℕ) : RectangleBudget m := by
  obtain ⟨C, hC, hclaim⟩ := commonBudgetLoss (m + 1)
  refine ⟨C, hC, fun K hK => ?_⟩
  obtain ⟨T, hT, hsmall, hloss⟩ := hclaim K hK
  refine ⟨T, hT, hsmall, fun d w hw hweight E hE D G hG hdensity I hI => ?_⟩
  apply hloss (Point d) (weightedMeasure w) (E ∩ rectangleIco I)
    (fun i => rectangleLabel w E G i (I i))
  intro i n hn
  have htail := rectangleCoordinateTail hmeas hstop i hw hweight hE hG hI hn
  rw [ENNReal.ofReal_mul (pow_nonneg κ_nonneg _), mul_assoc]
  exact htail.trans (mul_le_mul_right (geometricMean_le_of_density (hdensity I hI)) _)

end
end Zygmund.HalfOpen.Fibre
