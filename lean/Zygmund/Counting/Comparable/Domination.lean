module

public import Zygmund.Counting.Comparable.CompetitorIntersections
public import Zygmund.Counting.Shadow.HalfOpen
import Zygmund.FixedFamily.Selection
import Zygmund.FixedFamily.Forward
import Zygmund.Counting.FiniteFamilies.LocalOverlap

open MeasureTheory Set
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.HalfOpen.Density

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.LabelCounting (block fibreMeasure fibreSet exists_signedRho sum_indicator_eq_card)
open Zygmund.HalfOpen.RectangularShadow

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The points of `E ∩ I` where at least `n` other members through the point
have labels greater than or equal to the label of `I` in every coordinate. -/
def comparableLabelSet (w : Point d → ℝ) (E : Set (Point d)) (G H : Finset (Rectangle d))
    (I : Rectangle d) (n : ℕ) : Set (Point d) :=
  {x ∈ E ∩ rectangleIco I |
    n ≤ (H.filter fun J => x ∈ rectangleIco J ∧ ∀ i,
      let A := (G.image fun P => P i).image cubeIco
      let ρ := setDensity (fibreMeasure w i x) (fibreSet E i x)
      stoppingOverlap A ρ (cubeIco (I i)) (block x i) ≤
        stoppingOverlap A ρ (cubeIco (J i)) (block x i)).card}

/-- The pointwise application of the stopping construction, including the
positive finite measure of each projected cube. -/
def FibreStoppingForests (w : Point d → ℝ) (E : Set (Point d))
    (G : Finset (Rectangle d)) (x : Point d) : Prop :=
  ∀ i : Fin m,
    let A := (G.image fun P => P i).image cubeIco
    let ν := fibreMeasure w i x
    StoppingForest A (setDensity ν (fibreSet E i x)) ∧
      ∀ P ∈ A, 0 < ν P ∧ ν P ≠ ⊤

/-- The stopping-parent condition gives all density comparisons in the
half-open shadow theorem. -/
theorem ae_comparableLabelSet_le_goodSet {w : Point d → ℝ} {E : Set (Point d)}
    {D : ∀ i, HalfOpenGrid (d i)} {G H : Finset (Rectangle d)} {I : Rectangle d} {n : ℕ}
    (hG : (G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D) (hI : I ∈ G)
    (hH : H ⊆ G.erase I) (hn : 1 ≤ n)
    (hTrees : ∀ᵐ x ∂weightedMeasure w, x ∈ rectangleIco I → FibreStoppingForests w E G x) :
    ∀ᵐ x ∂weightedMeasure w,
      x ∈ comparableLabelSet w E G H I n →
        x ∈ densityGoodSetIco w I (E ∩ rectangleIco I) (competitorIntersections I H n) := by
  filter_upwards [hTrees] with x hxTrees hx
  obtain ⟨hxI, hxCount⟩ := hx
  have hForest := hxTrees hxI.2
  obtain ⟨W, R, hWX, hWCard, _, hxR, hR, hCoord⟩ :=
    comparableIntersection D G H I x E (fun i => fibreMeasure w i x) hG hI hH hxI
      (fun i => (hForest i).1) n hn hxCount
  have hWH : W ⊆ H := fun J hJ => (Finset.mem_filter.1 (hWX hJ)).1
  refine ⟨hxI, R, ⟨⟨x, hxR⟩, W, hWH, hWCard, hR⟩, hxR, fun i => ?_⟩
  obtain ⟨hMemR, _, _, _, hLe, hLocR, hLocI⟩ := hCoord i
  have hMemI : cubeIco (I i) ∈ (G.image fun P => P i).image cubeIco :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hI)
  have hRμ := (hForest i).2 _ hMemR
  have hIμ := (hForest i).2 _ hMemI
  rw [← ofReal_setDensity_eq_div _ _ _ hRμ.1 hRμ.2,
      ← ofReal_setDensity_eq_div _ _ _ hIμ.1 hIμ.2, hLocR, hLocI]
  exact (ENNReal.ofReal_le_ofReal hLe).trans_eq (by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num)

/-- The overlap superlevel set is the half-open shadow of the competitor intersections. -/
theorem competitorIntersections_setShadow {D : ∀ i, HalfOpenGrid (d i)}
    {I : Rectangle d} {H : Finset (Rectangle d)} {n : ℕ}
    (hn : 1 ≤ n) (hI : I ∈ halfOpenGridRectangles D)
    (hH : (H : Set (Rectangle d)) ⊆ halfOpenGridRectangles D) :
    setShadow rectangleIco (competitorIntersections I H n) =
      rectangleIco I ∩ {x | (n : ℝ≥0∞) ≤ setOverlap rectangleIco (H : Set (Rectangle d)) x} := by
  unfold setShadow
  rw [iUnion_subtype, competitorIntersectionShadow D I H n hn hI hH]
  congr 1
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, setOverlap_coe_finset, sum_indicator_eq_card]
  exact_mod_cast Iff.rfl

/-- The quantitative label-domination bound and its quarter-mass consequence.
The constants depend only on the dimensions and the bound on the rectangular
weight characteristic. The stopping forests and the positive finite cube
masses are supplied on almost every fibre of the top rectangle. -/
theorem labelDomination (d : Fin m → ℕ) (hm : 1 ≤ m) (hd : ∀ i, 0 < d i)
    {s A : ℝ} (hs : 1 < s) :
    ∃ B δ ρ : ℝ, 1 ≤ B ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < ρ ∧ ρ < 1 / 2 ∧
      4 * (m : ℝ) * B * ρ ^ (δ / m) ≤ 1 / 4 ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G H : Finset (Rectangle d)) (I : Rectangle d)
        (E : Set (Point d)) (n : ℕ),
        1 ≤ n → NullMeasurableSet E volume →
        (G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D → I ∈ G → H ⊆ G.erase I →
        (∀ᵐ x ∂weightedMeasure w, x ∈ rectangleIco I → FibreStoppingForests w E G x) →
        let X := comparableLabelSet w E G H I n
        let U := rectangleIco I ∩
          {x | (n : ℝ≥0∞) ≤ setOverlap rectangleIco (H : Set (Rectangle d)) x}
        weightedMeasure w X ≤ ENNReal.ofReal (4 * (m : ℝ) * B) *
          (volume U / volume (rectangleIco I)) ^ (δ / m) *
          weightedMeasure w (E ∩ rectangleIco I) ∧
        (volume U ≤ ENNReal.ofReal ρ * volume (rectangleIco I) →
          weightedMeasure w X ≤ ENNReal.ofReal (1 / 4) * weightedMeasure w (E ∩ rectangleIco I)) := by
  obtain ⟨B, δ, hB, hδ, hδ1, hShadow⟩ := densityShadow_halfOpen d hm hd hs (A := A)
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.zero_lt_of_lt hm
  have hC : 0 < 4 * (m : ℝ) * B := by positivity
  obtain ⟨ρ, hρ, hρhalf, hSmall⟩ :=
    exists_signedRho hC hδ (k := (m : ℝ) / 2) (by positivity)
  rw [show 2 * ((m : ℝ) / 2) = m by ring] at hSmall
  refine ⟨B, δ, ρ, hB, hδ, hδ1, hρ, hρhalf, hSmall, ?_⟩
  intro w hw hchar D G H I E n hn hE hG hI hH hTrees X U
  have hID := hG hI
  have hHD : (H : Set (Rectangle d)) ⊆ halfOpenGridRectangles D :=
    fun J hJ => hG (Finset.mem_erase.1 (hH hJ)).2
  let F := E ∩ rectangleIco I
  let J := competitorIntersections I H n
  have hF : NullMeasurableSet F volume :=
    hE.inter (measurableSet_rectangleIco I).nullMeasurableSet
  have hUpper := hShadow w hw hchar D I hID F hF inter_subset_right J
    (fun _ hR => competitorIntersection_admissible hID hHD hR)
  rw [competitorIntersections_setShadow hn hID hHD] at hUpper
  have hEstimate := (measure_mono_ae (ae_comparableLabelSet_le_goodSet hG hI hH hn hTrees)).trans hUpper
  refine ⟨hEstimate, fun hVol => hEstimate.trans ?_⟩
  have hRatio : volume U / volume (rectangleIco I) ≤ ENNReal.ofReal ρ :=
    ENNReal.div_le_of_le_mul hVol
  have hExp : 0 ≤ δ / (m : ℝ) := by positivity
  refine mul_le_mul' ?_ le_rfl
  calc
    ENNReal.ofReal (4 * (m : ℝ) * B) * (volume U / volume (rectangleIco I)) ^ (δ / m) ≤
        ENNReal.ofReal (4 * (m : ℝ) * B) * ENNReal.ofReal ρ ^ (δ / m) :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hRatio hExp)
    _ = ENNReal.ofReal (4 * (m : ℝ) * B * ρ ^ (δ / m)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hρ.le hExp, ← ENNReal.ofReal_mul hC.le]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hSmall

end
end Zygmund.HalfOpen.Density
