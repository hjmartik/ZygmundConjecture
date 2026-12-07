module

public import Zygmund.MartingaleProjection.HalfOpen.Averaging
public import Zygmund.DyadicGeometry.Flatten
import Zygmund.MartingaleProjection.HalfOpen.Reflection
import Zygmund.MartingaleProjection.HalfOpen.Family
import Zygmund.Relabelling.PairedChildren
import Zygmund.MaximalEstimates.Dyadic.ProjectedEstimates

open BoxIntegral MeasureTheory Set
open scoped ENNReal

namespace Zygmund.HalfOpen.Projection

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
open Zygmund.DyadicFamilies (cubeIco_subset_iff)
open Zygmund.DyadicFamilies.Maximal Zygmund.DyadicFamilies.HalfOpen.Measures

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The averaging rectangles add no removed differences. An
averaging rectangle contained in an original rectangle shares a coordinate
cube with it. -/
public theorem averagingGeometryIco (hm : 2 ≤ m) (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ)
    (hF : FiniteSettingIco D I k f) (G : Set (Rectangle d))
    (hG : G ⊆ finiteRectangles D I k) :
    let B := averagingRectangles D I k G
    removedRectangles D I k (G ∪ B) = removedRectangles D I k G ∧
    projectionIco D I k (G ∪ B) f = projectionIco D I k G f ∧
    ∀ R ∈ B, ∀ S ∈ G, (∀ i, cubeIco (R i) ⊆ cubeIco (S i)) → ∃ i, R i = S i := by
  intro B
  have hremoved : removedRectangles D I k (G ∪ B) = removedRectangles D I k G := by
    apply Set.Subset.antisymm
    · rintro L ⟨hL, R, hR, hLR⟩
      rcases hR with hRG | hRB
      · exact ⟨hL, R, hRG, hLR⟩
      · have hRi : ∀ i, R i ∈ interiorCubes (D i) (I i) k := by
          intro i
          obtain ⟨⟨l, hl, hLD⟩, _⟩ := hL i
          obtain ⟨⟨r, _, hRD⟩, hRI⟩ := hRB.1 i
          have hlr := (D i).exponent_le_of_le (hd i) hLD hRD (Box.coe_subset_coe.mp (hLR i))
          exact ⟨⟨r, hl.trans_le hlr, hRD⟩, hRI⟩
        obtain ⟨S, hS, hRS⟩ := averagingContainment m hm d hd D I k hF.top G hG R hRB hRi
        exact ⟨hL, S, hS, fun i => (hLR i).trans (hRS i)⟩
    · rintro L ⟨hL, R, hRG, hLR⟩
      exact ⟨hL, R, Or.inl hRG, hLR⟩
  refine ⟨hremoved, ?_, ?_⟩
  · change (fun x => f x - ∑' L : removedRectangles D I k (G ∪ B), fullDifferenceIco L.1 f x) =
      (fun x => f x - ∑' L : removedRectangles D I k G, fullDifferenceIco L.1 f x)
    rw [hremoved]
  · intro R hRB S hSG hRS
    exact averaging_exclusion D I k G R hRB S hSG fun i =>
      Box.coe_subset_coe.mpr (cubeIco_subset_iff.mp (hRS i))

/-- The ordinary maximal function on a half-open family in grouped coordinates. -/
@[expose] public def productMaximalIco (H : Set (Rectangle d))
    (f : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  ⨆ R ∈ H, ⨆ (_ : x ∈ productRectangleIco R),
    (∫⁻ y in productRectangleIco R, ENNReal.ofReal |f y| ∂volume) /
      volume (productRectangleIco R)

/-- Grouping coordinates leaves each half-open rectangle average and the maximal
function unchanged. -/
public theorem productMaximalIco_eq_maximalIco (H : Set (Rectangle d))
    (f : ProductPoint d → ℝ) (x : ProductPoint d) :
    productMaximalIco H f x =
      maximalIco H (f ∘ (_root_.Zygmund.Dyadic.Geometry.flattenCoordinates d).symm) (_root_.Zygmund.Dyadic.Geometry.flattenCoordinates d x) := by
  let e := _root_.Zygmund.Dyadic.Geometry.flattenCoordinates d
  have he : MeasurePreserving e volume volume := _root_.Zygmund.Dyadic.Geometry.volume_preserving_flattenCoordinates d
  have hpre (R : Rectangle d) : e ⁻¹' rectangleIco R = productRectangleIco R := by
    ext y
    simp only [mem_preimage, rectangleIco, productRectangleIco, cubeIco, mem_ofPred_eq,
      e, _root_.Zygmund.Dyadic.Geometry.flattenCoordinates_apply]
  unfold productMaximalIco maximalIco
  refine iSup_congr fun R => iSup_congr fun _ => iSup_congr_Prop ?_ fun _ => ?_
  · change x ∈ productRectangleIco R ↔ x ∈ e ⁻¹' rectangleIco R
    rw [hpre]
  · have hint : (∫⁻ y in productRectangleIco R, ENNReal.ofReal |f y| ∂volume) =
        ∫⁻ y in rectangleIco R, ENNReal.ofReal |(f ∘ e.symm) y| ∂volume := by
      have h := he.setLIntegral_comp_preimage_emb e.measurableEmbedding
        (fun y => ENNReal.ofReal |(f ∘ e.symm) y|) (rectangleIco R)
      simpa only [hpre, Function.comp_apply, MeasurableEquiv.symm_apply_apply] using h
    have hvol : volume (productRectangleIco R) = volume (rectangleIco R) := by
      rw [← hpre, ← e.measurableEmbedding.map_apply, he.map_eq]
    rw [hint, hvol]

/-- The signed maximal function takes the absolute value after each
half-open rectangle average. -/
@[expose] public def familySignedMaximalIco (H : Set (Rectangle d))
    (f : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  ⨆ R ∈ H, ⨆ (_ : x ∈ productRectangleIco R), ENNReal.ofReal |fullAverageIco R f x|

/-- On the averaging rectangles the projection preserves the input averages.
Consequently the ordinary maximal function of the input is the signed
maximal function of the projection there, which the enlarged family dominates. -/
public theorem auxiliaryMaximalControlIco (hm : 2 ≤ m) (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ) (hF : FiniteSettingIco D I k f)
    (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k) :
    let B := averagingRectangles D I k G
    let F := projectionIco D I k G f
    productMaximalIco B f = familySignedMaximalIco B F ∧
    familySignedMaximalIco B F ≤ familySignedMaximalIco (G ∪ B) F := by
  intro B F
  obtain ⟨hF', _, _, hmem, hpart⟩ := finiteProjectionReflection D hD I k f hF G hG
  have hB := averagingFamilyReflection D hD I k G
  have hneg : MeasurePreserving (Neg.neg : ProductPoint d → ProductPoint d) volume volume :=
    volume_preserving_pi (f := fun _ => Neg.neg) fun _ => Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : ProductPoint d → ProductPoint d) :=
    (MeasurableEquiv.neg (ProductPoint d)).measurableEmbedding
  constructor
  · funext x
    unfold productMaximalIco familySignedMaximalIco
    refine iSup_congr fun R => iSup_congr fun hR => iSup_congr fun hx => ?_
    have hR' : reflectRect R ∈
        averagingRectangles (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k (reflectRect '' G) :=
      hB ▸ (show reflectRect R ∈ reflectRect '' B from ⟨R, hR, rfl⟩)
    have hpre : Neg.neg ⁻¹' productRectangle (reflectRect R) = productRectangleIco R := by
      ext y
      exact (hmem R y).symm
    have hint : (∫⁻ y in productRectangleIco R, ENNReal.ofReal |f y| ∂volume) =
        ∫⁻ y in productRectangle (reflectRect R), ENNReal.ofReal |f (-y)| ∂volume := by
      have h := hneg.setLIntegral_comp_preimage_emb hemb
        (fun y => ENNReal.ofReal |f (-y)|) (productRectangle (reflectRect R))
      simpa only [hpre, neg_neg] using h
    have hvol : volume (productRectangleIco R) = volume (productRectangle (reflectRect R)) := by
      rw [← hpre, ← hemb.map_apply, hneg.map_eq]
    have havg : fullAverageIco R f x =
        fullAverage (reflectRect R) (fun y => f (-y)) (-x) :=
      hpart Finset.univ R f x
    rw [hint, hvol, lintegral_average_eq_fullAverage hF' hR'.1 ((hmem R x).mp hx), ← havg,
      averagingRectanglePreservationIco hm hd D hD I k f hF G hG R hR]
  · intro x
    unfold familySignedMaximalIco
    exact biSup_mono fun R hR => Or.inr hR

end

end Zygmund.HalfOpen.Projection
