module

public import Zygmund.FixedFamily.ProductFactors.Powers
import Zygmund.DependentSides.IndependentFactors.Dilations
public import Zygmund.FixedFamily.Implications.FullGridStrong

open MeasureTheory
open scoped ENNReal

namespace Zygmund.HalfOpen.FullGrid

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Factors.Powers
open Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper

/-- The full dyadic grid is the product of the full grid in the first
coordinate blocks and the full grid in the last block. -/
private theorem productFullGrid {n : ℕ} {d : Fin (n + 1) → ℕ}
    (D : ∀ i, CubeGrid (d i)) :
    productFamily (gridRectangles (fun i : Fin n => D i.castSucc))
        (allGridCubes (D (Fin.last n))) = gridRectangles D := by
  ext R
  constructor
  · intro hR i
    induction i using Fin.lastCases with
    | last => exact hR.2
    | cast i => exact hR.1 i
  · intro hR
    exact ⟨fun i => hR i.castSucc, hR (Fin.last n)⟩

/-- Adjoining the last dyadic factor and applying the endpoint-to-strong
estimate at `p = 2` gives the weighted full-grid bound for uniform
rectangular slice weights. -/
public theorem fullGridL2ByIndependentFactor {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ∀ i, CubeGrid (d i)) (w : Point d → ℝ),
      IsWeight w → _root_.Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight (Fin.last n) s A w →
      StrongBound (weightedMeasure w) rectangle (gridRectangles D) 2 C := by
  obtain ⟨B, hB⟩ := independentFactor_weightedStrong_of_dims hn d hd s A 1 n hs
    (by positivity)
  let C := B * ((2 : ℝ) / (2 - 1)) ^ ((n : ℝ) + 1)
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun D w hw hslice => ?_⟩
  let D' := fun i : Fin n => D i.castSucc
  have hbase : StrongEstimate volume rectangle (gridRectangles D') n 1 := by
    intro p hp _
    rw [one_mul, Real.rpow_natCast]
    exact _root_.Zygmund.DyadicFamilies.LabelCounting.maximalBound_volume_gridRectangles hn
      (fun i => hd i.castSucc) D' hp
  have htwo := (hB D (gridRectangles D') le_rfl hbase w hw hslice).2 2 one_lt_two
  rw [productFullGrid D] at htwo
  intro f hf
  exact (htwo f hf).trans (mul_le_mul'
    (ENNReal.ofReal_le_ofReal (le_max_left C 1)) le_rfl)

/-- The independent-factor proof gives the same `L²` estimate on the
prescribed half-open dyadic grids. -/
public theorem fullGridL2ByIndependentFactorIco {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ∀ i, HalfOpenGrid (d i)) (w : Point d → ℝ),
      IsWeight w → _root_.Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight (Fin.last n) s A w →
      StrongBound (weightedMeasure w) rectangleIco (halfOpenGridRectangles D) 2 C := by
  obtain ⟨C, hC, h⟩ := fullGridL2ByIndependentFactor hn d hd (A := A) hs
  refine ⟨C, hC, fun D w hw hslice => ?_⟩
  let D' := fun i => (D i).toCubeGrid
  exact (_root_.Zygmund.DyadicFamilies.EstimateImplications.strongBound_rectangleIco_iff
    (withDensity_absolutelyContinuous _ _) (Weighted.gridRectangles_countable D')).mpr
    (h D' w hw hslice)

private theorem permRect_image_gridRectangles {n : ℕ} {d : Fin (n + 1) → ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (D : ∀ i, CubeGrid (d i)) :
    _root_.Zygmund.DyadicFamilies.Slicing.permRect σ '' gridRectangles D =
      gridRectangles (_root_.Zygmund.DyadicFamilies.Slicing.permGrid σ D) := by
  ext R
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact _root_.Zygmund.DyadicFamilies.Slicing.permRect_mem_gridRectangles σ hS
  · intro hR
    obtain ⟨S, rfl⟩ := _root_.Zygmund.DyadicFamilies.HalfOpen.Uncoupled.permRect_surjective σ R
    exact ⟨S, fun i => by
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact hR j, rfl⟩

/-- The last-factor estimate gives the full-grid estimate for every distinguished
block, with one constant at fixed total dimension. -/
public theorem fullGridL2ByIndependentFactorUniform {n : ℕ} (hn : 1 ≤ n)
    (totalDim : ℕ) {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
      ∑ i, d i = totalDim → ∀ j (D : ∀ i, CubeGrid (d i)) (w : Point d → ℝ),
        IsWeight w → _root_.Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight j s A w →
        StrongBound (weightedMeasure w) rectangle (gridRectangles D) 2 C := by
  let P (d : Fin (n + 1) → ℕ) (C : ℝ) :=
    ∀ (D : ∀ i, CubeGrid (d i)) (w : Point d → ℝ),
      IsWeight w → _root_.Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight (Fin.last n) s A w →
      StrongBound (weightedMeasure w) rectangle (gridRectangles D) 2 C
  obtain ⟨C, hC⟩ := _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims totalDim P
    (fun _ B B' hBB' h D w hw hslice f hf =>
      (h D w hw hslice f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hBB') le_rfl))
    (fun d hd => by
      obtain ⟨B, _, hB⟩ := fullGridL2ByIndependentFactor hn d hd (A := A) hs
      exact ⟨B, hB⟩)
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun d hd hsum j D w hw hslice f hf => ?_⟩
  obtain ⟨σ, hσl, hσ⟩ := _root_.Zygmund.DyadicFamilies.Slicing.exists_perm_last j
  subst j
  have hsum' : ∑ i, d (σ i) = totalDim := (Equiv.sum_comp σ d).trans hsum
  have h := hC (fun i => d (σ i)) (fun i => hd (σ i)) hsum'
    (_root_.Zygmund.DyadicFamilies.Slicing.permGrid σ D) (w ∘ (_root_.Zygmund.DyadicFamilies.Slicing.permPoint σ).symm)
    (_root_.Zygmund.DyadicFamilies.Slicing.isWeight_comp_permPoint_symm σ hw)
    (_root_.Zygmund.DyadicFamilies.Slicing.sliceCoordinateWeight_perm σ hσ hslice)
  rw [_root_.Zygmund.DyadicFamilies.Slicing.weightedMeasure_comp_permPoint_symm,
    ← permRect_image_gridRectangles σ D] at h
  let e := _root_.Zygmund.DyadicFamilies.Slicing.permPoint (d := d) σ
  have hfcomp : (f ∘ e.symm) ∘ e = f := by
    funext x
    simp
  have he : MeasurePreserving e (weightedMeasure w) ((weightedMeasure w).map e) :=
    ⟨e.measurable, rfl⟩
  have hf' : AEMeasurable (f ∘ e.symm) ((weightedMeasure w).map e) :=
    hf.comp_quasiMeasurePreserving (MeasurePreserving.symm e he).quasiMeasurePreserving
  have ht := h (f ∘ e.symm) hf'
  rw [e.measurableEmbedding.eLpNorm_map_measure, e.measurableEmbedding.eLpNorm_map_measure,
    hfcomp] at ht
  have hmax : setAverageMaximal ((weightedMeasure w).map e) rectangle
        (_root_.Zygmund.DyadicFamilies.Slicing.permRect σ '' gridRectangles D) (f ∘ e.symm) ∘ e =
      setAverageMaximal (weightedMeasure w) rectangle (gridRectangles D) f := by
    funext x
    exact _root_.Zygmund.DyadicFamilies.Slicing.setAverageMaximal_map_permPoint σ _ _ f x
  rw [hmax] at ht
  exact ht.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C 1)) le_rfl)

/-- The uniform estimate for every distinguished block also holds for the
prescribed half-open grids. -/
public theorem fullGridL2ByIndependentFactorUniformIco {n : ℕ} (hn : 1 ≤ n)
    (totalDim : ℕ) {s A : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
      ∑ i, d i = totalDim → ∀ j (D : ∀ i, HalfOpenGrid (d i)) (w : Point d → ℝ),
        IsWeight w → _root_.Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight j s A w →
        StrongBound (weightedMeasure w) rectangleIco (halfOpenGridRectangles D) 2 C := by
  obtain ⟨C, hC, h⟩ := fullGridL2ByIndependentFactorUniform hn totalDim (A := A) hs
  refine ⟨C, hC, fun d hd hsum j D w hw hslice => ?_⟩
  let D' := fun i => (D i).toCubeGrid
  exact (_root_.Zygmund.DyadicFamilies.EstimateImplications.strongBound_rectangleIco_iff
    (withDensity_absolutelyContinuous _ _) (Weighted.gridRectangles_countable D')).mpr
    (h d hd hsum j D' w hw hslice)

end Zygmund.HalfOpen.FullGrid
