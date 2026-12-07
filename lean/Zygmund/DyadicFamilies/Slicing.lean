module

public import Zygmund.Counting.Principle
import Zygmund.FixedFamily.SparseOverlap.SlicingOverlap
import Zygmund.MaximalEstimates.Dyadic.SquareFunctions
import Zygmund.ChangeOfMeasure.MeasureBoundary
import Zygmund.Weights.Specification.AverageAndSparsityIdentities
import Zygmund.Measures.Weighted
import Zygmund.Continuous.ZygmundEstimates
import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds

/-! # Dyadic and continuous endpoint bounds by slicing

On each slice the weighted maximal estimate controls the overlap of finite
sparse families. The exhaustion argument extends this to the countable
family before the distinguished coordinate is integrated.
-/

open MeasureTheory
open scoped ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies Zygmund.DyadicFamilies.HalfOpen
open Zygmund.DyadicFamilies.FixedFamily (EndpointEstimate)

namespace Zygmund.WeightedFamilies

private theorem slicingEndpoint : _root_.Zygmund.DyadicFamilies.Slicing.SlicingEndpoint := by
  apply _root_.Zygmund.DyadicFamilies.Slicing.slicingEndpoint_of_rectangularEstimates Measures.selection
    Measures.rectangularDensity Maximal.weightedFullGridMaximal
  intro m d hm hd s hs A
  obtain ⟨C, c, _, hc, h⟩ := Exhaustion.Applications.weightedOverlapOfWeightedMaximal
    Measures.weightedMaximal m (∑ i, d i) hm s hs A
  exact ⟨C, c, hc, h d hd rfl⟩

/-- The pointwise positive representative preserves the slice weight condition. -/
public theorem sliceWeight_positiveRepresentative {n : ℕ} {d : Fin (n+1) → ℕ}
    {w : Point d → ℝ} {j : Fin (n+1)} {s A : ℝ} (hw : ∀ᵐ x ∂volume, 0 < w x)
    (hs : _root_.Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight j s A w) :
    _root_.Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight j s A (positiveRepresentative w) := by
  let d' := fun i : Fin n => d (j.succAbove i)
  let f := fun p : (Fin (d j) → ℝ) × (∀ i, Fin (d' i) → ℝ) =>
    _root_.Zygmund.Dyadic.Geometry.flattenCoordinates d (Maximal.insertBlock j p.swap)
  have hf : MeasurePreserving f volume volume :=
    (_root_.Zygmund.Dyadic.Geometry.volume_preserving_flattenCoordinates d).comp
      ((Maximal.measurePreserving_insertBlock j).comp Measure.measurePreserving_swap)
  have he := hf.quasiMeasurePreserving.ae
    (p := fun x => positiveRepresentative w x = w x) (positiveRepresentative_ae_eq hw)
  have hslices := Measure.ae_ae_of_ae_prod he
  filter_upwards [hs, hslices] with t ht heq
  have hflat := (_root_.Zygmund.Dyadic.Geometry.volume_preserving_flattenCoordinates d').symm
  have he' := hflat.quasiMeasurePreserving.ae heq
  have hident (x : Point d') :
      f (t, (_root_.Zygmund.Dyadic.Geometry.flattenCoordinates d').symm x) = _root_.Zygmund.DyadicFamilies.Slicing.insertBlock j x t := by
    funext l
    obtain ⟨⟨i,k⟩, rfl⟩ := (finSigmaFinEquiv (n := d)).surjective l
    rw [show f _ _ = _ from _root_.Zygmund.Dyadic.Geometry.flattenCoordinates_apply _ _ _ _]
    rw [Maximal.insertBlock_apply]
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨i, rfl⟩
    · rw [Fin.insertNth_apply_same, _root_.Zygmund.DyadicFamilies.Slicing.insertBlock_self]
      rfl
    · rw [Fin.insertNth_apply_succAbove, _root_.Zygmund.DyadicFamilies.Slicing.insertBlock_succAbove]
      exact _root_.Zygmund.DyadicFamilies.Continuous.flattenCoordinates_symm_apply d' x i k
  have hs' : (fun x => positiveRepresentative w (_root_.Zygmund.DyadicFamilies.Slicing.insertBlock j x t)) =ᵐ[volume]
      fun x => w (_root_.Zygmund.DyadicFamilies.Slicing.insertBlock j x t) := by
    filter_upwards [he'] with x hx
    change positiveRepresentative w (f (t, (_root_.Zygmund.Dyadic.Geometry.flattenCoordinates d').symm x)) = _ at hx
    rwa [hident] at hx
  rw [rectangularCharacteristic_congr_ae s hs']
  exact ht

/-- The weighted dyadic Zygmund endpoint on half-open grids, uniformly over the distinguished
coordinate and all positive block dimensions of fixed sum. -/
public theorem singletonEndpoint_uniform {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ (d : Fin (n+1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ (j : Fin (n+1)) (D : ∀ i, HalfOpenGrid (d i)) (w : Point d → ℝ),
      (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      _root_.Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight j s A w →
      ∀ E ⊆ halfOpenGridRectangles D,
        (SignedWeaklyIncomparable E {j} ∨ SignedWeaklyIncomparable E {j}ᶜ) →
        EndpointEstimate (weightedMeasure w) rectangleIco E ((n : ℝ) - 1) C := by
  obtain ⟨C, hC⟩ := slicingEndpoint n hn N s A hs
  refine ⟨C, fun d hd hN j D w hw hloc hslice E hE hsign => ?_⟩
  apply (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_rectangleIco_iff_of_grid
    (D := fun i => (D i).toCubeGrid) hE w).2
  rw [← weightedMeasure_congr_ae (positiveRepresentative_ae_eq hw)]
  exact endpointEstimate_of_logEndpointBound (n := n) (by omega)
    (hC d hd hN j (fun i => (D i).toCubeGrid) _ (isWeight_positiveRepresentative hw hloc)
      (sliceWeight_positiveRepresentative hw hslice) E hE (slicing_signed_of_singleton hsign))

/-- The sparse overlap under the slice condition for half-open sparse families, with the weight hypothesis
only on slices complementary to the distinguished coordinate. -/
public theorem singletonSparse_uniform {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (s A : ℝ) (hs : 1 < s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (d : Fin (n+1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ (j : Fin (n+1)) (D : ∀ i, HalfOpenGrid (d i)) (w : Point d → ℝ),
      (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      _root_.Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight j s A w →
      ∀ E ⊆ halfOpenGridRectangles D,
        (SignedWeaklyIncomparable E {j} ∨ SignedWeaklyIncomparable E {j}ᶜ) →
      ∀ G ⊆ E, ∀ η : ℝ, 0 < η → η ≤ 1 → FixedFamily.SetSparse (weightedMeasure w) rectangleIco η G →
        (∫⁻ x in FixedFamily.setShadow rectangleIco G, _root_.Zygmund.RectangleGeometry.exp (ENNReal.ofReal c *
          (ENNReal.ofReal η * FixedFamily.setOverlap rectangleIco G x) ^ (1 / (n : ℝ)))
          ∂weightedMeasure w) ≤ ENNReal.ofReal C * weightedMeasure w (FixedFamily.setShadow rectangleIco G) := by
  obtain ⟨c, C, hc, hC, h⟩ := Exhaustion.Applications.sparseOverlapBySlicing n hn N s A hs
  refine ⟨c, C, hc, hC, fun d hd hN j D w hw hloc hslice E hE hsign G hG η hη hη₁ hsp => ?_⟩
  have hct := (Weighted.gridRectangles_countable (fun i => (D i).toCubeGrid)).mono (hG.trans hE)
  have hac := _root_.Zygmund.DyadicFamilies.Continuous.weightedMeasure_absolutelyContinuous w
  have hbound := h d hd hN j (fun i => (D i).toCubeGrid) _ (isWeight_positiveRepresentative hw hloc)
    (sliceWeight_positiveRepresentative hw hslice) E hE (slicing_signed_of_singleton hsign)
    G hG η hη hη₁
  rw [weightedMeasure_congr_ae (positiveRepresentative_ae_eq hw)] at hbound
  rw [_root_.Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.lintegral_setOverlap_rectangleIco_eq hac hct
    (fun t => _root_.Zygmund.RectangleGeometry.exp (ENNReal.ofReal c * (ENNReal.ofReal η * t) ^ (1 / (n : ℝ)))),
    measure_congr (_root_.Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.setShadow_rectangleIco_ae_eq hac hct), one_div]
  exact hbound (_root_.Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.measureSparse_of_setSparse_rectangleIco hac hsp)

/-- The dyadic endpoint by slicing on half-open rectangles. Either orientation of the singleton
sign group gives the same endpoint. -/
public theorem dyadicEndpoint_slicing_uniform {n : ℕ} (hn : 2 ≤ n) (N : ℕ) : ∃ C : ℝ,
      ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      ∀ j : Fin (n + 1),
        (SignedWeaklyIncomparable G {j} ∨ SignedWeaklyIncomparable G {j}ᶜ) →
        EndpointEstimate volume rectangleIco G ((n : ℝ) - 1) C := by
  obtain ⟨C, hC⟩ := singletonEndpoint_uniform hn N 2 1 one_lt_two
  refine ⟨C, fun d hd hN D G hG j hj => ?_⟩
  have hslice : _root_.Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight j 2 1 (fun _ : Point d => (1 : ℝ)) :=
    Filter.Eventually.of_forall fun _ => rectangularCharacteristic_one_le_ofReal_one
  simpa only [Weighted.weightedMeasure_one] using hC d hd hN j D (fun _ => 1)
    (Filter.Eventually.of_forall fun _ => zero_lt_one) Weighted.isWeight_one.2 hslice G hG hj

/-- The dyadic Zygmund endpoint is the last-coordinate case of the dyadic slicing estimate. -/
public theorem dyadicZygmundEndpoint_uniform {n : ℕ} (hn : 2 ≤ n) (N : ℕ) : ∃ C : ℝ,
      ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      SignedWeaklyIncomparable G {Fin.last n}ᶜ →
        EndpointEstimate volume rectangleIco G ((n : ℝ) - 1) C := by
  obtain ⟨C, hC⟩ := dyadicEndpoint_slicing_uniform hn N
  exact ⟨C, fun d hd hN D G hG h => hC d hd hN D G hG (Fin.last n) (Or.inr h)⟩

/-- The dyadic endpoint by slicing on half-open rectangles. Either orientation of the singleton
sign group gives the same endpoint. -/
public theorem dyadicEndpoint_slicing {n : ℕ} (d : Fin (n + 1) → ℕ) (hn : 2 ≤ n)
    (hd : ∀ i, 0 < d i) : ∃ C : ℝ,
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      ∀ j : Fin (n + 1),
        (SignedWeaklyIncomparable G {j} ∨ SignedWeaklyIncomparable G {j}ᶜ) →
        EndpointEstimate volume rectangleIco G ((n : ℝ) - 1) C := by
  obtain ⟨C, h⟩ := dyadicEndpoint_slicing_uniform hn (∑ i, d i)
  exact ⟨C, h d hd rfl⟩

/-- The dyadic Zygmund endpoint is the last-coordinate case of the dyadic slicing estimate. -/
public theorem dyadicZygmundEndpoint {n : ℕ} (d : Fin (n + 1) → ℕ) (hn : 2 ≤ n)
    (hd : ∀ i, 0 < d i) : ∃ C : ℝ,
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      SignedWeaklyIncomparable G {Fin.last n}ᶜ →
        EndpointEstimate volume rectangleIco G ((n : ℝ) - 1) C := by
  obtain ⟨C, hC⟩ := dyadicEndpoint_slicing d hn hd
  exact ⟨C, fun D G hG h => hC D G hG (Fin.last n) (Or.inr h)⟩

/-- The Zygmund conjecture by slicing on the shifted grids and transferring the endpoint
to the continuous graph. The lower bound uses the free sides. -/
public theorem zygmund_slicing_uniform {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    _root_.Zygmund.HalfOpen.ZygmundAtTotalDimension n N := by
  constructor
  · apply _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N _
      (fun _ _ _ hle h phi hphi f hf lam hlam => (h phi hphi f hf lam hlam).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl))
    intro d hd
    -- The local transfer needs the bound at the total dimension of this vector.
    obtain ⟨K, hK⟩ := slicingEndpoint n hn (∑ i, d i) 2 1 one_lt_two
    have hsup : _root_.Zygmund.DyadicFamilies.Continuous.SingletonShiftedGridEndpoint d 2 1 K := by
      intro tau j G hG hsign w hw hslice
      have hgrid : G ⊆ gridRectangles (fun i => Endpoint.shiftedGrid (tau i)) := by
        rwa [← _root_.Zygmund.DyadicFamilies.Continuous.shiftedRectangles_eq_gridRectangles]
      rw [_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_rectangleIco_iff_of_grid hgrid w,
        _root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_logEndpointBound (by omega)]
      exact hK d hd rfl j _ w hw (_root_.Zygmund.DyadicFamilies.Continuous.sliceCoordinateWeight_of_sliceApBoundAt hslice)
        G hgrid (Or.inr (_root_.Zygmund.DyadicFamilies.Continuous.signedWeaklyIncomparable_singleton_iff_slicing.1 hsign))
    obtain ⟨C, hC⟩ := _root_.Zygmund.DyadicFamilies.Continuous.continuousZygmundSingletonFromDyadicSlicing
      n hn d hd 2 1 ((2 : ℝ) ^ (∑ i, d i)) K one_lt_two hsup
    refine ⟨C, fun phi hphi => ?_⟩
    have hslice : _root_.Zygmund.DyadicFamilies.Continuous.SliceApBoundAt (Fin.last n) 2 1 (fun _ : Point d => (1 : ℝ)) :=
      _root_.Zygmund.DyadicFamilies.Continuous.sliceApBoundAt_iff_sliceCoordinateWeight.2
        (Filter.Eventually.of_forall fun _ => rectangularCharacteristic_one_le_ofReal_one)
    have h := hC phi _ (Or.inl ⟨rfl, hphi⟩) _ Weighted.isWeight_one hslice (by
      rw [Weighted.weightedMeasure_one]
      exact Continuous.SlicingUpper.familyDoubling_volume _ _)
    rwa [Weighted.weightedMeasure_one] at h
  · intro d hd _ phi _ α C hα hend
    exact _root_.Zygmund.DyadicFamilies.Continuous.continuousZygmundEndpointLower n hn d hd phi α C hα hend

end Zygmund.WeightedFamilies
