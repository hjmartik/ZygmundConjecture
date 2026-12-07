module

public import Zygmund.FixedFamily.ProductFactors.Powers
public import Zygmund.DyadicFamilies.EstimateImplications
import Zygmund.Continuous.SliceTransport
import Zygmund.ChangeOfMeasure.EndpointRepresentatives

/-! # The endpoint after adjoining an independent dyadic factor -/

open MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper

namespace Zygmund.WeightedFamilies.Dyadic

/-- The Lebesgue strong growth on the original dyadic factors gives the
endpoint with the same logarithmic power after adjoining an independent
factor. The weighted hypothesis is on the complementary slices. -/
public theorem independentFactor_endpoint_uniform {n : ℕ} (hn : 1 ≤ n) (N : ℕ)
    (s A B β : ℝ) (hs : 1 < s) (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ (D : ∀ i, HalfOpenGrid (d i))
        (E : Set (Rectangle (fun i : Fin n => d i.castSucc))),
        E ⊆ halfOpenGridRectangles (fun i : Fin n => D i.castSucc) →
        StrongEstimate volume rectangleIco E β B →
        ∀ (w : Point d → ℝ), (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
        Slicing.SliceCoordinateWeight (Fin.last n) s A w →
        EndpointEstimate (weightedMeasure w) rectangleIco
          (productFamily E (allGridCubes (D (Fin.last n)).toCubeGrid)) β C := by
  obtain ⟨C, hC⟩ := independentFactor_endpoint hn N s A B β hs hβ
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro d hd hN D E hE hStrong w hw hloc hSlice
  let D' := fun i => (D i).toCubeGrid
  let P := productFamily E (allGridCubes (D' (Fin.last n)))
  have hE' : E ⊆ gridRectangles (fun i : Fin n => D' i.castSucc) := hE
  have hP : P ⊆ gridRectangles D' := by
    intro R hR i
    induction i using Fin.lastCases with
    | last => exact hR.2
    | cast i => exact hE' hR.1 i
  have hEc := (Weighted.gridRectangles_countable _).mono hE'
  have hPc := (Weighted.gridRectangles_countable _).mono hP
  have hStrong' : StrongEstimate volume rectangle E β B :=
    (_root_.Zygmund.DyadicFamilies.Continuous.strongBound_rectangleIco_iff
      Measure.AbsolutelyContinuous.rfl hEc).1 hStrong
  have hLast {v : Point d → ℝ} :
      Slicing.SliceCoordinateWeight (Fin.last n) s A v ↔
        Endpoint.Specification.SliceApBound s A v :=
    _root_.Zygmund.DyadicFamilies.Continuous.sliceApBoundAt_iff_sliceCoordinateWeight.symm.trans
      _root_.Zygmund.DyadicFamilies.Continuous.sliceApBoundAt_last_iff
  obtain ⟨hWeight, hSlice', hMeasure⟩ :=
    Endpoint.positiveRepresentative_slice_data hw hloc (hLast.mp hSlice)
  have hEndpoint := hC d hd hN D' E hE' hStrong' (positiveRepresentative w) hWeight
    (hLast.mpr hSlice')
  rw [hMeasure] at hEndpoint
  have hIco := (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_rectangleIco_iff
    (_root_.Zygmund.DyadicFamilies.Continuous.weightedMeasure_absolutelyContinuous w) hPc).2 hEndpoint
  intro f hf lam hlam
  exact (hIco f hf lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)

end Zygmund.WeightedFamilies.Dyadic
