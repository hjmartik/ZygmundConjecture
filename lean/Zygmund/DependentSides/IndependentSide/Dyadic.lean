module

public import Zygmund.DependentSides.IndependentSide.EndpointStatements
public import Zygmund.FixedFamily.ProductFactors.Powers

open MeasureTheory
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

public section

namespace Zygmund.DyadicFamilies.HalfOpen.IndependentSide

open Factors.TensorUpper

/-- Apply the dyadic independent-factor corollary in every product grid,
with one endpoint constant for all shifts, base families and slice-bounded weights. -/
theorem productEndpoint {n : ℕ} (hn : 1 ≤ n) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) (s A B β : ℝ) (hs : 1 < s) (hβ : 0 ≤ β) :
    ∃ C : ℝ, ∀ S' : Set (Fin n → ℝ), BaseStrong (fun i : Fin n => d i.castSucc) S' β B →
      ∀ w : Point d → ℝ, Weighted.IsWeight w → Slicing.SliceCoordinateWeight (Fin.last n) s A w →
        ∀ τ : ∀ i, Fin (d i) → Fin 3,
          FixedFamily.EndpointEstimate (Weighted.weightedMeasure w) rectangleIco
            (productFamily
              (_root_.Zygmund.DyadicFamilies.Continuous.roundedFamily (fun i : Fin n => τ i.castSucc) S')
              (allGridCubes (Endpoint.shiftedGrid (τ (Fin.last n))))) β C := by
  obtain ⟨C, hC⟩ :=
    (Factors.Powers.independentFactor_rectangleIco_of_dims hn d hd s A B β hs hβ).1
  refine ⟨C, fun S' hBase w hw hSlice τ => ?_⟩
  refine hC (fun i => Endpoint.shiftedGrid (τ i))
    (_root_.Zygmund.DyadicFamilies.Continuous.roundedFamily (fun i : Fin n => τ i.castSucc) S') ?_
    (hBase (fun i : Fin n => τ i.castSucc)) w hw hSlice
  rintro R' ⟨t, -, ht⟩ i
  exact ⟨rounding (t i), ht i⟩

end Zygmund.DyadicFamilies.HalfOpen.IndependentSide
