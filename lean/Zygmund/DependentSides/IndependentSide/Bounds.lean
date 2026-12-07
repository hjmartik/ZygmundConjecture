module

public import Zygmund.DependentSides.IndependentSide.EndpointStatements
public import Zygmund.DependentSides.IndependentSide.Rounding
public import Zygmund.DependentSides.IndependentSide.Dyadic
public import Zygmund.DependentSides.IndependentSide.Slices
import Zygmund.Continuous.Slicing.ExactTransfer

public section

namespace Zygmund.DyadicFamilies.HalfOpen.IndependentSide

/-- Adjoining an independent side preserves the endpoint power supplied
by the uniform Lebesgue strong estimate for the rounded base families. -/
theorem independentSide : DoublingEndpoint ∧ RectangularEndpoint ∧ AInftyEndpoint := by
  have hadj_pos : ∀ {n : ℕ} {S' : Set (Fin n → ℝ)},
      (∀ t ∈ S', ∀ i, 0 < t i) → ∀ t ∈ adjoinFreeSide S', ∀ i : Fin (n + 1), 0 < t i := by
    intro n S' hS' t ht i
    refine Fin.lastCases ?_ ?_ i
    · exact ht.2
    · intro j
      exact hS' (Fin.init t) ht.1 j
  have hDoubling : DoublingEndpoint := by
    intro n N hn s A D B β hs hβ
    refine Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N
      (fun (d : Fin (n + 1) → ℕ) (C : ℝ) =>
        ∀ S' : Set (Fin n → ℝ), (∀ t ∈ S', ∀ i, 0 < t i) →
          BaseStrong (fun i : Fin n => d i.castSucc) S' β B →
          ∀ w : Zygmund.RectangleGeometry.Point d → ℝ, Zygmund.Weighted.IsWeight w →
            Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight (Fin.last n) s A w →
            Zygmund.DyadicFamilies.Continuous.FamilyDoubling
              (Zygmund.Weighted.weightedMeasure w) D
              (Zygmund.DyadicFamilies.Continuous.scaleRectangles (adjoinFreeSide S')) →
            FreeSideEndpoint w S' β C)
      (fun d C C' hCC' h S' hS' hBase w hw hSlice hD =>
        Zygmund.DyadicFamilies.Continuous.EndpointBound.mono_const
          (h S' hS' hBase w hw hSlice hD) hCC')
      (fun d hd => ?_)
    obtain ⟨C₀, hC₀⟩ := productEndpoint hn d hd s A B β hs hβ
    obtain ⟨K, _, hK⟩ :=
      Zygmund.DyadicFamilies.HalfOpen.Continuous.ExactTransfer.continuousTransfer_doubling_exact d D
    refine ⟨(3 : ℝ) ^ (Finset.univ.sum d) * max C₀ 0 * K * (1 + Real.log K) ^ β,
      fun S' hS' hBase w hw hSlice hD => ?_⟩
    exact (hK (adjoinFreeSide S') (hadj_pos hS')
      (Zygmund.Weighted.weightedMeasure w) hD).2.1 hβ (le_max_right C₀ 0) fun τ => by
        rw [roundedFamily_adjoinFreeSide τ S']
        exact Zygmund.DyadicFamilies.Continuous.EndpointBound.mono_const
          (hC₀ S' hBase w hw hSlice τ) (le_max_left C₀ 0)
  have hRect : RectangularEndpoint := by
    intro n N hn s A B β hs hβ
    refine Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N
      (fun (d : Fin (n + 1) → ℕ) (C : ℝ) =>
        ∀ S' : Set (Fin n → ℝ), (∀ t ∈ S', ∀ i, 0 < t i) →
          BaseStrong (fun i : Fin n => d i.castSucc) S' β B →
          ∀ w : Zygmund.RectangleGeometry.Point d → ℝ, Zygmund.Weighted.IsWeight w →
            Zygmund.Weighted.rectangularCharacteristic s w ≤ ENNReal.ofReal A →
            FreeSideEndpoint w S' β C)
      (fun d C C' hCC' h S' hS' hBase w hw hA =>
        Zygmund.DyadicFamilies.Continuous.EndpointBound.mono_const
          (h S' hS' hBase w hw hA) hCC')
      (fun d hd => ?_)
    obtain ⟨C₀, hC₀⟩ := productEndpoint hn d hd s A B β hs hβ
    obtain ⟨C', hC'⟩ :=
      Zygmund.DyadicFamilies.Continuous.continuousTransferAp (n + 1) d hd s A β 0 C₀ hs hβ
    refine ⟨C', fun S' hS' hBase w hw hA => ?_⟩
    have hSlice := rectangularWeight_lastSlice hn hd hs hw hA
    exact (hC' w hw hA (adjoinFreeSide S') (hadj_pos hS')).1 fun τ => by
      rw [roundedFamily_adjoinFreeSide τ S']
      exact hC₀ S' hBase w hw hSlice τ
  have hAInfty : AInftyEndpoint := by
    intro n hn d hd S' hS' B β hβ hBase w hAinf
    obtain ⟨s, hs, hw, hfin⟩ := hAinf
    obtain ⟨C, hC⟩ :=
      hRect n (Finset.univ.sum d) hn s
        (Zygmund.Weighted.rectangularCharacteristic s w).toReal B β hs hβ
    exact ⟨C, hC d hd rfl S' hS' hBase w hw (ENNReal.ofReal_toReal hfin.ne).ge⟩
  exact ⟨hDoubling, hRect, hAInfty⟩

end Zygmund.DyadicFamilies.HalfOpen.IndependentSide
