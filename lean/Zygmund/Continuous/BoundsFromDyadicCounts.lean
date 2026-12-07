module

public import Zygmund.Continuous.MonomialEstimates
public import Zygmund.Continuous.ZygmundEstimates
public import Zygmund.DyadicFamilies.SignedEstimates.RectangleEstimates
public import Zygmund.DependentSides.Soria.Estimates

/-! # The continuous estimates from the dyadic rectangle counts -/

public section

namespace Zygmund.DyadicFamilies.Continuous

open Zygmund.RectangleGeometry

/-- The projection count on label vectors applies to the labels of each admissible
subfamily of rectangles in a product grid. -/
theorem projectionRectangleCount {m : ℕ} (d : Fin m → ℕ) (k : ℕ) :
    ProjectionRectangleCount d k := by
  intro _ D E hE hex T
  have h : LabelCounting.distinctCount E T ≤ LabelCounting.projectionCount m k T :=
    LabelCounting.distinctCount_le fun H r hadm =>
      LabelCounting.card_le_projectionCount k _ (LabelCounting.excludesOnSubsets_labelImage hE hadm hex)
  unfold LabelCounting.projectionCount at h
  exact_mod_cast h

/-- The two counts for a coupled family in four parameters. -/
theorem coupledRectangleCounts (d : Fin 4 → ℕ) : CoupledRectangleCounts d := by
  intro _ D E hE hcoupled T
  refine ⟨Soria.soriaCount d D E hE hcoupled T, ?_⟩
  exact_mod_cast Soria.soriaDistinctCount d D E hE hcoupled T

-- Apply the signed dyadic bound on each shifted grid of half-open rectangles.
theorem signedShiftedGridEstimates (n : ℕ) (hn : 2 ≤ n) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, SignedShiftedGridEstimates d s A C := by
  classical
  obtain ⟨C, hC⟩ := Signed.signed_endpointEstimate d (by omega) hd s hs A
  refine ⟨C, fun tau σ G hG hσ w hw hA => ?_⟩
  let P := Finset.univ.filter fun i => σ i = true
  have hP (i) : i ∈ P ↔ σ i = true := by simp [P]
  obtain ⟨hp, hn', hex⟩ := signedWeaklyIncomparable_iff_slicing.1 hσ
  have hsigned : _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable G P := by
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hn'
    refine ⟨⟨i, (hP i).2 hi⟩, ⟨j, Finset.mem_compl.2 (fun h => hj ((hP j).1 h))⟩, ?_⟩
    rintro I hI J hJ ⟨h₁, h₂⟩
    exact hex I hI J hJ ⟨fun l hl => cubeIco_ssubset_iff_coe.1 (h₁ l ((hP l).2 hl)),
      fun l hl => cubeIco_ssubset_iff_coe.1 (h₂ l (fun h => hl ((hP l).1 h)))⟩
  have hgrid : G ⊆ gridRectangles fun i => Endpoint.shiftedGrid (tau i) := hG
  rw [endpointBound_rectangleIco_iff_of_grid hgrid w, endpointBound_iff_endpointEstimate]
  convert hC w hw hA _ G P hgrid hsigned using 1
  push_cast
  ring

/-- The signed continuous Zygmund estimate. The singleton case with coordinate weights
is given by `continuousZygmundSingleton_uniform`. -/
theorem continuousZygmund : ContinuousZygmund := continuousZygmund_of_dyadicBounds signedShiftedGridEstimates

/-- One endpoint constant serves all positive block dimensions with the given sum. -/
theorem continuousZygmund_uniform (n : ℕ) (hn : 2 ≤ n) (totalDim : ℕ) (s A : ℝ)
    (hs : 1 < s) :
    ∃ C : ℝ, ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), SeparatelyMonotone phi →
      ∀ w : Point d → ℝ, Weighted.IsWeight w →
        Weighted.rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (Weighted.weightedMeasure w) openRectangle (zygmundRectangles d phi)
          ((n : ℝ) - 1) C :=
  Slicing.exists_uniform_of_dims totalDim _
    (fun _ _ _ h hbound phi hphi w hw hwA =>
      endpointBound_of_le_const (hbound phi hphi w hw hwA) h)
    (fun d hd => continuousZygmund n hn d hd s A hs)

/-- The weighted continuous bounds for the nonlinear Soria family. -/
theorem nonlinearSoria : NonlinearSoria := nonlinearSoria_of_counts coupledRectangleCounts

/-- The continuous monomial strong bound and its Lebesgue lower bound. -/
theorem monomialStrong : MonomialStrong :=
  monomialStrong_of_counts fun _ d k => projectionRectangleCount d k

/-- The monomial strong bound on a product grid for integer exponents. -/
theorem monomialStrongDyadic : MonomialStrongDyadic :=
  monomialStrongDyadic_of_counts fun _ d k => projectionRectangleCount d k

end Zygmund.DyadicFamilies.Continuous
