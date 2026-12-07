module

public import Zygmund.DependentSides.CoupledAndSeveralSideStatements
import Zygmund.DependentSides.LowerBounds.Statement
import Zygmund.Continuous.Slicing.SlicingUpper
import Zygmund.DyadicFamilies.Estimates.FixedOverlapAndVolumeOne
import Zygmund.DependentSides.MonomialSides.UniformWeightBounds
import Zygmund.DependentSides.IndependentFactors.Exponents

namespace Zygmund.DyadicFamilies.HalfOpen.MeasureComparison

/-- The four-parameter successive monotone bounds and the four conclusions of the estimates for several dependent sides. -/
public theorem coupledAndSeveralDependentSides : CoupledEstimates ∧ LebesgueDependentSideEstimates := by
  -- Part A: the four-parameter successive monotone bounds (the endpoint with two distinguished side lengths).
  have hCoupled : CoupledEstimates := by
    refine ⟨_root_.Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds.freeScaleLowerApplications.2.2.1, fun N s A hs => ?_⟩
    let P : (Fin 4 → ℕ) → ℝ → Prop := fun d C =>
      ∀ φ χ : PositivePairMap, Monotone φ → Monotone χ →
        ∀ w : Zygmund.RectangleGeometry.Point d → ℝ, Zygmund.Weighted.IsWeight w →
        Zygmund.Weighted.rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        let E := Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d)
          (Zygmund.DyadicFamilies.Continuous.soriaScales φ χ)
        Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate
          (Zygmund.Weighted.weightedMeasure w)
          Zygmund.DyadicFamilies.Continuous.openRectangle E (3 / 2) C ∧
        ∀ p : ℝ, 1 < p → Zygmund.DyadicFamilies.FixedFamily.StrongBound
          (Zygmund.Weighted.weightedMeasure w)
          Zygmund.DyadicFamilies.Continuous.openRectangle E p (C * (p / (p - 1)) ^ 2)
    have hmono : ∀ d C C', C ≤ C' → P d C → P d C' := by
      intro d C C' hCC' h φ χ hφ hχ w hw hA
      obtain ⟨hE, hS⟩ := h φ χ hφ hχ w hw hA
      refine ⟨endpointEstimate_of_le hE hCC', fun p hp => ?_⟩
      exact Zygmund.DyadicFamilies.Signed.strongBound_mono (hS p hp)
        (mul_le_mul_of_nonneg_right hCC' (pow_nonneg (div_pos (by linarith) (by linarith)).le _))
    -- Combine the per-dimension bounds of `nonlinearSoriaAllExponents` over the finitely many
    -- positive dimension vectors of total dimension `N`, then enlarge to ensure `0 < C`.
    obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono fun d hd => by
      obtain ⟨Cd, hCd⟩ := nonlinearSoriaAllExponents d hd s A hs
      exact ⟨Cd, fun φ χ hφ hχ w hw hA =>
        let h := hCd φ χ hφ hχ w hw hA
        ⟨h.2, h.1⟩⟩
    exact ⟨max C 1, lt_max_of_lt_right one_pos, fun d hd hsum =>
      hmono d C (max C 1) (le_max_left C 1) (hC d hd hsum)⟩
  -- The example with two dependent sides sharing one free side gives part (3).
  have hUncoupled : LebesgueSharedFreeSideCounterexample := by
    obtain ⟨hUpper, -, hPhi, hPsi, hLow, hStrongLowAll⟩ := Uncoupled.uncoupledSoria
    refine ⟨Uncoupled.soriaPhi, Uncoupled.soriaPsi, hPhi, hPsi, fun d hd => ?_⟩
    refine ⟨?_, ?_, hStrongLowAll.1 d hd⟩
    · -- Specialize the weighted upper bounds of the example with two dependent sides sharing one free side to Lebesgue measure (`w = 1`).
      obtain ⟨C, hC⟩ := hUpper d hd 2 1 one_lt_two
      obtain ⟨hEnd, hStr⟩ := hC Uncoupled.soriaPhi Uncoupled.soriaPsi hPhi hPsi
        (fun _ => 1) Zygmund.Weighted.isWeight_one
        rectangularCharacteristic_one_le_ofReal_one
      rw [Zygmund.Weighted.weightedMeasure_one] at hEnd hStr
      refine ⟨C, fun p hp => ?_,
        (Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate _ _ _ _ _).1 hEnd⟩
      have h := hStr p hp
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      exact h
    · -- Endpoint lower bound `2 ≤ α` from the strong lower bound via the passage from the endpoint to strong L^p.
      intro α C hα hE
      exact hLow.2.2.1 d hd α C hα
        ((Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate _ _ _ _ _).2 hE)
  exact ⟨hCoupled, lebesgueFourParameterSuccessiveBounds, _root_.Zygmund.DyadicFamilies.HalfOpen.MonomialSides.sideApplications.2.2.1,
    hUncoupled, lebesgueMonomialBoundsAndGridVariants_of_endpoint _root_.Zygmund.DyadicFamilies.HalfOpen.MonomialSides.sideApplications.2.2.2.1⟩

end Zygmund.DyadicFamilies.HalfOpen.MeasureComparison
