module

public import Zygmund.DependentSides.CoupledAndSeveralSideStatements
import Zygmund.DependentSides.MonomialSides.UniformWeightBounds
import Zygmund.Continuous.Slicing.SlicingUpper
import Zygmund.DependentSides.IndependentFactors.Exponents
import Zygmund.DyadicFamilies.Estimates.FixedOverlapAndVolumeOne
import Zygmund.Measures.Reflection
import Zygmund.DyadicFamilies.Estimates.WeightedLabels

namespace Zygmund.DyadicFamilies.HalfOpen.MeasureComparison

/-- Upper estimates for rectangular weights, slice weights and locally finite product measures.
-/
public theorem halfClosedAndOpenDensityEstimates : HalfClosedAndOpenDensityEstimates := by
  -- Continuous rectangular A_∞ upper bounds: combine the all-nonincreasing Zygmund endpoint,
  -- the uncoupled Soria endpoint, the independent-side Soria endpoint and the monomial
  -- free-side endpoint in `measuresContinuous_of`.
  have hAE : AntitoneZygmundEndpoint := by
    intro n hn d hd s A hs
    obtain ⟨C, _, hC⟩ := Signed.Exponents.weightedContinuousEndpoint_all d (by omega) hd s hs A
    exact ⟨C, fun phi _ w hw hA =>
      (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate _ _ _ _ _).1 (hC phi w hw hA)⟩
  have hU : SoriaUncoupledEndpoint := by
    intro d hd s A hs
    obtain ⟨C, hC⟩ := Uncoupled.uncoupledSoriaUpper d hd s A hs
    exact ⟨C, fun phi psi hphi hpsi w hw hA =>
      (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate _ _ _ _ _).1
        (hC phi psi hphi hpsi w hw hA).1⟩
  have hContinuous : MeasuresContinuous :=
    measuresContinuous_of hAE hU _root_.Zygmund.DyadicFamilies.HalfOpen.MonomialSides.sideApplications.1
      _root_.Zygmund.DyadicFamilies.HalfOpen.MonomialSides.sideApplications.2.2.2.1
  -- Locally finite product measures on half-open dyadic grids: choose the m-interval
  -- constant from the unweighted maximal theorem and apply `productMeasureMaximalIco`.
  have hProduct : MeasuresProductMaximal := by
    intro m hm
    obtain ⟨C, hCpos, hIFB⟩ := Measures.exists_intervalFactorBound hm
    refine ⟨C, ?_⟩
    intro d hd μs _ _ D hIco G hG hW p hp f _
    have hWIco : Measures.WeaklyIncomparableIco G :=
      fun R hR S hS hRS => hW R hR S hS fun i =>
        _root_.Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 (hRS i)
    change MeasureTheory.eLpNorm (Measures.measureMaximalIco (Measures.productMeasure μs) G f)
        (ENNReal.ofReal p) (Measures.productMeasure μs) ≤
      ENNReal.ofReal (C * (p / (p - 1)) ^ ((m : ℝ) - 1)) *
        MeasureTheory.eLpNorm f (ENNReal.ofReal p) (Measures.productMeasure μs)
    by_cases hnorm : MeasureTheory.eLpNorm f (ENNReal.ofReal p) (Measures.productMeasure μs) = ⊤
    · have hpdiv : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
      have hcoef : 0 < C * (p / (p - 1)) ^ ((m : ℝ) - 1) :=
        mul_pos hCpos (Real.rpow_pos_of_pos hpdiv _)
      rw [hnorm, ENNReal.mul_top (ENNReal.ofReal_pos.2 hcoef).ne']
      exact le_top
    · have hmem : MeasureTheory.MemLp f (ENNReal.ofReal p) (Measures.productMeasure μs) :=
        lt_top_iff_ne_top.2 hnorm
      have hexp : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]
        norm_num
      rw [hexp, Real.rpow_natCast]
      exact Measures.productMeasureMaximalIco m hm C hIFB d hd μs D hIco G hG hWIco p hp f hmem
  exact ⟨measuresDyadic, hContinuous, fun _ d => labelCounts d,
    measuresSlicingDyadic, measuresSlicingContinuous, hProduct⟩

end Zygmund.DyadicFamilies.HalfOpen.MeasureComparison
