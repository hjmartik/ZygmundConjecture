module

public import Zygmund.DependentSides.MonomialSides.IndependentAndZeroColumns
import Zygmund.DependentSides.IndependentSide.Bounds
import Zygmund.Continuous.Slicing.SliceCriteria
import Zygmund.DependentSides.Soria.Estimates

public section

namespace Zygmund.DyadicFamilies.HalfOpen.MonomialSides

/-- The five-factor coupled Soria family has weighted endpoint power two. -/
theorem soriaEndpoint : SoriaIndependentEndpoint := by
  intro d hd s A hs
  let d' : Fin 4 → ℕ := fun i => d i.castSucc
  obtain ⟨_, B, _, hB⟩ :=
    Zygmund.DyadicFamilies.Soria.dyadicSoria d' (fun i => hd i.castSucc) 2 one_lt_two 1
  obtain ⟨C, hC⟩ :=
    Zygmund.DyadicFamilies.HalfOpen.IndependentSide.independentSide.2.1
      4 (Finset.univ.sum d) (by omega) s A B 2 hs (by norm_num)
  refine ⟨C, fun phi chi hphi hchi w hw hA =>
    hC d hd rfl (Zygmund.DyadicFamilies.Continuous.soriaScales phi chi)
      Zygmund.DyadicFamilies.Continuous.soriaScales_pos (fun τ' => ?_) w hw hA⟩
  refine (Zygmund.DyadicFamilies.Continuous.strongBound_rectangleIco_iff
    MeasureTheory.Measure.AbsolutelyContinuous.rfl
    (Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.roundedFamily_countable τ' _)).2 ?_
  have hstr := (hB (fun _ => (1 : ℝ)) Zygmund.Weighted.isWeight_one
    Zygmund.DyadicFamilies.HalfOpen.rectangularCharacteristic_one_le_ofReal_one
    (fun i => Zygmund.Endpoint.shiftedGrid (τ' i))
    (Zygmund.DyadicFamilies.Continuous.roundedFamily τ'
      (Zygmund.DyadicFamilies.Continuous.soriaScales phi chi))
    (Zygmund.DyadicFamilies.Continuous.roundedFamily_subset_shiftedRectangles τ' _)
    (Zygmund.DyadicFamilies.Continuous.coupledWeaklyIncomparable_dyadicClasses
      ((Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.scaleExcludesPattern_soriaScales_and_rounded
        hphi hchi).2 τ'))).2.1
  rw [Zygmund.Weighted.weightedMeasure_one] at hstr
  exact hstr

end Zygmund.DyadicFamilies.HalfOpen.MonomialSides
