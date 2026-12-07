module

public import Zygmund.DependentSides.MonomialSides.IndependentAndZeroColumns
import Zygmund.DependentSides.MonomialSides.Soria
import Zygmund.DependentSides.MonomialSides.RealZero
import Zygmund.DependentSides.MonomialSides.IntegerZero
import Zygmund.DependentSides.LowerBounds.Statement

public section

namespace Zygmund.DyadicFamilies.HalfOpen.MonomialSides

/-- Weighted upper bounds for the independent-side and monomial families for every `p > 1`.
-/
theorem sideApplications :
    SoriaIndependentEndpoint ∧ IndependentSoriaStrong ∧ LebesgueSuccessiveBoundsWithIndependentSide ∧
      MonomialFreeSideEndpoint ∧ MonomialStrongRealAndIntegerExponents ∧
      IntegerGridIdentity ∧ IntegerZeroColumn ∧ IntegerGridBounds := by
  have hSoriaStrong : IndependentSoriaStrong := by
    intro d hd s A hs
    obtain ⟨C₀, hC₀⟩ := soriaEndpoint d hd s A hs
    obtain ⟨C, hC⟩ := endpointTwo_strongThree
      (ι := {pc : (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) ×
          (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) //
          Monotone pc.1 ∧ Monotone pc.2})
      (F := fun pc => _root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles
        (adjoinFreeSide (_root_.Zygmund.DyadicFamilies.Continuous.soriaScales pc.1.1 pc.1.2)))
      fun pc => hC₀ pc.1.1 pc.1.2 pc.2.1 pc.2.2
    exact ⟨C, fun phi chi hphi hchi w hw hchar =>
      (hC ⟨(phi, chi), hphi, hchi⟩ w hw hchar).1⟩
  have hSoriaLow : SoriaIndependentLower := by
    intro d hd
    obtain ⟨c, hc, hlow⟩ := _root_.Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds.freeScaleLowerApplications.2.2.2 (Finset.univ.sum d)
    exact ⟨c, hc, fun phi chi hphi hchi p hp _ =>
      hlow d hd rfl phi chi hphi hchi p hp⟩
  have hLebesgueDependentSideEstimates : LebesgueSuccessiveBoundsWithIndependentSide :=
    lebesgueSuccessiveBoundsWithIndependentSide_of_endpointAndLower soriaEndpoint hSoriaLow
  obtain ⟨hGridId, hIntZero⟩ := integerZeroEndpoint
  have hMonomialFree : MonomialFreeSideEndpoint := by
    intro m d hd k hk1 hkm
    refine ⟨realZeroEndpoint m d hd k hk1 hkm, fun s A hs => ?_⟩
    obtain ⟨C, hC⟩ := hIntZero m d hd k hk1 hkm s A hs
    refine ⟨C, fun a D hzero w hw hchar => ?_⟩
    rw [hGridId m d hd k a D]
    exact hC a D hzero w hw hchar
  have hMonomialStrong : MonomialStrongRealAndIntegerExponents :=
    monomialStrongRealAndIntegerExponents_of_freeSideLower hMonomialFree
  have hIntGridBounds : IntegerGridBounds := by
    intro m d hd k hk1 hkm
    obtain ⟨_, _, _, _, hIntStrong, _, _, hIntSharp⟩ := hMonomialStrong m d hd k hk1 hkm
    refine ⟨fun s A hs => ?_, fun a D hzero α C hα hE => ?_⟩
    · obtain ⟨C, hC⟩ := hIntStrong s A hs
      refine ⟨C, fun a D w hw hchar p hp => ?_⟩
      rw [← hGridId m d hd k a D]
      exact hC a D w hw hchar p hp
    · rw [← hGridId m d hd k a D] at hE
      exact hIntSharp a D hzero α C hα hE
  exact ⟨soriaEndpoint, hSoriaStrong, hLebesgueDependentSideEstimates, hMonomialFree, hMonomialStrong,
    hGridId, hIntZero, hIntGridBounds⟩

end Zygmund.DyadicFamilies.HalfOpen.MonomialSides
