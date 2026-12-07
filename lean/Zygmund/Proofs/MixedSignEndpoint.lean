module

public import Zygmund.Proofs.DyadicZygmund
import Zygmund.Proofs.GridConversions
import Zygmund.Proofs.RectangularCharacteristic
import Zygmund.Counting.WeakIncomparability.GrowthUniform
import Zygmund.DependentSides.Dyadic.SignedEstimates
import Mathlib.Tactic

/-! # The dyadic endpoint for mixed signs -/

namespace Zygmund.Proofs

open Zygmund.Specification MeasureTheory
open scoped Classical ENNReal

/-- Bounding the width of the label set gives the endpoint whenever both signs occur. -/
public theorem mixedSignDyadicEndpointByCounting : WeightedMixedSignDyadicEndpoint := by
  intro m N hm s A hs
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C, hC, h⟩ := Zygmund.WeightedFamilies.signedEndpointByWidth_uniform hm N s A hs
  refine ⟨C, hC, fun d hd hN w hw D E hE P hP => ?_⟩
  have hMix : Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P.toFinset := by
    obtain ⟨⟨hPne, hPcne⟩, hE⟩ := hP
    refine ⟨by simpa using hPne, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hPcne
      exact ⟨i, Finset.mem_compl.2 (fun hmem => hi (Set.mem_toFinset.1 hmem))⟩
    · rintro I hI J hJ ⟨hpos, hneg⟩
      have hS (i : Fin (n + 1)) : I i ≤ J i ∨ J i ≤ I i := by
        by_cases hi : i ∈ P
        · exact Or.inl (Zygmund.DyadicFamilies.coe_ssubset_coe_iff.1
            (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 (hpos i (by simpa)))).le
        · exact Or.inr (Zygmund.DyadicFamilies.coe_ssubset_coe_iff.1
            (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 (hneg i (by simpa)))).le
      exact hE ⟨I, hI, J, hJ, Zygmund.DyadicFamilies.rectanglesIntersect_of_le_or_le hS,
        fun i hi => hpos i (by simpa), fun i hi => hneg i (by simpa using hi)⟩
  have h' := h d hd hN w hw.1.2 hw.1.1
    ((rectangularCharacteristic_eq_library s w).ge.trans hw.2) (fun i => (D i).toProofGrid) E hE P.toFinset hMix
  rw [Nat.cast_sub hm, Nat.cast_ofNat] at h'
  exact h'

/-- The mixed-sign width estimate gives the dyadic endpoint by counting. -/
public theorem dyadicZygmundEndpointByCounting : DyadicZygmundEndpointForRectangularWeights := by
  intro n N hn s A hs
  obtain ⟨C, hC, hend⟩ :=
    mixedSignDyadicEndpointByCounting (n + 1) N (by omega) s A hs
  refine ⟨C, hC, ?_⟩
  intro d hd hN D E hE hsign w hw hA
  let i : Fin n := ⟨0, by omega⟩
  have hmixed : WeaklyIncomparableWithMixedSigns E ({Fin.last n}ᶜ) :=
    ⟨⟨⟨i.castSucc, Fin.castSucc_ne_last i⟩, ⟨Fin.last n, by simp⟩⟩, hsign⟩
  have h := hend d hd hN w ⟨hw, hA⟩ D E hE _ hmixed
  have hexp : ((n + 1 : ℕ) : ℝ) - 2 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_add, Nat.cast_one]
    ring
  rwa [hexp] at h

end Zygmund.Proofs
