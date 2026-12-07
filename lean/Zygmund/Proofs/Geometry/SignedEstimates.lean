module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.SignedDyadic
import Zygmund.Proofs.DependentSides.ProjectionExclusions
import Zygmund.Proofs.MainBounds
import Zygmund.Counting.WeakIncomparability.Signed
import Zygmund.Counting.SignedCounts.Anchor
import Zygmund.Proofs.LabelCounting.FullGridBounds
import Zygmund.DyadicFamilies.Signed.Upper
import Zygmund.MaximalEstimates.LowerBounds.SignedClassSharpness
import Zygmund.Counting.WeakIncomparability.VolumeOne
import Mathlib.Tactic

/-! # Signed exclusions and dyadic endpoints -/

namespace Zygmund.Proofs
open Zygmund.Specification MeasureTheory
open scoped Classical ENNReal BigOperators

private theorem fullSignPattern {m : ℕ} (P : Set (Fin m)) :
    IsPatternOn (↑(Finset.univ : Finset (Fin m))) P Pᶜ :=
  ⟨disjoint_compl_right, by simp⟩

public theorem signedDistinctLabelBound : SignedDistinctLabelBound := by
  intro m d hm D E hE P hP T
  have hex := containmentSigns_of_excludes (fullSignPattern P) hP
  exact Zygmund.WeightedFamilies.signedDistinctCount (T := T) (by omega)
    (D := fun i => (D i).toProofGrid.toCubeGrid) hE (fun i => decide (i ∈ P))
    (by simpa only [decide_eq_true_eq] using hex)

private theorem signedWeaklyIncomparable_of_mixedSigns {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} {P : Set (Fin m)} (hP : WeaklyIncomparableWithMixedSigns E P) :
    Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P.toFinset := by
  obtain ⟨⟨hPne, hPcne⟩, hE⟩ := hP
  refine ⟨by simpa using hPne, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hPcne
    exact ⟨i, Finset.mem_compl.2 (fun hmem => hi (Set.mem_toFinset.1 hmem))⟩
  · rintro I hI J hJ ⟨hpos, hneg⟩
    have hS (i : Fin m) : I i ≤ J i ∨ J i ≤ I i := by
      by_cases hi : i ∈ P
      · exact Or.inl (Zygmund.DyadicFamilies.coe_ssubset_coe_iff.1
          (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 (hpos i (by simpa)))).le
      · exact Or.inr (Zygmund.DyadicFamilies.coe_ssubset_coe_iff.1
          (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 (hneg i (by simpa)))).le
    exact hE ⟨I, hI, J, hJ, Zygmund.DyadicFamilies.rectanglesIntersect_of_le_or_le hS,
      fun i hi => hpos i (by simpa), fun i hi => hneg i (by simpa using hi)⟩

public theorem mixedSignWidthLabelBound : MixedSignWidthLabelBound := by
  intro m d _ D E hE P hP T
  exact Zygmund.DyadicFamilies.HalfOpen.Counts.Anchor.pairwiseWidthCount_le_of_signedWeaklyIncomparable
    (D := fun i => (D i).toProofGrid.toCubeGrid) hE (signedWeaklyIncomparable_of_mixedSigns hP) T

public theorem weightedMonotoneDyadicCountingEndpoint : WeightedMonotoneDyadicCountingEndpoint := by
  intro n N hn s A hs
  obtain ⟨C, hC, h⟩ := signedDyadicMaximalEstimateAndSharpness.mixedEndpoint (n + 1) N (by omega) s A hs
  refine ⟨C, hC, fun d hd hN w hw D Φ hsep hinc => ?_⟩
  let G := dyadicZygmundRectangles D Φ
  have hG : G ⊆ halfOpenGridRectangles D := by
    rintro I ⟨t, _, ht⟩ i
    exact ⟨t i, ht i⟩
  have hinc' : ∃ i, Zygmund.DyadicFamilies.MonotoneIn Φ i := by
    obtain ⟨i, hi⟩ := hinc
    exact ⟨i, fun u a b hab => hi (Function.update u i a) (Function.update u i b)
      (fun j hj => by simp [Function.update_of_ne hj]) (by simpa using hab)⟩
  have hsep' : Zygmund.DyadicFamilies.HalfOpen.Signed.Upper.SeparatelyMonotoneInt Φ := by
    intro i
    rcases hsep i with hi | hi
    · exact Or.inl (fun u a b hab => hi (Function.update u i a) (Function.update u i b)
        (fun j hj => by simp [Function.update_of_ne hj]) (by simpa using hab))
    · exact Or.inr (fun u a b hab => hi (Function.update u i a) (Function.update u i b)
        (fun j hj => by simp [Function.update_of_ne hj]) (by simpa using hab))
  obtain ⟨P, hP⟩ := Zygmund.DyadicFamilies.HalfOpen.Signed.Upper.exists_signedWeaklyIncomparable_dyadicZygmund
    d hd (fun i => (D i).toProofGrid.toCubeGrid) Φ hsep' hinc'
  have hmix : WeaklyIncomparableWithMixedSigns G (P : Set (Fin (n + 1))) := by
    refine ⟨⟨by simpa using hP.1, ?_⟩, ?_⟩
    · obtain ⟨i, hi⟩ := hP.2.1
      exact ⟨i, Finset.mem_compl.1 hi⟩
    · have hmem : ∀ I ∈ G,
          I ∈ Zygmund.RectangleGeometry.dyadicZygmundRectangles
            (fun i => (D i).toProofGrid.toCubeGrid) Φ := by
        rintro I ⟨_, ⟨a, rfl⟩, ha⟩
        exact ⟨a, ha⟩
      rintro ⟨I, hI, J, hJ, -, hp, hn⟩
      exact hP.2.2 I (hmem I hI) J (hmem J hJ) ⟨hp, hn⟩
  have hmono := h d hd hN w hw D G hG (P : Set (Fin (n + 1))) hmix
  rw [show (((n + 1 : ℕ) : ℝ) - 2) = (n : ℝ) - 1 by push_cast; ring] at hmono
  exact hmono

public theorem ordinaryDyadicEndpoint : OrdinaryDyadicEndpoint := by
  intro m N hm
  obtain ⟨C, hC, hfull⟩ := Supporting.weightedFullGridEndpoint m N hm 2 1 one_lt_two
  refine ⟨C, hC, fun d hd hN D E hE _ => ?_⟩
  have hw : HasRectangularWeightBound 2 1 (fun _ : Point d => 1) := by
    refine ⟨⟨Zygmund.Weighted.isWeight_one.2, ae_of_all _ (fun _ => zero_lt_one)⟩, ?_⟩
    unfold ApBound
    rw [rectangularCharacteristic_eq_library]
    exact Zygmund.DyadicFamilies.HalfOpen.rectangularCharacteristic_one_le_ofReal_one
  have h := hfull d hd hN (fun _ => 1) hw D
  change EndpointEstimate (Zygmund.Weighted.weightedMeasure (fun _ : Point d => 1)) _ _ _ _ at h
  rw [Zygmund.Weighted.weightedMeasure_one] at h
  intro f hf lam hlam
  refine (measure_mono fun x hx => ?_).trans (h f hf lam hlam)
  exact lt_of_lt_of_le hx (Zygmund.Endpoint.setAverageMaximal_mono_family _ rectangleIco hE f x)

open Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne
  (volumeOneDyadic standardProductGrid volumeOnePhiInt
    volumeOneDyadic_subset_dyadicZygmund mem_zygmundRectangles_volumeOnePhiReal_iff)

private theorem volumeOneDyadicCorrespondence {m : ℕ} (d : Fin m → ℕ) :
    volumeOneDyadicRectangles d = volumeOneDyadic d := by
  ext R
  constructor
  · rintro ⟨hR, hvol⟩
    refine ⟨fun i => ?_, hvol⟩
    obtain ⟨k, hk⟩ := hR i
    refine ⟨k, ?_⟩
    rw [standardProductGrid, Zygmund.Endpoint.shiftedGrid_cubes]
    exact hk
  · rintro ⟨hR, hvol⟩
    refine ⟨fun i => ?_, hvol⟩
    obtain ⟨k, hk⟩ := hR i
    rw [standardProductGrid, Zygmund.Endpoint.shiftedGrid_cubes] at hk
    exact ⟨k, hk⟩

public theorem volumeOneRectangles : VolumeOneRectangles := by
  intro n hn d hd
  rw [volumeOneDyadicCorrespondence]
  obtain ⟨hi, hpattern, hgraph, hdyadic, hopen⟩ := Zygmund.WeightedFamilies.volumeOne_rectangles hn d hd
  have hcont : volumeOneOpenRectangles d =
      Zygmund.RectangleGeometry.zygmundRectangles d (volumeOnePhiReal d) :=
    Set.ext (fun R => (mem_zygmundRectangles_volumeOnePhiReal_iff d hd R).symm)
  refine ⟨hi, ?_, ?_, ?_, ?_, fun α B _ _ h => hdyadic α B h, ?_⟩
  · intro P hP
    have hPc : P.toFinsetᶜ.Nonempty := by
      obtain ⟨i, hi⟩ := hP.2
      exact ⟨i, Finset.mem_compl.2 (fun him => hi (Set.mem_toFinset.1 him))⟩
    obtain ⟨I, hI, J, hJ, hIJ, hp, hn⟩ := hpattern P.toFinset (by simpa using hP.1) hPc
    exact ⟨I, hI, J, hJ, hIJ, fun i hi => hp i (Set.mem_toFinset.2 hi),
      fun i hi => hn i (by simpa using hi)⟩
  · intro R hR
    obtain ⟨k, hk⟩ := hgraph hR
    refine ⟨k, fun i => ?_⟩
    have h := hk i
    rwa [standardProductGrid, Zygmund.Endpoint.shiftedGrid_cubes] at h
  · intro i a b hEq hab
    unfold volumeOneScaleMap
    refine Int.floor_mono (div_le_div_of_nonneg_right (neg_le_neg ?_) (Nat.cast_nonneg _))
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (Int.cast_le.2 ?_) (Nat.cast_nonneg _)
    by_cases hj : j = i
    · simpa [hj] using hab
    · exact (hEq j hj).le
  · intro R
    rw [hcont]
    rfl
  · intro α B _ _ h
    rw [hcont] at h
    exact hopen α B h

end Zygmund.Proofs
