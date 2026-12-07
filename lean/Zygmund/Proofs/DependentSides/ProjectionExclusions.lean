module

public import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.DependentSides
public import Zygmund.Specification.SignedDyadic
public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.DependentSides.SuccessiveMonotonicity.CountStatements
import Zygmund.Proofs.MainBounds
import Zygmund.Continuous.ProjectionStrong
import Zygmund.DependentSides.Dyadic.ProjectionUpper
import Zygmund.DependentSides.SuccessiveMonotonicity.Endpoint
public import Zygmund.Continuous.Slicing.SliceCriteria
import Zygmund.DyadicFamilies.Signed.Exponents
import Zygmund.Counting.SignedCounts.Polynomial
import Zygmund.Counting.FiniteFamilies.ProjectionEstimates
import Zygmund.Counting.SignedCounts.FullGrid
import Zygmund.Continuous.WeightedTransfer
import Mathlib.Tactic

/-! # Exclusions for graphs and coordinate projections

Strict side-length and containment inequalities are expressed by their two
sets of coordinates. These sets supply the signs for the projection and
two-coordinate estimates.
-/

namespace Zygmund.Proofs
open Zygmund.Specification MeasureTheory
open scoped Classical ENNReal BigOperators

open Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria
  (ScaleExcludesPattern ScaleRealizesSign scaleExcludesPattern_graphScales)
open Zygmund.SuccessiveMonotonicity
  (dyadicSoriaUniform FamilyTwoCoordinateExclusions TuplesTwoCoordinateExclusions
    twoCoordinateRest soriaCount soriaWidthCount)

public theorem scaleSigns_of_tuplesExclude {m : ℕ} {S : Set (Fin m → ℝ)}
    {F P N : Set (Fin m)} (hPN : IsPatternOn F P N) (hex : TuplesExclude S P N) :
    ScaleExcludesPattern F (fun i => decide (i ∈ P)) S := by
  intro u hu v hv h
  apply hex
  refine ⟨u, hu, v, hv, ?_, ?_⟩
  · intro i hi
    have hF : i ∈ F := hPN.2 ▸ Or.inl hi
    simpa only [ScaleRealizesSign, decide_eq_true_eq, ite_eq_left hi] using h i hF
  · intro i hi
    have hF : i ∈ F := hPN.2 ▸ Or.inr hi
    have hn : i ∉ P := fun hp => Set.disjoint_left.1 hPN.1 hp hi
    simpa only [ScaleRealizesSign, decide_eq_true_eq, ite_eq_right hn] using h i hF

public theorem containmentSigns_of_excludes {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} {J : Finset (Fin m)} {P N : Set (Fin m)}
    (hPN : IsPatternOn (J : Set (Fin m)) P N) (hex : ExcludesContainmentPattern E P N) :
    Zygmund.DyadicFamilies.ExcludesPattern E J (fun i => if i ∈ P then 1 else -1) := by
  intro I hI K hK hint h
  apply hex
  refine ⟨I, hI, K, hK, hint, ?_, ?_⟩
  · intro i hi
    have hF : i ∈ (J : Set (Fin m)) := hPN.2 ▸ Or.inl hi
    have hsign := h i hF
    simp only [ite_eq_left hi, Zygmund.DyadicFamilies.factorSign] at hsign
    split at hsign
    · assumption
    · split at hsign <;> contradiction
  · intro i hi
    have hF : i ∈ (J : Set (Fin m)) := hPN.2 ▸ Or.inr hi
    have hn : i ∉ P := fun hp => Set.disjoint_left.1 hPN.1 hp hi
    have hsign := h i hF
    simp only [ite_eq_right hn, Zygmund.DyadicFamilies.factorSign] at hsign
    split at hsign
    · contradiction
    · split at hsign
      · assumption
      · contradiction

public theorem excludesOnSubsets_of_dyadicProjectionExclusions {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} {k : ℕ} (h : HasDyadicProjectionExclusions E k) :
    Zygmund.DyadicFamilies.ExcludesOnSubsets E k := by
  intro J hJ
  obtain ⟨P, N, hPN, h⟩ := h J hJ
  refine ⟨fun i => if i ∈ P then 1 else -1, fun i _ => ?_, containmentSigns_of_excludes hPN h⟩
  change (if i ∈ P then 1 else -1 : SignType) ≠ 0
  split <;> decide

public theorem graphSideLengthExclusion : GraphSideLengthExclusion := by
  intro n φ P hP hN
  have hex := scaleExcludesPattern_graphScales (phi := φ) hP hN
    (fun i => decide (i ∈ Fin.castSucc '' P)) (by simp)
  rintro ⟨u, hu, v, hv, hp, hn⟩
  apply hex u hu v hv
  intro i _
  by_cases hi : i ∈ Fin.castSucc '' P
  · simpa only [ScaleRealizesSign, decide_eq_true_eq, ite_eq_left hi] using hp i hi
  · simpa only [ScaleRealizesSign, decide_eq_true_eq, ite_eq_right hi] using hn i hi

public theorem continuousProjectionStrong : ContinuousProjectionStrong := by
  intro m N k hm hk hkm s A hs
  obtain ⟨C, hC, h⟩ :=
    Zygmund.WeightedFamilies.Continuous.projectionStrong_of_scaleExclusions m N hm s A hs
  refine ⟨C, hC, fun d hd hN S hS hex w hw hA => h d hd hN k hk hkm S hS ?_
    w hw.2 hw.1 ((rectangularCharacteristic_eq_library s w).ge.trans hA)⟩
  intro J hJ
  have hk' : k < m := by have := J.card_le_univ; simp at this; omega
  obtain ⟨P, N, hPN, hex⟩ := hex hk' J hJ
  exact ⟨fun i => decide (i ∈ P), scaleSigns_of_tuplesExclude hPN hex⟩

public theorem dyadicProjectionStrong : DyadicProjectionStrong := by
  intro m N k hm hk hkm s A hs
  obtain ⟨C, h⟩ := Zygmund.WeightedFamilies.Dyadic.projectionStrong_upper_uniform hm N s A hs
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun d hd hN D E hE hex w hw hA p hp => ?_⟩
  have hS := h d hd hN k hk hkm w hw.2 hw.1
    ((rectangularCharacteristic_eq_library s w).ge.trans hA) (fun i => (D i).toProofGrid) E hE
    (fun hlt => excludesOnSubsets_of_dyadicProjectionExclusions (hex hlt)) p hp
  exact Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg
      (div_nonneg (by linarith) (by linarith)) _)) hS

private theorem finsetPattern {m : ℕ} {a : Fin m} {P N : Set (Fin m)}
    (h : IsPatternOn {a}ᶜ P N) :
    Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions.IsPatternOn
      (Finset.univ.erase a) P.toFinset N.toFinset := by
  refine ⟨Finset.disjoint_left.2 (fun i hi hN => Set.disjoint_left.1 h.1
    (Set.mem_toFinset.1 hi) (Set.mem_toFinset.1 hN)), ?_⟩
  ext i
  have he : i ∈ P ∨ i ∈ N ↔ i ≠ a := by
    change i ∈ P ∪ N ↔ _
    rw [h.2]
    rfl
  simpa only [Finset.mem_union, Set.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    using he

public theorem tuplesTwoCoordinateExclusions_of_hasExclusions {m : ℕ} {α : Type*} [LinearOrder α]
    {V : Set (Fin m → α)} {i j : Fin m} (h : HasTwoCoordinateExclusions V i j) :
    TuplesTwoCoordinateExclusions V i j := by
  have hF (l : Fin m) : l ∈ twoCoordinateRest i j ↔ l ∈ ({i,j}ᶜ : Set (Fin m)) := by
    simp [twoCoordinateRest]
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · rintro ⟨u, hu, v, hv, hp, hn⟩
    exact h.1 ⟨u, hu, v, hv, fun l hl => hp l ((hF l).2 hl), fun l hl => hn l (by simpa using hl)⟩
  · rintro ⟨u, hu, v, hv, hp, hn⟩
    exact h.2.1 ⟨u, hu, v, hv, fun l hl => hp l ((hF l).2 hl), fun l hl => hn l (by simpa using hl)⟩
  · obtain ⟨P, N, hPN, hsep, hex⟩ := h.2.2 a ((hF a).1 ha)
    refine ⟨P.toFinset, N.toFinset, finsetPattern hPN, ?_, ?_⟩
    · simpa only [Set.mem_toFinset, and_comm] using hsep
    · rintro ⟨u, hu, v, hv, hp, hn⟩
      exact hex ⟨u, hu, v, hv, fun l hl => hp l (Set.mem_toFinset.2 hl),
        fun l hl => hn l (Set.mem_toFinset.2 hl)⟩

public theorem familyTwoCoordinateExclusions_of_containmentExclusions {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} {i j : Fin m} (h : HasTwoContainmentExclusions E i j) :
    FamilyTwoCoordinateExclusions E i j := by
  have hF (l : Fin m) : l ∈ twoCoordinateRest i j ↔ l ∈ ({i,j}ᶜ : Set (Fin m)) := by
    simp [twoCoordinateRest]
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · rintro ⟨I, hI, J, hJ, hint, hp, hn⟩
    exact h.1 ⟨I, hI, J, hJ, hint, fun l hl => hp l ((hF l).2 hl), fun l hl => hn l (by simpa using hl)⟩
  · rintro ⟨I, hI, J, hJ, hint, hp, hn⟩
    exact h.2.1 ⟨I, hI, J, hJ, hint, fun l hl => hp l ((hF l).2 hl), fun l hl => hn l (by simpa using hl)⟩
  · obtain ⟨P, N, hPN, hsep, hex⟩ := h.2.2 a ((hF a).1 ha)
    refine ⟨P.toFinset, N.toFinset, finsetPattern hPN, ?_, ?_⟩
    · simpa only [Set.mem_toFinset, and_comm] using hsep
    · rintro ⟨I, hI, J, hJ, hint, hp, hn⟩
      exact hex ⟨I, hI, J, hJ, hint, fun l hl => hp l (Set.mem_toFinset.2 hl),
        fun l hl => hn l (Set.mem_toFinset.2 hl)⟩

public theorem twoCoordinateLabelCount : TwoCoordinateLabelCount := by
  intro m hm
  obtain ⟨Cv, hCv, hv⟩ := soriaCount m hm
  obtain ⟨Cd, hCd, hd⟩ := soriaWidthCount m hm
  refine ⟨max Cv Cd, hCv.trans_le (le_max_left _ _), fun T i j hij => ⟨?_, ?_⟩⟩
  · intro V hV U hU hanti
    rw [add_comm (T : ℝ) 1]
    exact (hv T i j hij V (tuplesTwoCoordinateExclusions_of_hasExclusions hV) U hU hanti).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro d _ D E hE hex
    rw [add_comm (T : ℝ) 1]
    exact (hd d (fun i => (D i).toProofGrid.toCubeGrid) E hE i j hij
      (familyTwoCoordinateExclusions_of_containmentExclusions hex) T).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

public theorem dyadicTwoCoordinateEndpoint : DyadicTwoCoordinateEndpoint := by
  intro m N hm s A hs
  let P (d : Fin m → ℕ) (C : ℝ) :=
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      (∃ i j, i ≠ j ∧ HasTwoContainmentExclusions E i j) →
      ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
        EndpointEstimate (weightedMeasure w) rectangleIco E ((m : ℝ) - 5 / 2) C
  have hmono (d) (C C' : ℝ) (hle : C ≤ C') (h : P d C) : P d C' := by
    intro D E hE hex w hw hA f hf lam hlam
    exact (h D E hE hex w hw hA f hf lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl)
  obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono (by
    intro d hd
    obtain ⟨B, _, hB⟩ := dyadicSoriaUniform m hm d hd s A hs
    refine ⟨B, fun D E hE ⟨i, j, hij, hex⟩ w hw hA => ?_⟩
    let v := Zygmund.Weighted.positiveRepresentative w
    have hae := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
    have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
    have hvA := (Zygmund.Weighted.rectangularCharacteristic_congr_ae s hae).le.trans
      ((rectangularCharacteristic_eq_library s w).ge.trans hA)
    change EndpointEstimate (Zygmund.Weighted.weightedMeasure w) _ _ _ _
    rw [← Zygmund.Weighted.weightedMeasure_congr_ae hae]
    exact hB v hv hvA (fun i => (D i).toProofGrid) E hE i j hij (familyTwoCoordinateExclusions_of_containmentExclusions hex))
  exact ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun d hd hN => hmono d C _ (le_max_left _ _) (hC d hd hN)⟩

public theorem weightedNonincreasingEndpoint : WeightedNonincreasingEndpoint :=
  separatelyMonotoneMaximalEstimateAndSharpness.nonincreasingEndpoint

public theorem twoCoordinateDyadicProjection : TwoCoordinateDyadicProjection := by
  intro m hm d E i j hij h J hJ
  have hlt : J.card < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin, hJ]
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have heq : (J : Set (Fin m)) = {a}ᶜ := by
    have hsub : J ⊆ Finset.univ.erase a :=
      fun x hx => Finset.mem_erase.2 ⟨fun he => ha (he ▸ hx), Finset.mem_univ _⟩
    have hcard : (Finset.univ.erase a).card ≤ J.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hJ]
      omega
    rw [Finset.eq_of_subset_of_card_le hsub hcard]
    ext x
    simp
  rw [heq]
  by_cases hai : a = i
  · subst a
    exact ⟨{i,j}ᶜ, {j}, ⟨by simp, by ext x; by_cases hx : x = j <;> simp [hx, hij.symm]⟩, h.2.1⟩
  by_cases haj : a = j
  · subst a
    exact ⟨{i,j}ᶜ, {i}, ⟨by simp, by ext x; by_cases hx : x = i <;> simp [hx, hij]⟩, h.1⟩
  obtain ⟨P, N, hPN, _, hex⟩ := h.2.2 a (by simp [hai,haj])
  exact ⟨P, N, hPN, hex⟩

open Zygmund.DyadicFamilies.LabelCounting
  (card_le_projectionCount projectionCount_le_mul_pow)
open Zygmund.DyadicFamilies.HalfOpen.Counts.FullGrid (pairwiseDistinctCount_le_pow)
open Zygmund.DyadicFamilies.HalfOpen.Counts.Polynomial (pairwiseDistinctCount_le_projectionCount_of_excludesOnSubsets projectionCount_self)

public theorem projectionLabelCount : ProjectionLabelCount := by
  refine ⟨?_, ?_, ?_⟩
  · intro m k T _ hkm V hex
    rcases lt_or_eq_of_le hkm with hk | rfl
    · apply card_le_projectionCount
      intro J hJ
      obtain ⟨P, N, hPN, h⟩ := hex hk J hJ
      refine ⟨fun i => decide (i ∈ P), ?_⟩
      intro u hu v hv hsign
      apply h
      refine ⟨u, hu, v, hv, ?_, ?_⟩
      · intro i hi
        have hF : i ∈ (J : Set (Fin m)) := hPN.2 ▸ Or.inl hi
        simpa only [Zygmund.DyadicFamilies.LabelCounting.StrictSign, decide_eq_true_eq, ite_eq_left hi] using hsign i hF
      · intro i hi
        have hF : i ∈ (J : Set (Fin m)) := hPN.2 ▸ Or.inr hi
        have hn : i ∉ P := fun hp => Set.disjoint_left.1 hPN.1 hp hi
        simpa only [Zygmund.DyadicFamilies.LabelCounting.StrictSign, decide_eq_true_eq, ite_eq_right hn] using hsign i hF
    · change V.card ≤ Zygmund.DyadicFamilies.LabelCounting.projectionCount k k T
      rw [projectionCount_self]
      simpa using V.card_le_univ
  · intro m k T _ hkm d _ D E hE hex
    rcases lt_or_eq_of_le hkm with hk | rfl
    · exact pairwiseDistinctCount_le_projectionCount_of_excludesOnSubsets
        (D := fun i => (D i).toProofGrid.toCubeGrid) hE (excludesOnSubsets_of_dyadicProjectionExclusions (hex hk)) T
    · change LabelCounts.pairwiseDistinctCount E T ≤ Zygmund.DyadicFamilies.LabelCounting.projectionCount k k T
      rw [projectionCount_self]
      exact pairwiseDistinctCount_le_pow E T
  · intro m _
    refine ⟨(2 : ℝ) ^ m, by positivity, fun k T hk => ?_⟩
    have hsum : (∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) ≤ (2 : ℝ) ^ m := by
      rw [← Nat.cast_ofNat (R := ℝ), ← Nat.cast_pow, ← Nat.sum_range_choose, Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun _ _ _ => Nat.cast_nonneg _
    have h := projectionCount_le_mul_pow m k T
    rw [Real.rpow_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_right hsum (by positivity))

end Zygmund.Proofs
