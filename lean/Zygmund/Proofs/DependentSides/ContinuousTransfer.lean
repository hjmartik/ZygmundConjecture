module

public import Zygmund.Specification.DependentSides
import Zygmund.Proofs.DependentSides.ProjectionExclusions
public import Zygmund.Specification.Counting
import Zygmund.Proofs.MainBounds
import Zygmund.Proofs.LabelCounting.FullGridBounds
import Zygmund.Continuous.WeightedTransfer
import Zygmund.Continuous.IndependentSide
import Zygmund.DyadicFamilies.Slicing
import Zygmund.DependentSides.IndependentSide.Rounding
import Zygmund.Continuous.Slicing.WeightNorm
import Zygmund.Slicing.Geometry
import Mathlib.Tactic

/-! # Side exclusions under rounding and continuous endpoint estimates -/

namespace Zygmund.Proofs
open Zygmund.Specification MeasureTheory
open scoped Classical ENNReal BigOperators

open Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria
  (roundedFamily_excludesPattern_of_scaleExcludesPattern)
open Zygmund.WeightedFamilies.Continuous
  (roundedHalfOpenGrid roundedFamily_subset_halfOpenGrid
    familyDoubling_scaleRectangles_of_ap continuousTransfer_doubling_uniform)
open Zygmund.DyadicFamilies.Continuous (roundedFamily RealizesSign)

private theorem roundedExcludes {m : ℕ} {d : Fin m → ℕ}
    {S : Set (Fin m → ℝ)} (hS : ∀ a ∈ S, ∀ i, 0 < a i)
    {F P N : Set (Fin m)} (hPN : IsPatternOn F P N) (hex : TuplesExclude S P N)
    (τ : ∀ i, Fin (d i) → Fin 3) : ExcludesContainmentPattern (roundedFamily τ S) P N := by
  have h := roundedFamily_excludesPattern_of_scaleExcludesPattern hS
    (scaleSigns_of_tuplesExclude hPN hex) τ
  rintro ⟨I, hI, J, hJ, hint, hp, hn⟩
  apply h I hI J hJ hint
  intro i hi
  rw [← hPN.2] at hi
  rcases hi with hi | hi
  · have hp' : Zygmund.RectangleGeometry.cubeIco (I i) ⊂ Zygmund.RectangleGeometry.cubeIco (J i) := hp i hi
    simpa only [RealizesSign, decide_eq_true_eq, ite_eq_left hi] using hp'
  · have hip : i ∉ P := fun hpi => Set.disjoint_left.1 hPN.1 hpi hi
    have hn' : Zygmund.RectangleGeometry.cubeIco (J i) ⊂ Zygmund.RectangleGeometry.cubeIco (I i) := hn i hi
    simpa only [RealizesSign, decide_eq_true_eq, ite_eq_right hip] using hn'

private theorem twoCoordinateRoundedExclusions {m : ℕ} {d : Fin m → ℕ}
    {S : Set (Fin m → ℝ)} (hS : ∀ a ∈ S, ∀ i, 0 < a i)
    {i j : Fin m} (hex : HasTwoCoordinateExclusions S i j)
    (τ : ∀ i, Fin (d i) → Fin 3) : HasTwoContainmentExclusions (roundedFamily τ S) i j := by
  let F : Set (Fin m) := {i,j}ᶜ
  have hPi : IsPatternOn (F ∪ {i}) F {i} := ⟨by simp [F], rfl⟩
  have hPj : IsPatternOn (F ∪ {j}) F {j} := ⟨by simp [F], rfl⟩
  refine ⟨roundedExcludes hS hPi hex.1 τ, roundedExcludes hS hPj hex.2.1 τ, fun a ha => ?_⟩
  obtain ⟨P, N, hPN, hsep, h⟩ := hex.2.2 a ha
  exact ⟨P, N, hPN, hsep, roundedExcludes hS hPN h τ⟩

public theorem continuousTwoCoordinateEndpoint : ContinuousTwoCoordinateEndpoint := by
  intro m N hm s A hs
  obtain ⟨C₀, h₀, hDy⟩ := dyadicTwoCoordinateEndpoint m N hm s A hs
  let D : ℝ := (8 : ℝ) ^ ((N : ℝ) * s) * A
  obtain ⟨K, hK, hT⟩ := continuousTransfer_doubling_uniform N D
  let α : ℝ := (m : ℝ) - 5 / 2
  have hα : 0 ≤ α := by dsimp [α]; exact sub_nonneg.2 ((by norm_num : (5 / 2 : ℝ) ≤ 4).trans (by exact_mod_cast hm))
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hlog : 0 ≤ Real.log K := Real.log_nonneg hK
  refine ⟨3 ^ N * C₀ * K * (1 + Real.log K) ^ α, by positivity, ?_⟩
  intro d hd hN S hS ⟨i, j, hij, hex⟩ w hw hA
  let v := Zygmund.Weighted.positiveRepresentative w
  have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
  have hae := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
  have hvA : ApBound s A v := by
    unfold ApBound
    rw [rectangularCharacteristic_eq_library, Zygmund.Weighted.rectangularCharacteristic_congr_ae s hae,
      ← rectangularCharacteristic_eq_library]
    exact hA
  have hD := familyDoubling_scaleRectangles_of_ap hS hs hv
    ((rectangularCharacteristic_eq_library s v).ge.trans hvA)
  rw [hN] at hD
  change EndpointEstimate (Zygmund.Weighted.weightedMeasure w) _ _ _ _
  rw [← Zygmund.Weighted.weightedMeasure_congr_ae hae]
  refine (hT d hN S hS _ hD).2.1 hα h₀.le (fun τ => ?_)
  let G : ∀ i, HalfOpenGrid (d i) := fun i =>
    let H := roundedHalfOpenGrid (τ i)
    ⟨H.cubes, H.side_length, H.pairwise_disjoint, H.covers, H.nested⟩
  exact hDy d hd hN G (roundedFamily τ S) (roundedFamily_subset_halfOpenGrid τ S)
    ⟨i, j, hij, twoCoordinateRoundedExclusions hS hex τ⟩ v
    ⟨hv.2, ae_of_all _ hv.1⟩ hvA

public theorem roundedIndependentSideFamily : RoundedIndependentSideFamily := by
  have hround (k : ℤ) : rounding ((2 : ℝ) ^ (k - 2 : ℤ)) = k :=
    (Zygmund.Endpoint.rounding_eq_iff (zpow_pos two_pos _) k).2
      ⟨zpow_lt_zpow_right₀ one_lt_two (by omega), le_rfl⟩
  refine ⟨fun k => ⟨_, zpow_pos two_pos _, hround k⟩, ?_⟩
  intro n _ d _ D S _
  ext R
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hR⟩
    exact ⟨⟨_, ⟨Fin.init t, ht.1, rfl⟩, fun i => hR i.castSucc⟩,
      Set.mem_iUnion.2 ⟨_, hR (Fin.last n)⟩⟩
  · rintro ⟨⟨_, ⟨u, hu, rfl⟩, hR⟩, ht⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ht
    let t : Fin (n + 1) → ℝ := Fin.snoc u ((2 : ℝ) ^ (k - 2 : ℤ))
    refine ⟨_, ⟨t, ⟨by simpa [t] using hu, by simpa only [t, Fin.snoc_last] using zpow_pos (two_pos : (0 : ℝ) < 2) (k - 2)⟩, rfl⟩, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa only [t, Fin.snoc_last, hround] using hk
    | cast i => simpa only [t, Fin.snoc_castSucc, initialProjection] using hR i

open Zygmund.Specification.LabelCounts
/-- Adjoining one ordered side bounds the width by the count on the remaining sides. -/
public theorem independentSideWidthCount : IndependentSideWidthCount :=
  Zygmund.Proofs.Supporting.independentSideWidthCount

public theorem roundedIndependentSideCount : RoundedIndependentSideCount := by
  intro n hn d hd D S hS T
  rw [roundedIndependentSideFamily.2 n hn d hd D S hS]
  exact Zygmund.Proofs.Supporting.independentSideWidthCount hn D _ (by
    rintro R ⟨a, _, ha⟩ i
    exact ⟨a i, ha i⟩) T

private def shiftGrid {m : ℕ} {d : Fin m → ℕ}
    (τ : ∀ i, Fin (d i) → Fin 3) (i : Fin m) : HalfOpenGrid (d i) :=
  let H := roundedHalfOpenGrid (τ i)
  ⟨H.cubes, H.side_length, H.pairwise_disjoint, H.covers, H.nested⟩

private theorem roundedRectangles_shiftGrid {m : ℕ} {d : Fin m → ℕ}
    (τ : ∀ i, Fin (d i) → Fin 3) (S : Set (Fin m → ℝ)) :
    roundedRectangles (shiftGrid τ) S = roundedFamily τ S := by
  ext R
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hR⟩
    exact ⟨a, ha, hR⟩
  · rintro ⟨a, ha, hR⟩
    exact ⟨_, ⟨a, ha, rfl⟩, hR⟩

private theorem roundedProjectionExclusions {m k : ℕ} {d : Fin m → ℕ}
    {S : Set (Fin m → ℝ)} (hS : ∀ a ∈ S, ∀ i, 0 < a i)
    (hex : HasProjectionExclusions S k) (τ : ∀ i, Fin (d i) → Fin 3) :
    HasDyadicProjectionExclusions (roundedFamily τ S) k := by
  intro J hJ
  obtain ⟨P, N, hPN, h⟩ := hex J hJ
  exact ⟨P, N, hPN, roundedExcludes hS hPN h τ⟩

private theorem adjoined_positive {m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : ∀ a ∈ S, ∀ i, 0 < a i) :
    ∀ u ∈ adjoinSideLength S, ∀ i, 0 < u i := by
  intro u hu i
  induction i using Fin.lastCases with
  | last => exact hu.2
  | cast j => exact hS (Fin.init u) hu.1 j

public theorem continuousIndependentSideEndpoint : ContinuousIndependentSideEndpoint := by
  intro n N k hn hk hkn s A D hs
  let P (d : Fin (n+1) → ℕ) (C : ℝ) :=
    ∀ S : Set (Fin n → ℝ), (∀ a ∈ S, ∀ i, 0 < a i) → HasProjectionExclusions S k →
    ∀ w : Point d → ℝ, IsWeight w → SliceApBound s A w →
    FamilyDoubling (weightedMeasure w) D (scaleRectangles (adjoinSideLength S)) →
    EndpointEstimate (weightedMeasure w) openRectangle (scaleRectangles (adjoinSideLength S)) k C
  have hmono (d) (C C' : ℝ) (hle : C ≤ C') (h : P d C) : P d C' := by
    intro S hS hex w hw hslice hD f hf lam hlam
    exact (h S hS hex w hw hslice hD f hf lam hlam).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl)
  have fix (d : Fin (n+1) → ℕ) (hd : ∀ i, 0 < d i) : ∃ C, P d C := by
    let d' : Fin n → ℕ := fun i => d i.castSucc
    obtain ⟨B, _, hB⟩ := dyadicProjectionStrong n (∑ i, d' i) k hn hk hkn.le 2 1 one_lt_two
    obtain ⟨C, hC⟩ := Zygmund.WeightedFamilies.Continuous.independentSide_endpoint
      n (∑ i, d i) (by omega) s A D B k hs (Nat.cast_nonneg _)
    refine ⟨C, fun S hS hex w hw hslice hD => ?_⟩
    let v := Zygmund.Weighted.positiveRepresentative w
    have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
    have hae := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
    have hslice' : Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight (Fin.last n) s A w := by
      filter_upwards [hslice] with t ht
      rw [Zygmund.DyadicFamilies.Slicing.rectangularCharacteristic_slice_last,
        ← rectangularCharacteristic_eq_library]
      exact ht
    change EndpointEstimate (Zygmund.Weighted.weightedMeasure w) _ _ _ _
    rw [← Zygmund.Weighted.weightedMeasure_congr_ae hae]
    refine hC d hd rfl S hS ?_ v hv
      (Zygmund.WeightedFamilies.sliceWeight_positiveRepresentative hw.2 hslice') ?_
    · intro τ p hp _
      have h1 : IsWeight (fun _ : Point d' => 1) :=
        ⟨Zygmund.Weighted.isWeight_one.2, ae_of_all _ (fun _ => zero_lt_one)⟩
      have hA : ApBound 2 1 (fun _ : Point d' => 1) := by
        unfold ApBound
        rw [rectangularCharacteristic_eq_library]
        exact Zygmund.DyadicFamilies.HalfOpen.rectangularCharacteristic_one_le_ofReal_one
      have h := hB d' (fun i => hd i.castSucc) rfl (shiftGrid τ) (roundedFamily τ S)
        (roundedFamily_subset_halfOpenGrid τ S) (fun _ => roundedProjectionExclusions hS hex τ)
        (fun _ => 1) h1 hA p hp
      change Zygmund.DyadicFamilies.FixedFamily.StrongBound (Zygmund.Weighted.weightedMeasure (fun _ : Point d' => 1))
        _ _ _ _ at h
      rw [Zygmund.Weighted.weightedMeasure_one] at h
      exact Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.maximalOpNorm_le_of_strongBound h
    · rw [Zygmund.Weighted.weightedMeasure_congr_ae hae]
      exact hD
  obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono fix
  exact ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun d hd hN => hmono d C _ (le_max_left _ _) (hC d hd hN)⟩

public theorem continuousIndependentSideCountingEndpoint : ContinuousIndependentSideCountingEndpoint := by
  intro n N k hn hk hkn s A hs
  let D : ℝ := 8 ^ ((N : ℝ) * s) * A
  obtain ⟨K, hK, hT⟩ := continuousTransfer_doubling_uniform N D
  obtain ⟨B, hB, hpol⟩ := projectionLabelCount.power n (by omega)
  obtain ⟨C, hC, hDy⟩ := labelCountGrowth.endpoint (n + 1) N (by omega) s A k 0 hs (Nat.cast_nonneg _) le_rfl
  have hKpos := zero_lt_one.trans_le hK
  have hlog := Real.log_nonneg hK
  refine ⟨3 ^ N * (C * B) * K * (1 + Real.log K) ^ (k : ℝ), by positivity, ?_⟩
  intro d hd hN S hS hex w hw hA
  let v := Zygmund.Weighted.positiveRepresentative w
  have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
  have hae := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
  have hvA : ApBound s A v := by
    unfold ApBound
    rw [rectangularCharacteristic_eq_library, Zygmund.Weighted.rectangularCharacteristic_congr_ae s hae,
      ← rectangularCharacteristic_eq_library]
    exact hA
  have hD := familyDoubling_scaleRectangles_of_ap (adjoined_positive hS) hs hv
    ((rectangularCharacteristic_eq_library s v).ge.trans hvA)
  rw [hN] at hD
  change EndpointEstimate (Zygmund.Weighted.weightedMeasure w) _ _ _ _
  rw [← Zygmund.Weighted.weightedMeasure_congr_ae hae]
  refine (hT d hN _ (adjoined_positive hS) _ hD).2.1 (Nat.cast_nonneg k) (mul_nonneg hC.le hB.le) ?_
  intro τ
  let τ' := fun i : Fin n => τ i.castSucc
  let G := roundedFamily τ (adjoinSideLength S)
  let G' := roundedFamily τ' S
  have hwid (T : ℕ) : pairwiseWidthCount G T ≤ pairwiseDistinctCount G' T := by
    dsimp only [G, G']
    rw [← roundedRectangles_shiftGrid, ← roundedRectangles_shiftGrid]
    exact roundedIndependentSideCount n (by omega) d hd (shiftGrid τ) S hS T
  have hcount : CountGrowth (widthCount G) B (k : ℝ) (0 : ℝ) := by
    intro T hT
    rw [Real.rpow_zero, mul_one]
    change (pairwiseWidthCount G ⌊T⌋₊ : ℝ) ≤ _
    refine (Nat.cast_le.2 (hwid _)).trans ((Nat.cast_le.2 ?_).trans ((hpol k ⌊T⌋₊ hkn.le).trans ?_))
    · exact projectionLabelCount.dyadic n k _ (by omega) hkn.le _ (fun i => hd i.castSucc)
        (shiftGrid τ') G' (roundedFamily_subset_halfOpenGrid τ' S) (fun _ => roundedProjectionExclusions hS hex τ')
    · rw [Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le hT]) _) hB.le
  have h := hDy d hd hN (shiftGrid τ) G (roundedFamily_subset_halfOpenGrid τ _) v
    ⟨hv.2, ae_of_all _ hv.1⟩ hvA B hB hcount
  intro f hf lam hlam
  have h' := h f hf lam hlam
  simp only [Real.rpow_zero, mul_one] at h'
  exact h'

end Zygmund.Proofs
