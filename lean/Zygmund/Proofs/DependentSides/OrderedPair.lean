module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.ConcreteDependentSideExamples
import Zygmund.Proofs.MainBounds
import Zygmund.Proofs.DependentSides.ProjectionExclusions
import Zygmund.Proofs.DependentSides.FreeSideLowerBounds
import Zygmund.Counting.SignedCounts.Intersection
import Zygmund.Continuous.WeightedTransfer
import Zygmund.Endpoint.SliceInjectivity
import Zygmund.Endpoint.RoundedScales
import Mathlib.Tactic

/-! # The two dependent sides that are ordered together -/

namespace Zygmund.Proofs
open Zygmund.Specification MeasureTheory _root_.Zygmund.Specification.LabelCounts
open scoped Classical BigOperators ENNReal

private theorem orderedPair_form : orderedPairSideLengths =
    Set.range (fun u : Fin 2 → PositiveSide =>
      ![(u 0 : ℝ), (u 1 : ℝ), (u 0 : ℝ) * (u 1 : ℝ), ((u 0 : ℝ) * (u 1 : ℝ)) ^ (2 : ℕ)]) := by
  apply congrArg Set.range
  funext u i
  fin_cases i <;> simp [Fin.prod_univ_two, Fin.append, Fin.addCases, mul_pow]

private theorem orderedPairLabel_card {T : ℕ} (U : Finset (Fin 4 → Fin (T+1)))
    (hanti : IsAntichain (· ≤ ·) (U : Set (Fin 4 → Fin (T + 1))))
    (hsame : ∀ u ∈ U, ∀ v ∈ U, u 0 = v 0 → u 1 = v 1 → u ≤ v ∨ v ≤ u)
    (hstrict : ∀ u ∈ U, ∀ v ∈ U, u 0 < v 0 → u 1 < v 1 → u ≤ v) :
    Set.InjOn (fun v : Fin 4 → Fin (T+1) => (v 0, v 1)) (U : Set (Fin 4 → Fin (T + 1))) ∧ U.card ≤ 2*T+1 := by
  have hinj : Set.InjOn (fun v : Fin 4 → Fin (T+1) => (v 0, v 1)) (U : Set (Fin 4 → Fin (T + 1))) := by
    intro u hu v hv h
    by_contra hne
    rcases hsame u hu v hv (congrArg Prod.fst h) (congrArg Prod.snd h) with h | h
    · exact hanti hu hv hne h
    · exact hanti hv hu (Ne.symm hne) h
  let key (v : Fin 4 → Fin (T+1)) : Fin (2*T+1) :=
    ⟨(v 0).val + T - (v 1).val, by have := (v 0).isLt; omega⟩
  refine ⟨hinj, ?_⟩
  have hkey : Set.InjOn key (U : Set (Fin 4 → Fin (T + 1))) := by
    intro u hu v hv h
    have heq : (u 0).val + T - (u 1).val = (v 0).val + T - (v 1).val := congrArg Fin.val h
    have hU := (u 1).isLt
    have hV := (v 1).isLt
    rcases lt_trichotomy (u 0) (v 0) with hlt | h0 | hgt
    · have hlt' : u 1 < v 1 := by
        change (u 1).val < (v 1).val
        have : (u 0).val < (v 0).val := hlt
        omega
      exact (hanti hu hv (fun h => hlt.ne (congrFun h 0)) (hstrict u hu v hv hlt hlt')).elim
    · apply hinj hu hv
      refine Prod.ext h0 (Fin.ext ?_)
      change (u 1).val = (v 1).val
      have : (u 0).val = (v 0).val := congrArg Fin.val h0
      omega
    · have hgt' : v 1 < u 1 := by
        change (v 1).val < (u 1).val
        have : (v 0).val < (u 0).val := hgt
        omega
      exact (hanti hv hu (fun h => hgt.ne (congrFun h 0)) (hstrict v hv u hu hgt hgt')).elim
  simpa only [Finset.card_image_of_injOn hkey, Fintype.card_fin] using (U.image key).card_le_univ

private theorem orderedLabels :
    ∀ (T : ℕ) (label : Fin 4 → ℝ → Fin (T + 1)), (∀ i, Monotone (label i)) →
    ∀ U : Finset (Fin 4 → Fin (T + 1)),
      (↑U : Set (Fin 4 → Fin (T + 1))) ⊆ (fun a i => label i (a i)) '' orderedPairSideLengths →
      IsAntichain (· ≤ ·) (↑U : Set (Fin 4 → Fin (T + 1))) →
      Set.InjOn (fun v : Fin 4 → Fin (T + 1) => (v 0, v 1)) ↑U ∧ U.card ≤ 2 * T + 1 := by
  intro T label hlabel U hU hanti
  rw [orderedPair_form] at hU
  apply orderedPairLabel_card U hanti
  · intro u hu v hv h0 h1
    obtain ⟨_, ⟨s,rfl⟩,rfl⟩ := hU hu
    obtain ⟨_, ⟨t,rfl⟩,rfl⟩ := hU hv
    let p : ℝ := s 0 * s 1
    let q : ℝ := t 0 * t 1
    have hnonneg : 0 ≤ p := (mul_pos (s 0).2 (s 1).2).le
    have hnonneg' : 0 ≤ q := (mul_pos (t 0).2 (t 1).2).le
    have hle :
        ∀ {p q : ℝ}, 0 ≤ p → p ≤ q →
        label 2 p ≤ label 2 q ∧ label 3 (p ^ (2 : ℕ)) ≤ label 3 (q ^ (2 : ℕ)) :=
      fun hp hpq => ⟨hlabel 2 hpq, hlabel 3 (pow_le_pow_left₀ hp hpq 2)⟩
    rcases le_total p q with h | h
    · exact Or.inl (fun i => by fin_cases i; exacts [h0.le, h1.le, (hle hnonneg h).1, (hle hnonneg h).2])
    · exact Or.inr (fun i => by fin_cases i; exacts [h0.ge, h1.ge, (hle hnonneg' h).1, (hle hnonneg' h).2])
  · intro u hu v hv h0 h1
    obtain ⟨_, ⟨s,rfl⟩,rfl⟩ := hU hu
    obtain ⟨_, ⟨t,rfl⟩,rfl⟩ := hU hv
    have hs : (s 0 : ℝ) ≤ t 0 := le_of_not_gt (fun h => h0.not_ge (hlabel 0 h.le))
    have ht : (s 1 : ℝ) ≤ t 1 := le_of_not_gt (fun h => h1.not_ge (hlabel 1 h.le))
    have hprod := mul_le_mul hs ht (s 1).2.le (t 0).2.le
    intro i
    fin_cases i
    · exact h0.le
    · exact h1.le
    · exact hlabel 2 hprod
    · exact hlabel 3 (pow_le_pow_left₀ (mul_pos (s 0).2 (s 1).2).le hprod 2)

public theorem roundedOrderedPairLabelBound : RoundedOrderedPairLabelBound := by
  intro D T
  let E := roundedRectangles (d := fun _ : Fin 4 => 1) D orderedPairSideLengths
  have hgrid : E ⊆ halfOpenGridRectangles D := by
    rintro R ⟨a, _, ha⟩ i
    exact ⟨a i, ha i⟩
  have hlabel : ∀ H r, AdmissiblePairwiseLabels E T H r →
      ∀ U : Finset (Fin 4 → Fin (T + 1)), U ⊆ labelImage r H →
      IsIncomparable U →
        Set.InjOn (fun v : Fin 4 → Fin (T + 1) => (v 0, v 1)) (U : Set (Fin 4 → Fin (T + 1))) ∧ U.card ≤ 2 * T + 1 := by
    intro H r h U hU hanti
    have hex (v : Fin 4 → Fin (T+1)) (hv : v ∈ U) :
        ∃ (I : Rectangle (fun _ : Fin 4 => 1)), I ∈ H ∧ labelVector r I = v ∧
          ∃ s : Fin 2 → PositiveSide, ∀ i, I i ∈ (D i).cubes
            (rounding (![(s 0 : ℝ), (s 1 : ℝ), (s 0 : ℝ) * (s 1 : ℝ),
              ((s 0 : ℝ) * (s 1 : ℝ)) ^ (2 : ℕ)] i)) := by
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (hU hv)
      obtain ⟨a, ⟨s, hs, rfl⟩, hR⟩ := h.1 hI
      rw [orderedPair_form] at hs
      obtain ⟨t, rfl⟩ := hs
      exact ⟨I, hI, rfl, t, hR⟩
    let tuple (s : Fin 2 → PositiveSide) : Fin 4 → ℝ :=
      ![(s 0 : ℝ), (s 1 : ℝ), (s 0 : ℝ) * (s 1 : ℝ),
        ((s 0 : ℝ) * (s 1 : ℝ)) ^ (2 : ℕ)]
    have hpos (s : Fin 2 → PositiveSide) (i : Fin 4) : 0 < tuple s i := by
      fin_cases i
      · exact (s 0).2
      · exact (s 1).2
      · exact mul_pos (s 0).2 (s 1).2
      · exact pow_pos (mul_pos (s 0).2 (s 1).2) _
    have hle {I J : Rectangle (fun _ : Fin 4 => 1)} (hI : I ∈ H) (hJ : J ∈ H)
        {s t : Fin 2 → PositiveSide}
        (hs : ∀ i, I i ∈ (D i).cubes (rounding (tuple s i)))
        (ht : ∀ i, J i ∈ (D i).cubes (rounding (tuple t i)))
        (i : Fin 4) (hle : tuple s i ≤ tuple t i) :
        labelVector r I i ≤ labelVector r J i := by
      apply h.2.2 i (I i) (Finset.mem_image_of_mem _ hI) (J i) (Finset.mem_image_of_mem _ hJ)
      let D' := (D i).toProofGrid.toCubeGrid
      have hD' : Zygmund.RectangleGeometry.IcoGrid D' :=
        ⟨(D i).pairwise_disjoint, (D i).covers, (D i).nested⟩
      obtain ⟨x, hxI, hxJ⟩ := Zygmund.DyadicFamilies.rectanglesIntersect_iff.1 (h.2.1 I hI J hJ) i
      exact Zygmund.Endpoint.cubeIco_subset_of_mem_cubes_of_scale_le D' hD'
        (hs i) (ht i) (Zygmund.Endpoint.rounding_mono (hpos s i) hle) hxI hxJ
    have hstrict {I J : Rectangle (fun _ : Fin 4 => 1)} (hI : I ∈ H) (hJ : J ∈ H)
        {s t : Fin 2 → PositiveSide}
        (hs : ∀ i, I i ∈ (D i).cubes (rounding (tuple s i)))
        (ht : ∀ i, J i ∈ (D i).cubes (rounding (tuple t i)))
        (i : Fin 4) (hlt : labelVector r I i < labelVector r J i) : tuple s i ≤ tuple t i :=
      le_of_not_gt (fun hh => hlt.not_ge (hle hJ hI ht hs i hh.le))
    apply orderedPairLabel_card U hanti
    · intro u hu v hv h0 h1
      obtain ⟨I, hI, rfl, s, hs⟩ := hex u hu
      obtain ⟨J, hJ, rfl, t, ht⟩ := hex v hv
      let p : ℝ := (s 0 : ℝ) * (s 1 : ℝ)
      let q : ℝ := (t 0 : ℝ) * (t 1 : ℝ)
      rcases le_total p q with h | h
      · refine Or.inl (fun i => ?_)
        fin_cases i
        · exact h0.le
        · exact h1.le
        · exact hle hI hJ hs ht 2 h
        · exact hle hI hJ hs ht 3 (pow_le_pow_left₀ (mul_pos (s 0).2 (s 1).2).le h 2)
      · refine Or.inr (fun i => ?_)
        fin_cases i
        · exact h0.ge
        · exact h1.ge
        · exact hle hJ hI ht hs 2 h
        · exact hle hJ hI ht hs 3 (pow_le_pow_left₀ (mul_pos (t 0).2 (t 1).2).le h 2)
    · intro u hu v hv h0 h1
      obtain ⟨I, hI, rfl, s, hs⟩ := hex u hu
      obtain ⟨J, hJ, rfl, t, ht⟩ := hex v hv
      have hprod : (s 0 : ℝ) * (s 1 : ℝ) ≤ (t 0 : ℝ) * (t 1 : ℝ) :=
        mul_le_mul (hstrict hI hJ hs ht 0 h0) (hstrict hI hJ hs ht 1 h1) (s 1).2.le (t 0).2.le
      intro i
      fin_cases i
      · exact h0.le
      · exact h1.le
      · exact hle hI hJ hs ht 2 hprod
      · exact hle hI hJ hs ht 3 (pow_le_pow_left₀ (mul_pos (s 0).2 (s 1).2).le hprod 2)
  refine ⟨hlabel, ?_⟩
  exact Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection.pairwiseWidthCount_le fun H r hadm =>
    Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection.ambientWidth_le fun U hU hanti =>
      (hlabel H r hadm U hU hanti).2

public theorem orderedCoordinatePairBounds : OrderedCoordinatePairBounds := by
  refine ⟨orderedLabels, ?_⟩
  intro s A hs
  let d : Fin 4 → ℕ := fun _ => 1
  let D : ℝ := (8 : ℝ) ^ ((4 : ℝ) * s) * A
  obtain ⟨K, hK, hT⟩ := Zygmund.WeightedFamilies.Continuous.continuousTransfer_doubling_uniform 4 D
  obtain ⟨C, hC, hD⟩ := labelCountGrowth.endpoint 4 4 (by decide) s A 1 0 hs zero_le_one le_rfl
  have hKpos := zero_lt_one.trans_le hK
  have hlog := Real.log_nonneg hK
  refine ⟨3 ^ (4 : ℕ) * (C * 2) * K * (1 + Real.log K) ^ (1 : ℝ), by positivity, ?_⟩
  intro w hw hA
  have hS := monomialLengths_positive ![![1,1], ![2,2]]
  have hsum : ∑ i, d i = 4 := by decide
  let v := Zygmund.Weighted.positiveRepresentative w
  have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1
  have hae := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
  have hvA' := (Zygmund.Weighted.rectangularCharacteristic_congr_ae s hae).le.trans
    ((rectangularCharacteristic_eq_library s w).ge.trans hA)
  have hvA : ApBound s A v := (rectangularCharacteristic_eq_library s v).le.trans hvA'
  have hdoub := Zygmund.WeightedFamilies.Continuous.familyDoubling_scaleRectangles_of_ap hS hs hv hvA'
  rw [hsum] at hdoub
  constructor
  · change EndpointEstimate (Zygmund.Weighted.weightedMeasure w) _ _ _ _
    rw [← Zygmund.Weighted.weightedMeasure_congr_ae hae]
    refine (hT d hsum orderedPairSideLengths hS _ hdoub).2.1 zero_le_one (by positivity) ?_
    intro τ
    let Ds : ∀ i, HalfOpenGrid (d i) := fun i =>
      let H := Zygmund.WeightedFamilies.Continuous.roundedHalfOpenGrid (τ i)
      ⟨H.cubes, H.side_length, H.pairwise_disjoint, H.covers, H.nested⟩
    let G := Zygmund.DyadicFamilies.Continuous.roundedFamily τ orderedPairSideLengths
    have hG : G = roundedRectangles Ds orderedPairSideLengths := by
      ext R
      constructor
      · rintro ⟨u, hu, hR⟩
        exact ⟨_, ⟨u, hu, rfl⟩, hR⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, hR⟩
        exact ⟨u, hu, hR⟩
    have hcnt : CountGrowth (widthCount G) 2 1 0 := by
      intro T hT'
      rw [Real.rpow_one, Real.rpow_zero, mul_one]
      change (pairwiseWidthCount G ⌊T⌋₊ : ℝ) ≤ _
      rw [hG]
      have h := Nat.cast_le (α := ℝ) |>.2 (roundedOrderedPairLabelBound Ds ⌊T⌋₊).2
      push_cast at h
      exact h.trans (by linarith [Nat.floor_le hT'])
    have hh := hD d (fun _ => Nat.zero_lt_one) hsum Ds G
      (Zygmund.WeightedFamilies.Continuous.roundedFamily_subset_halfOpenGrid τ _) v
      ⟨hv.2, ae_of_all _ hv.1⟩ hvA 2 (by norm_num) hcnt
    intro f hf lam hlam
    have he := hh f hf lam hlam
    simp only [Real.rpow_zero, mul_one] at he
    exact he
  · obtain ⟨c, hc, h⟩ := monomialSideSharpness.continuous 2 2 4 (by decide) (by decide)
    have hlow := (h d (fun _ => Nat.zero_lt_one) hsum ![![1,1], ![2,2]]).2
    norm_num at hlow
    exact hlow

end Zygmund.Proofs
