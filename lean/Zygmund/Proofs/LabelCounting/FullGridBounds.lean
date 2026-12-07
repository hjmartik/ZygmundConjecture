module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.FixedFamily
public import Zygmund.Specification.CountingOverlap
public import Zygmund.Specification.WeaklyIncomparable
public import Zygmund.Proofs.LabelCounting.StoppingLabels
public import Zygmund.Proofs.MainBounds
import Zygmund.MaximalEstimates.FullGrid.ByFactors
import Zygmund.DyadicFamilies.Slicing
import Zygmund.Counting.IndependentCoordinateWidth
import Zygmund.Counting.MixedSignsAndOverlap
import Zygmund.Counting.SignedCounts.FullGrid
import Zygmund.Slicing.IndependentSideEndpoint
import Zygmund.FixedFamily.Exhaustion.StrongRange
import Zygmund.Slicing.Endpoint

/-! # Full-grid and independent-factor consequences of the labelled estimates -/

namespace Zygmund.Proofs.Supporting
open _root_.Zygmund.Specification _root_.Zygmund.Statements
open MeasureTheory
open scoped ENNReal Classical BigOperators

/-- Incomparability of the labels implies injectivity of projection off the last factor. -/
public theorem independentSideWidthCount : IndependentSideWidthCount := by
  intro n d hn D E hE T
  open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection in
  open Zygmund.HalfOpen.Counts in
  refine pairwiseWidthCount_le fun H r hadm => ?_
  obtain ⟨hr, hlabels⟩ := projectedLabelling E ((D (Fin.last n)).toProofGrid.toCubeGrid)
    H r (by
      refine ⟨?_, hadm.2⟩
      intro R hR
      obtain ⟨hfirst, hlast⟩ := hadm.1 hR
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hlast
      exact ⟨hfirst, k, hk⟩)
  exact ((width_le_card_projected (Zygmund.DyadicFamilies.LabelCounting.labelImage r H)).trans_eq
    (congrArg Finset.card hlabels.symm)).trans (card_labelImage_le_pairwiseDistinctCount hr)

/-- The full-grid width bound gives the weighted endpoint with `m - 1` logarithms. -/
public theorem weightedFullGridEndpoint : WeightedFullGridEndpoint := by
  intro m N hm s A hs
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨C, hC, hbound⟩ := Zygmund.Proofs.labelCountGrowth.endpoint m N hm s A (m - 1) 0
    hs (by linarith) le_rfl
  refine ⟨C, hC, ?_⟩
  intro d hd hN w hw D
  have hcount : CountGrowth (widthCount (halfOpenGridRectangles D)) 1 (m - 1) 0 := by
    intro T hT
    have h := Zygmund.DyadicFamilies.HalfOpen.Counts.FullGrid.pairwiseWidthCount_le_pow_pred
      (halfOpenGridRectangles D) ⌊T⌋₊
    rw [one_mul, Real.rpow_zero, mul_one, ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ m),
      Real.rpow_natCast]
    refine (by exact_mod_cast h : (widthCount (halfOpenGridRectangles D) T : ℝ) ≤
      ((⌊T⌋₊ : ℝ) + 1) ^ (m - 1)).trans ?_
    exact pow_le_pow_left₀ (by positivity)
      (by
        rw [Nat.cast_one, add_comm (⌊T⌋₊ : ℝ) 1]
        exact add_le_add_right (Nat.floor_le hT) 1) _
  have hb := hbound d hd hN D _ Set.Subset.rfl w hw.1 hw.2 1 one_pos hcount
  simpa only [Real.rpow_zero, mul_one] using! hb

/-- Treating one coordinate as the independent factor gives the full-grid `L²` estimate. -/
public theorem dyadicFullGridSliceL2 : DyadicFullGridSliceL2 := by
  intro n N hn s A hs
  obtain ⟨B, hB, hb⟩ := Zygmund.HalfOpen.FullGrid.fullGridL2ByIndependentFactorUniformIco
    hn N (A := A) hs
  refine ⟨B, hB, ?_⟩
  intro d hd hN w hw j hslice D
  let v := Zygmund.Weighted.positiveRepresentative w
  have hae := Zygmund.Weighted.positiveRepresentative_ae_eq hw.2
  have hμ : weightedMeasure v = weightedMeasure w :=
    Zygmund.Weighted.weightedMeasure_congr_ae hae
  have hslice' : Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight j s A w := by
    filter_upwards [hslice] with t ht
    exact (Zygmund.Proofs.rectangularCharacteristic_eq_library _ _).ge.trans ht
  rw [← hμ]
  exact hb d hd hN j (fun i => (D i).toProofGrid) v
    (Zygmund.Weighted.isWeight_positiveRepresentative hw.2 hw.1)
    (Zygmund.WeightedFamilies.sliceWeight_positiveRepresentative hw.2 hslice')

private theorem volumeOneFamily_eq_library {n : ℕ} (d : Fin (n + 1) → ℕ) :
    volumeOneDyadicRectangles d =
      Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.volumeOneDyadic d := by
  ext R
  constructor
  · rintro ⟨hR, hvol⟩
    refine ⟨fun i => ?_, hvol⟩
    obtain ⟨k, hk⟩ := hR i
    refine ⟨k, ?_⟩
    rw [Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.standardProductGrid,
      Zygmund.Endpoint.shiftedGrid_cubes]
    exact hk
  · rintro ⟨hR, hvol⟩
    refine ⟨fun i => ?_, hvol⟩
    obtain ⟨k, hk⟩ := hR i
    rw [Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.standardProductGrid,
      Zygmund.Endpoint.shiftedGrid_cubes] at hk
    exact ⟨k, hk⟩

/-- The volume-one family forces the ordinary exponential power at each fixed positive
mutual-overlap threshold. -/
public theorem ordinarySmallOverlapSharpPower : OrdinarySmallOverlapSharpPower := by
  intro m hm d hd ρ γ c C hρ hρhalf hγ hc hC htest
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  by_contra! hlt
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨G, hG, hsmall, hbad⟩ := Zygmund.HalfOpen.volumeOne_smallOverlap_sharp d
    (by omega) hd hρ hρhalf hc hC (one_div_lt_one_div_of_lt hγ hlt)
  rw [← volumeOneFamily_eq_library d] at hG
  exact (not_lt_of_ge (htest G hG G.finite_toSet hsmall)) hbad

/-- The weighted transfer applies to every positive number of factors. -/
public theorem weightedMaximalTransfer : WeightedMaximalTransfer := by
  intro m N hm s A β B hs hβ _
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let P (d : Fin (n + 1) → ℕ) (C : ℝ) : Prop :=
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      StrongEstimateUpToTwo G β B → ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
        StrongEstimate (weightedMeasure w) rectangleIco G β C
  open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange in
  have hmono (d) (C C' : ℝ) (hle : C ≤ C') (h : P d C) : P d C' := by
    intro D G hG hu w hw hA p hp
    refine strongBound_const_mono (mul_le_mul_of_nonneg_right hle ?_)
      (h D G hG hu w hw hA p hp)
    exact Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono (by
    intro d hd
    have ht := Zygmund.SingletonSlices.IndependentSide.weightedMaximalTransfer_fixed d
    obtain ⟨C, hC⟩ := ht.of_ae_pos hd s hs A B β hβ
    refine ⟨C, ?_⟩
    intro D G hG hu w hw hA p hp
    let D' := fun i => (D i).toProofGrid.toCubeGrid
    have hG' : G ⊆ Zygmund.RectangleGeometry.gridRectangles D' := hG
    have hcount := (Zygmund.Weighted.gridRectangles_countable D').mono hG'
    have hm' : ∀ p : ℝ, 1 < p → p ≤ 2 →
        Zygmund.Weighted.MaximalBound volume G p (B * (p / (p - 1)) ^ β) := by
      intro p hp hp'
      exact (Zygmund.DyadicFamilies.EstimateImplications.strongBound_rectangleIco_iff
        Measure.AbsolutelyContinuous.rfl hcount).mp (hu p hp hp')
    exact (Zygmund.DyadicFamilies.EstimateImplications.strongBound_rectangleIco_iff
      (withDensity_absolutelyContinuous _ _) hcount).mpr
      (hC D' G hG' hm' w hw.2 hw.1
        ((Zygmund.Proofs.rectangularCharacteristic_eq_library s w).ge.trans hA) p hp))
  exact ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), fun d hd hN =>
    hmono d C _ (le_max_left _ _) (hC d hd hN)⟩

end Zygmund.Proofs.Supporting
