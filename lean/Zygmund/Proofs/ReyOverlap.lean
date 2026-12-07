module

public import Zygmund.Statements.MainStatements
public import Zygmund.Proofs.RectangularCharacteristic
import Zygmund.Proofs.GridConversions
import Zygmund.Proofs.Maximal.FixedFamily
import Zygmund.DyadicFamilies.WeightedOverlap
import Zygmund.Counting.WeakIncomparability.GrowthUniform
import Zygmund.Counting.WeakIncomparability.Signed
import Zygmund.Continuous.GridTransport
import Zygmund.Continuous.Comparison
import Zygmund.FixedFamily.Implications.FullGridStrong
import Mathlib.Tactic

/-! # Two proofs of the weighted estimates for weakly incomparable families

The weighted maximal estimate for a weakly incomparable family follows either from
martingale differences and change of measure or from counting distinct labels.
In both arguments the fixed-family strong estimate gives the sparse overlap bounds.
-/

namespace Zygmund.Proofs

open Zygmund.Specification MeasureTheory
open scoped BigOperators Classical ENNReal

private theorem maximalWeightedByMartingales : WeightedWeaklyIncomparableMaximal := by
  intro m N hm s A hs
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C, hC, h⟩ := Zygmund.WeightedFamilies.weightedWeaklyIncomparableMaximal_uniform hm N hs A
  refine ⟨C, hC, fun d hd hN D G hG hweak w hw hA p hp => ?_⟩
  rw [Nat.add_sub_cancel]
  exact h d hd hN (fun i => (D i).toProofGrid) G hG hweak w hw.2 hw.1 ((rectangularCharacteristic_eq_library s w).ge.trans hA) p hp

private theorem maximalWeightedByCounting : WeightedWeaklyIncomparableMaximal := by
  intro m N hm s A hs
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C, hC, hstrong⟩ := Zygmund.WeightedFamilies.labelCountLogarithmicStrong_uniform
    hm N s A n hs (Nat.cast_nonneg n)
  let B : ℝ := (n + 1 : ℕ)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C * B, mul_pos hC hB, ?_⟩
  intro d hd hN D G hG hweak w hw hA p hp
  -- Weak incomparability excludes strict increase in all coordinates.
  have hex : Zygmund.DyadicFamilies.ExcludesPattern G Finset.univ (fun _ => 1) := by
    intro I hI J hJ _ hsign
    apply hweak I hI J hJ
    intro i
    exact (Zygmund.DyadicFamilies.Continuous.factorSign_eq_iff_realizesSign I J i true).1
      (hsign i (Finset.mem_univ i))
  -- Subtracting the minimum label injects the label set into the boundary of the box.
  have hgrowth (T : ℝ) (hT : 0 ≤ T) :
      (Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection.pairwiseDistinctCount G ⌊T⌋₊ : ℝ) ≤
        B * (1 + T) ^ (n : ℝ) * Real.log (Real.exp 1 + T) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one]
    have hcount := Zygmund.WeightedFamilies.signedCountGrowth (D := fun i => (D i).toProofGrid.toCubeGrid)
      (by omega) hG (fun _ => true) hex ⌊T⌋₊
    rw [Nat.add_sub_cancel] at hcount
    exact hcount.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith [Nat.floor_le hT]) (Nat.cast_nonneg n)) hB.le)
  have h := hstrong d hd hN w hw.2 hw.1 ((rectangularCharacteristic_eq_library s w).ge.trans hA)
    B 0 hB le_rfl (fun i => (D i).toProofGrid) G hG hgrowth p hp
  dsimp only at h
  rw [Real.rpow_zero, mul_one] at h
  rw [Nat.add_sub_cancel]
  exact h

private theorem overlapWeightedOfMaximal (hmax : WeightedWeaklyIncomparableMaximal) :
    WeaklyIncomparableOverlap := by
  intro m N hm s A hs
  obtain ⟨B, hB, hstrong⟩ := hmax m N hm s A hs
  let β : ℝ := (m - 1 : ℕ)
  have hβ : 0 < β := by
    dsimp only [β]
    exact_mod_cast (show 0 < m - 1 by omega)
  let c : ℝ := (1 / 2) * (Real.exp 1 * B) ^ (-(1 / β))
  refine ⟨B, c, Real.exp 1 + 1, hB, by dsimp [c]; positivity, by positivity, ?_⟩
  intro d hd hN D G hG hweak w hw hA η hη hη₁
  let : IsLocallyFiniteMeasure (weightedMeasure w) :=
    Zygmund.DyadicFamilies.Continuous.isLocallyFiniteMeasure_weightedMeasure hw.1
  have hfamily : FixedRectangleFamily rectangleIco G := by
    refine Or.inl ⟨(Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridRectangles_countable
      (fun i => (D i).toProofGrid)).mono hG, fun R _ => ?_⟩
    exact ⟨Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco R,
      fun _ hx i j => ⟨(hx i j).1.le, (hx i j).2⟩,
      fun _ hx i j => ⟨(hx i j).1, (hx i j).2.le⟩⟩
  obtain ⟨hmoment, hexp⟩ := Supporting.strongToSparseOverlap
    (weightedMeasure w) rectangleIco G hfamily β B hβ.le hB
    (hstrong d hd hN D G hG hweak w hw hA) η hη hη₁
  exact ⟨hmoment, hexp hβ⟩

/-- Martingale differences give the maximal estimate. Sparse duality gives the
overlap moments and the exponential estimate for the same weighted measure. -/
public theorem reyMaximalAndSparseOverlapByMartingales : _root_.Zygmund.Statements.ReyMaximalAndSparseOverlap :=
  ⟨maximalWeightedByMartingales, overlapWeightedOfMaximal maximalWeightedByMartingales⟩

/-- Counting distinct labels gives the maximal estimate. Sparse duality then
gives both overlap estimates for the same weighted measure. -/
public theorem reyMaximalAndSparseOverlapByCounting : _root_.Zygmund.Statements.ReyMaximalAndSparseOverlap :=
  ⟨maximalWeightedByCounting, overlapWeightedOfMaximal maximalWeightedByCounting⟩

/-- The martingale estimate and change of measure give the strong bound.
Sparse duality gives the overlap moments and exponential estimate. -/
public theorem reyMaximalAndSparseOverlap : Zygmund.Statements.ReyMaximalAndSparseOverlap :=
  reyMaximalAndSparseOverlapByMartingales

end Zygmund.Proofs
