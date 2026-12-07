module

public import Zygmund.Counting.WeakIncomparability.SignedUniform
public import Zygmund.Counting.Principle
public import Zygmund.Counting.WeakIncomparability.VolumeOne
import Zygmund.Counting.MixedSignsAndOverlap
import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds

/-! # The three conclusions of the maximal estimates for signed dyadic families -/

open MeasureTheory
open scoped ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen
open Zygmund.DyadicFamilies.HalfOpen.MeasureComparison
open Zygmund.HalfOpen

namespace Zygmund.WeightedFamilies

/-- The label-count proof of both upper bounds of Rey’s conjecture. The constant for
half-sparse families absorbs the factor corresponding to η = 1/2. -/
public theorem rey_counting_uniform {n : ℕ} (hn : 2 ≤ n + 1) (N : ℕ) :
    _root_.Zygmund.HalfOpen.ReyAtTotalDimension n N := by
  obtain ⟨K, c, C, hK, hc, hC, h⟩ := signedStrongAndOverlap_uniform hn N 2 1 one_lt_two
  have hLeb (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (hsum : ∑ i, d i = N)
      (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)) (hG : G ⊆ halfOpenGridRectangles D)
      (hweak : WeaklyIncomparable G) :=
    h d hd hsum (fun _ => 1) (Filter.Eventually.of_forall fun _ => zero_lt_one)
      Weighted.isWeight_one.2 rectangularCharacteristic_one_le_ofReal_one D G hG (fun _ => true)
      ((weaklyIncomparableIffExcludes _ d G).1 hweak)
  simp only [Weighted.weightedMeasure_one, Nat.add_sub_cancel] at hLeb
  refine ⟨⟨K, hK, ?_⟩, c * (1 / 2 : ℝ) ^ (1 / (n : ℝ)), C, by positivity, hC, ?_⟩
  · intro d hd hsum D G hG hweak p hp
    simpa only [Real.rpow_natCast] using (hLeb d hd hsum D G hG hweak).1 p hp
  · intro d hd hsum D G hG hweak hsp
    have bound := ((hLeb d hd hsum D G hG hweak).2 G Set.Subset.rfl (1/2)
      (by norm_num) (by norm_num) hsp).2
    have hpow : 0 ≤ 1 / (n : ℝ) := by positivity
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ hpow, ENNReal.ofReal_mul hc.le,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) hpow, mul_assoc] using bound

/-- The maximal estimates for signed dyadic families on half-open dyadic rectangles, including the volume-one lower bound. -/
public theorem dyadicSignedEstimates {n : ℕ} (d : Fin (n + 1) → ℕ) (hn : 2 ≤ n)
    (hd : ∀ i, 0 < d i) :
    (∃ C : ℝ, ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)),
      G ⊆ halfOpenGridRectangles D →
      ((∃ P : Finset (Fin (n + 1)), SignedWeaklyIncomparable G P) ∨ WeaklyIncomparable G) →
      ∀ p : ℝ, 1 < p → StrongBound volume rectangleIco G p (C * (p / (p - 1)) ^ (n : ℝ))) ∧
    (∃ C : ℝ, ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)),
      G ⊆ halfOpenGridRectangles D → ∀ P : Finset (Fin (n + 1)), SignedWeaklyIncomparable G P →
      EndpointEstimate volume rectangleIco G ((n : ℝ) - 1) C) ∧
    WeaklyIncomparable (Signed.VolumeOne.volumeOneDyadic d) ∧
      ∀ α C : ℝ, EndpointEstimate volume rectangleIco (Signed.VolumeOne.volumeOneDyadic d) α C →
        (n : ℝ) ≤ α := by
  classical
  obtain ⟨K, c, C, _, _, _, h⟩ := signedStrongAndOverlap (by omega) d hd 2 1 one_lt_two
  obtain ⟨K₂, _, hend⟩ := signedEndpointByWidth d (by omega) hd (A := 1) one_lt_two
  refine ⟨⟨K, ?_⟩, ⟨K₂, ?_⟩, ?_, fun α C h =>
    volumeOneDyadic_endpointPower_ge (by omega) d hd α C h⟩
  · intro D G hG hsign p hp
    have hex : ∃ P : Fin (n + 1) → Bool,
        ExcludesPattern G Finset.univ (fun i => if P i then 1 else -1) := by
      rcases hsign with ⟨P, hP⟩ | hG
      · exact ⟨fun i => decide (i ∈ P), by simpa using ((signedIffExcludes _ d G P).1 hP).2.2⟩
      · exact ⟨fun _ => true, (weaklyIncomparableIffExcludes _ d G).1 hG⟩
    obtain ⟨P, hP⟩ := hex
    have hw := (h (fun _ => 1) (Filter.Eventually.of_forall fun _ => zero_lt_one)
      Weighted.isWeight_one.2 rectangularCharacteristic_one_le_ofReal_one D G hG P hP).1 p hp
    simpa only [Weighted.weightedMeasure_one, Nat.add_sub_cancel] using hw
  · intro D G hG P hsign
    have h := hend _ Weighted.isWeight_one rectangularCharacteristic_one_le_ofReal_one D G P hG hsign
    rw [Weighted.weightedMeasure_one] at h
    have hpow : ((↑(n + 1 - 2 : ℕ)) : ℝ) = (n : ℝ) - 1 := by
      rw [show n + 1 - 2 = n - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    exact hpow ▸ h
  · exact incomparableWeaklyIncomparable _ _ _ (by omega)
      (Signed.VolumeOne.incomparable_volumeOneDyadic d hd)

end Zygmund.WeightedFamilies
