module

public import Zygmund.DependentSides.Dyadic.ProjectionSharpness
import Zygmund.Counting.SignedCounts.Polynomial
import Zygmund.Counting.DistinctGrowth
import Zygmund.Slicing.Endpoint
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-! # Strong `L^p` bounds from exclusions on every set of `k + 1` coordinates in the half-open grid -/

open MeasureTheory
open scoped ENNReal BigOperators
open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.HalfOpen.Counts.Polynomial

namespace Zygmund.WeightedFamilies.Dyadic

/-- A projection exclusion is needed only for `k < m`. One constant serves
all weights with the given characteristic bound, grids, families and exponents. -/
public theorem projectionStrong_upper {m : ℕ} (hm : 2 ≤ m) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (s A : ℝ) (hs : 1 < s) (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      (k < m → ExcludesOnSubsets E k) →
      ∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) rectangleIco E p
        (C * (p / (p - 1)) ^ (k : ℝ)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C, _, hStrong⟩ :=
    _root_.Zygmund.HalfOpen.Density.labelCountLogarithmicStrong d hm hd (A := A) hs (Nat.cast_nonneg k)
  let B : ℝ := max 1 (∑ j ∈ Finset.range (k + 1), ((n + 1).choose j : ℝ))
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C * B, ?_⟩
  intro w hw hloc hA D E hE hex p hp
  let v := positiveRepresentative w
  have hae := positiveRepresentative_ae_eq hw
  have hAv : rectangularCharacteristic s v ≤ ENNReal.ofReal A := by
    rwa [rectangularCharacteristic_congr_ae s hae]
  have hgrid : E ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hE
  have hcount (T : ℝ) (hT : 0 ≤ T) :
      (pairwiseDistinctCount E ⌊T⌋₊ : ℝ) ≤ B * (1 + T) ^ (k : ℝ) *
        Real.log (Real.exp 1 + T) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one]
    have h := pairwiseDistinctCount_real_le_projectionCount hgrid hk hkm hex ⌊T⌋₊
    refine h.trans ?_
    have hpow : ((⌊T⌋₊ : ℝ) + 1) ^ (k : ℝ) ≤ (1 + T) ^ (k : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith [Nat.floor_le hT]) (Nat.cast_nonneg k)
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (by positivity) _)).trans (mul_le_mul_of_nonneg_left hpow hB.le)
  rw [← weightedMeasure_congr_ae hae]
  simpa only [Real.rpow_zero, mul_one] using
    hStrong B 0 hB le_rfl v (isWeight_positiveRepresentative hw hloc) hAv D E hE hcount p hp

/-- The `L^p` bound from exclusions on every set of k+1 coordinates with the constant chosen before the block decomposition
of the total dimension and the projection dimension. -/
public theorem projectionStrong_upper_uniform {m : ℕ} (hm : 2 ≤ m) (N : ℕ)
    (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) →
      LocallyIntegrable w volume → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      (k < m → ExcludesOnSubsets E k) →
      ∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) rectangleIco E p
        (C * (p / (p - 1)) ^ (k : ℝ)) := by
  let P (d : Fin m → ℕ) (C : ℝ) (k : ℕ) :=
    ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      (k < m → ExcludesOnSubsets E k) →
      ∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) rectangleIco E p
        (C * (p / (p - 1)) ^ (k : ℝ))
  have enlarge {d C C' k} (hle : C ≤ C') (h : P d C k) : P d C' k := by
    intro w hw hl hA D E hE hex p hp
    apply _root_.Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono _ (h w hw hl hA D E hE hex p hp)
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg
      (div_nonneg (zero_lt_one.trans hp).le (sub_pos.2 hp).le) _)
  apply Slicing.exists_uniform_of_dims N (fun d C => ∀ k, 1 ≤ k → k ≤ m → P d C k)
    (fun _ _ _ hle h k hk hkm => enlarge hle (h k hk hkm))
  intro d hd
  choose K hK using fun i : Fin m =>
    projectionStrong_upper hm d hd s A hs (i.val + 1) (by omega) (by omega)
  obtain ⟨C, hC⟩ := (Set.finite_range K).bddAbove
  refine ⟨C, ?_⟩
  intro k hk hkm
  let i : Fin m := ⟨k - 1, by omega⟩
  have heq : i.val + 1 = k := by dsimp [i]; omega
  have h : P d (K i) (i.val + 1) := hK i
  rw [heq] at h
  exact enlarge (hC (Set.mem_range_self i)) h

end Zygmund.WeightedFamilies.Dyadic
