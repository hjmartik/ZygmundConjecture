module

import Zygmund.Proofs.GridConversions
public import Zygmund.Proofs.ReyOverlap
public import Zygmund.Proofs.MixedSignEndpoint
public import Zygmund.Statements.Counting
public import Zygmund.Weights.Specification.Statements
import Zygmund.MaximalEstimates.ContinuousZygmundEndpoint
import Zygmund.MaximalEstimates.WeakIncomparability
import Zygmund.Proofs.Maximal.LebesgueSeparatelyMonotone
import Zygmund.Proofs.Lacunary.WeightedContinuousEndpoint
import Zygmund.Continuous.OneDependentSide
import Zygmund.Continuous.ProjectionStrong
import Zygmund.Counting.WeakIncomparability.Signed
import Zygmund.Counting.WeakIncomparability.GrowthUniform
import Zygmund.Continuous.GridTransport
import Zygmund.FixedFamily.Exhaustion.StrongRange
import Zygmund.DependentSides.Dyadic.SignedEstimates
import Zygmund.Slicing.SingletonSignEndpoint
import Zygmund.Counting.SignedCounts.FullGrid
import Zygmund.Continuous.WeightedTransfer
import Zygmund.Proofs.Maximal.MeasureComparison
import Zygmund.Continuous.Slicing.WeightNorm
import Zygmund.Counting.Estimates
import Zygmund.Counting.Counts.Rescaling
import Zygmund.Continuous.Monomial
import Zygmund.Continuous.DependentSides.FreeSideSharpness
import Zygmund.DependentSides.IndependentFactors.Dilations
import Mathlib.Tactic

/-! # Maximal estimates from label counts and lower bounds from free sides

The width and distinct-label counts give estimates for dyadic families and,
by comparison with adjacent grids, for separately monotone graphs, monomial
families, and the lacunary volume-one family. Free sides give the lower bounds
for the strong norm in families with dependent sides.
-/

namespace Zygmund.Proofs

open Zygmund.Specification MeasureTheory
open scoped BigOperators Classical ENNReal

private theorem graphRectangles_eq {n : ℕ} (d : Fin (n + 1) → ℕ) (φ : SideLengthMap n) :
    zygmundRectangles d φ = Zygmund.RectangleGeometry.zygmundRectangles d φ := by
  ext R
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, hR⟩
    exact ⟨a, hR⟩
  · rintro ⟨a, hR⟩
    exact ⟨_, ⟨a, rfl⟩, hR⟩

private theorem monotoneWeighted : WeightedMonotoneBounds := by
  intro n N hn s A hs
  obtain ⟨Cs, Ce, h⟩ := Zygmund.WeightedFamilies.Continuous.oneDependentSide_maximal n N hn s A hs
  refine ⟨max Cs 1, max Ce 1, lt_max_of_lt_right zero_lt_one,
    lt_max_of_lt_right zero_lt_one, ?_⟩
  intro d hd hN φ hφ w hloc hpos hA
  let v := Zygmund.Weighted.positiveRepresentative w
  have hv := Zygmund.Weighted.isWeight_positiveRepresentative hpos hloc
  have hae := Zygmund.Weighted.positiveRepresentative_ae_eq hpos
  have hmeasure := Zygmund.Weighted.weightedMeasure_congr_ae hae
  have hchar := Zygmund.Weighted.rectangularCharacteristic_congr_ae s hae
  have hsigned : Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.SeparatelyMonotoneAny φ := by
    refine ⟨{i | CoordinateMonotone φ i}, fun i hi => hi, fun i hi => ?_⟩
    exact (hφ i).resolve_left hi
  obtain ⟨hstrong, hendpoint⟩ := h d hd hN φ hsigned v hv (hchar.le.trans ((rectangularCharacteristic_eq_library s w).ge.trans hA))
  rw [graphRectangles_eq d φ]
  change StrongEstimate (Zygmund.Weighted.weightedMeasure w) _ _ _ _ ∧
    (_ → EndpointEstimate (Zygmund.Weighted.weightedMeasure w) _ _ _ _)
  rw [← hmeasure]
  refine ⟨?_, ?_⟩
  · intro p hp
    exact Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg
        (div_nonneg (by linarith) (by linarith)) _)) (hstrong p hp)
  · rintro ⟨i, hi⟩
    exact (hendpoint ⟨{j | CoordinateMonotone φ j}, ⟨i, hi⟩, fun j hj => hj,
      fun j hj => (hφ j).resolve_left hj⟩).mono_const (le_max_left _ _)

/-- The all-sign strong bound, mixed-sign endpoint and volume-one example. -/
public theorem signedDyadicMaximalEstimateAndSharpness : _root_.Zygmund.Statements.SignedDyadicMaximalBounds := by
  refine ⟨?_, ?_, ?_⟩
  · intro m N hm s A hs
    obtain ⟨C, _, _, hC, _, _, h⟩ := Zygmund.WeightedFamilies.signedStrongAndOverlap_uniform hm N s A hs
    refine ⟨C, hC, fun d hd hN D E hE P hP w hw hA => ?_⟩
    let σ : Fin m → Bool := fun i => decide (i ∈ P)
    have hEx : Zygmund.DyadicFamilies.ExcludesPattern E Finset.univ
        (fun i => if σ i then 1 else -1) := by
      intro I hI J hJ hIJ hsign
      refine hP ⟨I, hI, J, hJ, hIJ, ?_, ?_⟩
      · intro i hi
        have h := (Zygmund.DyadicFamilies.Continuous.factorSign_eq_iff_realizesSign I J i (σ i)).1
          (hsign i (Finset.mem_univ i))
        change Zygmund.RectangleGeometry.cubeIco (I i) ⊂ Zygmund.RectangleGeometry.cubeIco (J i)
        simpa only [σ, decide_eq_true_eq, ite_eq_left hi, Zygmund.DyadicFamilies.Continuous.RealizesSign] using h
      · intro i hi
        have h := (Zygmund.DyadicFamilies.Continuous.factorSign_eq_iff_realizesSign I J i (σ i)).1
          (hsign i (Finset.mem_univ i))
        have hn : i ∉ P := hi
        change Zygmund.RectangleGeometry.cubeIco (J i) ⊂ Zygmund.RectangleGeometry.cubeIco (I i)
        simpa only [σ, decide_eq_true_eq, ite_eq_right hn, Zygmund.DyadicFamilies.Continuous.RealizesSign] using h
    exact (h d hd hN w hw.2 hw.1 ((rectangularCharacteristic_eq_library s w).ge.trans hA)
      (fun i => (D i).toProofGrid) E hE σ hEx).1
  · exact mixedSignDyadicEndpointByCounting
  · intro m hm d hd
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn : 1 ≤ n := by omega
    have hfamily : volumeOneDyadicRectangles d =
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
    rw [hfamily]
    have hIncomp := (Zygmund.WeightedFamilies.volumeOne_rectangles hn d hd).1
    refine ⟨fun I hI J hJ hsub => ?_, fun α C _ _ hE => ?_⟩
    · exact hIncomp I hI J hJ hsub
    · simpa only [Nat.add_sub_cancel] using
        Zygmund.WeightedFamilies.volumeOneDyadic_endpointPower_ge hn d hd α C hE

/-- Growth of the width count gives the weak estimate with logarithmic and
iterated logarithmic factors. Polynomial growth of the distinct-label count
gives the strong `Lᵖ` estimate. -/
public theorem labelCountGrowth : _root_.Zygmund.Statements.LabelCountGrowth := by
  constructor
  · intro m N hm s A α θ hs hα hθ
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    obtain ⟨C, hC, h⟩ :=
      Zygmund.WeightedFamilies.labelCountLogarithmicEndpoint_uniform hm N s A α θ hs hα hθ
    refine ⟨C, hC, fun d hd hN D E hE w hw hA B hB hcount f hf lam hlam => ?_⟩
    have h' := h d hd hN w hw.2 hw.1
      ((rectangularCharacteristic_eq_library s w).ge.trans hA) (fun i => (D i).toProofGrid) E hE B hB hcount f hf lam hlam
    simp only [← mul_assoc] at h'
    exact h'
  · intro m N hm s A β hs hβ
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    obtain ⟨C, hC, h⟩ := Zygmund.WeightedFamilies.labelCountLogarithmicStrong_uniform hm N s A β hs hβ
    refine ⟨C, hC, fun d hd hN D E hE w hw hA B hB hcount p hp => ?_⟩
    have h' := h d hd hN w hw.2 hw.1 ((rectangularCharacteristic_eq_library s w).ge.trans hA) B 0 hB le_rfl
      (fun i => (D i).toProofGrid) E hE (fun T hT => by rw [Real.rpow_zero, mul_one]; exact hcount T hT) p hp
    dsimp only at h'
    rw [Real.rpow_zero, mul_one] at h'
    exact h'

private theorem weightedCounts (m N : ℕ) (s A : ℝ) :
    HalfOpenWeightedLabelCountEstimates m N s A := by
  intro hm hs
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let P (d : Fin (n + 1) → ℕ) (C : ℝ) : Prop :=
    ∀ w : Point d → ℝ, HasRectangularWeightBound s A w →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
        DyadicLabelCountBoundsForFamily (weightedMeasure w) E C
  have hmono (d) (C C' : ℝ) (hle : C ≤ C') (h : P d C) : P d C' := by
    intro w hw D E hE
    obtain ⟨hend, hstrong, hsparse⟩ := h w hw D E hE
    refine ⟨?_, ?_, ?_⟩
    · intro f hf lam hlam
      exact (hend f hf lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl)
    · intro p hp f hf
      exact (hstrong p hp f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))) le_rfl)
    · intro G hG η hη hη₁ hsp q hq
      exact (hsparse G hG η hη hη₁ hsp q hq).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))) le_rfl)
  obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono (by
    intro d hd
    obtain ⟨C, _, h⟩ := Zygmund.HalfOpen.dyadicLabelCountEstimates d hm hd (A := A) hs
    exact ⟨C, fun w hw D E hE =>
      h w hw.1.1 hw.1.2 ((rectangularCharacteristic_eq_library s w).ge.trans hw.2) (fun i => (D i).toProofGrid) E hE⟩)
  exact ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun d hd hN =>
    hmono d C _ (le_max_left _ _) (hC d hd hN)⟩

private theorem logBudget_comparison {t : ℝ} (ht : 0 ≤ t) :
    let T := Real.log (Real.exp 1 + t)
    let L := Real.logb 2 (Real.exp 1 + t)
    0 ≤ T ∧ T ≤ L ∧ (1 + L) / (1 + T) ≤ (Real.log 2)⁻¹ := by
  intro T L
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog' : Real.log 2 ≤ 1 := by
    calc
      Real.log 2 ≤ (2 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      _ = 1 := by norm_num
  have hT : 0 ≤ T := Real.log_nonneg
    ((Real.one_le_exp zero_le_one).trans (le_add_of_nonneg_right ht))
  have hd : L = T / Real.log 2 := rfl
  refine ⟨hT, ?_, ?_⟩
  · rw [hd, le_div_iff₀ hlog]
    nlinarith
  · rw [hd, div_le_iff₀ (by positivity : 0 < 1 + T), inv_mul_eq_div,
      le_div_iff₀ hlog]
    calc
      (1 + T / Real.log 2) * Real.log 2 = Real.log 2 + T := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hlog.ne']
      _ ≤ 1 + T := add_le_add_left hlog' T

/-- The width and distinct-label upper bounds with natural-log budgets. -/
public theorem weightedMaximalUpperBoundsFromCounts : ∀ m N : ℕ, 2 ≤ m → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      let μ := weightedMeasure w
      WeakEndpoint μ rectangleIco E (fun t => t * widthCount E (Real.log (Real.exp 1 + t))) C ∧
      ∀ p : ℝ, 1 < p →
        maximalOpNorm μ rectangleIco E p ≤ ENNReal.ofReal C * (distinctCount E (p / (p - 1)) : ℝ≥0∞) := by
  intro m N hm s A hs
  obtain ⟨C, hC, h⟩ := weightedCounts m N s A hm hs
  obtain ⟨R, hR, hrescale⟩ := Zygmund.HalfOpen.labelCountRescaling m hm
  let K := max (R * ((Real.log 2)⁻¹) ^ m) 1
  have hK : 1 ≤ K := le_max_right _ _
  refine ⟨C * K, mul_pos hC (zero_lt_one.trans_le hK), ?_⟩
  intro d hd hN D E hE w hw hA μ
  obtain ⟨hend, hstrong, _⟩ := h d hd hN w ⟨hw, hA⟩ D E hE
  constructor
  · intro f hf lam hlam
    let u (x : Point d) := |f x| / lam
    let T (x : Point d) := Real.log (Real.exp 1 + u x)
    let L (x : Point d) := Real.logb 2 (Real.exp 1 + u x)
    have hp (x : Point d) : 0 ≤ u x := div_nonneg (abs_nonneg _) hlam.le
    have hc (x : Point d) : (widthCount E (L x) : ℝ) ≤ K * (widthCount E (T x) : ℝ) := by
      obtain ⟨hT, hTL, hratio⟩ := logBudget_comparison (hp x)
      refine (hrescale d hd (fun i => (D i).toProofGrid.toCubeGrid) E hE (T x) (L x) hT hTL).2.trans ?_
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hratio m) hR.le).trans
        (le_max_left _ _)
    calc
      _ ≤ ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (u x) * (widthCount E (L x) : ℝ≥0∞) ∂μ :=
        hend f hf lam hlam
      _ ≤ ENNReal.ofReal C * ∫⁻ x,
          ENNReal.ofReal K * ENNReal.ofReal (u x * (widthCount E (T x) : ℝ)) ∂μ := by
        apply mul_le_mul' le_rfl
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (hp x),
          ← ENNReal.ofReal_mul (zero_le_one.trans hK)]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_assoc, mul_comm K (u x), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hc x) (hp x)
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul hC.le]
  · intro p hp
    have hnorm := Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.maximalOpNorm_le_of_strongBound
      (hstrong p hp)
    refine hnorm.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (mul_nonneg hC.le (zero_le_one.trans hK))]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le hK) (Nat.cast_nonneg _))

/-- The full-grid width bound and the comparison with adjacent grids give the
endpoint with `m - 1` logarithms for an all-nonincreasing side-length map. -/
private theorem monotoneAllNegative : WeightedNonincreasingEndpoint := by
  intro n N hn s A hs
  obtain ⟨B, hB, hcount⟩ := weightedMaximalUpperBoundsFromCounts (n + 1) N (by omega) s A hs
  let D : ℝ := (2 : ℝ) ^ ((N : ℝ) * s) * A
  obtain ⟨K, hK, htransfer⟩ := Zygmund.WeightedFamilies.Continuous.continuousTransfer_doubling_uniform N D
  let C₀ : ℝ := B * (2 : ℝ) ^ n
  have hC₀ : 0 < C₀ := mul_pos hB (pow_pos two_pos n)
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK
  refine ⟨(3 : ℝ) ^ N * C₀ * K * (1 + Real.log K) ^ (n : ℝ), by positivity, ?_⟩
  intro d hd hN φ _ w hloc hpos hA
  let S := graphSideLengths φ
  have hS : ∀ t ∈ S, ∀ i, 0 < t i := Zygmund.DyadicFamilies.Continuous.graphScales_pos φ
  have hw : IsWeight w := ⟨hloc, hpos⟩
  have hD : FamilyDoubling (weightedMeasure w) D (scaleRectangles S) := by
    simpa only [D, hN] using rectangularWeightFamilyDoubling (n + 1) d hd s A hs w hw hA S
  -- The rectangular characteristic controls doubling on the graph family.
  apply (htransfer d hN S hS (weightedMeasure w) hD).2.1 (Nat.cast_nonneg n) hC₀.le
  intro τ
  let Dτ : ∀ i, HalfOpenGrid (d i) := fun i =>
    let G := Zygmund.WeightedFamilies.Continuous.roundedHalfOpenGrid (τ i)
    ⟨G.cubes, G.side_length, G.pairwise_disjoint, G.covers, G.nested⟩
  let E := Zygmund.DyadicFamilies.Continuous.roundedFamily τ S
  have hE : E ⊆ halfOpenGridRectangles Dτ :=
    Zygmund.WeightedFamilies.Continuous.roundedFamily_subset_halfOpenGrid τ S
  -- The width of the rounded subfamily is at most the full-grid width.
  have hwidth (T : ℝ) (hT : 0 ≤ T) : (widthCount E T : ℝ) ≤ (1 + T) ^ n := by
    have hmono := Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection.pairwiseWidthCount_mono hE ⌊T⌋₊
    have hfull := Zygmund.DyadicFamilies.HalfOpen.Counts.FullGrid.pairwiseWidthCount_le_pow_pred
      (halfOpenGridRectangles Dτ) ⌊T⌋₊
    rw [Nat.add_sub_cancel] at hfull
    calc
      _ ≤ ((⌊T⌋₊ : ℝ) + 1) ^ n := by exact_mod_cast hmono.trans hfull
      _ ≤ (1 + T) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [Nat.floor_le hT]
  let μ := weightedMeasure w
  change EndpointEstimate μ rectangleIco E (n : ℝ) C₀
  have hend := (hcount d hd hN Dτ E hE w hw hA).1
  intro f hf lam hlam
  let u (x : Point d) := |f x| / lam
  have hpoint (x : Point d) :
      u x * ↑(widthCount E (Real.log (Real.exp 1 + u x))) ≤
        (2 : ℝ) ^ n * logPowerOrlicz (n : ℝ) (u x) := by
    have hu : 0 ≤ u x := div_nonneg (abs_nonneg _) hlam.le
    let T := Real.log (Real.exp 1 + u x)
    have hT : 1 ≤ T := by
      simpa only [T, Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hu)
    have hc : (widthCount E T : ℝ) ≤ (2 * T) ^ n :=
      (hwidth T (zero_le_one.trans hT)).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) n)
    rw [logPowerOrlicz, Real.rpow_natCast]
    calc
      _ ≤ u x * (2 * T) ^ n := mul_le_mul_of_nonneg_left hc hu
      _ = _ := by
        rw [mul_pow]
        exact mul_left_comm (u x) ((2 : ℝ) ^ n) (T ^ n)
  calc
    _ ≤ ENNReal.ofReal B * ∫⁻ x,
        ENNReal.ofReal (u x * ↑(widthCount E (Real.log (Real.exp 1 + u x)))) ∂μ := hend f hf lam hlam
    _ ≤ ENNReal.ofReal B * ∫⁻ x,
        ENNReal.ofReal ((2 : ℝ) ^ n * logPowerOrlicz (n : ℝ) (u x)) ∂μ := by
      exact mul_le_mul' le_rfl (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpoint x))
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ n)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul hB.le]

/-- Separately monotone graphs, with the volume-one example for the all-nonincreasing class. -/
public theorem separatelyMonotoneMaximalEstimateAndSharpness : _root_.Zygmund.Statements.SeparatelyMonotoneMaximalBounds := by
  let h := Zygmund.Proofs.FamilyEstimates.continuousMonotone
  refine ⟨monotoneWeighted, monotoneAllNegative, h.strongSharp, ?_,
    fun n hn d hd => ⟨h.volumeOneAntitone n hn d hd, h.volumeOneFamily n hn d hd,
      h.volumeOneSharp n hn d hd⟩⟩
  intro n hn d hd φ hφ hmono
  simpa only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] using h.endpointSharp n hn d hd φ hφ hmono

private theorem lacunarySides_positive :
    ∀ t ∈ lacunarySides, ∀ i, 0 < t i := by
  rintro _ ⟨s, hs, j, _, rfl⟩ i
  let r := (2 : ℝ) ^ ((2 : ℕ) ^ j)
  have hr : 0 < r := by dsimp [r]; positivity
  fin_cases i
  · change 0 < r * s
    exact mul_pos hr hs
  · change 0 < s / r
    exact div_pos hs hr
  · change 0 < (s ^ 2)⁻¹
    exact inv_pos.mpr (pow_pos hs 2)

private theorem lacunarySides_product :
    ∀ t ∈ lacunarySides, ∏ i, t i = 1 := by
  rintro _ ⟨s, hs, j, _, rfl⟩
  rw [Fin.prod_univ_three]
  let r := (2 : ℝ) ^ ((2 : ℕ) ^ j)
  have hr : 0 < r := by dsimp [r]; positivity
  change (r * s) * (s / r) * (s ^ 2)⁻¹ = 1
  field_simp

/-- The weighted lacunary endpoint and strong estimate. -/
public theorem weightedLacunaryEndpointAndStrongBounds : ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ w : Point (fun _ : Fin 3 => 1) → ℝ, IsWeight w → ApBound s A w →
      WeakEndpoint (weightedMeasure w) openRectangle lacunaryFamily iteratedLogGrowth C ∧
      StrongEstimate (weightedMeasure w) openRectangle lacunaryFamily 2 C := by
  intro s A hs
  obtain ⟨Cw, hCw, hweak⟩ := Zygmund.Proofs.FamilyEstimates.weightedLacunary s A hs
  obtain ⟨Cs, hCs, hstrong⟩ :=
    Zygmund.WeightedFamilies.Continuous.projectionStrong_of_scaleExclusions 3 3 (by decide) s A hs
  refine ⟨max Cw Cs, hCw.trans_le (le_max_left _ _), fun w hw hA => ⟨?_, ?_⟩⟩
  · intro f hf lam hlam
    exact (hweak w hw.1 hw.2 hA f hf lam hlam).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  · have hex (J : Finset (Fin 3)) (hJ : J.card = 2 + 1) :
        ∃ σ : Fin 3 → Bool,
          Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.ScaleExcludesPattern
            (J : Set (Fin 3)) σ lacunarySides := by
      have hJ' : J = Finset.univ := Finset.eq_univ_of_card J (by simpa using hJ)
      refine ⟨fun _ => true, fun u hu v hv hlt => ?_⟩
      have hprod : (∏ i, u i) < ∏ i, v i := by
        apply Finset.prod_lt_prod_of_nonempty₀ (fun i _ => lacunarySides_positive u hu i)
        · intro i _
          exact hlt i (by simp [hJ'])
        · exact Finset.univ_nonempty
      rw [lacunarySides_product u hu, lacunarySides_product v hv] at hprod
      exact (lt_irrefl (1 : ℝ)) hprod
    have h := hstrong (fun _ => 1) (fun _ => by decide) (by decide)
      2 (by decide) (by decide) lacunarySides lacunarySides_positive hex
      w hw.2 hw.1 ((rectangularCharacteristic_eq_library s w).ge.trans hA)
    intro p hp
    exact Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg
        (div_nonneg (by linarith) (by linarith)) _)) (h p hp)

/-- The monomial strong estimate, uniform over real exponents. -/
public theorem weightedMonomialStrongBounds : ∀ k r N : ℕ, 1 ≤ k → 1 ≤ r → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ a : Fin r → Fin k → ℝ, ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      StrongEstimate (weightedMeasure w) openRectangle (scaleRectangles (monomialSideLengths a)) k C := by
  classical
  intro k r N hk hr s A hs
  let padExp (a : Fin r → Fin k → ℝ) : Fin (k + r) → Fin (k + r) → ℝ :=
    fun j i =>
      if hj : k ≤ (j : ℕ) then
        if hi : (i : ℕ) < k then a ⟨(j : ℕ) - k, by have := j.isLt; omega⟩ ⟨(i : ℕ), hi⟩ else 0
      else 0
  have hScales : ∀ a : Fin r → Fin k → ℝ,
      monomialSideLengths a =
        Zygmund.DyadicFamilies.Continuous.monomialScales k (padExp a) := by
    intro a
    let e : Fin k ↪ Fin (k + r) :=
      ⟨Fin.castAdd r, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hfilt :
        Finset.univ.filter (fun i : Fin (k + r) => (i : ℕ) < k) = Finset.univ.map e := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.isLt
    have hprod : ∀ (s : Fin (k + r) → ℝ) (j : Fin r),
        ∏ i ∈ Finset.univ.filter (fun i : Fin (k + r) => (i : ℕ) < k),
            s i ^ padExp a (Fin.natAdd k j) i =
          ∏ i : Fin k, s (Fin.castAdd r i) ^ a j i := by
      intro s j
      rw [hfilt, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      have he : e i = Fin.castAdd r i := rfl
      rw [he]
      have hj : k ≤ ((Fin.natAdd k j : Fin (k + r)) : ℕ) := by rw [Fin.val_natAdd]; omega
      have hi : ((Fin.castAdd r i : Fin (k + r)) : ℕ) < k := i.isLt
      have hsub : (⟨((Fin.natAdd k j : Fin (k + r)) : ℕ) - k, by omega⟩ : Fin r) = j :=
        Fin.ext (by dsimp; omega)
      have hidx : (⟨((Fin.castAdd r i : Fin (k + r)) : ℕ), hi⟩ : Fin k) = i :=
        Fin.ext rfl
      simp only [padExp, dite_eq_left hj, dite_eq_left hi, hsub, hidx]
    ext t
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨fun q => ?_, fun j hj => ?_⟩
      · refine Fin.addCases (m := k) (n := r)
          (motive := fun q =>
            0 < Fin.append (fun i => (s i : ℝ)) (fun j => ∏ i, (s i : ℝ) ^ a j i) q)
          (fun i => ?_) (fun j => ?_) q
        · rw [Fin.append, Fin.addCases_left]
          exact (s i).2
        · rw [Fin.append, Fin.addCases_right]
          exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (s i).2 (a j i)
      · let j' : Fin r := ⟨(j : ℕ) - k, by have := j.isLt; omega⟩
        have hjEq : j = Fin.natAdd k j' := Fin.ext (by dsimp [j']; omega)
        rw [hjEq, hprod]
        simp only [Fin.append, Fin.addCases_left, Fin.addCases_right]
    · rintro ⟨htpos, hteq⟩
      refine ⟨fun i => ⟨t (Fin.castAdd r i), htpos (Fin.castAdd r i)⟩, ?_⟩
      funext q
      refine Fin.addCases (m := k) (n := r)
        (motive := fun q =>
          Fin.append (fun i => t (Fin.castAdd r i))
            (fun j => ∏ i, t (Fin.castAdd r i) ^ a j i) q = t q)
        (fun i => ?_) (fun j => ?_) q
      · rw [Fin.append, Fin.addCases_left]
      · rw [Fin.append, Fin.addCases_right, ← hprod t j]
        exact (hteq (Fin.natAdd k j) (by rw [Fin.val_natAdd]; omega)).symm
  obtain ⟨C, hC, h⟩ :=
    Zygmund.WeightedFamilies.Continuous.projectionStrong_of_scaleExclusions (k + r) N (by omega) s A hs
  refine ⟨C, hC, fun d hd hN a w hw hA => ?_⟩
  rw [hScales a]
  have hEx := (Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.scaleExcludesPattern_monomialScales_and_rounded
    (d := d) (k := k) (padExp a)).1
  exact h d hd hN k hk (by omega) _ (Zygmund.DyadicFamilies.Continuous.monomialScales_pos _)
    hEx w hw.2 hw.1 ((rectangularCharacteristic_eq_library s w).ge.trans hA)

/-- The Lebesgue strong lower bound for each real monomial family. -/
public theorem monomialLowerBoundsFromFreeSides : ∀ k r N : ℕ, 1 ≤ k → 1 ≤ r → ∃ c > (0 : ℝ),
    ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ a : Fin r → Fin k → ℝ,
      StrongGrowthLowerBound volume openRectangle (scaleRectangles (d := d) (monomialSideLengths a)) k c := by
  intro k r N hk hr
  obtain ⟨c, hc, h⟩ := Zygmund.WeightedFamilies.Continuous.freeSideLower_uniform N
  refine ⟨c, hc, fun d hd hN a p hp => ?_⟩
  have hpos : ∀ u ∈ monomialSideLengths a, ∀ i, 0 < u i := by
    rintro _ ⟨s, rfl⟩ i
    refine Fin.addCases (m := k) (n := r)
      (motive := fun i => 0 < Fin.append (fun i => (s i : ℝ)) (fun j => ∏ i, (s i : ℝ) ^ a j i) i)
      (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (s i).2
    · rw [Fin.append_right]
      exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (s i).2 _
  have hfree : ∀ z : Fin (k + r) → ℤ, ∃ u ∈ monomialSideLengths a,
      ∀ i : Fin (k + r), (i : ℕ) < k → u i = (2 : ℝ) ^ z i := by
    intro z
    let s : Fin k → PositiveSide := fun i => ⟨(2 : ℝ) ^ z (Fin.castAdd r i), zpow_pos two_pos _⟩
    refine ⟨Fin.append (fun i => (s i : ℝ)) (fun j => ∏ i, (s i : ℝ) ^ a j i),
      ⟨s, rfl⟩, fun i hi => ?_⟩
    rw [show i = Fin.castAdd r ⟨i.val, hi⟩ from Fin.ext rfl, Fin.append_left]
  have hcoef : 0 < c * (p / (p - 1)) ^ k :=
    mul_pos hc (pow_pos (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)) _)
  rw [Real.rpow_natCast]
  exact (Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.ofReal_le_maximalOpNorm_iff_normLowerBound
    hcoef).1 ((h d hd hN k hk (by omega)).1 (monomialSideLengths a) hpos hfree p hp)

/-- The Lebesgue strong and endpoint lower bounds from the original free sides. -/
public theorem successiveMonotoneLowerBoundsFromFreeSides : ∀ k r totalDim : ℕ, ∀ hk : 0 < k, 2 ≤ k → 1 ≤ r → ∃ c > (0 : ℝ),
    ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (φ : SideLengthMap k) (χ : Fin r → PositiveSide → PositiveSide → PositiveSide),
      let E := successiveRectangles d hk φ χ
      StrongGrowthLowerBound volume openRectangle E k c ∧
      EndpointPowerLowerBound volume openRectangle E ((k : ℝ) - 1) := by
  intro k r N hk hk₂ hr
  obtain ⟨c, hc, h⟩ := Zygmund.WeightedFamilies.Continuous.freeSideLower_uniform N
  refine ⟨c, hc, fun d hd hN φ χ => ?_⟩
  let S := realSideLengths (successiveSideLengths hk φ χ)
  have hS : ∀ s ∈ S, ∀ i, 0 < s i := by
    rintro _ ⟨s, _, rfl⟩ i
    exact (s i).2
  have hfree : ∀ a : Fin (k + r) → ℤ, ∃ s ∈ S,
      ∀ i : Fin (k + r), (i : ℕ) < k → s i = (2 : ℝ) ^ a i := by
    intro a
    let u : Fin k → PositiveSide :=
      fun i => ⟨(2 : ℝ) ^ a (Fin.castAdd r i), zpow_pos two_pos _⟩
    let v := Fin.append u (fun j : Fin r => successiveSide hk φ χ u j j.isLt)
    refine ⟨fun i => (v i).1, ⟨v, ⟨u, rfl⟩, rfl⟩, fun i hi => ?_⟩
    have hcast : i = Fin.castAdd r ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hcast]
    simp only [v, Fin.append_left, u]
  refine ⟨?_, ?_⟩
  · intro p hp
    have hpos : 0 < c * (p / (p - 1)) ^ k :=
      mul_pos hc (pow_pos (div_pos (by linarith) (by linarith)) _)
    rw [Real.rpow_natCast]
    exact (Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.ofReal_le_maximalOpNorm_iff_normLowerBound
      hpos).1 ((h d hd hN k (by omega) (by omega)).1 S hS hfree p hp)
  · intro α B hα _ hE
    exact Zygmund.WeightedFamilies.Applications.freeSide_endpointPower d hd (by omega)
      (by omega) hS hfree hα hE

/-- The lower bounds when an independent last side is adjoined. -/
public theorem successiveLowerBoundsWithIndependentSide : ∀ k r totalDim : ℕ, ∀ hk : 0 < k, 2 ≤ k → 1 ≤ r → ∃ c > (0 : ℝ),
    ∀ d : Fin (k + r + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (φ : SideLengthMap k) (χ : Fin r → PositiveSide → PositiveSide → PositiveSide),
      let E := scaleRectangles (d := d)
        (adjoinSideLength (realSideLengths (successiveSideLengths hk φ χ)))
      StrongGrowthLowerBound volume openRectangle E ((k : ℝ) + 1) c ∧
      EndpointPowerLowerBound volume openRectangle E k := by
  intro k r N hk hk₂ hr
  obtain ⟨c, hc, h⟩ := Zygmund.WeightedFamilies.Continuous.freeSideLower_uniform N
  refine ⟨c, hc, fun d hd hN φ χ => ?_⟩
  let S := adjoinSideLength (realSideLengths (successiveSideLengths hk φ χ))
  let j : Fin (k + r + 1) := ⟨k, by omega⟩
  let jlast := Fin.last (k + r)
  let σ : Equiv.Perm (Fin (k + r + 1)) := Equiv.swap j jlast
  let S' : Set (Fin (k + r + 1) → ℝ) := (fun s => s ∘ σ) '' S
  have hS : ∀ s ∈ S, ∀ i, 0 < s i := by
    intro s hs i
    rcases hs with ⟨⟨u, _, hu⟩, hlast⟩
    refine Fin.lastCases hlast (fun l => ?_) i
    rw [← congrFun hu l]
    exact (u l).2
  have hS' : ∀ s ∈ S', ∀ i, 0 < s i := by
    rintro _ ⟨s, hs, rfl⟩ i
    exact hS s hs (σ i)
  have hfree : ∀ a : Fin (k + r + 1) → ℤ, ∃ s ∈ S',
      ∀ i : Fin (k + r + 1), (i : ℕ) < k + 1 → s i = (2 : ℝ) ^ a i := by
    intro a
    let u : Fin k → PositiveSide :=
      fun i => ⟨(2 : ℝ) ^ a (Fin.castAdd r i).castSucc, zpow_pos two_pos _⟩
    let v := Fin.append u (fun i : Fin r => successiveSide hk φ χ u i i.isLt)
    let s : Fin (k + r + 1) → ℝ := Fin.snoc (fun i => (v i).1) ((2 : ℝ) ^ a j)
    have hs : s ∈ S := by
      refine ⟨⟨v, ⟨u, rfl⟩, ?_⟩, ?_⟩
      · funext i
        change (v i).1 = s i.castSucc
        simp only [s, Fin.snoc_castSucc]
      · simp only [s, Fin.snoc_last]
        exact zpow_pos two_pos _
    refine ⟨s ∘ σ, ⟨s, hs, rfl⟩, fun i hi => ?_⟩
    by_cases hik : i.val < k
    · have hij : i ≠ j := fun heq => by
        have he := congrArg Fin.val heq
        dsimp [j] at he
        omega
      have hil : i ≠ jlast := fun heq => by
        have he := congrArg Fin.val heq
        dsimp [jlast] at he
        omega
      have heq : (Fin.castAdd r (⟨i.val, hik⟩ : Fin k)).castSucc = i := Fin.ext rfl
      change s (σ i) = _
      rw [show σ i = i from Equiv.swap_apply_of_ne_of_ne hij hil, ← heq]
      simp only [s, Fin.snoc_castSucc, v, Fin.append_left, u]
    · have heq : i = j := Fin.ext (by dsimp [j]; omega)
      change s (σ i) = _
      rw [heq, show σ j = jlast from Equiv.swap_apply_left _ _]
      exact Fin.snoc_last _ _
  have hstrong : StrongGrowthLowerBound volume openRectangle (scaleRectangles (d := d) S)
      ((k : ℝ) + 1) c := by
    intro p hp
    have hN' : ∑ i, d (σ i) = N := (Equiv.sum_comp σ d).trans hN
    have hpos : 0 < c * (p / (p - 1)) ^ (k + 1) :=
      mul_pos hc (pow_pos (div_pos (by linarith) (by linarith)) _)
    have h' := (Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.ofReal_le_maximalOpNorm_iff_normLowerBound
      hpos).1 ((h (fun i => d (σ i)) (fun i => hd _) hN' (k + 1) (by omega) (by omega)).1 S' hS' hfree p hp)
    have h'perm : Zygmund.DyadicFamilies.Continuous.NormLowerBound
        (d := fun i => d (σ i)) volume openRectangle
        (Zygmund.DyadicFamilies.Slicing.permRect σ '' scaleRectangles (d := d) S)
        p (c * (p / (p - 1)) ^ (k + 1)) := by
      change Zygmund.DyadicFamilies.Continuous.NormLowerBound
        (d := fun i => d (σ i)) volume openRectangle
        (Zygmund.DyadicFamilies.Slicing.permRect σ '' Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) S)
        p (c * (p / (p - 1)) ^ (k + 1))
      rw [Zygmund.DyadicFamilies.HalfOpen.Uncoupled.image_permRect_scaleRectangles]
      exact h'
    rw [← Nat.cast_succ, Real.rpow_natCast]
    exact Zygmund.DyadicFamilies.HalfOpen.Uncoupled.normLowerBound_of_perm σ h'perm
  refine ⟨hstrong, fun α B hα _ hE => ?_⟩
  have hdata := Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.measurableFiniteExhaustion_openRectangle
    volume (scaleRectangles (d := d) S)
  have hmin := Zygmund.DyadicFamilies.HalfOpen.le_of_endpointEstimate_of_normLowerBound
    hdata.1 hdata.2 hα hc hE (fun p hp _ => hstrong p hp)
  linarith

/-- Both successive families have the lower bounds supplied by their free sides. -/
public theorem successiveSideLowerBounds : SuccessiveSideSharpness :=
  ⟨successiveMonotoneLowerBoundsFromFreeSides, successiveLowerBoundsWithIndependentSide⟩

end Zygmund.Proofs
