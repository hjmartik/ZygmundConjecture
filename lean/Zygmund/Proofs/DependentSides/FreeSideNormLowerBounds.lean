module

public import Zygmund.Specification.DependentSides
import Zygmund.Continuous.FreeSideLower
import Zygmund.Continuous.DependentSides.FreeSideSharpness
import Zygmund.ChangeOfMeasure.UniformSparseBounds
import Zygmund.Proofs.FreeSideNorm
import Zygmund.Proofs.GridConversions
import Zygmund.FixedFamily.Implications.FullGridStrong
import Mathlib.Tactic

/-! # Strong and endpoint lower bounds from the free sides -/

namespace Zygmund.Proofs.FamilyEstimates

open Zygmund.Specification MeasureTheory Filter
open scoped BigOperators Classical ENNReal

open Zygmund.DyadicFamilies.HalfOpen
  (normLowerBound_of_le normLowerBound_allExponents normLowerBound_one
    le_of_endpointEstimate_of_normLowerBound)
open Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm
  (ofReal_le_maximalOpNorm_iff_normLowerBound)
open Zygmund.DyadicFamilies.Continuous (strongMaximal_lower)
open Zygmund.RectangleGeometry (gridRectangles rectangle)

/-- The full grid in the first `k` factors gives the lower bound `(p')^k`,
uniformly at fixed total dimension. -/
private theorem fullGridLower (k r N : ℕ) (hk : 1 ≤ k) :
    ∃ c > (0 : ℝ), ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (p : ℝ), 1 < p →
      NormLowerBound volume rectangleIco (halfOpenGridRectangles fun i : Fin k =>
        D (Fin.castAdd r i)) p (c * (p / (p - 1)) ^ k) := by
  let P := fun (d : Fin (k + r) → ℕ) (_ : Unit) (c _ : ℝ) =>
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (p : ℝ), 1 < p →
      NormLowerBound volume rectangleIco (halfOpenGridRectangles fun i : Fin k =>
        D (Fin.castAdd r i)) p (c * (p / (p - 1)) ^ k)
  have mono : ∀ d i {c C c' C'}, c' ≤ c → C ≤ C' → P d i c C → P d i c' C' := by
    intro d i c C c' C' ha _ h D p hp
    exact normLowerBound_of_le (h D p hp)
      (mul_le_mul_of_nonneg_right ha (pow_nonneg
        (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)).le _))
  suffices per : ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → ∀ i,
      ∃ c C, 0 < c ∧ 0 < C ∧ P d i c C by
    obtain ⟨c, _, hc, _, h⟩ :=
      (Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.exists_uniform_positive_pair_iff P mono).1 per N
    exact ⟨c, hc, fun d hd hdN => h d hd hdN ()⟩
  intro d hd _
  obtain ⟨c, hc, hlow⟩ :=
    strongMaximal_lower (fun i : Fin k => d (Fin.castAdd r i)) (fun i => hd _) hk
  refine ⟨min c ((2 : ℝ) ^ k)⁻¹, 1, lt_min hc (by positivity), one_pos, fun D p hp => ?_⟩
  let D' := fun i : Fin k => (D (Fin.castAdd r i)).toProofGrid.toCubeGrid
  have hone (q : ℝ) (hq : 2 < q) :
      NormLowerBound volume rectangle (gridRectangles D') q 1 := by
    choose Q hQ _ using fun i => (D' i).covers 0 0
    exact normLowerBound_one (fun i => ⟨0, hQ i⟩)
      (Zygmund.Weighted.measurableSet_rectangle Q)
      (Zygmund.Weighted.volume_rectangle_ne_zero Q)
      (Zygmund.Weighted.volume_rectangle_ne_top Q) (by linarith)
  intro B hB
  apply normLowerBound_allExponents (hlow D') hone hp B
  intro f hf
  rw [← eLpNorm_congr_ae (Zygmund.DyadicFamilies.EstimateImplications.setAverageMaximal_rectangleIco_ae_eq
    Measure.AbsolutelyContinuous.rfl (Zygmund.Weighted.gridRectangles_countable D') f)]
  exact hB f hf

/-- Free-side strong and endpoint lower bounds on dyadic and continuous rectangles. -/
public theorem freeSideLower :
    Zygmund.Specification.FreeSideLowerBounds := by
  refine ⟨?_, ?_⟩
  · intro k r totalDim hk hr
    obtain ⟨c, hc, hFull⟩ := fullGridLower k r totalDim hk
    refine ⟨c, hc, fun d hd hdN D σ => ?_⟩
    dsimp only
    let E := dyadicScaleRectangles D (Set.range fun a => Fin.append a (σ a))
    have strong (p : ℝ) (hp : 1 < p) :
        NormLowerBound volume rectangleIco E p (c * (p / (p - 1)) ^ (k : ℝ)) := by
      have hpos : 0 < c * (p / (p - 1)) ^ k :=
        mul_pos hc (pow_pos (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)) _)
      rw [Real.rpow_natCast]
      exact (ofReal_le_maximalOpNorm_iff_normLowerBound hpos).1
        (((ofReal_le_maximalOpNorm_iff_normLowerBound hpos).2 (hFull d hd hdN D p hp)).trans
          (_root_.Zygmund.Proofs.Supporting.dyadicFreeSideNorm D σ hp))
    refine ⟨strong, fun α B hα _ hE => ?_⟩
    let D' := fun i => (D i).toProofGrid.toCubeGrid
    have hct : E.Countable :=
      (Zygmund.Weighted.gridRectangles_countable D').mono (by
        rintro R ⟨a, _, ha⟩ i
        exact ⟨a i, ha i⟩)
    refine le_of_endpointEstimate_of_normLowerBound
      (fun R _ => ⟨Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco R, ?_⟩)
      (Zygmund.DyadicFamilies.FixedFamily.finiteExhaustion_of_countable hct) hα hc hE
      (fun p hp _ => strong p hp)
    rw [Zygmund.Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Zygmund.Weighted.volume_rectangle_ne_top _
  · -- Continuous extension with dyadic free sides and positive dependent sides.
    intro k r totalDim hk hr
    have hkr : k < k + r := by omega
    obtain ⟨c, hc, hlow⟩ := Zygmund.WeightedFamilies.Continuous.freeSideLower_uniform totalDim
    refine ⟨c, hc, fun d hd hdN σ => ?_⟩
    dsimp only
    have hS : ∀ s ∈ freeDyadicSideLengths σ, ∀ i : Fin (k + r), 0 < s i := by
      rintro _ ⟨a, rfl⟩ i
      dsimp only
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left]
        positivity
      · rw [Fin.append_right]
        exact (σ a j).2
    have hfree : ∀ a : Fin (k + r) → ℤ,
        ∃ s ∈ freeDyadicSideLengths σ, ∀ i : Fin (k + r), (i : ℕ) < k → s i = (2 : ℝ) ^ a i := by
      intro a
      let a₀ : Fin k → ℤ := fun j => a (Fin.castAdd r j)
      refine ⟨Fin.append (fun i => (2 : ℝ) ^ a₀ i) (fun j => (σ a₀ j : ℝ)), ⟨a₀, rfl⟩,
        fun i hi => ?_⟩
      have hi_eq : i = Fin.castAdd r ⟨i.val, hi⟩ := Fin.ext (by simp)
      rw [hi_eq, Fin.append_left]
    refine ⟨fun p hp => ?_, fun α B hα _ hE => ?_⟩
    · rw [Real.rpow_natCast]
      have hp' : 0 < c * (p / (p - 1)) ^ k :=
        mul_pos hc (pow_pos (div_pos (zero_lt_one.trans hp) (sub_pos.2 hp)) _)
      exact (Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.ofReal_le_maximalOpNorm_iff_normLowerBound
        hp').1 ((hlow d hd hdN k hk hkr).1 (freeDyadicSideLengths σ) hS hfree p hp)
    · exact Zygmund.WeightedFamilies.Applications.freeSide_endpointPower d hd hk hkr hS hfree hα hE

end Zygmund.Proofs.FamilyEstimates
