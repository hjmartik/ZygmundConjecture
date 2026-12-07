module

public import Zygmund.Continuous.IndependentSide
public import Zygmund.Counting.SignedCounts.MaximalAndSparseEstimates
import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds
public import Zygmund.Continuous.Slicing.SliceCriteria
public import Zygmund.MaximalEstimates.FullGrid.Doubling
import Zygmund.DependentSides.Dyadic.ProjectionUpper
import Zygmund.Continuous.DependentSides.Soria
import Zygmund.Continuous.WeightedTransfer

/-! # Adjoining an independent side to the coupled family -/

open MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.HalfOpen
open Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm
open Zygmund.DyadicFamilies.HalfOpen.Continuous
open Zygmund.WeightedFamilies.Continuous

namespace Zygmund.WeightedFamilies.Applications

/-- The dyadic projection bound and the independent-side estimate give endpoint
power two. The fixed-family endpoint-to-strong implication gives strong power three. -/
public theorem soriaIndependent_maximal (N : ℕ) (s A : ℝ) (hs : 1 < s) :
    ∃ C₁ C₂ : ℝ, ∀ (d : Fin 5 → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ φ χ : (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
        Monotone φ → Monotone χ →
        ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          EndpointBound (weightedMeasure w) openRectangle
            (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (adjoinFreeSide (soriaScales φ χ))) 2 C₁ ∧
          StrongEstimateAllP (weightedMeasure w) openRectangle
            (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (adjoinFreeSide (soriaScales φ χ))) 3 C₂ := by
  let P (d : Fin 5 → ℕ) (C : ℝ) : Prop :=
    ∀ φ χ : (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      Monotone φ → Monotone χ →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle
          (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (adjoinFreeSide (soriaScales φ χ))) 2 C
  have hP (d : Fin 5 → ℕ) (hd : ∀ i, 0 < d i) : ∃ C : ℝ, P d C := by
    let d' (i : Fin 4) := d i.castSucc
    obtain ⟨B, hB⟩ := _root_.Zygmund.WeightedFamilies.Dyadic.projectionStrong_upper (by decide) d'
      (fun i => hd i.castSucc) 2 1 one_lt_two 2 (by decide) (by decide)
    let D := (8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A
    obtain ⟨C, hC⟩ := independentSide_endpoint 4 (∑ i, d i) (by decide) s A D B 2 hs (by norm_num)
    refine ⟨C, fun φ χ hφ hχ w hw hwA =>
      hC d hd rfl (soriaScales φ χ) soriaScales_pos ?_ w hw
        (IndependentSide.rectangularWeight_lastSlice (by decide) hd hs hw hwA) ?_⟩
    · intro τ p hp _
      let G := roundedFamily (d := d') τ (soriaScales φ χ)
      have hEx : 2 < 4 → ExcludesOnSubsets G 2 := by
        intro _
        apply excludesOnSubsets_of_excludesOnEverySubset
        intro J hJ
        have htriples : ∀ J : Finset (Fin 4), J.card = 3 →
            ∃ a b c : Fin 4, [a, b, c].Sublist [0, 2, 3, 1] ∧ J = {a, b, c} := by decide
        obtain ⟨a, b, c, habc, rfl⟩ := htriples J hJ
        refine ⟨fun i => decide (i ≠ b), ?_⟩
        have hscale := soriaScales_excludesTriple hφ hχ a b c habc
        simpa only [Finset.coe_insert, Finset.coe_singleton] using
          SliceCriteria.roundedFamily_excludesPattern_of_scaleExcludesPattern soriaScales_pos hscale τ
      have hDy := hB (fun _ => 1) (ae_of_all _ (fun _ => zero_lt_one)) Weighted.isWeight_one.2
        _root_.Zygmund.DyadicFamilies.HalfOpen.rectangularCharacteristic_one_le_ofReal_one
        (fun i => roundedHalfOpenGrid (τ i)) G (roundedFamily_subset_halfOpenGrid τ _) hEx p hp
      rw [Weighted.weightedMeasure_one] at hDy
      exact maximalOpNorm_le_of_strongBound (by simpa only [Nat.cast_ofNat] using hDy)
    · apply familyDoubling_scaleRectangles_of_ap _ hs hw hwA
      intro t ht i
      induction i using Fin.lastCases with
      | last => exact ht.2
      | cast j => exact soriaScales_pos (Fin.init t) ht.1 j
  obtain ⟨C₁, hC₁⟩ := Slicing.exists_uniform_of_dims N P
    (fun _ _ _ hle h φ χ hφ hχ w hw hwA => (h φ χ hφ hχ w hw hwA).mono_const hle) hP
  obtain ⟨C₂, hC₂⟩ := exists_strongEstimateAllP_of_endpointBound 2 C₁ (by norm_num)
  refine ⟨C₁, C₂, fun d hd hN φ χ hφ hχ w hw hwA => ?_⟩
  have hend := hC₁ d hd hN φ χ hφ hχ w hw hwA
  have hloc := isLocallyFiniteMeasure_weightedMeasure hw.2
  have hdata := SliceCriteria.measurableFiniteExhaustion_openRectangle (weightedMeasure w)
    (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (adjoinFreeSide (soriaScales φ χ)))
  exact ⟨hend, by
    have h := hC₂ _ _ _ hloc hdata.1 hdata.2 hend
    norm_num at h
    exact h⟩

end Zygmund.WeightedFamilies.Applications
