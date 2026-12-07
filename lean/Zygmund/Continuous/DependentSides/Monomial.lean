module

public import Zygmund.Continuous.DependentSides.FreeSideSharpness
public import Zygmund.DependentSides.MonomialSides.UniformWeightBounds
import Zygmund.Continuous.ProjectionStrong
import Zygmund.DependentSides.Dyadic.ProjectionUpper
import Zygmund.Continuous.DependentSides.MonomialZero

/-! # The maximal bounds for real and integer monomial exponents -/

open MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies Zygmund.DyadicFamilies.Continuous
open Zygmund.DyadicFamilies.HalfOpen.MonomialSides

namespace Zygmund.WeightedFamilies.Applications

/-- Uniform strong and zero-column endpoint estimates for monomial families.
The dyadic estimates hold on the half-open grid with the prescribed integer equations. -/
public theorem monomial_maximal_halfOpen (m N : ℕ) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ (k : ℕ), 1 ≤ k → k < m →
        (∀ (a : Fin m → Fin m → ℝ) (w : Point d → ℝ),
          IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          upperEstimates (weightedMeasure w) openRectangle
            (Zygmund.DyadicFamilies.Continuous.scaleRectangles (monomialScales k a)) k
            (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) C) ∧
        (∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, HalfOpenGrid (d i)) (w : Point d → ℝ),
          IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          upperEstimates (weightedMeasure w) rectangleIco
            (Zygmund.DyadicFamilies.scaleRectangles (fun i => (D i).toCubeGrid)
              (integerMonomialTuples k a)) k
            (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) C) := by
  by_cases hm : 2 ≤ m
  · obtain ⟨C₁, _, hcontinuous⟩ := _root_.Zygmund.WeightedFamilies.Continuous.projectionStrong_of_scaleExclusions m N hm s A hs
    obtain ⟨C₂, hdyadic⟩ := _root_.Zygmund.WeightedFamilies.Dyadic.projectionStrong_upper_uniform hm N s A hs
    obtain ⟨C₀, hEndpoint⟩ := monomial_zeroEndpoint_uniform m N s A hs
    let C := max (max C₁ C₂) C₀
    have h₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have h₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have h₀ : C₀ ≤ C := le_max_right _ _
    refine ⟨C, fun d hd hN k hk hkm => ⟨?_, ?_⟩⟩
    · intro a w hw hA
      refine ⟨?_, fun hzero => EndpointBound.mono_const
        ((hEndpoint d hd hN k hk hkm).1 a hzero w hw hA) h₀⟩
      intro p hp f hf
      have hEx := (_root_.Zygmund.DyadicFamilies.HalfOpen.Continuous.SliceCriteria.scaleExcludesPattern_monomialScales_and_rounded
        (d := d) (k := k) a).1
      have h := hcontinuous d hd hN k hk hkm.le _ (monomialScales_pos a)
        hEx w (ae_of_all _ hw.1) hw.2 hA p hp f hf
      rw [Real.rpow_natCast] at h
      exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right h₁ (by positivity))) le_rfl)
    · intro a D w hw hA
      let D' := fun i => (D i).toCubeGrid
      let G := _root_.Zygmund.DyadicFamilies.scaleRectangles D' (integerMonomialTuples k a)
      have hsubset : G ⊆ gridRectangles D' := fun _ ⟨u, _, hu⟩ i => ⟨u i, hu i⟩
      have hId : dyadicScaleRectangles D' (monomialScales k fun j i => (a j i : ℝ)) = G :=
        sideApplications.2.2.2.2.2.1 m d hd k a D'
      have hEx : k < m → ExcludesOnSubsets G k := by
        intro _
        apply excludesOnSubsets_of_excludesOnEverySubset
        intro T hT
        obtain ⟨σ, hσ⟩ := dyadic_monomial_excludes D' (fun j i => (a j i : ℝ)) hT
        refine ⟨σ, fun I hI J hJ hIJ hsign => ?_⟩
        rw [← hId] at hI hJ
        refine hσ I hI J hJ ((rectangleIco_inter_nonempty_iff I J).1 hIJ) ?_
        intro i hi
        exact (realizesSign_iff_coe I J i (σ i)).1 (hsign i hi)
      refine ⟨?_, fun hzero => ?_⟩
      · intro p hp f hf
        have h := hdyadic d hd hN k hk hkm.le w (ae_of_all _ hw.1) hw.2 hA
          D G hsubset hEx p hp f hf
        rw [Real.rpow_natCast] at h
        exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right h₂ (by positivity))) le_rfl)
      · exact ((hEndpoint d hd hN k hk hkm).2 a D hzero w hw hA).mono_const h₀
  · exact ⟨1, fun _ _ _ k hk hkm => False.elim (hm (by omega))⟩

/-- Both necessary powers for the integer-exponent grid family, with the endpoint
power asserted when a column corresponding to a free coordinate vanishes. -/
public theorem integerMonomial_sharpness (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {m : ℕ} (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ (k : ℕ), 1 ≤ k → k < m → ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, HalfOpenGrid (d i)),
      let G := Zygmund.DyadicFamilies.scaleRectangles (fun i => (D i).toCubeGrid)
        (integerMonomialTuples k a)
      (∀ p : ℝ, 1 < p → ENNReal.ofReal (c * (p / (p - 1)) ^ k) ≤
        _root_.Zygmund.DyadicFamilies.HalfOpen.Continuous.WeightNorm.maximalOpNorm volume rectangleIco G p) ∧
      ((∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
        ∀ {α C : ℝ}, 0 ≤ α → EndpointBound volume rectangleIco G α C → (k : ℝ) - 1 ≤ α) := by
  obtain ⟨c, hc, h⟩ := _root_.Zygmund.WeightedFamilies.Continuous.freeSideLower_uniform N
  refine ⟨c, hc, fun {m} d hd hdN k hk hkm a D => ?_⟩
  intro G
  let S := monomialScales k (fun j i => (a j i : ℝ))
  have hG : dyadicScaleRectangles (fun i => (D i).toCubeGrid) S = G :=
    sideApplications.2.2.2.2.2.1 m d hd k a (fun i => (D i).toCubeGrid)
  have hfree := monomialScales_dyadic_completion (k := k) a
  refine ⟨fun p hp => ?_, fun _ α C hα hE => ?_⟩
  · rw [← hG]
    exact (h d hd hdN k hk hkm).2 S hfree D p hp
  · rw [← hG] at hE
    exact freeSide_endpointPower_dyadic d hd hk hkm hfree D hα hE

end Zygmund.WeightedFamilies.Applications
