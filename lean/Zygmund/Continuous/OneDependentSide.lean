module

public import Zygmund.Continuous.ProjectionStrong
public import Zygmund.Continuous.Slicing.SlicingUpper
public import Zygmund.Continuous.WeightedTransfer
public import Zygmund.Counting.Principle
import Zygmund.Continuous.ZygmundEstimates
import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds
import Zygmund.Counting.WeakIncomparability.SignedUniform
import Zygmund.Counting.MixedSignsAndOverlap

/-! # Maximal estimates for one separately monotone dependent side -/

open MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies.Continuous
open Zygmund.DyadicFamilies.HalfOpen.Continuous

namespace Zygmund.WeightedFamilies.Continuous

/-- A mixed-sign endpoint bound in the dyadic grids passes to a separately monotone
graph with a nondecreasing free variable. The graph is rounded in each adjacent grid. -/
public theorem separatelyMonotoneEndpointOfDyadic {n : ℕ} (hn : 2 ≤ n)
    (d : Fin (n + 1) → ℕ) {s A B₀ : ℝ} (hs : 1 < s) (hB₀ : 0 < B₀)
    (hEndpoint : ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, Zygmund.DyadicFamilies.HalfOpenGrid (d i)) (E : Set (Rectangle d))
        (P : Finset (Fin (n + 1))), E ⊆ Zygmund.DyadicFamilies.halfOpenGridRectangles D →
        Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P →
        EndpointBound (weightedMeasure w) rectangleIco E ((n + 1 - 2 : ℕ) : ℝ) B₀) :
    ∃ C : ℝ, ∀ φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), SeparatelyMonotone φ →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle (zygmundRectangles d φ) ((n : ℝ) - 1) C := by
  classical
  let D₀ : ℝ := (8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s) * A
  obtain ⟨K₀, _, htransfer₀⟩ := continuousTransfer_doubling_uniform (∑ i, d i) D₀
  refine ⟨(3 : ℝ) ^ (∑ i, d i) * B₀ * K₀ * (1 + Real.log K₀) ^ ((n : ℝ) - 1), ?_⟩
  intro φ hφ w hw hA
  obtain ⟨P, ⟨i₀, hi₀⟩, hP, hN⟩ := hφ
  let σ : Fin (n + 1) → Bool := fun i => decide (i ∈ Fin.castSucc '' P)
  let P₀ : Finset (Fin (n + 1)) := Finset.univ.filter fun i => σ i = true
  have hP₀ (i) : i ∈ P₀ ↔ σ i = true := by simp [P₀]
  have hσ : SliceCriteria.ScaleExcludesPattern Set.univ σ (graphScales φ) :=
    SliceCriteria.scaleExcludesPattern_graphScales hP hN σ (fun i => by simp [σ])
  have hD : FamilyDoubling (weightedMeasure w) D₀ (scaleRectangles (graphScales φ)) :=
    familyDoubling_scaleRectangles_of_ap (graphScales_pos φ) hs hw hA
  have hα : 0 ≤ (n : ℝ) - 1 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hEnd := (htransfer₀ d rfl _ (graphScales_pos φ) (weightedMeasure w) hD).2.1 hα hB₀.le ?_
  · rwa [scaleRectangles_graphScales] at hEnd
  · intro τ
    have hsign : SignedWeaklyIncomparable σ (roundedFamily (d := d) τ (graphScales φ)) := by
      exact ⟨⟨i₀.castSucc, by simp [σ, hi₀]⟩, ⟨Fin.last n, by simp [σ]⟩,
        SliceCriteria.roundedFamily_excludesPattern_of_scaleExcludesPattern (graphScales_pos φ) hσ τ⟩
    obtain ⟨hpos, hneg, hex⟩ := signedWeaklyIncomparable_iff_slicing.1 hsign
    have hGsign : _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable (roundedFamily (d := d) τ (graphScales φ)) P₀ := by
      obtain ⟨i, hi⟩ := hpos
      obtain ⟨j, hj⟩ := hneg
      refine ⟨⟨i, (hP₀ i).2 hi⟩, ⟨j, Finset.mem_compl.2 (fun h => hj ((hP₀ j).1 h))⟩, ?_⟩
      rintro I hI J hJ ⟨h₁, h₂⟩
      exact hex I hI J hJ
        ⟨fun l hl => cubeIco_ssubset_iff_coe.1 (h₁ l ((hP₀ l).2 hl)),
         fun l hl => cubeIco_ssubset_iff_coe.1 (h₂ l (fun h => hl ((hP₀ l).1 h)))⟩
    have he := hEndpoint w hw hA (fun i => roundedHalfOpenGrid (τ i)) _ P₀
      (roundedFamily_subset_halfOpenGrid τ _) hGsign
    have hexp : ((n + 1 - 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [show n + 1 - 2 = n - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    simpa only [hexp] using he

/-- The full signed exclusion gives the strong estimate by counting distinct labels.
When both signs occur, the incomparable label count gives the endpoint. -/
public theorem oneDependentSide_maximal (n N : ℕ) (hn : 2 ≤ n) (s A : ℝ) (hs : 1 < s) :
    ∃ C₁ C₂ : ℝ, ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), SliceCriteria.SeparatelyMonotoneAny φ →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        WeightNorm.StrongEstimateAllP (weightedMeasure w) openRectangle (zygmundRectangles d φ)
          (n : ℝ) C₁ ∧
        (SeparatelyMonotone φ →
          EndpointBound (weightedMeasure w) openRectangle (zygmundRectangles d φ)
            ((n : ℝ) - 1) C₂) := by
  classical
  obtain ⟨B, _, _, hB, _, _, hstrong⟩ := _root_.Zygmund.WeightedFamilies.signedStrongAndOverlap_uniform
    (m := n + 1) (by omega) N s A hs
  let D : ℝ := (8 : ℝ) ^ ((N : ℝ) * s) * A
  obtain ⟨C₁, _, hStrongTransfer⟩ := strongEstimateAllP_scaleRectangles_of_doubling N D B hB
  let P (d : Fin (n + 1) → ℕ) (C : ℝ) : Prop :=
    ∀ φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), SeparatelyMonotone φ →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle (zygmundRectangles d φ) ((n : ℝ) - 1) C
  have hdim (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) : ∃ C, P d C := by
    obtain ⟨B₀, hB₀, hEndpoint⟩ := _root_.Zygmund.HalfOpen.signedEndpointByWidth d (by omega) hd (A := A) hs
    exact separatelyMonotoneEndpointOfDyadic hn d hs hB₀ hEndpoint
  obtain ⟨C₂, hC₂⟩ := _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P
    (fun _ _ _ hle h φ hφ w hw hA => (h φ hφ w hw hA).mono_const hle) hdim
  refine ⟨C₁, C₂, fun d hd hN φ hφ w hw hA => ⟨?_, fun hφ' => hC₂ d hd hN φ hφ' w hw hA⟩⟩
  obtain ⟨P, hP, hN'⟩ := hφ
  let σ : Fin (n + 1) → Bool := fun i => decide (i ∈ Fin.castSucc '' P)
  have hσ : SliceCriteria.ScaleExcludesPattern Set.univ σ (graphScales φ) :=
    SliceCriteria.scaleExcludesPattern_graphScales hP hN' σ (fun i => by simp [σ])
  have hD : FamilyDoubling (weightedMeasure w) D (scaleRectangles (graphScales φ)) := by
    have h := familyDoubling_scaleRectangles_of_ap (graphScales_pos φ) hs hw hA
    simpa only [D, hN] using h
  have hBound := hStrongTransfer (n : ℝ) d hN (graphScales φ) (graphScales_pos φ)
    (weightedMeasure w) hD fun τ => ?_
  · rwa [scaleRectangles_graphScales] at hBound
  intro p hp
  have hex := SliceCriteria.roundedFamily_excludesPattern_of_scaleExcludesPattern (graphScales_pos φ) hσ τ
  have hsign : _root_.Zygmund.DyadicFamilies.ExcludesPattern (roundedFamily (d := d) τ (graphScales φ)) Finset.univ
      (fun i => if σ i then 1 else -1) := by
    intro I hI J hJ hIJ hsign
    exact hex I hI J hJ hIJ fun i _ =>
      (factorSign_eq_iff_realizesSign I J i (σ i)).1 (hsign i (Finset.mem_univ i))
  simpa only [Nat.add_sub_cancel] using
    (hstrong d hd hN w (ae_of_all _ hw.1) hw.2 hA
      (fun i => roundedHalfOpenGrid (τ i)) _ (roundedFamily_subset_halfOpenGrid τ _) σ hsign).1 p hp

end Zygmund.WeightedFamilies.Continuous

namespace Zygmund.WeightedFamilies

/-- The Zygmund conjecture by the mixed-sign width estimate and the prescribed dyadic
covering under family doubling. The free sides force the endpoint power. -/
public theorem zygmund_counting_uniform {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    _root_.Zygmund.HalfOpen.ZygmundAtTotalDimension n N := by
  obtain ⟨_, C, h⟩ := Continuous.oneDependentSide_maximal n N hn 2 1 one_lt_two
  constructor
  · refine ⟨C, fun d hd hN φ hφ => ?_⟩
    have hMixed := _root_.Zygmund.DyadicFamilies.HalfOpen.separatelyMonotone_of_forall_monotoneIn (by omega) hφ
    have hSeparate : SliceCriteria.SeparatelyMonotoneAny φ := by
      obtain ⟨P, _, hP, hN'⟩ := hMixed
      exact ⟨P, hP, hN'⟩
    have hEndpoint := (h d hd hN φ hSeparate _ Weighted.isWeight_one
      _root_.Zygmund.DyadicFamilies.HalfOpen.rectangularCharacteristic_one_le_ofReal_one).2 hMixed
    rwa [Weighted.weightedMeasure_one] at hEndpoint
  · intro d hd _ φ _ α C hα hEndpoint
    exact _root_.Zygmund.DyadicFamilies.Continuous.continuousZygmundEndpointLower n hn d hd φ α C hα hEndpoint

end Zygmund.WeightedFamilies
