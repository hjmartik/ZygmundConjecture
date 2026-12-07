module

public import Zygmund.Specification.Lacunary
import Zygmund.Lacunary.MarkedCells.Endpoint
import Zygmund.Weights.Specification.AverageAndSparsityIdentities
import Mathlib.Tactic

/-! # The weighted continuous lacunary endpoint -/

namespace Zygmund.Proofs.FamilyEstimates

open Zygmund.Specification MeasureTheory Filter
open scoped BigOperators Classical ENNReal

/-- The weighted continuous lacunary endpoint with almost-everywhere positivity. -/
public theorem weightedLacunary :
    ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ w : Point (fun _ : Fin 3 => 1) → ℝ,
      LocallyIntegrable w volume → (∀ᵐ x ∂volume, 0 < w x) →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        WeakEndpoint (weightedMeasure w) openRectangle lacunaryFamily iteratedLogGrowth C := by
  intro s A hs
  obtain ⟨C, hC, hmain⟩ :=
    Zygmund.Lacunary.MarkedCells.lacunaryEndpointAndSharpness.1 s A hs
  -- The open carrier agrees almost everywhere with the half-open carrier `(lower, upper]`.
  have hopen : ∀ R : Zygmund.Specification.Rectangle (fun _ : Fin 3 => 1),
      Zygmund.Specification.openRectangle R =ᵐ[volume] Zygmund.RectangleGeometry.rectangle R := by
    intro R
    have hpi : Zygmund.Specification.openRectangle R =
        Set.univ.pi fun k : Fin (∑ i : Fin 3, (fun _ : Fin 3 => 1) i) =>
          Set.Ioo
            ((R ((finSigmaFinEquiv (n := fun _ : Fin 3 => 1)).symm k).1).lower
              ((finSigmaFinEquiv (n := fun _ : Fin 3 => 1)).symm k).2)
            ((R ((finSigmaFinEquiv (n := fun _ : Fin 3 => 1)).symm k).1).upper
              ((finSigmaFinEquiv (n := fun _ : Fin 3 => 1)).symm k).2) := by
      ext x
      constructor
      · intro h k _
        have h' := h ((finSigmaFinEquiv (n := fun _ : Fin 3 => 1)).symm k).1
          ((finSigmaFinEquiv (n := fun _ : Fin 3 => 1)).symm k).2
        rw [Sigma.eta, Equiv.apply_symm_apply] at h'
        exact h'
      · intro h i j
        have h' := h (finSigmaFinEquiv (n := fun _ : Fin 3 => 1) ⟨i, j⟩) (Set.mem_univ _)
        beta_reduce at h'
        rw [Equiv.symm_apply_apply] at h'
        exact h'
    rw [hpi, Zygmund.Weighted.rectangle_eq_pi]
    exact Measure.pi_Ioo_ae_eq_pi_Ioc
  -- The rectangular characteristic is unchanged when open faces are replaced by half-open faces.
  have hcharEq : ∀ v : Zygmund.Specification.Point (fun _ : Fin 3 => 1) → ℝ,
      Zygmund.Specification.rectangularCharacteristic s v =
        Zygmund.Weighted.rectangularCharacteristic s v := by
    intro v
    have hav : ∀ (R : Zygmund.Specification.Rectangle (fun _ : Fin 3 => 1))
        (g : Zygmund.Specification.Point (fun _ : Fin 3 => 1) → ℝ≥0∞),
        Zygmund.Specification.setAverage volume (Zygmund.Specification.openRectangle R) g =
          Zygmund.Weighted.measureAverage volume R g := by
      intro R g
      unfold Zygmund.Specification.setAverage Zygmund.Weighted.measureAverage
      rw [Measure.restrict_congr_set (hopen R), measure_congr (hopen R)]
    unfold Zygmund.Specification.rectangularCharacteristic Zygmund.Weighted.rectangularCharacteristic
    apply iSup_congr
    intro R
    change (⨆ _ : R ∈ Zygmund.Specification.cubeRectangles (fun _ : Fin 3 => 1), _) =
      (⨆ _ : R ∈ Zygmund.Specification.cubeRectangles (fun _ : Fin 3 => 1), _)
    apply iSup_congr
    intro _
    rw [hav, hav]
  refine ⟨C, hC, fun w hloc hpos hA => ?_⟩
  have he := Zygmund.Weighted.positiveRepresentative_ae_eq hpos
  have hchar : Zygmund.Weighted.rectangularCharacteristic s
      (Zygmund.Weighted.positiveRepresentative w) ≤ ENNReal.ofReal A := by
    rw [Zygmund.Weighted.rectangularCharacteristic_congr_ae s he, ← hcharEq w]
    exact hA
  rw [show Zygmund.Specification.weightedMeasure w =
      Zygmund.Weighted.weightedMeasure (Zygmund.Weighted.positiveRepresentative w) from
    (Zygmund.Weighted.weightedMeasure_congr_ae he).symm]
  exact hmain _ (Zygmund.Weighted.isWeight_positiveRepresentative hpos hloc) hchar

end Zygmund.Proofs.FamilyEstimates
