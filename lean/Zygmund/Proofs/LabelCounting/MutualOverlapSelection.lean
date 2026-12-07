module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.CountingOverlap
import Zygmund.Proofs.LabelCounting.StoppingLabels
import Zygmund.Proofs.MainBounds
import all Zygmund.Counting.FiniteFamilies.Selection
import Zygmund.ChangeOfMeasure.MeasureBoundary
import Zygmund.FixedFamily.Selection
import Zygmund.Slicing.Endpoint
import Zygmund.Counting.WidthEndpoint

/-! # Córdoba–Fefferman selection by the shadow functional -/

open MeasureTheory
open scoped ENNReal Classical BigOperators

namespace Zygmund.DyadicFamilies.LabelCounting

open Zygmund.RectangleGeometry Zygmund.Weighted
open Selection

variable {m : ℕ} {d : Fin m → ℕ}

/-- Retain the maximizing property along with the insertion and removal tests. -/
private theorem variationalMaximum (ρ : ℝ) (hρ : 0 < ρ) (F : Finset (Rectangle d)) :
    ∃ G ⊆ F, (∀ H ⊆ F, functional ρ H ≤ functional ρ G) ∧
      SmallOverlap ρ (G : Set (Rectangle d)) ∧
      ∀ I ∈ F \ G, ENNReal.ofReal ρ * volume (rectangle I) ≤
        volume (rectangle I ∩ shadow (G : Set (Rectangle d))) := by
  obtain ⟨G, hGmem, hmax⟩ :=
    F.powerset.exists_max_image (functional ρ) ⟨∅, Finset.empty_mem_powerset F⟩
  have hGF := Finset.mem_powerset.1 hGmem
  refine ⟨G, hGF, fun H hH => hmax H (Finset.mem_powerset.mpr hH), ?_, ?_⟩
  · -- Removal: `Φ(𝒢 ∖ {I}) ≤ Φ(𝒢)`.
    intro I hI
    have hI' : I ∈ G := hI
    set G' := G.erase I with hG'
    have hle := hmax G' (Finset.mem_powerset.2 ((Finset.erase_subset I G).trans hGF))
    have hins : insert I G' = G := Finset.insert_erase hI'
    have hnot : I ∉ G' := Finset.notMem_erase I G
    rw [← hins, functional_insert ρ hnot] at hle
    have hsplit := toReal_inter_add_diff I G'
    have hcoe : ((G : Set (Rectangle d)) \ {I}) = (G' : Set (Rectangle d)) := by
      rw [hG', Finset.coe_erase]
    rw [hcoe]
    have hreal : (volume (rectangle I ∩ shadow (G' : Set (Rectangle d)))).toReal ≤
        ρ * (volume (rectangle I)).toReal := by
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top_of_subset Set.inter_subset_left
        (volume_rectangle_ne_top I)),
      ← ENNReal.ofReal_toReal (volume_rectangle_ne_top I), ← ENNReal.ofReal_mul hρ.le]
    exact ENNReal.ofReal_le_ofReal hreal
  · -- Insertion: `Φ(𝒢 ∪ {I}) ≤ Φ(𝒢)` for `I ∈ ℱ ∖ 𝒢`.
    intro I hI
    obtain ⟨hIF, hIG⟩ := Finset.mem_sdiff.1 hI
    have hle := hmax (insert I G)
      (Finset.mem_powerset.2 (Finset.insert_subset hIF hGF))
    rw [functional_insert ρ hIG] at hle
    have hsplit := toReal_inter_add_diff I G
    have hreal : ρ * (volume (rectangle I)).toReal ≤
        (volume (rectangle I ∩ shadow (G : Set (Rectangle d)))).toReal := by
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top_of_subset Set.inter_subset_left
        (volume_rectangle_ne_top I)),
      ← ENNReal.ofReal_toReal (volume_rectangle_ne_top I), ← ENNReal.ofReal_mul hρ.le]
    exact ENNReal.ofReal_le_ofReal hreal

/-- The insertion test gives the weighted shadow comparison for the chosen family. -/
private theorem weightedShadow_of_insertion
    (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (F : Finset (Rectangle d)), (F : Set _) ⊆ gridRectangles D →
      ∀ G : Finset (Rectangle d),
        (∀ I ∈ F \ G, ENNReal.ofReal ρ * volume (rectangle I) ≤
          volume (rectangle I ∩ shadow (G : Set (Rectangle d)))) →
      weightedMeasure w (shadow (F : Set (Rectangle d))) ≤
        ENNReal.ofReal C * weightedMeasure w (shadow (G : Set (Rectangle d))) := by
  obtain ⟨Cs, hCs⟩ := weightedFullGridBoundAtWeightExponent d hd s hs A
  set K : ℝ := max Cs 0 with hKdef
  have hK : 0 ≤ K := le_max_right _ _
  have hs0 : 0 < s := by linarith
  refine ⟨K ^ s * (ρ ^ s)⁻¹, ?_⟩
  intro w hw hA D F hF G hins
  set μ := weightedMeasure w with hμ
  set S := shadow (G : Set (Rectangle d)) with hS
  have hSm : MeasurableSet S := measurableSet_shadow_finset G
  set g : Point d → ℝ := S.indicator fun _ => (1 : ℝ) with hg
  set M := maximal (gridRectangles D) g with hM
  have hMm : Measurable M := measurable_maximal (gridRectangles_countable D) g
  have hhalo := shadow_subset_halo (D := D) hρ1 hF hins
  have hsne : ENNReal.ofReal s ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hs0
  -- Weighted Chebyshev on the halo.
  have hcheb : ENNReal.ofReal ρ ^ s * μ {x | ENNReal.ofReal ρ ≤ M x} ≤ ∫⁻ x, M x ^ s ∂μ := by
    calc ENNReal.ofReal ρ ^ s * μ {x | ENNReal.ofReal ρ ≤ M x}
        ≤ ENNReal.ofReal ρ ^ s * μ {x | ENNReal.ofReal ρ ^ s ≤ M x ^ s} :=
          mul_le_mul' le_rfl (measure_mono fun x hx => ENNReal.rpow_le_rpow hx hs0.le)
      _ ≤ ∫⁻ x, M x ^ s ∂μ := mul_meas_ge_le_lintegral (hMm.pow_const s) _
  -- The `L^s(μ)` norms.
  have hnorm : ∫⁻ x, M x ^ s ∂μ = eLpNorm M (ENNReal.ofReal s) μ ^ s := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hsne ENNReal.ofReal_ne_top hMm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hs0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne',
      ENNReal.rpow_one]
    simp only [eNorm_eq_self]
  have hgnorm : eLpNorm g (ENNReal.ofReal s) μ = μ S ^ (1 / s) := by
    rw [hg, eLpNorm_indicator_const hSm.nullMeasurableSet hsne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs0.le]
    simp
  have hsup' : eLpNorm M (ENNReal.ofReal s) μ ≤ ENNReal.ofReal K * μ S ^ (1 / s) := by
    rw [← hgnorm]
    exact (hCs w hw hA D g (measurable_const.indicator hSm).aemeasurable).trans
      (by gcongr; exact le_max_left _ _)
  have hpow : eLpNorm M (ENNReal.ofReal s) μ ^ s ≤ ENNReal.ofReal K ^ s * μ S := by
    calc eLpNorm M (ENNReal.ofReal s) μ ^ s ≤ (ENNReal.ofReal K * μ S ^ (1 / s)) ^ s :=
          ENNReal.rpow_le_rpow hsup' hs0.le
      _ = ENNReal.ofReal K ^ s * μ S := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
  -- Divide by `ρ^s`.
  have ha0 : ENNReal.ofReal ρ ^ s ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hρ) ENNReal.ofReal_ne_top).ne'
  have hatop : ENNReal.ofReal ρ ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  have hX : μ {x | ENNReal.ofReal ρ ≤ M x} ≤
      (ENNReal.ofReal ρ ^ s)⁻¹ * (ENNReal.ofReal K ^ s * μ S) := by
    calc μ {x | ENNReal.ofReal ρ ≤ M x}
        = (ENNReal.ofReal ρ ^ s)⁻¹ * (ENNReal.ofReal ρ ^ s * μ {x | ENNReal.ofReal ρ ≤ M x}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hatop, one_mul]
      _ ≤ (ENNReal.ofReal ρ ^ s)⁻¹ * (ENNReal.ofReal K ^ s * μ S) :=
          mul_le_mul' le_rfl (hcheb.trans (hnorm ▸ hpow))
  have hconst : ENNReal.ofReal (K ^ s * (ρ ^ s)⁻¹) =
      ENNReal.ofReal K ^ s * (ENNReal.ofReal ρ ^ s)⁻¹ := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hK s), ENNReal.ofReal_rpow_of_nonneg hK hs0.le,
      ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hρ s),
      ENNReal.ofReal_rpow_of_nonneg hρ.le hs0.le]
  calc μ (shadow (F : Set (Rectangle d))) ≤ μ {x | ENNReal.ofReal ρ ≤ M x} := measure_mono hhalo
    _ ≤ (ENNReal.ofReal ρ ^ s)⁻¹ * (ENNReal.ofReal K ^ s * μ S) := hX
    _ = ENNReal.ofReal (K ^ s * (ρ ^ s)⁻¹) * μ S := by rw [hconst]; ring

end Zygmund.DyadicFamilies.LabelCounting

namespace Zygmund.Proofs.Supporting
open _root_.Zygmund.Specification _root_.Zygmund.Statements
/-- The variational maximum has the two overlap properties and the same
weighted shadow comparison in the half-open convention. -/
public theorem smallMutualOverlapSelection : SmallMutualOverlapSelection := by
  intro m N hm s A ρ hs hρ hρhalf
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let P (d : Fin (n + 1) → ℕ) (C : ℝ) : Prop :=
    ∀ (w : Point d → ℝ), HasRectangularWeightBound s A w →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (F : Finset (Rectangle d)),
        (F : Set (Rectangle d)) ⊆ halfOpenGridRectangles D →
        ∃ G ⊆ F, (∀ H ⊆ F, Zygmund.DyadicFamilies.LabelCounting.Selection.functional ρ H ≤
          Zygmund.DyadicFamilies.LabelCounting.Selection.functional ρ G) ∧
          SmallMutualOverlap (G : Set (Rectangle d)) ρ ∧
          (∀ R ∈ F \ G, ENNReal.ofReal ρ * volume (rectangleIco R) ≤
            volume (rectangleIco R ∩ setShadow rectangleIco (G : Set (Rectangle d)))) ∧
          weightedMeasure w (setShadow rectangleIco (F : Set (Rectangle d))) ≤
            ENNReal.ofReal C * weightedMeasure w (setShadow rectangleIco (G : Set (Rectangle d)))
  have hmono (d) (C C' : ℝ) (hle : C ≤ C') (h : P d C) : P d C' := by
    intro w hw D F hF
    obtain ⟨G, hG, hmax, ho, hin, hsh⟩ := h w hw D F hF
    exact ⟨G, hG, hmax, ho, hin, hsh.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hle) le_rfl)⟩
  obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono (by
    intro d hd
    obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.LabelCounting.weightedShadow_of_insertion
      hd s hs A ρ hρ (by linarith)
    refine ⟨C, ?_⟩
    intro w hw D F hF
    obtain ⟨G, hG, hmax, hsmall, hins⟩ :=
      Zygmund.DyadicFamilies.LabelCounting.variationalMaximum ρ hρ F
    have hμ : weightedMeasure w ≪ volume := withDensity_absolutelyContinuous (volume : Measure (Point d))
      (fun x => ENNReal.ofReal (w x))
    let v := Zygmund.Weighted.positiveRepresentative w
    have hvw := Zygmund.Weighted.positiveRepresentative_ae_eq hw.1.2
    have hv := Zygmund.Weighted.isWeight_positiveRepresentative hw.1.2 hw.1.1
    have hchar := (Zygmund.Weighted.rectangularCharacteristic_congr_ae s hvw).le.trans
      ((Zygmund.Proofs.rectangularCharacteristic_eq_library s w).ge.trans hw.2)
    have heq : Zygmund.Weighted.weightedMeasure v = Zygmund.Weighted.weightedMeasure w :=
      Zygmund.Weighted.weightedMeasure_congr_ae hvw
    refine ⟨G, hG, hmax, Zygmund.HalfOpen.smallOverlapIco_of_smallOverlap G.countable_toSet hsmall, ?_, ?_⟩
    · intro R hR
      have hRae := Zygmund.Endpoint.rectangleIco_ae_eq_rectangle
        (Measure.AbsolutelyContinuous.rfl : (volume : Measure (Point d)) ≪ volume) R
      have hGae := Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.setShadow_rectangleIco_ae_eq
        (Measure.AbsolutelyContinuous.rfl : (volume : Measure (Point d)) ≪ volume) G.countable_toSet
      change ENNReal.ofReal ρ * volume (Zygmund.RectangleGeometry.rectangleIco R) ≤
        volume (Zygmund.RectangleGeometry.rectangleIco R ∩
          Zygmund.DyadicFamilies.FixedFamily.setShadow Zygmund.RectangleGeometry.rectangleIco (G : Set _))
      rw [measure_congr hRae, measure_congr (ae_eq_set_inter hRae hGae)]
      exact hins R hR
    · have h := hC v hv hchar (fun i => (D i).toProofGrid.toCubeGrid) F hF G hins
      rw [heq] at h
      exact (measure_congr (Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.setShadow_rectangleIco_ae_eq
        hμ F.countable_toSet)).trans_le (h.trans_eq (congrArg (fun t => ENNReal.ofReal C * t)
        (measure_congr (Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.setShadow_rectangleIco_ae_eq
          hμ G.countable_toSet)).symm)))
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro d hd hN w hw D F hF obj
  obtain ⟨G, hG, hmax, hsmall, hin, hsh⟩ := hmono d C _ (le_max_left _ _) (hC d hd hN) w hw D F hF
  have hobj (H : Finset (Rectangle d)) :
      obj H = Zygmund.DyadicFamilies.LabelCounting.Selection.functional ρ H := by
    simp only [obj, Zygmund.DyadicFamilies.LabelCounting.Selection.functional]
    congr 2
    · exact measure_congr (Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.setShadow_rectangleIco_ae_eq
        (Measure.AbsolutelyContinuous.rfl : (volume : Measure (Point d)) ≪ volume) H.countable_toSet)
    · refine Finset.sum_congr rfl fun R _ => ?_
      exact congrArg ENNReal.toReal (Zygmund.Endpoint.measure_rectangleIco
        (Measure.AbsolutelyContinuous.rfl : (volume : Measure (Point d)) ≪ volume) R)
  refine ⟨G, hG, fun H hH => by simpa only [hobj] using hmax H hH, hsmall, hin, ?_, hsh⟩
  intro x hx
  obtain ⟨R, hxR⟩ := Set.mem_iUnion.mp hx
  simp only [Set.mem_ofPred_eq, setAverageMaximal]
  apply le_iSup₂_of_le R.val (hF R.property)
  apply le_iSup_of_le hxR
  have hSm : MeasurableSet (setShadow rectangleIco (G : Set (Rectangle d))) :=
    Zygmund.DyadicFamilies.FixedFamily.measurableSet_setShadow G.countable_toSet
      (fun R _ => Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco R)
  have hRpos : volume (rectangleIco R.val) ≠ 0 := by
    change volume (Zygmund.RectangleGeometry.rectangleIco R.val) ≠ 0
    rw [Zygmund.Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact (Zygmund.Endpoint.Specification.volume_rectangle_pos _).ne'
  have hRtop : volume (rectangleIco R.val) ≠ ⊤ := by
    change volume (Zygmund.RectangleGeometry.rectangleIco R.val) ≠ ⊤
    rw [Zygmund.Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Zygmund.Weighted.volume_rectangle_ne_top _
  have hs' : ENNReal.ofReal ρ * volume (rectangleIco R.val) ≤
      volume (rectangleIco R.val ∩ setShadow rectangleIco (G : Set (Rectangle d))) := by
    by_cases hRG : R.val ∈ G
    · have hsub : rectangleIco R.val ⊆ setShadow rectangleIco (G : Set _) := by
        intro y hy
        exact Set.mem_iUnion.mpr ⟨(⟨R.val, hRG⟩ : (G : Set (Rectangle d))), hy⟩
      rw [Set.inter_eq_left.mpr hsub]
      exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr (by linarith)) le_rfl).trans_eq (one_mul _)
    · exact hin R.val (Finset.mem_sdiff.mpr ⟨R.property, hRG⟩)
  apply (ENNReal.le_div_iff_mul_le (Or.inl hRpos) (Or.inl hRtop)).mpr
  have e := Zygmund.DyadicFamilies.FixedFamily.lintegral_ofReal_abs_indicator_one
    (μ := volume) hSm (rectangleIco R.val)
  rw [e, Set.inter_comm]
  exact hs'

end Zygmund.Proofs.Supporting
