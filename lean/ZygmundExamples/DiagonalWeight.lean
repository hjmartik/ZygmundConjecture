module

public import Zygmund.Specification.WeaklyIncomparable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Zygmund.Proofs.MainBounds
import ZygmundExamples.DiagonalWeight.Slices
import Zygmund.Endpoint.SliceIntegration
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-! # The diagonal density on the complementary slice -/

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.Examples

open Zygmund.Specification
open Zygmund.Examples.DiagonalWeight

/-- Cartesian coordinates for blocks of dimension one. -/
@[expose] public def scalarCoordinate {m : ℕ} (x : Point (fun _ : Fin m => 1)) (i : Fin m) : ℝ :=
  x (finSigmaFinEquiv (n := fun _ : Fin m => 1) ⟨i, 0⟩)

/-- A density on three scalar blocks, independent of the last one. -/
@[expose] public noncomputable def diagonalDensity (δ : ℝ) (x : Point (fun _ : Fin 3 => 1)) : ℝ :=
  |scalarCoordinate x 0 - scalarCoordinate x 1| ^ (-δ)

/-- The density |x₁−x₂|^(−δ) satisfies the slice hypothesis, while the
joint density on the unit square is essentially unbounded relative to the
product of its normalized marginals. -/
@[expose] public noncomputable def DiagonalSliceWeightExample : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    IsWeight (diagonalDensity δ) ∧
    (∃ s A : ℝ, 1 < s ∧ SliceApBoundAt (Fin.last 2) s A (diagonalDensity δ)) ∧
    let w := fun x y : ℝ => |x - y| ^ (-δ)
    let marginal := fun x => ∫ y in Ico (0 : ℝ) 1, w x y
    let mass := ∫ x in Ico (0 : ℝ) 1, marginal x
    ∀ C : ℝ, 0 ≤ C →
      0 < volume {p ∈ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) |
        C * ((marginal p.1 / mass) * (marginal p.2 / mass)) < w p.1 p.2 / mass}

private abbrev twoBlocks : Fin 2 → ℕ := fun _ => 1
private abbrev threeBlocks : Fin 3 → ℕ := fun _ => 1

private theorem diagonal_slice_identification (δ : ℝ) (x : Point twoBlocks) (t : Fin 1 → ℝ) :
    diagonalDensity δ (insertBlock (d := threeBlocks) (Fin.last 2) x t) =
      rawDiagonalWeight δ (MeasurableEquiv.piFinTwo (fun _ => ℝ) x) := by
  change diagonalDensity δ (Zygmund.DyadicFamilies.Slicing.insertBlock (d := threeBlocks) (Fin.last 2) x t) = _
  unfold diagonalDensity scalarCoordinate
  change |(Zygmund.DyadicFamilies.Slicing.insertBlock (d := threeBlocks) (Fin.last 2) x t)
      (finSigmaFinEquiv (n := threeBlocks) ⟨(Fin.last 2).succAbove 0, 0⟩) -
    (Zygmund.DyadicFamilies.Slicing.insertBlock (d := threeBlocks) (Fin.last 2) x t)
      (finSigmaFinEquiv (n := threeBlocks) ⟨(Fin.last 2).succAbove 1, 0⟩)| ^ (-δ) = _
  rw [Zygmund.DyadicFamilies.Slicing.insertBlock_succAbove,
    Zygmund.DyadicFamilies.Slicing.insertBlock_succAbove]
  rfl

private theorem diagonal_slice_representative (δ : ℝ) (x : Point twoBlocks) (t : Fin 1 → ℝ) :
    diagonalWeightThree δ (insertBlock (d := threeBlocks) (Fin.last 2) x t) =
      diagonalWeight δ (MeasurableEquiv.piFinTwo (fun _ => ℝ) x) := by
  change diagonalWeightThree δ (Zygmund.DyadicFamilies.Slicing.insertBlock (d := threeBlocks) (Fin.last 2) x t) = _
  unfold diagonalWeightThree
  change diagonalWeight δ
    ((Zygmund.DyadicFamilies.Slicing.insertBlock (d := threeBlocks) (Fin.last 2) x t)
      (finSigmaFinEquiv (n := threeBlocks) ⟨(Fin.last 2).succAbove 0, 0⟩),
     (Zygmund.DyadicFamilies.Slicing.insertBlock (d := threeBlocks) (Fin.last 2) x t)
      (finSigmaFinEquiv (n := threeBlocks) ⟨(Fin.last 2).succAbove 1, 0⟩)) = _
  rw [Zygmund.DyadicFamilies.Slicing.insertBlock_succAbove,
    Zygmund.DyadicFamilies.Slicing.insertBlock_succAbove]
  rfl

private theorem pair_representative_ae (δ : ℝ) :
    (fun x : Point twoBlocks => diagonalWeight δ (MeasurableEquiv.piFinTwo (fun _ => ℝ) x)) =ᵐ[volume]
      fun x => rawDiagonalWeight δ (MeasurableEquiv.piFinTwo (fun _ => ℝ) x) :=
  (volume_preserving_piFinTwo (fun _ => ℝ)).quasiMeasurePreserving.ae (diagonalWeight_ae_eq_raw δ)

private theorem diagonal_representative_ae (δ : ℝ) :
    diagonalWeightThree δ =ᵐ[volume] diagonalDensity δ := by
  let e := Zygmund.Endpoint.appendLastEquiv (d := threeBlocks)
  have he : MeasurePreserving e (volume.prod volume) volume :=
    Zygmund.Endpoint.coe_appendLastEquiv (d := threeBlocks) ▸
      Zygmund.Endpoint.measurePreserving_appendLastPoint
  have hs : ∀ᵐ x ∂(volume.prod volume), diagonalWeightThree δ (e x) = diagonalDensity δ (e x) := by
    have h := Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Point twoBlocks)))
      (ν := (volume : Measure (Fin 1 → ℝ)))
    filter_upwards [h.ae (pair_representative_ae δ)] with p hp
    have hp' : e p = insertBlock (d := threeBlocks) (Fin.last 2) p.1 p.2 := by
      rw [show e p = Zygmund.RectangleGeometry.appendLastPoint p.1 p.2 from
        congrFun Zygmund.Endpoint.coe_appendLastEquiv p]
      exact (Zygmund.DyadicFamilies.Slicing.insertBlock_last_eq_appendLastPoint
        (d := threeBlocks) p.1 p.1 p.2 (fun i j => by congr)).symm
    rw [hp', diagonal_slice_representative, diagonal_slice_identification]
    exact hp
  filter_upwards [(he.symm e).quasiMeasurePreserving.ae hs] with x hx
  simpa only [MeasurableEquiv.apply_symm_apply] using hx

private theorem unitMarginal_eq (δ t : ℝ) :
    (∫ y in Ico (0 : ℝ) 1, |t - y| ^ (-δ)) = (diagonalUnitMarginal δ t).toReal := by
  unfold diagonalUnitMarginal
  simp_rw [abs_sub_comm t]
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg (y - t)) _)
    (((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.pow_const _).aestronglyMeasurable)

private theorem unitMass_eq {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    (∫ x in Ico (0 : ℝ) 1, ∫ y in Ico (0 : ℝ) 1, |x - y| ^ (-δ)) = (diagonalUnitMass δ).toReal := by
  have hm : Measurable (diagonalUnitMarginal δ) := by
    unfold diagonalUnitMarginal
    exact (((continuous_abs.comp (continuous_snd.sub continuous_fst)).measurable.pow_const _).ennreal_ofReal).lintegral_prod_right'
  simp_rw [unitMarginal_eq]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hm.ennreal_toReal.aestronglyMeasurable]
  have hmass : diagonalUnitMass δ = ∫⁻ x in Ico (0 : ℝ) 1, diagonalUnitMarginal δ x := by
    unfold diagonalUnitMass
    change (∫⁻ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, ENNReal.ofReal (rawDiagonalWeight δ p)
      ∂(volume : Measure ℝ).prod volume) = _
    rw [setLIntegral_prod _ (measurable_rawDiagonalWeight δ).ennreal_ofReal.aemeasurable]
    apply lintegral_congr
    intro x
    unfold diagonalUnitMarginal rawDiagonalWeight
    simp_rw [abs_sub_comm x]
  rw [hmass]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ico (a := (0 : ℝ)) (b := 1))] with t ht
  exact ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (diagonalUnitMarginal_bounds hδ hδ1 ht).2)

/-- The diagonal density satisfies the slice bound while its normalized joint
density is essentially unbounded compared with the product of its marginals. -/
public theorem diagonalSliceWeightExample : DiagonalSliceWeightExample := by
  intro δ hδ hδ1
  have hv := diagonalWeightThree_isWeight hδ1
  have hae := diagonal_representative_ae δ
  refine ⟨⟨hv.2.congr hae, ?_⟩, ?_, ?_⟩
  · filter_upwards [hae] with x hx
    exact hx ▸ hv.1 x
  · refine ⟨2, 6 / (1 - δ), one_lt_two, ?_⟩
    filter_upwards [diagonalWeightThree_sliceCoordinateWeight hδ hδ1] with t ht
    have hslice : (fun x => diagonalWeightThree δ (insertBlock (d := threeBlocks) (Fin.last 2) x t)) =ᵐ[volume]
        fun x => diagonalDensity δ (insertBlock (d := threeBlocks) (Fin.last 2) x t) := by
      filter_upwards [pair_representative_ae δ] with x hx
      rw [diagonal_slice_representative, diagonal_slice_identification]
      exact hx
    have heq := Zygmund.Weighted.rectangularCharacteristic_congr_ae 2 hslice
    exact (Zygmund.Proofs.rectangularCharacteristic_eq_library _ _).le.trans (heq.ge.trans ht)
  · dsimp only
    intro C hC
    simp_rw [unitMass_eq hδ hδ1, unitMarginal_eq]
    exact normalizedDiagonalWeight_essentiallyUndominated hδ hδ1 hC

end Zygmund.Examples
