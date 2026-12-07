module

public import ZygmundExamples.DiagonalWeight.RectangularCharacteristic
public import Zygmund.Slicing.Geometry
public import Zygmund.Continuous.SliceTransport
public import Mathlib.MeasureTheory.Constructions.Pi
import Zygmund.Counting.FiniteFamilies.LocalOverlap
import Zygmund.Counting.Exclusions.Extremizers

/-! The diagonal example in the three-coordinate slicing predicates. -/

open Set MeasureTheory
open scoped ENNReal

namespace Zygmund.Examples.DiagonalWeight
open Zygmund.RectangleGeometry

noncomputable section

private abbrev d2 : Fin 2 → ℕ := fun _ => 1
private abbrev d3 : Fin 3 → ℕ := fun _ => 1

private def pairEquiv : Point d2 ≃ᵐ ℝ × ℝ :=
  MeasurableEquiv.piFinTwo (fun _ => ℝ)

private theorem pairEquiv_preserving : MeasurePreserving pairEquiv volume volume :=
  volume_preserving_piFinTwo (fun _ => ℝ)

private def pairRectangle (R : Rectangle d2) : Set (ℝ × ℝ) :=
  Ioc ((R 0).lower 0) ((R 0).upper 0) ×ˢ Ioc ((R 1).lower 0) ((R 1).upper 0)

private theorem pairEquiv_preimage_rectangle (R : Rectangle d2) :
    pairEquiv ⁻¹' pairRectangle R = rectangle R := by
  ext x
  constructor
  · intro hx i j
    fin_cases i <;> fin_cases j
    · exact hx.1
    · exact hx.2
  · intro hx
    exact ⟨hx 0 0, hx 1 0⟩

private theorem pairEquiv_average (R : Rectangle d2) (f : ℝ × ℝ → ℝ) :
    Weighted.measureAverage volume R (fun x => ENNReal.ofReal (f (pairEquiv x))) =
      pairAverage (pairRectangle R) f := by
  unfold Weighted.measureAverage pairAverage
  have hm : NullMeasurableSet (pairRectangle R) volume :=
    (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet
  rw [← pairEquiv_preimage_rectangle,
    pairEquiv_preserving.setLIntegral_comp_preimage_emb pairEquiv.measurableEmbedding
      (fun p => ENNReal.ofReal (f p)) (pairRectangle R),
    pairEquiv_preserving.measure_preimage hm]

private theorem pairEquiv_characteristic {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Weighted.rectangularCharacteristic (d := d2) 2 (fun x => diagonalWeight δ (pairEquiv x)) ≤
      ENNReal.ofReal (6 / (1 - δ)) := by
  unfold Weighted.rectangularCharacteristic
  refine iSup_le fun R => iSup_le fun _ => ?_
  have h : (2 : ℝ) - 1 = 1 := by norm_num
  simp only [h, inv_one, Real.rpow_neg_one, ENNReal.rpow_one, pairEquiv_average]
  rw [pairEquiv_average R (fun p => (diagonalWeight δ p)⁻¹)]
  exact pairRectangle_positiveDiagonalA2 hδ hδ1 ((R 0).lower_lt_upper 0) ((R 1).lower_lt_upper 0)

/-- The positive diagonal weight on three scalar coordinates, independent of the last coordinate. -/
@[expose] public def diagonalWeightThree (δ : ℝ) (x : Point (fun _ : Fin 3 => 1)) : ℝ :=
  diagonalWeight δ
    (x (finSigmaFinEquiv (n := fun _ : Fin 3 => 1) ⟨0, 0⟩), x (finSigmaFinEquiv (n := fun _ : Fin 3 => 1) ⟨1, 0⟩))

/-- The three-coordinate weight satisfies the rectangular weight condition on slices
perpendicular to the last coordinate. -/
public theorem diagonalWeightThree_sliceCoordinateWeight {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    _root_.Zygmund.DyadicFamilies.Slicing.SliceCoordinateWeight (d := fun _ : Fin 3 => 1)
      (Fin.last 2) 2 (6 / (1 - δ)) (diagonalWeightThree δ) := by
  refine Filter.Eventually.of_forall fun t => ?_
  have hs (x : Point d2) :
      diagonalWeightThree δ (_root_.Zygmund.DyadicFamilies.Slicing.insertBlock (d := d3) (Fin.last 2) x t) =
        diagonalWeight δ (pairEquiv x) := by
    unfold diagonalWeightThree
    change diagonalWeight δ
      ((_root_.Zygmund.DyadicFamilies.Slicing.insertBlock (d := d3) (Fin.last 2) x t)
        (finSigmaFinEquiv (n := d3) ⟨(Fin.last 2).succAbove 0, 0⟩),
       (_root_.Zygmund.DyadicFamilies.Slicing.insertBlock (d := d3) (Fin.last 2) x t)
        (finSigmaFinEquiv (n := d3) ⟨(Fin.last 2).succAbove 1, 0⟩)) = _
    rw [_root_.Zygmund.DyadicFamilies.Slicing.insertBlock_succAbove, _root_.Zygmund.DyadicFamilies.Slicing.insertBlock_succAbove]
    rfl
  simp_rw [hs]
  exact pairEquiv_characteristic hδ hδ1

/-- The same bound in the continuous slicing interface. -/
public theorem diagonalWeightThree_sliceApBoundAt {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    _root_.Zygmund.DyadicFamilies.Continuous.SliceApBoundAt (d := fun _ : Fin 3 => 1)
      (Fin.last 2) 2 (6 / (1 - δ)) (diagonalWeightThree δ) :=
  _root_.Zygmund.DyadicFamilies.Continuous.sliceApBoundAt_iff_sliceCoordinateWeight.mpr
    (diagonalWeightThree_sliceCoordinateWeight hδ hδ1)

private theorem pairDiagonalWeight_locallyIntegrable {δ : ℝ} (hδ : δ < 1) :
    LocallyIntegrable (fun x : Point d2 => diagonalWeight δ (pairEquiv x)) volume := by
  refine _root_.Zygmund.DyadicFamilies.LabelCounting.locallyIntegrable_of_lintegral_closedBall_ne_top
    ((measurable_diagonalWeight δ).comp pairEquiv.measurable) (fun x => (diagonalWeight_pos δ _).le) ?_
  intro N
  let R : ℝ := N + 1
  let I := Icc (-R) R
  have hR : 0 < R := by positivity
  have hB : Metric.closedBall (0 : Point d2) N ⊆ pairEquiv ⁻¹' (I ×ˢ I) := by
    intro x hx
    have hn : ‖x‖ ≤ (N : ℝ) := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have h (i : Fin 2) : |x i| ≤ R := (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans
      (hn.trans (by dsimp [R]; linarith))
    exact ⟨abs_le.1 (h 0), abs_le.1 (h 1)⟩
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_set hB)
  rw [pairEquiv_preserving.setLIntegral_comp_preimage_emb pairEquiv.measurableEmbedding
    (fun p => ENNReal.ofReal (diagonalWeight δ p)) (I ×ˢ I),
    lintegral_congr_ae ((ae_restrict_of_ae (diagonalWeight_ae_eq_raw δ)).mono
      fun _ hh => congrArg ENNReal.ofReal hh)]
  change (∫⁻ p in I ×ˢ I, ENNReal.ofReal (rawDiagonalWeight δ p)
    ∂(volume : Measure ℝ).prod volume) ≠ ⊤
  rw [setLIntegral_prod_symm _ (measurable_rawDiagonalWeight δ).ennreal_ofReal.aemeasurable]
  let C := ENNReal.ofReal (2 * (2 * R) ^ (1 - δ) / (1 - δ))
  have hvol : volume I ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hvol) ?_
  rw [← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := -R) (b := R))] with y hy
  exact shiftedAbsPowerLIntegral_le δ (2 * R) y hδ (by positivity) I
    (fun x hx => abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)

/-- The positive representative on three scalar coordinates is locally integrable. -/
public theorem diagonalWeightThree_isWeight {δ : ℝ} (hδ : δ < 1) :
    Weighted.IsWeight (diagonalWeightThree δ) := by
  refine ⟨fun x => diagonalWeight_pos δ _, ?_⟩
  have hf : LocallyIntegrable (fun x : Point (_root_.Zygmund.DyadicFamilies.Continuous.firstDims (k := 2) (n := 1) d3) =>
      diagonalWeight δ (pairEquiv x)) volume :=
    pairDiagonalWeight_locallyIntegrable hδ
  have h := _root_.Zygmund.DyadicFamilies.HalfOpen.Classification.locallyIntegrable_splitPoint_mul
    (k := 2) (n := 1) (d := d3) hf (locallyIntegrable_const (1 : ℝ))
  have hEq : (fun x : Point d3 => diagonalWeight δ
      (pairEquiv (_root_.Zygmund.DyadicFamilies.Continuous.splitPoint (k := 2) (n := 1) d3 x).1) * (1 : ℝ)) =
        diagonalWeightThree δ := by
    funext x
    rw [mul_one]
    unfold diagonalWeightThree
    change diagonalWeight δ
      (((_root_.Zygmund.DyadicFamilies.Continuous.splitPoint (k := 2) (n := 1) d3 x).1
          (finSigmaFinEquiv (n := d2) ⟨0, 0⟩)),
        ((_root_.Zygmund.DyadicFamilies.Continuous.splitPoint (k := 2) (n := 1) d3 x).1
          (finSigmaFinEquiv (n := d2) ⟨1, 0⟩))) = _
    rw [_root_.Zygmund.DyadicFamilies.Continuous.splitPoint_fst, _root_.Zygmund.DyadicFamilies.Continuous.splitPoint_fst]
    rfl
  exact hEq ▸ h

end
end Zygmund.Examples.DiagonalWeight
