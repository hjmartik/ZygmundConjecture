module

public import Zygmund.Specification.DependentSides
import Zygmund.Proofs.GridConversions
import Zygmund.Continuous.FreeScaleLower
import Zygmund.FixedFamily.Implications.FullGridStrong

/-! # Comparison with the dyadic maximal operator in the free coordinates -/

namespace Zygmund.Proofs.Supporting
open _root_.Zygmund.Specification
open MeasureTheory
open scoped ENNReal BigOperators
open Zygmund.RectangleGeometry (CubeGrid gridRectangles rectangle)
local notation "maximal" => Zygmund.Endpoint.Specification.setAverageMaximal
open Zygmund.DyadicFamilies.Continuous (firstDims lastDims splitPoint joinRect tensor tensor_apply
  joinRect_castAdd joinRect_natAdd rectangle_joinRect
  average_tensor_indicator eLpNorm_tensor_indicator eLpNorm_tensor_indicator_real
  exhaustion_by_finite le_setAverageMaximal measurable_setAverageMaximal measurableSet_rectangle)

private theorem tensorDominatesOnFullTop {k r : ℕ} {d : Fin (k + r) → ℕ}
    (D : ∀ i, CubeGrid (d i)) (σ : (Fin k → ℤ) → (Fin r → ℤ))
    {F : Set (Rectangle (firstDims d))} {E : Set (Rectangle d)}
    {Q : Rectangle (lastDims d)} {top : ℤ}
    (hQ : ∀ j, Q j ∈ (D (Fin.natAdd k j)).cubes top)
    (hF : ∀ I ∈ F, ∃ a : Fin k → ℤ,
      (∀ i, I i ∈ (D (Fin.castAdd r i)).cubes (a i)) ∧ ∀ j, σ a j ≤ top)
    (hE : ∀ R : Rectangle d, ∀ a, (∀ i, R i ∈ (D i).cubes (Fin.append a (σ a) i)) →
      R ∈ E)
    {g : Point (firstDims d) → ℝ} (hg : AEMeasurable g volume) (x : Point d) :
    tensor d (maximal volume rectangle F g) ((rectangle Q).indicator fun _ => 1) x ≤
      maximal volume rectangle E (tensor d g ((rectangle Q).indicator fun _ => 1)) x := by
  conv_lhs => rw [tensor_apply]
  by_cases hy : (splitPoint d x).2 ∈ rectangle Q
  · rw [Set.indicator_of_mem hy, mul_one]
    refine iSup₂_le fun I hI => iSup_le fun hxI => ?_
    obtain ⟨a, ha, hσ⟩ := hF I hI
    rw [Zygmund.Weighted.mem_rectangle_iff] at hy
    choose P hP hyP using fun j => (D (Fin.natAdd k j)).covers (σ a j)
      (fun l => (splitPoint d x).2 (finSigmaFinEquiv ⟨j, l⟩))
    have hPQ : rectangle P ⊆ rectangle Q := by
      intro z hz
      rw [Zygmund.Weighted.mem_rectangle_iff] at hz ⊢
      intro j
      exact Zygmund.Weighted.CubeGrid.subset_of_le _ (hP j) (hQ j) (hσ j)
        ⟨_, (BoxIntegral.Box.mem_coe _).2 (hyP j), hy j⟩ (hz j)
    have hIE : joinRect d I P ∈ E := by
      apply hE _ a
      refine Fin.addCases (fun i => ?_) (fun j => ?_)
      · rw [joinRect_castAdd, Fin.append_left]
        exact ha i
      · rw [joinRect_natAdd, Fin.append_right]
        exact hP j
    have hxIP : x ∈ rectangle (joinRect d I P) := by
      rw [rectangle_joinRect]
      refine ⟨hxI, ?_⟩
      rw [Zygmund.Weighted.mem_rectangle_iff]
      exact fun j => (BoxIntegral.Box.mem_coe _).2 (hyP j)
    refine le_trans ?_ (le_setAverageMaximal hIE hxIP)
    rw [rectangle_joinRect,
      average_tensor_indicator (Zygmund.Weighted.volume_rectangle_ne_zero P)
        (Zygmund.Weighted.volume_rectangle_ne_top P) (measurableSet_rectangle Q) hPQ hg]
  · rw [Set.indicator_of_notMem hy, mul_zero]
    exact zero_le

/-- Every `Lᵖ` bound on the family of dyadic completions bounds the full dyadic maximal operator in the free coordinates. -/
public theorem dyadicFreeSideBound {k r : ℕ} {d : Fin (k + r) → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (σ : (Fin k → ℤ) → (Fin r → ℤ))
    {p K : ℝ} (hp : 1 < p)
    (hK : ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume rectangleIco
        (dyadicScaleRectangles D (Set.range fun a => Fin.append a (σ a))) f)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal p) volume) :
    ∀ g : Point (fun i : Fin k => d (Fin.castAdd r i)) → ℝ, MemLp g (ENNReal.ofReal p) volume →
      eLpNorm (setAverageMaximal volume rectangleIco
        (halfOpenGridRectangles fun i : Fin k => D (Fin.castAdd r i)) g)
        (ENNReal.ofReal p) volume ≤ ENNReal.ofReal K * eLpNorm g (ENNReal.ofReal p) volume := by
  classical
  let D' := fun i => (D i).toProofGrid.toCubeGrid
  let E := dyadicScaleRectangles D (Set.range fun a => Fin.append a (σ a))
  have hEc : E.Countable :=
    (Zygmund.Weighted.gridRectangles_countable D').mono (by
      rintro R ⟨a, _, ha⟩ i
      exact ⟨a i, ha i⟩)
  have hK' (f : Point d → ℝ) (hf : MemLp f (ENNReal.ofReal p) volume) :
      eLpNorm (maximal volume rectangle E f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal K * eLpNorm f (ENNReal.ofReal p) volume := by
    rw [← eLpNorm_congr_ae (Zygmund.DyadicFamilies.EstimateImplications.setAverageMaximal_rectangleIco_ae_eq
      Measure.AbsolutelyContinuous.rfl hEc f)]
    exact hK f hf
  intro g hg
  have hp0 : 0 < p := zero_lt_one.trans hp
  let D₀ := fun i : Fin k => D' (Fin.castAdd r i)
  change eLpNorm (maximal volume Zygmund.RectangleGeometry.rectangleIco (gridRectangles D₀) g)
    (ENNReal.ofReal p) volume ≤ _
  rw [eLpNorm_congr_ae (Zygmund.DyadicFamilies.EstimateImplications.setAverageMaximal_rectangleIco_ae_eq
    Measure.AbsolutelyContinuous.rfl (Zygmund.Weighted.gridRectangles_countable D₀) g)]
  apply exhaustion_by_finite D₀ hp0 _ g hg
  intro F hF hFfin f hf
  have hscales : ∀ I ∈ F, ∃ a : Fin k → ℤ, ∀ i, I i ∈ (D₀ i).cubes (a i) := by
    intro I hI
    choose a ha using hF hI
    exact ⟨a, ha⟩
  choose! a ha using hscales
  let top : ℤ := ∑ I ∈ hFfin.toFinset, ∑ j, |σ (a I) j|
  have htop (I : Rectangle (firstDims d)) (hI : I ∈ F) (j : Fin r) : σ (a I) j ≤ top :=
    (le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (σ (a I) j))
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun I => ∑ j, |σ (a I) j|)
        (fun I _ => Finset.sum_nonneg fun j _ => abs_nonneg (σ (a I) j))
        (hFfin.mem_toFinset.2 hI)))
  choose Q hQ _ using fun j => (D' (Fin.natAdd k j)).covers top 0
  have hdom := tensorDominatesOnFullTop D' σ hQ
    (fun I hI => ⟨a I, ha I hI, htop I hI⟩)
    (fun R b hb => show R ∈ E from ⟨_, ⟨b, rfl⟩, hb⟩) hf.aemeasurable
  have hmeas : Measurable (maximal volume rectangle F f) :=
    measurable_setAverageMaximal measurableSet_rectangle hFfin.countable f
  have hQm := measurableSet_rectangle Q
  have hQ0 := Zygmund.Weighted.volume_rectangle_ne_zero Q
  have hQf := Zygmund.Weighted.volume_rectangle_ne_top Q
  have hT := eLpNorm_tensor_indicator_real hf.aestronglyMeasurable hQm hp0
  have hTm : MemLp (tensor d f ((rectangle Q).indicator fun _ => 1)) (ENNReal.ofReal p)
      volume := by
    rw [memLp_iff, hT]
    exact ENNReal.mul_lt_top hf.eLpNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hQf)
  have hL : eLpNorm (maximal volume rectangle F f) (ENNReal.ofReal p) volume *
      volume (rectangle Q) ^ (1 / p) ≤
      eLpNorm (maximal volume rectangle E (tensor d f ((rectangle Q).indicator fun _ => 1)))
        (ENNReal.ofReal p) volume := by
    rw [← eLpNorm_tensor_indicator hmeas.aemeasurable hQm hp0]
    apply eLpNorm_mono_eNorm_ae
    · have hTensor : tensor d (maximal volume rectangle F f)
          ((rectangle Q).indicator fun _ => 1) = fun x =>
          maximal volume rectangle F f (splitPoint d x).1 *
            (rectangle Q).indicator (fun _ => 1) (splitPoint d x).2 :=
        funext (tensor_apply d _ _)
      rw [hTensor]
      exact (((hmeas.comp measurable_fst).mul ((measurable_const.indicator hQm).comp
        measurable_snd)).comp (splitPoint d).measurable).aestronglyMeasurable
    · exact ae_of_all _ fun x => by simpa only [eNorm_eq_self] using hdom x
  have hi := hL.trans (hK' _ hTm)
  rw [hT, ← mul_assoc] at hi
  exact (ENNReal.mul_le_mul_iff_left
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hQ0) hQf).ne'
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hQf)).mp hi

/-- The free-coordinate norm is bounded by the completed-family norm with
constant one. -/
public theorem dyadicFreeSideNorm {k r : ℕ} {d : Fin (k + r) → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (σ : (Fin k → ℤ) → (Fin r → ℤ)) {p : ℝ} (hp : 1 < p) :
    maximalOpNorm volume rectangleIco (halfOpenGridRectangles fun i : Fin k =>
      D (Fin.castAdd r i)) p ≤
    maximalOpNorm volume rectangleIco (dyadicScaleRectangles D
      (Set.range fun a => Fin.append a (σ a))) p := by
  unfold maximalOpNorm
  refine le_sInf fun K hK => ?_
  by_cases hKt : K = ⊤
  · exact hKt ▸ le_top
  have hKreal : ENNReal.ofReal K.toReal = K := ENNReal.ofReal_toReal hKt
  apply sInf_le
  intro f hf
  rw [← hKreal]
  exact dyadicFreeSideBound D σ hp (fun g hg => by rw [hKreal]; exact hK g hg) f hf

end Zygmund.Proofs.Supporting
