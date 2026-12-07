module

public import Zygmund.Endpoint.SliceInjectivity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration over slices

Write a point of `ℝ^d` as `x = (x', t)`, where `x'` collects the first `n` factors and `t`
is the last factor. For `dμ = w dx` and the slice measures `dμ_t(x') = w(x', t) dx'`,
the dyadic endpoint argument uses
`∫ f dμ = ∫_{ℝ^{d_m}} ∫ f(x', t) dμ_t(x') dt`,
in particular `μ(S) = ∫ μ_t({x' : (x', t) ∈ S}) dt`. This is Tonelli's theorem, after the
identification of `ℝ^d` with the product `ℝ^{d'} × ℝ^{d_m}` by `(x', t) ↦ appendLastPoint x' t`,
which preserves Lebesgue measure.

The file also records that the slices `w(·, t)` of a locally integrable weight are locally
integrable for almost every `t`.
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry

/-- The slice measure `μ_t = w(·, t) dx'` on the first `n` factors. -/
noncomputable def sliceMeasure {n : ℕ} {d : Fin (n + 1) → ℕ} (w : Point d → ℝ)
    (t : Fin (d (Fin.last n)) → ℝ) : Measure (Point fun i : Fin n => d i.castSucc) :=
  volume.withDensity fun x' => ENNReal.ofReal (w (appendLastPoint x' t))

end Zygmund.Endpoint

end

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

noncomputable section

/-! ## The product structure `ℝ^d = ℝ^{d'} × ℝ^{d_m}` -/

section Product

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- The coordinate identification `ℝ^{d'} × ℝ^{d_m} ≃ ℝ^d`: the two coordinate lists are
concatenated (`Fin a ⊕ Fin b ≃ Fin (a + b)`), and `a + b` is the total dimension. -/
def appendLastEquiv :
    (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) ≃ᵐ Point d :=
  ((MeasurableEquiv.sumPiEquivProdPi
      fun _ : Fin (∑ i : Fin n, d i.castSucc) ⊕ Fin (d (Fin.last n)) => ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv)).trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (finCongr (Fin.sum_univ_castSucc d).symm))

theorem coe_appendLastEquiv :
    ⇑(appendLastEquiv (d := d)) = fun p => appendLastPoint p.1 p.2 := by
  funext p j
  simp only [appendLastEquiv, MeasurableEquiv.trans_apply, appendLastPoint]
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  generalize Fin.cast (Fin.sum_univ_castSucc d) j = k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp
    rfl
  · simp
    rfl

theorem measurable_appendLastPoint :
    Measurable fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
      appendLastPoint p.1 p.2 := by
  rw [← coe_appendLastEquiv]
  exact appendLastEquiv.measurable

theorem measurableEmbedding_appendLastPoint :
    MeasurableEmbedding
      fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
        appendLastPoint p.1 p.2 := by
  rw [← coe_appendLastEquiv]
  exact appendLastEquiv.measurableEmbedding

/-- `(x', t) ↦ (x', t)` carries `dx' dt` to Lebesgue measure on `ℝ^d`. -/
theorem measurePreserving_appendLastPoint :
    MeasurePreserving
      (fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
        appendLastPoint p.1 p.2) (volume.prod volume) volume := by
  rw [← coe_appendLastEquiv]
  exact (volume_measurePreserving_piCongrLeft (fun _ => ℝ)
      (finCongr (Fin.sum_univ_castSucc d).symm)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) finSumFinEquiv).comp
      (MeasurePreserving.symm _ (volume_measurePreserving_sumPiEquivProdPi _)))

theorem continuous_appendLastPoint :
    Continuous fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
      appendLastPoint p.1 p.2 := by
  refine continuous_pi fun j => ?_
  simp only [appendLastPoint]
  generalize Fin.cast (Fin.sum_univ_castSucc d) j = k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.addCases_left]
    exact (continuous_apply i).comp continuous_fst
  · simp only [Fin.addCases_right]
    exact (continuous_apply i).comp continuous_snd

theorem measurable_appendLastPoint_left (t : Fin (d (Fin.last n)) → ℝ) :
    Measurable fun x' : Point (fun i : Fin n => d i.castSucc) => appendLastPoint x' t :=
  measurable_appendLastPoint.comp (measurable_id.prodMk measurable_const)

/-- Functions equal almost everywhere on `ℝ^d` have almost everywhere equal slices, for
almost every `t`. -/
theorem ae_slice_ae_eq {β : Type*} {w w' : Point d → β} (h : w =ᵐ[volume] w') :
    ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
      (fun x' : Point (fun i : Fin n => d i.castSucc) => w (appendLastPoint x' t)) =ᵐ[volume]
        fun x' => w' (appendLastPoint x' t) := by
  have h1 : ∀ᵐ p ∂((volume : Measure (Point fun i : Fin n => d i.castSucc)).prod
      (volume : Measure (Fin (d (Fin.last n)) → ℝ))),
      w (appendLastPoint p.1 p.2) = w' (appendLastPoint p.1 p.2) :=
    measurePreserving_appendLastPoint.quasiMeasurePreserving.ae (p := fun x => w x = w' x) h
  have h2 : ∀ᵐ q ∂((volume : Measure (Fin (d (Fin.last n)) → ℝ)).prod
      (volume : Measure (Point fun i : Fin n => d i.castSucc))),
      w (appendLastPoint q.2 q.1) = w' (appendLastPoint q.2 q.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (p := fun p => w (appendLastPoint p.1 p.2) = w' (appendLastPoint p.1 p.2)) h1
  exact Measure.ae_ae_of_ae_prod h2

end Product

/-! ## Weighted measures and their slices -/

section Weight

variable {m : ℕ} {d : Fin m → ℕ} {w : Point d → ℝ}

/-- A positive weight has the same null sets as Lebesgue measure: `dx ≪ w dx`. -/
theorem volume_absolutelyContinuous_withDensity (hwm : AEStronglyMeasurable w volume)
    (hw : ∀ x, 0 < w x) :
    volume ≪ volume.withDensity fun x => ENNReal.ofReal (w x) :=
  MeasureTheory.withDensity_absolutelyContinuous' hwm.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun x => (ENNReal.ofReal_pos.2 (hw x)).ne')

/-- `w dx ≪ dx`. -/
theorem withDensity_absolutelyContinuous :
    volume.withDensity (fun x => ENNReal.ofReal (w x)) ≪ volume :=
  MeasureTheory.withDensity_absolutelyContinuous _ _

end Weight

section Slice

variable {n : ℕ} {d : Fin (n + 1) → ℕ} {w : Point d → ℝ}

/-- `∫ g dμ = ∫_{ℝ^{d_m}} ∫ g(x', t) dμ_t(x') dt` for `dμ = w dx`, `dμ_t = w(·, t) dx'`
and nonnegative `g`. -/
theorem lintegral_withDensity_slice (hw : AEStronglyMeasurable w volume)
    (g : Point d → ℝ≥0∞) (hg : AEMeasurable g volume) :
    ∫⁻ x, g x ∂(volume.withDensity fun x => ENNReal.ofReal (w x)) =
      ∫⁻ t, ∫⁻ x', g (appendLastPoint x' t) ∂(sliceMeasure w t) := by
  -- Replace `w` by a measurable representative `w'`; this changes neither `μ` nor, for
  -- almost every `t`, the slice measure `μ_t`.
  set w' := hw.mk w
  have hρ : Measurable fun x => ENNReal.ofReal (w' x) :=
    ENNReal.measurable_ofReal.comp hw.stronglyMeasurable_mk.measurable
  have hμ : volume.withDensity (fun x => ENNReal.ofReal (w x)) =
      volume.withDensity (fun x => ENNReal.ofReal (w' x)) :=
    withDensity_congr_ae (hw.ae_eq_mk.fun_comp ENNReal.ofReal)
  have hslice : ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
      sliceMeasure w t =
        volume.withDensity fun x' => ENNReal.ofReal (w' (appendLastPoint x' t)) := by
    filter_upwards [ae_slice_ae_eq hw.ae_eq_mk] with t ht
    exact withDensity_congr_ae (ht.fun_comp ENNReal.ofReal)
  have hprod : ∫⁻ x, ((fun x => ENNReal.ofReal (w' x)) * g) x ∂volume =
      ∫⁻ p, ((fun x => ENNReal.ofReal (w' x)) * g) (appendLastPoint p.1 p.2)
        ∂((volume : Measure (Point fun i : Fin n => d i.castSucc)).prod
          (volume : Measure (Fin (d (Fin.last n)) → ℝ))) :=
    (measurePreserving_appendLastPoint.lintegral_comp_emb
      measurableEmbedding_appendLastPoint _).symm
  have hae : AEMeasurable (fun p : (Point fun i : Fin n => d i.castSucc) ×
      (Fin (d (Fin.last n)) → ℝ) =>
        ((fun x => ENNReal.ofReal (w' x)) * g) (appendLastPoint p.1 p.2))
      ((volume : Measure (Point fun i : Fin n => d i.castSucc)).prod
        (volume : Measure (Fin (d (Fin.last n)) → ℝ))) :=
    (hρ.aemeasurable.mul hg).comp_quasiMeasurePreserving
      measurePreserving_appendLastPoint.quasiMeasurePreserving
  rw [hμ, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), hprod,
    lintegral_prod_symm _ hae]
  refine lintegral_congr_ae ?_
  filter_upwards [hslice] with t ht
  have hρt : Measurable fun x' : Point (fun i : Fin n => d i.castSucc) =>
      ENNReal.ofReal (w' (appendLastPoint x' t)) :=
    hρ.comp (measurable_appendLastPoint_left t)
  rw [ht, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρt
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

/-- `μ(S) = ∫_{ℝ^{d_m}} μ_t({x' : (x', t) ∈ S}) dt` for measurable `S`. -/
theorem measure_withDensity_slice (hw : AEStronglyMeasurable w volume) {S : Set (Point d)}
    (hS : MeasurableSet S) :
    (volume.withDensity fun x => ENNReal.ofReal (w x)) S =
      ∫⁻ t, sliceMeasure w t {x' | appendLastPoint x' t ∈ S} := by
  rw [← lintegral_indicator_one hS,
    lintegral_withDensity_slice hw _ (measurable_one.indicator hS).aemeasurable]
  refine lintegral_congr fun t => ?_
  have hmeas : MeasurableSet
      {x' : Point (fun i : Fin n => d i.castSucc) | appendLastPoint x' t ∈ S} :=
    hS.preimage (measurable_appendLastPoint_left t)
  rw [← lintegral_indicator_one hmeas]
  rfl

/-- The slices `w(·, t)` of an almost everywhere strongly measurable function are almost
everywhere strongly measurable, for almost every `t`. -/
theorem ae_aestronglyMeasurable_slice (hw : AEStronglyMeasurable w volume) :
    ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
      AEStronglyMeasurable
        (fun x' : Point (fun i : Fin n => d i.castSucc) => w (appendLastPoint x' t)) volume := by
  filter_upwards [ae_slice_ae_eq hw.ae_eq_mk] with t ht
  exact ((hw.stronglyMeasurable_mk.measurable.comp
    (measurable_appendLastPoint_left t)).aestronglyMeasurable).congr ht.symm

/-- `μ_t ≪ dx'` for every `t`. -/
theorem sliceMeasure_absolutelyContinuous (t : Fin (d (Fin.last n)) → ℝ) :
    sliceMeasure w t ≪ volume :=
  MeasureTheory.withDensity_absolutelyContinuous _ _

/-- For a positive weight, `dx' ≪ μ_t` for almost every `t`. -/
theorem ae_volume_absolutelyContinuous_sliceMeasure (hwm : AEStronglyMeasurable w volume)
    (hw : ∀ x, 0 < w x) :
    ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)), volume ≪ sliceMeasure w t := by
  filter_upwards [ae_aestronglyMeasurable_slice hwm] with t ht
  exact volume_absolutelyContinuous_withDensity ht fun x' => hw _

/-- The slices `w(·, t)` of a locally integrable weight are locally integrable for almost
every `t`. On each compact box `B_N × C_N` (closed balls of radius `N`), Fubini's theorem
gives integrability of the slices for almost every `t ∈ C_N`; every compact set of the first
`n` factors lies in some `B_N`. -/
theorem ae_locallyIntegrable_slice (hw : LocallyIntegrable w volume) :
    ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
      LocallyIntegrable
        (fun x' : Point (fun i : Fin n => d i.castSucc) => w (appendLastPoint x' t)) volume := by
  have hN : ∀ N : ℕ, ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
      t ∈ Metric.closedBall (0 : Fin (d (Fin.last n)) → ℝ) N →
        IntegrableOn
          (fun x' : Point (fun i : Fin n => d i.castSucc) => w (appendLastPoint x' t))
          (Metric.closedBall 0 N) volume := by
    intro N
    have hK : IsCompact ((Metric.closedBall (0 : Point fun i : Fin n => d i.castSucc) N) ×ˢ
        (Metric.closedBall (0 : Fin (d (Fin.last n)) → ℝ) N)) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have h1 : IntegrableOn
        (fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
          w (appendLastPoint p.1 p.2))
        ((Metric.closedBall 0 N) ×ˢ (Metric.closedBall 0 N))
        ((volume : Measure (Point fun i : Fin n => d i.castSucc)).prod
          (volume : Measure (Fin (d (Fin.last n)) → ℝ))) :=
      (measurePreserving_appendLastPoint.integrableOn_image
        measurableEmbedding_appendLastPoint).1
        (hw.integrableOn_isCompact (hK.image continuous_appendLastPoint))
    have h2 : Integrable
        (fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
          w (appendLastPoint p.1 p.2))
        (((volume : Measure (Point fun i : Fin n => d i.castSucc)).restrict
            (Metric.closedBall 0 N)).prod
          ((volume : Measure (Fin (d (Fin.last n)) → ℝ)).restrict
            (Metric.closedBall 0 N))) := by
      rw [Measure.prod_restrict]
      exact h1
    exact (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).1 h2.prod_left_ae
  rw [← ae_all_iff] at hN
  filter_upwards [hN] with t ht
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge (max R ‖t‖)
  exact (ht N (mem_closedBall_zero_iff.2 ((le_max_right _ _).trans hN))).mono_set
    (hR.trans (Metric.closedBall_subset_closedBall ((le_max_left _ _).trans hN)))

end Slice

end

end Zygmund.Endpoint
