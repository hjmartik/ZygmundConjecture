module

public import Zygmund.MartingaleProjection.HalfOpen.AveragesAndReflection
public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.DyadicGeometry.SmallestScaleProducts
import Zygmund.MaximalEstimates.Dyadic.SquareFunctions

open BoxIntegral MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace Zygmund.HalfOpen.Projection

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification Zygmund.Dyadic.Geometry
open Zygmund.DyadicFamilies.Maximal

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The composition of the half-open martingale differences in the selected blocks. -/
@[expose] public def partialDifferenceIco (A : Finset (Fin m))
    (K : PartialRectangle d A) (f : ProductPoint d → ℝ) : ProductPoint d → ℝ :=
  ((Finset.univ : Finset A).sort (· ≤ ·)).foldr
    (fun i g x => cubeDifferenceIco (K i) (fun y => g (Function.update x i y)) (x i)) f

/-- Tuples of half-open dyadic subcubes in the selected blocks, at every scale. -/
@[expose] public def partialSubrectanglesIco (D : ∀ i, _root_.Zygmund.DyadicFamilies.HalfOpenGrid (d i))
    (I : Rectangle d) (A : Finset (Fin m)) : Set (PartialRectangle d A) :=
  {K | ∀ i : A, (∃ l : ℤ, K i ∈ (D i).cubes l) ∧ cubeIco (K i) ⊆ cubeIco (I i)}

/-- The product square-function estimate for the half-open grids. The integral for each partial rectangle
runs over its selected factors times the unselected factors of the top rectangle. -/
@[expose] public def ProductSquareEstimateIco : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, _root_.Zygmund.DyadicFamilies.HalfOpenGrid (d i)) (I : Rectangle d),
      (∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l) →
      ∀ (u v : ProductPoint d → ℝ),
        IntegrableOn u (productRectangleIco I) volume →
        IntegrableOn v (productRectangleIco I) volume →
        (∀ᵐ x ∂(volume.restrict (productRectangleIco I)), 0 < v x) →
        ∀ (A : Finset (Fin m)), A.Nonempty → ∀ (p : ℝ), 1 < p → p ≤ 2 →
          (∑' K : partialSubrectanglesIco D I A,
            ∫⁻ x in productRectangleIco (completePartialRectangle I A K.1),
              ENNReal.ofReal ((partialDifferenceIco A K.1 u x) ^ 2 /
                (partialAverageIco A (completePartialRectangle I A K.1) v x) ^ (2 - p)) ∂volume) ≤
            ENNReal.ofReal ((2 : ℝ) ^ ((2 - p) * ∑ i ∈ A, (d i : ℝ)) *
              ((3 - p) / (p - 1)) ^ A.card) *
              ∫⁻ x in productRectangleIco I, ENNReal.ofReal ((u x) ^ 2 / (v x) ^ (2 - p)) ∂volume

private theorem cube_boundary_ae_eq {n : ℕ} (Q : Box (Fin n)) :
    cubeIco Q =ᵐ[(volume : Measure (Fin n → ℝ))] (Q : Set (Fin n → ℝ)) := by
  rw [_root_.Zygmund.DyadicFamilies.cubeIco_eq_pi, Box.coe_eq_pi, volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm

private theorem ae_block (i : Fin m) {P : (Fin (d i) → ℝ) → Prop}
    (h : ∀ᵐ y ∂volume, P y) : ∀ᵐ x : ProductPoint d ∂volume, P (x i) := by
  rw [volume_pi]
  exact (Measure.quasiMeasurePreserving_eval _ i).ae h

/-- The two grouped product rectangles differ by a Lebesgue null set. -/
public theorem productRectangleIco_ae_eq (R : Rectangle d) :
    productRectangleIco R =ᵐ[(volume : Measure (ProductPoint d))] productRectangle R := by
  rw [Filter.eventuallyEqSet_iff]
  have h := Filter.eventually_all.mpr fun i =>
    ae_block (d := d) i (Filter.eventuallyEqSet_iff.mp (cube_boundary_ae_eq (R i)))
  exact h.mono fun x hx => forall_congr' hx

private theorem cubeAverage_boundary {n : ℕ} (Q : Box (Fin n)) :
    ∀ᵐ x ∂volume, ∀ f, cubeAverageIco Q f x = cubeAverage Q f x := by
  have hQ := cube_boundary_ae_eq Q
  have hμ := measure_congr hQ
  have hrestrict := Measure.restrict_congr_set hQ
  filter_upwards [Filter.eventuallyEqSet_iff.mp hQ] with x hx
  intro f
  simp only [cubeAverageIco, cubeAverage, cubeMean, Measure.real, hμ, hrestrict]
  by_cases h : x ∈ (Q : Set (Fin n → ℝ))
  · rw [indicator_of_mem (hx.mpr h), indicator_of_mem h]
  · rw [indicator_of_notMem (fun hm => h (hx.mp hm)), indicator_of_notMem h]

private theorem cubeDifference_boundary {n : ℕ} (Q : Box (Fin n)) :
    ∀ᵐ x ∂volume, ∀ f, cubeDifferenceIco Q f x = cubeDifference Q f x := by
  filter_upwards [(Filter.eventually_all_finset (Prepartition.splitCenter Q).boxes).mpr
    (fun J _ => cubeAverage_boundary J), cubeAverage_boundary Q] with x hchildren hparent
  intro f
  simp only [cubeDifferenceIco, cubeDifference, Pi.sub_apply, Finset.sum_apply, hparent f]
  rw [Finset.sum_congr rfl (fun J hJ => hchildren J hJ f)]

-- Fubini transfers an almost-everywhere equality to almost every coordinate slice.
private theorem ae_update_congr (i : Fin m) {f g : ProductPoint d → ℝ}
    (hfg : f =ᵐ[volume] g) :
    ∀ᵐ x ∂volume, (fun y => f (Function.update x i y)) =ᵐ[volume]
      (fun y => g (Function.update x i y)) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e : ProductPoint d ≃ᵐ
        ((∀ j : Fin n, Fin (d (i.succAbove j)) → ℝ) × (Fin (d i) → ℝ)) :=
      (MeasurableEquiv.piFinSuccAbove (fun j => Fin (d j) → ℝ) i).trans
        MeasurableEquiv.prodComm
    have he : MeasurePreserving e volume (volume.prod volume) :=
      Measure.measurePreserving_swap.comp
        (volume_preserving_piFinSuccAbove (fun j => Fin (d j) → ℝ) i)
    have hprod : (fun z => f (e.symm z)) =ᵐ[volume.prod volume]
        (fun z => g (e.symm z)) :=
      (he.symm e).quasiMeasurePreserving.ae_eq_comp hfg
    have hslice := Measure.ae_ae_of_ae_prod hprod
    have hreturn :=
      (Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving).ae hslice
    filter_upwards [hreturn] with x hx
    change (fun y => f (i.insertNth y (i.removeNth x))) =ᵐ[volume]
      (fun y => g (i.insertNth y (i.removeNth x))) at hx
    simpa only [Fin.insertNth_removeNth] using hx

private theorem cubeAverage_congr {n : ℕ} (Q : Box (Fin n)) {f g : (Fin n → ℝ) → ℝ}
    (hfg : f =ᵐ[volume] g) (x : Fin n → ℝ) : cubeAverage Q f x = cubeAverage Q g x := by
  have hInt : (∫ y in (Q : Set (Fin n → ℝ)), f y ∂volume) =
      ∫ y in (Q : Set (Fin n → ℝ)), g y ∂volume :=
    integral_congr_ae (ae_restrict_of_ae hfg)
  rw [cubeAverage, cubeAverage, cubeMean, cubeMean, hInt]

private theorem cubeDifference_congr {n : ℕ} (Q : Box (Fin n)) {f g : (Fin n → ℝ) → ℝ}
    (hfg : f =ᵐ[volume] g) (x : Fin n → ℝ) :
    cubeDifference Q f x = cubeDifference Q g x := by
  simp only [cubeDifference, Pi.sub_apply, Finset.sum_apply, cubeAverage_congr _ hfg]

private theorem foldr_boundary_ae_eq {A : Finset (Fin m)}
    (L : List A) (K : PartialRectangle d A) (f : ProductPoint d → ℝ)
    (left right : ∀ {n : ℕ}, Box (Fin n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ)
    (hboundary : ∀ {n : ℕ} (Q : Box (Fin n)), ∀ᵐ x ∂volume, ∀ u, left Q u x = right Q u x)
    (hcongr : ∀ {n : ℕ} (Q : Box (Fin n)) {u v : (Fin n → ℝ) → ℝ},
      u =ᵐ[volume] v → ∀ x, right Q u x = right Q v x) :
    L.foldr (fun i g x => left (K i) (fun y => g (Function.update x i y)) (x i)) f =ᵐ[volume]
      L.foldr (fun i g x => right (K i) (fun y => g (Function.update x i y)) (x i)) f := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    filter_upwards [ae_update_congr i.1 ih, ae_block i.1 (hboundary (K i))] with x hslice hpoint
    exact (hpoint _).trans (hcongr (K i) hslice (x i))

/-- Changing the cube boundaries preserves the partial average almost everywhere. -/
public theorem partialAverageIco_ae_eq (A : Finset (Fin m)) (R : Rectangle d)
    (f : ProductPoint d → ℝ) :
    partialAverageIco A R f =ᵐ[volume] partialAverage A (fun i => R i) f := by
  let L := (Finset.univ : Finset A).sort (· ≤ ·)
  have hmap : (do let i ← L; pure (i.1) : List (Fin m)) = L.map Subtype.val :=
    List.flatMap_pure_eq_map Subtype.val L
  unfold partialAverageIco partialAverage
  change List.foldr _ f (do let i ← L; pure (i.1) : List (Fin m)) =ᵐ[volume] List.foldr _ f L
  rw [hmap, List.foldr_map]
  exact foldr_boundary_ae_eq L (fun i : A => R i) f
    @cubeAverageIco @cubeAverage @cubeAverage_boundary @cubeAverage_congr

/-- Changing the cube boundaries preserves the partial difference almost everywhere. -/
public theorem partialDifferenceIco_ae_eq (A : Finset (Fin m)) (K : PartialRectangle d A)
    (f : ProductPoint d → ℝ) :
    partialDifferenceIco A K f =ᵐ[volume] partialDifference A K f :=
  foldr_boundary_ae_eq _ _ f @cubeDifferenceIco @cubeDifference
    @cubeDifference_boundary @cubeDifference_congr

private theorem partialSubrectanglesIco_eq (D : ∀ i, _root_.Zygmund.DyadicFamilies.HalfOpenGrid (d i))
    (I : Rectangle d) (A : Finset (Fin m)) :
    partialSubrectanglesIco D I A = partialSubrectangles (fun i => (D i).toCubeGrid) I A := by
  ext K
  simp only [partialSubrectanglesIco, partialSubrectangles, subcubes, Set.mem_ofPred_eq,
    _root_.Zygmund.DyadicFamilies.cubeIco_subset_iff, Box.coe_subset_coe]
  rfl

/-- The product estimate follows from the slice induction after identifying the
integration regions and coordinate operators almost everywhere. -/
public theorem productSquareEstimateIco : ProductSquareEstimateIco := by
  intro m hm d hd D I hI u v hu hv hvpos A hA p hp hp2
  have htop := Measure.restrict_congr_set (productRectangleIco_ae_eq I)
  rw [IntegrableOn, htop] at hu hv
  rw [htop] at hvpos ⊢
  rw [partialSubrectanglesIco_eq]
  refine le_trans (le_of_eq (tsum_congr fun K => ?_))
    (productSquareEstimate m hm d hd (fun i => (D i).toCubeGrid) I hI u v hu hv hvpos A hA p hp hp2)
  rw [partialRectangle_eq_productRectangle,
    Measure.restrict_congr_set (productRectangleIco_ae_eq (completePartialRectangle I A K.1))]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (partialDifferenceIco_ae_eq A K.1 u),
    ae_restrict_of_ae (partialAverageIco_ae_eq A (completePartialRectangle I A K.1) v)] with x hΔ hE
  have hK : (fun i : A => completePartialRectangle I A K.1 i) = K.1 :=
    funext (completePartialRectangle_selected I A K.1)
  simp only [hΔ, hE, hK]

end

end Zygmund.HalfOpen.Projection
