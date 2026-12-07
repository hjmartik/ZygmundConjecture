module

public import Zygmund.MartingaleProjection.HalfOpen.Reflection
public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.MartingaleProjection.HalfOpen.AveragingMaximalEstimate
public import Zygmund.MartingaleProjection.HalfOpen.ProductSquare
import Zygmund.MaximalEstimates.Dyadic.SquareFunctions

open BoxIntegral MeasureTheory Set
open scoped Classical ENNReal

namespace Zygmund.HalfOpen.Projection

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
open Zygmund.DyadicFamilies Zygmund.DyadicFamilies.HalfOpen.Measures

variable {m : ℕ} {d : Fin m → ℕ}

noncomputable section

/-- The signed maximal function on the half-open grid. The absolute value is
taken after the rectangular average. -/
@[expose] public def signedMaximalIco (D : ∀ i, HalfOpenGrid (d i))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  ⨆ R ∈ halfOpenGridRectangles D, ⨆ (_ : x ∈ productRectangleIco R),
    ENNReal.ofReal |(∫ y in productRectangleIco R, g y ∂volume) /
      volume.real (productRectangleIco R)|

/-- The rectangular square function on the full half-open grid. -/
@[expose] public def squareFunctionIco (D : ∀ i, HalfOpenGrid (d i))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  (∑' R : halfOpenGridRectangles D, ENNReal.ofReal |fullDifferenceIco R.1 g x| ^ 2) ^ (1 / 2 : ℝ)

private theorem reflectCube_twice {n : ℕ} (Q : Box (Fin n)) :
    reflectBox (reflectBox Q) = Q :=
  box_eq_of_lower_upper (neg_neg Q.lower) (neg_neg Q.upper)

private theorem reflectRect_twice (R : Rectangle d) : reflectRect (reflectRect R) = R :=
  funext fun i => reflectCube_twice (R i)

private theorem halfOpen_toIco {n : ℕ} (D : HalfOpenGrid n) : IcoGrid D.toCubeGrid :=
  ⟨D.pairwise_disjoint, D.covers, D.nested⟩

private def reflectedGrids (D : ∀ i, HalfOpenGrid (d i)) (i : Fin m) : CubeGrid (d i) :=
  reflectGrid (D i).toCubeGrid (halfOpen_toIco (D i))

private theorem reflect_mem_grids (D : ∀ i, HalfOpenGrid (d i)) (R : Rectangle d) :
    reflectRect R ∈ gridRectangles (reflectedGrids D) ↔ R ∈ halfOpenGridRectangles D := by
  change (∀ i, ∃ l, reflectBox (R i) ∈ (reflectedGrids D i).cubes l) ↔ _
  apply forall_congr'
  intro i
  apply exists_congr
  intro l
  rw [show (reflectedGrids D i).cubes l = reflectBox '' (D i).cubes l from
    reflectGrid_cubes _ _ _]
  exact (Function.Involutive.injective reflectCube_twice).mem_set_image

private theorem neg_mem_reflected (R : Rectangle d) (x : ProductPoint d) :
    -x ∈ productRectangle (reflectRect R) ↔ x ∈ productRectangleIco R := by
  simp only [productRectangle, productRectangleIco, Set.mem_ofPred_eq, reflectRect,
    Pi.neg_apply, Box.mem_coe, mem_reflectBox_iff, neg_neg]

private theorem volume_preserving_grouped_neg :
    MeasurePreserving (Neg.neg : ProductPoint d → ProductPoint d) volume volume := by
  let e := _root_.Zygmund.Dyadic.Geometry.flattenCoordinates d
  have he : MeasurePreserving e volume volume := _root_.Zygmund.Dyadic.Geometry.volume_preserving_flattenCoordinates d
  have h : MeasurePreserving (Neg.neg : Point d → Point d) volume volume :=
    Measure.measurePreserving_neg volume
  convert (he.symm e).comp (h.comp he) using 1
  funext x
  apply e.injective
  change e (-x) = e (e.symm (-e x))
  rw [e.apply_symm_apply]
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
  simp only [e, _root_.Zygmund.Dyadic.Geometry.flattenCoordinates_apply, Pi.neg_apply]

private theorem signedMean_reflect (R : Rectangle d) (g : ProductPoint d → ℝ) :
    (∫ y in productRectangle (reflectRect R), g (-y) ∂volume) /
      volume.real (productRectangle (reflectRect R)) =
    (∫ y in productRectangleIco R, g y ∂volume) / volume.real (productRectangleIco R) := by
  have hmp : MeasurePreserving (Neg.neg : ProductPoint d → ProductPoint d) volume volume :=
    volume_preserving_grouped_neg
  have hme : MeasurableEmbedding (Neg.neg : ProductPoint d → ProductPoint d) :=
    (MeasurableEquiv.neg (ProductPoint d)).measurableEmbedding
  have hpre : Neg.neg ⁻¹' productRectangle (reflectRect R) = productRectangleIco R :=
    Set.ext (neg_mem_reflected R)
  have hmeasure : volume (productRectangle (reflectRect R)) = volume (productRectangleIco R) := by
    calc
      _ = (Measure.map Neg.neg volume) (productRectangle (reflectRect R)) := by rw [hmp.map_eq]
      _ = _ := by rw [hme.map_apply, hpre]
  have hInt := hmp.setIntegral_preimage_emb hme (fun y => g (-y))
    (productRectangle (reflectRect R))
  have hInt' : (∫ y in productRectangle (reflectRect R), g (-y) ∂volume) =
      ∫ y in productRectangleIco R, g y ∂volume := by
    simpa only [hpre, neg_neg] using hInt.symm
  rw [hInt', Measure.real, Measure.real, hmeasure]

private theorem norm_reflect {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (F : ProductPoint d → E) (p : ℝ≥0∞) :
    eLpNorm (fun x => F (-x)) p volume = eLpNorm F p volume := by
  have hmp : MeasurePreserving (Neg.neg : ProductPoint d → ProductPoint d) volume volume :=
    volume_preserving_grouped_neg
  have hme : MeasurableEmbedding (Neg.neg : ProductPoint d → ProductPoint d) :=
    (MeasurableEquiv.neg (ProductPoint d)).measurableEmbedding
  change eLpNorm (F ∘ Neg.neg) p volume = eLpNorm F p volume
  rw [← hme.eLpNorm_map_measure, hmp.map_eq]

private theorem signedMaximalIco_reflect (D : ∀ i, HalfOpenGrid (d i))
    (g : ProductPoint d → ℝ) :
    signedMaximalIco D g = fun x => signedMaximal (reflectedGrids D) (fun y => g (-y)) (-x) := by
  funext x
  apply le_antisymm
  · refine iSup_le fun R => iSup_le fun hR => iSup_le fun hx => ?_
    rw [← signedMean_reflect]
    exact le_iSup₂_of_le (reflectRect R) ((reflect_mem_grids D R).2 hR)
      (le_iSup_of_le ((neg_mem_reflected R x).2 hx) le_rfl)
  · refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun hx => ?_
    let R := reflectRect Q
    have hRQ : reflectRect R = Q := reflectRect_twice Q
    rw [← hRQ, signedMean_reflect]
    have hR : R ∈ halfOpenGridRectangles D := (reflect_mem_grids D R).1 (hRQ ▸ hQ)
    have hxR : x ∈ productRectangleIco R := (neg_mem_reflected R x).1 (hRQ ▸ hx)
    exact le_iSup₂_of_le R hR (le_iSup_of_le hxR le_rfl)

private theorem squareFunctionIco_reflect (D : ∀ i, HalfOpenGrid (d i))
    (g : ProductPoint d → ℝ) :
    squareFunctionIco D g = fun x => squareFunction (reflectedGrids D) (fun y => g (-y)) (-x) := by
  let e : halfOpenGridRectangles D ≃ gridRectangles (reflectedGrids D) :=
    { toFun := fun R => ⟨reflectRect R.1, (reflect_mem_grids D R.1).2 R.2⟩
      invFun := fun Q => ⟨reflectRect Q.1, (reflect_mem_grids D _).1 (by
        rw [reflectRect_twice]; exact Q.2)⟩
      left_inv := fun R => Subtype.ext (reflectRect_twice R.1)
      right_inv := fun Q => Subtype.ext (reflectRect_twice Q.1) }
  funext x
  unfold squareFunctionIco squareFunction
  congr 1
  rw [← e.tsum_eq]
  exact tsum_congr fun R => by rw [fullDifferenceIco_reflect]; rfl

/-- The product maximal square-function estimate on half-open grids, including `p = 1`. -/
public theorem squareEstimateIco (hm : 1 ≤ m) (hd : ∀ i, 0 < d i)
    (D : ∀ i, HalfOpenGrid (d i)) (H : Finset (Rectangle d))
    (hH : (H : Set (Rectangle d)) ⊆ halfOpenGridRectangles D)
    (g : ProductPoint d → ℝ) (_hg : LocallyIntegrable g volume)
    (hex : g = (fun x => ∑ R ∈ H, fullDifferenceIco R g x))
    (p : ℝ) (hp : 1 ≤ p) (hp3 : p ≤ 3 / 2) :
    eLpNorm (signedMaximalIco D g) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (6 * (∑ i, d i) + 10)) *
        eLpNorm (squareFunctionIco D g) (ENNReal.ofReal p) volume := by
  have hgrid : (H.image reflectRect : Set (Rectangle d)) ⊆ gridRectangles (reflectedGrids D) := by
    intro Q hQ
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hQ
    exact (reflect_mem_grids D R).2 (hH hR)
  have hr : (fun x => g (-x)) = (fun x =>
        ∑ Q ∈ H.image reflectRect, fullDifference Q (fun y => g (-y)) x) := by
    funext x
    calc
      g (-x) = ∑ R ∈ H, fullDifferenceIco R g (-x) := congrFun hex _
      _ = ∑ R ∈ H, fullDifference (reflectRect R) (fun y => g (-y)) x := by
        simp only [fullDifferenceIco_reflect, neg_neg]
      _ = _ := by
        rw [Finset.sum_image fun _ _ _ _ h => (Function.Involutive.injective reflectRect_twice) h]
  rw [signedMaximalIco_reflect, squareFunctionIco_reflect, norm_reflect, norm_reflect]
  exact _root_.Zygmund.DyadicFamilies.Maximal.squareEstimate m hm d hd (reflectedGrids D) (H.image reflectRect)
    hgrid (fun y => g (-y)) hr p hp hp3

/-- The ordinary half-open maximal operator in one selected coordinate. Its
input is nonnegative and all other coordinates are fixed in the average. -/
@[expose] public def coordinateGridMaximalIco (D : ∀ i, HalfOpenGrid (d i))
    (i : Fin m) (F : ProductPoint d → ℝ≥0∞) (x : ProductPoint d) : ℝ≥0∞ :=
  ⨆ Q : {Q : Box (Fin (d i)) | ∃ n : ℤ, Q ∈ (D i).toCubeGrid.cubesAtGeneration n},
    (cubeIco Q.1).indicator (fun _ => (volume (cubeIco Q.1))⁻¹ *
      ∫⁻ y in cubeIco Q.1, F (Function.update x i y)) (x i)

/-- Compose the ordinary maximal operators in the specified coordinate order. -/
@[expose] public def iteratedGridMaximalIco (D : ∀ i, HalfOpenGrid (d i))
    (order : List (Fin m)) (F : ProductPoint d → ℝ≥0∞) : ProductPoint d → ℝ≥0∞ :=
  order.foldr (fun i G => coordinateGridMaximalIco D i G) F

private theorem coordinateGridMaximalIco_ae (D : ∀ i, HalfOpenGrid (d i))
    (i : Fin m) (F : ProductPoint d → ℝ≥0∞) :
    coordinateGridMaximalIco D i F =ᵐ[volume]
      _root_.Zygmund.Dyadic.coordinateGridMaximal (fun j => (D j).toCubeGrid) i F := by
  let Qs := {Q : Box (Fin (d i)) | ∃ n : ℤ, Q ∈ (D i).toCubeGrid.cubesAtGeneration n}
  have hQs : Qs.Countable := (D i).toCubeGrid.countable_all_cubes.mono fun Q hQ =>
    mem_iUnion.2 hQ
  let _ : Countable Qs := hQs.to_subtype
  have hc (Q : Qs) : cubeIco Q.1 =ᵐ[(volume : Measure (Fin (d i) → ℝ))]
      (Q.1 : Set (Fin (d i) → ℝ)) := by
    rw [cubeIco_eq_pi, Box.coe_eq_pi, volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm
  have hmem : ∀ᵐ x : ProductPoint d ∂volume, ∀ Q : Qs,
      x i ∈ cubeIco Q.1 ↔ x i ∈ (Q.1 : Set (Fin (d i) → ℝ)) := by
    rw [volume_pi, ae_all_iff]
    exact fun Q => (Measure.quasiMeasurePreserving_eval _ i).ae
      (Filter.eventuallyEqSet_iff.mp (hc Q))
  filter_upwards [hmem] with x hx
  unfold coordinateGridMaximalIco _root_.Zygmund.Dyadic.coordinateGridMaximal
  apply iSup_congr
  intro Q
  rcases em (x i ∈ (Q.1 : Set (Fin (d i) → ℝ))) with hQ | hQ
  · rw [indicator_of_mem ((hx Q).mpr hQ), _root_.Zygmund.Dyadic.coordinateGridAverage_of_mem _ _ _ _ hQ,
      Measure.restrict_congr_set (hc Q), measure_congr (hc Q)]
  · rw [indicator_of_notMem (fun h => hQ ((hx Q).mp h)),
      _root_.Zygmund.Dyadic.coordinateGridAverage_of_notMem _ _ _ _ hQ]

private theorem foldr_preserves_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {α : Type*} {β : Type*} (op op' : α → (X → β) → (X → β))
    (h : ∀ i F G, F =ᵐ[μ] G → op i F =ᵐ[μ] op' i G)
    (order : List α) (F : X → β) : order.foldr op F =ᵐ[μ] order.foldr op' F := by
  induction order with
  | nil => rfl
  | cons i order ih => exact h i _ _ ih

private theorem iteratedGridMaximalIco_ae (D : ∀ i, HalfOpenGrid (d i))
    (order : List (Fin m)) (F : ProductPoint d → ℝ≥0∞) :
    iteratedGridMaximalIco D order F =ᵐ[volume]
      order.foldr (fun i G => _root_.Zygmund.Dyadic.coordinateGridMaximal (fun j => (D j).toCubeGrid) i G) F :=
  foldr_preserves_ae (μ := volume) (coordinateGridMaximalIco D)
    (_root_.Zygmund.Dyadic.coordinateGridMaximal (fun j => (D j).toCubeGrid))
    (fun i f g h => (coordinateGridMaximalIco_ae D i f).trans
      (_root_.Zygmund.Dyadic.coordinateGridMaximal_ae_congr (fun j => (D j).toCubeGrid) i f g h)) order F

private theorem productMaximalIco_ae (D : ∀ i, HalfOpenGrid (d i)) (g : ProductPoint d → ℝ) :
    productMaximalIco (halfOpenGridRectangles D) g =ᵐ[volume]
      productMaximal (gridRectangles (fun j => (D j).toCubeGrid)) g := by
  have hcount := _root_.Zygmund.Dyadic.Geometry.countable_gridRectangles (fun j => (D j).toCubeGrid)
  let _ : Countable (halfOpenGridRectangles D) := hcount.to_subtype
  have hmem : ∀ᵐ x ∂volume, ∀ R : halfOpenGridRectangles D,
      x ∈ productRectangleIco R.1 ↔ x ∈ productRectangle R.1 :=
    ae_all_iff.2 fun R => Filter.eventuallyEqSet_iff.mp (productRectangleIco_ae_eq R.1)
  filter_upwards [hmem] with x hx
  unfold productMaximalIco productMaximal
  change (⨆ R ∈ halfOpenGridRectangles D, ⨆ (_ : x ∈ productRectangleIco R), _) =
    (⨆ R ∈ halfOpenGridRectangles D, ⨆ (_ : x ∈ productRectangle R), _)
  refine iSup_congr fun R => iSup_congr fun hR => ?_
  refine iSup_congr_Prop (hx ⟨R, hR⟩) fun _ => ?_
  have h := productRectangleIco_ae_eq R
  rw [Measure.restrict_congr_set h, measure_congr h]

/-- The full product maximal inequality, including the intermediate norm of
   the ordered composition of the ordinary one-coordinate operators. -/
public theorem ordinaryProductMaximalIco (D : ∀ i, HalfOpenGrid (d i))
    (hd : ∀ i, 0 < d i) (g : ProductPoint d → ℝ) (p : ℝ) (hp : 1 < p)
    (hg : MemLp g (ENNReal.ofReal p) volume) :
    let F := fun x => ENNReal.ofReal |g x|
    let T := iteratedGridMaximalIco D (List.finRange m) F
    eLpNorm (productMaximalIco (halfOpenGridRectangles D) g) (ENNReal.ofReal p) volume ≤
      eLpNorm T (ENNReal.ofReal p) volume ∧
    eLpNorm T (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal ((p / (p - 1)) ^ m) * eLpNorm g (ENNReal.ofReal p) volume := by
  dsimp only
  let D' : ∀ i, CubeGrid (d i) := fun j => (D j).toCubeGrid
  let F := fun x => ENNReal.ofReal |g x|
  let T := _root_.Zygmund.Dyadic.iteratedGridMaximal D' F
  have hT := iteratedGridMaximalIco_ae D (List.finRange m) F
  have hM := productMaximalIco_ae D g
  rw [eLpNorm_congr_ae hT, eLpNorm_congr_ae hM]
  obtain ⟨_, hfinite, _, _, _, hnorm⟩ := _root_.Zygmund.Dyadic.ordinary_coordinate_composition D' hd g p hp hg
  change eLpNorm (productMaximal (gridRectangles D') g) (ENNReal.ofReal p) volume ≤
    eLpNorm T (ENNReal.ofReal p) volume ∧ eLpNorm T (ENNReal.ofReal p) volume ≤ _
  rw [eLpNorm_eq_toReal _ hfinite]
  refine ⟨?_, hnorm⟩
  apply eLpNorm_mono_eNorm_ae
    (_root_.Zygmund.Dyadic.measurable_productMaximal _ (_root_.Zygmund.Dyadic.Geometry.countable_gridRectangles D') g).aestronglyMeasurable
  filter_upwards [hfinite, _root_.Zygmund.Dyadic.productMaximal_le_iteratedGridMaximal_ae D' g hg.aestronglyMeasurable]
    with x hx hle
  rw [eNorm_eq_self, Real.eNorm_toReal hx.ne]
  exact hle

private theorem orderedCoordinate_power (D : ∀ i, CubeGrid (d i)) (hd : ∀ i, 0 < d i)
    (F : ProductPoint d → ℝ≥0∞) (hF : Measurable F) (p : ℝ) (hp : 1 < p)
    (order : List (Fin m)) :
    (∫⁻ x, (order.foldr (fun i G => _root_.Zygmund.Dyadic.coordinateGridMaximal D i G) F x) ^ p) ≤
      (ENNReal.ofReal ((p / (p - 1)) ^ order.length)) ^ p * ∫⁻ x, (F x) ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hp' : 0 ≤ p / (p - 1) := div_nonneg hp0 (by linarith)
  induction order with
  | nil => simp
  | cons i order ih =>
    have htail := _root_.Zygmund.Dyadic.measurable_foldr_coordinateGridMaximal D order F hF
    calc
      _ ≤ (ENNReal.ofReal (p / (p - 1))) ^ p *
          ∫⁻ x, (order.foldr (fun j G => _root_.Zygmund.Dyadic.coordinateGridMaximal D j G) F x) ^ p :=
        _root_.Zygmund.Dyadic.coordinateGridMaximal_power_integral D i (hd i) _ htail p hp
      _ ≤ (ENNReal.ofReal (p / (p - 1))) ^ p *
          ((ENNReal.ofReal ((p / (p - 1)) ^ order.length)) ^ p * ∫⁻ x, (F x) ^ p) :=
        mul_le_mul' le_rfl ih
      _ = _ := by
        rw [List.length_cons, pow_succ, ENNReal.ofReal_mul (pow_nonneg hp' _),
          ENNReal.mul_rpow_of_nonneg _ _ hp0]
        ac_rfl

/-- The norm of the ordered ordinary maximal composition in a subset of
coordinates uses the number of selected blocks. -/
public theorem ordinarySelectedMaximalIco (D : ∀ i, HalfOpenGrid (d i))
    (hd : ∀ i, 0 < d i) (A : Finset (Fin m)) (g : ProductPoint d → ℝ)
    (p : ℝ) (hp : 1 < p) (hg : MemLp g (ENNReal.ofReal p) volume) :
    eLpNorm (iteratedGridMaximalIco D (A.sort (· ≤ ·)) (fun x => ENNReal.ofReal |g x|))
      (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal ((p / (p - 1)) ^ A.card) * eLpNorm g (ENNReal.ofReal p) volume := by
  let D' : ∀ i, CubeGrid (d i) := fun j => (D j).toCubeGrid
  let order := A.sort (· ≤ ·)
  let F : ProductPoint d → ℝ≥0∞ := fun x => ENNReal.ofReal |g x|
  have hF : AEMeasurable F volume := by
    simpa only [F, Real.eNorm_eq_ofReal_abs] using hg.aestronglyMeasurable.eNorm
  have hFae := hF.ae_eq_mk
  have hT := (iteratedGridMaximalIco_ae D order F).trans
    (_root_.Zygmund.Dyadic.foldr_coordinateGridMaximal_ae_congr D' order F (hF.mk F) hFae)
  have hTm := _root_.Zygmund.Dyadic.measurable_foldr_coordinateGridMaximal D' order (hF.mk F) hF.measurable_mk
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpE := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have h := orderedCoordinate_power D' hd (hF.mk F) hF.measurable_mk p hp order
  have hInt : (∫⁻ x, (hF.mk F x) ^ p) = ∫⁻ x, (F x) ^ p :=
    lintegral_congr_ae (hFae.symm.fun_comp (fun t : ℝ≥0∞ => t ^ p))
  rw [hInt] at h
  have hpow := ENNReal.rpow_le_rpow h (one_div_nonneg.mpr hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hpow
  rw [eLpNorm_congr_ae hT,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE ENNReal.ofReal_ne_top hTm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  simpa only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs, order, Finset.length_sort, F] using hpow

end

end Zygmund.HalfOpen.Projection
