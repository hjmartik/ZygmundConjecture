module

public import Zygmund.MartingaleProjection.HalfOpen.Reflection
public import Zygmund.MartingaleProjection.HalfOpen.ProductSquare
public import Zygmund.DyadicFamilies.EstimateImplications
import Zygmund.MartingaleProjection.HalfOpen.WeightedSquare
import Zygmund.DyadicGeometry.ComposedCoordinateDifferences
import Zygmund.DyadicGeometry.GridProductAlgebra
import Zygmund.MartingaleProjection.FiniteFamilies
import Zygmund.DyadicGeometry.ProductMean

open BoxIntegral MeasureTheory Set
open scoped Classical ENNReal

namespace Zygmund.HalfOpen.Projection

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification Zygmund.Dyadic.Geometry
open Zygmund.DyadicFamilies Zygmund.DyadicFamilies.HalfOpen.Measures

variable {m : ℕ} {d : Fin m → ℕ}

private theorem neg_mem_reflectRect (R : Rectangle d) (x : ProductPoint d) :
    -x ∈ productRectangle (reflectRect R) ↔ x ∈ productRectangleIco R := by
  simp only [productRectangle, productRectangleIco, Set.mem_ofPred_eq, reflectRect,
    Pi.neg_apply, Box.mem_coe, mem_reflectBox_iff, neg_neg]

/-- The half-open rectangular difference vanishes off its indexing rectangle. -/
public theorem fullDifferenceIco_eq_zero_of_notMem (R : Rectangle d)
    (f : ProductPoint d → ℝ) (x : ProductPoint d) (hx : x ∉ productRectangleIco R) :
    fullDifferenceIco R f x = 0 := by
  rw [fullDifferenceIco_reflect]
  exact fullDifference_eq_zero_of_notMem _ _ _ (fun h => hx ((neg_mem_reflectRect R x).1 h))

private theorem reflect_mem_splitCenter {n : ℕ} {Q J : Box (Fin n)}
    (hJ : J ∈ Prepartition.splitCenter Q) :
    reflectBox J ∈ Prepartition.splitCenter (reflectBox Q) := by
  rw [Prepartition.mem_splitCenter] at hJ ⊢
  obtain ⟨s, rfl⟩ := hJ
  refine ⟨sᶜ, ?_⟩
  apply box_eq_of_lower_upper <;> funext j <;> by_cases hj : j ∈ s <;>
    simp [reflectBox, Box.splitCenterBox, Set.piecewise, hj] <;> ring

/-- The rectangular difference is constant on a product of half-open children. -/
public theorem fullDifferenceIco_eq_on_children (R J : Rectangle d)
    (hJ : ∀ i, J i ∈ Prepartition.splitCenter (R i)) (f : ProductPoint d → ℝ)
    {x y : ProductPoint d} (hx : x ∈ productRectangleIco J) (hy : y ∈ productRectangleIco J) :
    fullDifferenceIco R f x = fullDifferenceIco R f y := by
  rw [fullDifferenceIco_reflect, fullDifferenceIco_reflect]
  exact fullDifference_eq_on_children (reflectRect R) (reflectRect J)
    (fun i => reflect_mem_splitCenter (hJ i)) _ _ ((neg_mem_reflectRect J x).2 hx)
    _ ((neg_mem_reflectRect J y).2 hy)

private theorem reflectBox_lt_iff_halfOpen {n : ℕ} {L Q : Box (Fin n)} :
    reflectBox L < reflectBox Q ↔ cubeIco L ⊂ cubeIco Q := by
  rw [lt_iff_le_not_ge, ← Box.coe_subset_coe, ← Box.coe_subset_coe,
    coe_reflectBox, coe_reflectBox, Set.neg_subset_neg, Set.neg_subset_neg,
    ssubset_iff_subset_not_subset]

private def halfOpenReflectedGrid {n : ℕ} (D : HalfOpenGrid n) : CubeGrid n :=
  reflectGrid D.toCubeGrid (show IcoGrid D.toCubeGrid from ⟨D.pairwise_disjoint, D.covers, D.nested⟩)

private theorem reflect_generation {n : ℕ} (D : HalfOpenGrid n) {a : ℤ} {Q : Box (Fin n)}
    (hQ : Q ∈ D.cubes a) : reflectBox Q ∈ (halfOpenReflectedGrid D).cubesAtGeneration (-a) := by
  rw [CubeGrid.cubesAtGeneration_neg, show (halfOpenReflectedGrid D).cubes a =
    reflectBox '' D.cubes a from reflectGrid_cubes _ _ _]
  exact ⟨Q, hQ, rfl⟩

private theorem reflect_integrableOn {n : ℕ} (Q : Box (Fin n)) {f : (Fin n → ℝ) → ℝ}
    (hf : IntegrableOn f (cubeIco Q) volume) :
    IntegrableOn (fun x => f (-x)) (reflectBox Q : Set (Fin n → ℝ)) volume := by
  have hpre : Neg.neg ⁻¹' cubeIco Q = (reflectBox Q : Set (Fin n → ℝ)) := by
    ext x
    exact (mem_reflectBox_iff Q x).symm
  have hmp : MeasurePreserving (Neg.neg : (Fin n → ℝ) → (Fin n → ℝ)) volume volume :=
    Measure.measurePreserving_neg volume
  change IntegrableOn (f ∘ Neg.neg) (reflectBox Q : Set (Fin n → ℝ)) volume
  simpa only [hpre] using
    (hmp.integrableOn_comp_preimage _root_.Zygmund.DyadicFamilies.HalfOpen.Measures.measurableEmbedding_neg (f := f) (s := cubeIco Q)).2 hf

/-- The average of one half-open difference is zero unless the averaging cube
is a strict subcube. In the strict case it retains the difference there. -/
public theorem cubeAverageIco_difference (n : ℕ) (hn : 0 < n) (D : HalfOpenGrid n)
    {a b : ℤ} (L Q : Box (Fin n)) (hL : L ∈ D.cubes a) (hQ : Q ∈ D.cubes b)
    (f : (Fin n → ℝ) → ℝ) (hf : IntegrableOn f (cubeIco Q) volume) :
    cubeAverageIco L (cubeDifferenceIco Q f) =
      if cubeIco L ⊂ cubeIco Q then (cubeIco L).indicator (cubeDifferenceIco Q f) else 0 := by
  have h := grid_average_difference hn (halfOpenReflectedGrid D) _ _
    (reflect_generation D hL) (reflect_generation D hQ) _ (reflect_integrableOn Q hf)
  funext x
  rw [cubeAverageIco_reflect]
  have he : (fun y => cubeDifferenceIco Q f (-y)) = cubeDifference (reflectBox Q) (fun y => f (-y)) :=
    funext fun y => by rw [cubeDifferenceIco_reflect, neg_neg]
  rw [he, h, reflectBox_lt_iff_halfOpen]
  by_cases hsub : cubeIco L ⊂ cubeIco Q
  · rw [ite_eq_left hsub, ite_eq_left hsub]
    have hm : -x ∈ (reflectBox L : Set (Fin n → ℝ)) ↔ x ∈ cubeIco L := by
      rw [Box.mem_coe, mem_reflectBox_iff, neg_neg]
    by_cases hx : x ∈ cubeIco L
    · rw [indicator_of_mem (hm.2 hx), indicator_of_mem hx, cubeDifferenceIco_reflect]
    · rw [indicator_of_notMem (fun h => hx (hm.1 h)), indicator_of_notMem hx]
  · simp [hsub]

/-- One-coordinate half-open martingale differences are idempotent, and two
with distinct indices have zero composition. -/
public theorem cubeDifferenceIco_comp (n : ℕ) (hn : 0 < n) (D : HalfOpenGrid n)
    {a b : ℤ} (L Q : Box (Fin n)) (hL : L ∈ D.cubes a) (hQ : Q ∈ D.cubes b)
    (f : (Fin n → ℝ) → ℝ) (hf : IntegrableOn f (cubeIco Q) volume) :
    cubeDifferenceIco L (cubeDifferenceIco Q f) = if L = Q then cubeDifferenceIco Q f else 0 := by
  have h := grid_difference_difference hn (halfOpenReflectedGrid D) _ _
    (reflect_generation D hL) (reflect_generation D hQ) _ (reflect_integrableOn Q hf)
  funext x
  rw [cubeDifferenceIco_reflect]
  have he : (fun y => cubeDifferenceIco Q f (-y)) = cubeDifference (reflectBox Q) (fun y => f (-y)) :=
    funext fun y => by rw [cubeDifferenceIco_reflect, neg_neg]
  rw [he, h]
  have hEq : reflectBox L = reflectBox Q ↔ L = Q :=
    (Function.Involutive.injective reflectBox_involutive).eq_iff
  by_cases hLQ : L = Q <;> simp [hEq, hLQ, cubeDifferenceIco_reflect]

private theorem neg_update_coordinate (x : ProductPoint d) (i : Fin m) (y : Fin (d i) → ℝ) :
    -(Function.update x i y) = Function.update (-x) i (-y) := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [h]

/-- Reflection conjugates the full product average. -/
public theorem fullAverageIco_reflect (R : Rectangle d) (g : ProductPoint d → ℝ) (x : ProductPoint d) :
    fullAverageIco R g x = fullAverage (reflectRect R) (fun y => g (-y)) (-x) := by
  let A : Finset (Fin m) := Finset.univ
  have hfold : ∀ (L : List A) (p : ProductPoint d),
      List.foldr (fun (i : Fin m) h a => cubeAverageIco (R i) (fun y => h (Function.update a i y)) (a i)) g
          (do let i ← L; pure i.1) p =
        List.foldr (fun (i : A) h => coordinateAverage i.1 (reflectRect R i.1) h)
          (fun y => g (-y)) L (-p) := by
    intro L
    induction L with
    | nil => intro p; simp
    | cons i tl ih =>
      intro p
      have hdo : (do let a ← i :: tl; pure a.1 : List (Fin m)) =
          i.1 :: (do let a ← tl; pure a.1) := rfl
      rw [hdo]
      simp only [List.foldr_cons, coordinateAverage]
      rw [cubeAverageIco_reflect]
      change cubeAverage (reflectBox (R i.1))
          (fun y => List.foldr _ g (do let a ← tl; pure a.1) (Function.update p i.1 (-y))) (-(p i.1)) =
        cubeAverage (reflectBox (R i.1))
          (fun y => List.foldr _ (fun w => g (-w)) tl (Function.update (-p) i.1 y)) ((-p) i.1)
      congr 1
      funext y
      rw [ih, neg_update_coordinate, neg_neg]
  unfold fullAverageIco fullAverage partialAverage
  exact hfold _ x

private def reflectedBounded (F : boundedMeasurableFunctions d) : boundedMeasurableFunctions d :=
  ⟨fun x => F.1 (-x), F.2.1.comp measurable_neg, by
    obtain ⟨C, hC, hbound⟩ := F.2.2
    exact ⟨C, hC, fun x => hbound (-x)⟩⟩

private theorem reflect_fullDifference (Q : Rectangle d) (F : boundedMeasurableFunctions d) :
    (fun x => fullDifferenceIco Q F.1 (-x)) =
      (productDifferenceMap Finset.univ (reflectRect Q) (reflectedBounded F)).1 := by
  rw [← fullDifference_eq_productDifferenceMap]
  funext x
  rw [fullDifferenceIco_reflect, neg_neg]
  rfl

/-- A failure of strict nesting in a single coordinate forces the full
half-open average of the difference to vanish on bounded measurable inputs. -/
public theorem fullAverageIco_difference_eq_zero (D : ∀ i, HalfOpenGrid (d i))
    (R Q : Rectangle d) (hR : R ∈ halfOpenGridRectangles D) (hQ : Q ∈ halfOpenGridRectangles D)
    (hbad : ∃ i, 0 < d i ∧ ¬ cubeIco (R i) ⊂ cubeIco (Q i)) (F : boundedMeasurableFunctions d) :
    fullAverageIco R (fullDifferenceIco Q F.1) = 0 := by
  change (∀ i, ∃ l, R i ∈ (D i).cubes l) at hR
  change (∀ i, ∃ l, Q i ∈ (D i).cubes l) at hQ
  choose a ha using hR
  choose b hb using hQ
  have h := grid_productAverageMap_mul_full_difference_eq_zero
    (fun i => halfOpenReflectedGrid (D i)) (fun i => -a i) (fun i => -b i)
    Finset.univ (reflectRect R) (reflectRect Q)
    (fun i _ => reflect_generation (D i) (ha i)) (fun i => reflect_generation (D i) (hb i)) (by
      obtain ⟨i, hi, hnot⟩ := hbad
      exact ⟨i, Finset.mem_univ i, hi, fun hh => hnot (reflectBox_lt_iff_halfOpen.1 hh)⟩)
  funext x
  rw [fullAverageIco_reflect, reflect_fullDifference, fullAverage_eq_productAverageMap]
  change ((productAverageMap Finset.univ (reflectRect R) *
      productDifferenceMap Finset.univ (reflectRect Q)) (reflectedBounded F)).1 (-x) = 0
  rw [h]
  rfl

/-- Composition of full half-open differences retains exactly the matching
rectangle, on bounded measurable inputs. -/
public theorem fullDifferenceIco_comp (D : ∀ i, HalfOpenGrid (d i))
    (R Q : Rectangle d) (hR : R ∈ halfOpenGridRectangles D) (hQ : Q ∈ halfOpenGridRectangles D)
    (hd : ∀ i, 0 < d i) (F : boundedMeasurableFunctions d) :
    fullDifferenceIco R (fullDifferenceIco Q F.1) = if R = Q then fullDifferenceIco Q F.1 else 0 := by
  change (∀ i, ∃ l, R i ∈ (D i).cubes l) at hR
  change (∀ i, ∃ l, Q i ∈ (D i).cubes l) at hQ
  choose a ha using hR
  choose b hb using hQ
  have h := grid_productDifferenceMap_mul_full
    (fun i => halfOpenReflectedGrid (D i)) (fun i => -a i) (fun i => -b i)
    hd Finset.univ (reflectRect R) (reflectRect Q)
    (fun i _ => reflect_generation (D i) (ha i)) (fun i => reflect_generation (D i) (hb i))
  have hsame : (∀ i ∈ (Finset.univ : Finset (Fin m)), reflectRect R i = reflectRect Q i) ↔ R = Q := by
    constructor
    · intro heq
      funext i
      exact (Function.Involutive.injective reflectBox_involutive) (heq i (Finset.mem_univ i))
    · rintro rfl
      exact fun _ _ => rfl
  funext x
  rw [fullDifferenceIco_reflect, reflect_fullDifference, fullDifference_eq_productDifferenceMap]
  change ((productDifferenceMap Finset.univ (reflectRect R) *
      productDifferenceMap Finset.univ (reflectRect Q)) (reflectedBounded F)).1 (-x) = _
  by_cases heq : R = Q
  · rw [ite_eq_left (hsame.2 heq)] at h
    rw [h, ite_eq_left heq]
    simpa only [neg_neg] using (congrFun (reflect_fullDifference Q F) (-x)).symm
  · rw [ite_eq_right (fun hh => heq (hsame.1 hh))] at h
    rw [h, ite_eq_right heq]
    rfl

/-- A single half-open martingale difference integrates to zero. -/
public theorem integral_cubeDifferenceIco {n : ℕ} (Q : Box (Fin n))
    (f : (Fin n → ℝ) → ℝ) (hf : IntegrableOn f (cubeIco Q) volume) :
    (∫ x, cubeDifferenceIco Q f x) = 0 := by
  have hQ : cubeIco Q =ᵐ[(volume : Measure (Fin n → ℝ))] (Q : Set (Fin n → ℝ)) := by
    rw [cubeIco_eq_pi, Box.coe_eq_pi, volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm
  rw [IntegrableOn, Measure.restrict_congr_set hQ] at hf
  rw [integral_congr_ae (cubeDifferenceIco_ae_eq Q f)]
  exact DifferenceAlgebra.integral_boxDifference Q f hf

/-- The full average retains the difference on a rectangle which is a strict
subcube in every coordinate. -/
public theorem fullAverageIco_difference_of_strict (D : ∀ i, HalfOpenGrid (d i))
    (R Q : Rectangle d) (hR : R ∈ halfOpenGridRectangles D) (hQ : Q ∈ halfOpenGridRectangles D)
    (hd : ∀ i, 0 < d i) (hstrict : ∀ i, cubeIco (R i) ⊂ cubeIco (Q i))
    (f : ProductPoint d → ℝ) :
    fullAverageIco R (fullDifferenceIco Q f) =
      (productRectangleIco R).indicator (fullDifferenceIco Q f) := by
  change (∀ i, ∃ l, R i ∈ (D i).cubes l) at hR
  change (∀ i, ∃ l, Q i ∈ (D i).cubes l) at hQ
  choose a ha using hR
  choose b hb using hQ
  have hchild (i : Fin m) : ∃ J, J ∈ Prepartition.splitCenter (reflectRect Q i) ∧
      reflectRect R i ≤ J :=
    grid_child_of_strict_containment (hd i) (halfOpenReflectedGrid (D i))
      (reflect_generation (D i) (ha i)) (reflect_generation (D i) (hb i))
      (reflectBox_lt_iff_halfOpen.2 (hstrict i))
  choose J hJ hRJ using hchild
  let f' := fun x : ProductPoint d => f (-x)
  let F : boundedMeasurableFunctions d := ⟨fullDifference (reflectRect Q) f',
    measurable_fullDifference _ _, bounded_fullDifference _ _⟩
  have he : (fun x => fullDifferenceIco Q f (-x)) = F.1 := by
    funext x
    rw [fullDifferenceIco_reflect, neg_neg]
  funext x
  rw [fullAverageIco_reflect, he, fullAverage_eq_productAverageMap,
    productAverageMap_univ_eq_integral]
  by_cases hx : x ∈ productRectangleIco R
  · have hxr := (neg_mem_reflectRect R x).2 hx
    have hc : ∀ y ∈ productRectangle (reflectRect R), F.1 y = F.1 (-x) := fun y hy =>
      fullDifference_eq_on_children _ J hJ _ y (fun i => hRJ i (hy i)) _
        (fun i => hRJ i (hxr i))
    rw [indicator_of_mem hxr, indicator_of_mem hx,
      setIntegral_congr_fun (measurableSet_productRectangle _) hc, setIntegral_const, smul_eq_mul,
      mul_div_cancel_left₀ _ (productRectangle_volume_pos _).ne']
    exact (congrFun he (-x)).symm.trans (by rw [neg_neg])
  · rw [indicator_of_notMem (fun hxr => hx ((neg_mem_reflectRect R x).1 hxr)),
      indicator_of_notMem hx]

/-- The full product average–difference identity on bounded measurable inputs. -/
public theorem fullAverageIco_difference (D : ∀ i, HalfOpenGrid (d i))
    (R Q : Rectangle d) (hR : R ∈ halfOpenGridRectangles D) (hQ : Q ∈ halfOpenGridRectangles D)
    (hd : ∀ i, 0 < d i) (F : boundedMeasurableFunctions d) :
    fullAverageIco R (fullDifferenceIco Q F.1) =
      if ∀ i, cubeIco (R i) ⊂ cubeIco (Q i) then
        (productRectangleIco R).indicator (fullDifferenceIco Q F.1) else 0 := by
  split_ifs with h
  · exact fullAverageIco_difference_of_strict D R Q hR hQ hd h _
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact fullAverageIco_difference_eq_zero D R Q hR hQ ⟨i, hd i, hi⟩ F

/-- Integrating one coordinate of a full half-open difference on its indexing
cube gives zero with every other coordinate fixed. -/
public theorem integral_coordinate_fullDifferenceIco (D : ∀ i, HalfOpenGrid (d i))
    (Q : Rectangle d) (hQ : Q ∈ halfOpenGridRectangles D) (F : boundedMeasurableFunctions d)
    (i : Fin m) (hi : 0 < d i) (x : ProductPoint d) :
    (∫ y in cubeIco (Q i), fullDifferenceIco Q F.1 (Function.update x i y)) = 0 := by
  obtain ⟨a, ha⟩ := hQ i
  let J := reflectBox (Q i)
  let U := productDifferenceMap Finset.univ (reflectRect Q) (reflectedBounded F)
  have h := grid_averageMap_mul_productDifferenceMap_eq_zero Finset.univ i (Finset.mem_univ i)
    hi (halfOpenReflectedGrid (D i)) J (reflectRect Q) (reflect_generation (D i) ha)
    (reflect_generation (D i) ha) (lt_irrefl J)
  let t := Function.update (-x) i J.upper
  have ht : t i ∈ J := by
    rw [show t i = J.upper by simp [t]]
    exact J.upper_mem
  have ha' : coordinateAverage i J U.1 t = 0 := by
    have hval := congrArg (fun T : Module.End ℝ (boundedMeasurableFunctions d) =>
      (T (reflectedBounded F)).1 t) h
    simpa only [mul_apply_eq_comp, averageMap_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply, U]
      using hval
  rw [coordinateAverage_of_mem i J U.1 t ht] at ha'
  have hzero : (∫ y in (J : Set (Fin (d i) → ℝ)), U.1 (Function.update (-x) i y)) = 0 := by
    have hzero' := (div_eq_zero_iff.mp ha').resolve_right (box_volume_pos J).ne'
    simpa [t, Function.update_idem] using hzero'
  have hmp : MeasurePreserving (Neg.neg : (Fin (d i) → ℝ) → (Fin (d i) → ℝ)) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : Neg.neg ⁻¹' (J : Set (Fin (d i) → ℝ)) = cubeIco (Q i) := by
    ext y
    simp [J, mem_reflectBox_iff]
  have hInt := hmp.setIntegral_preimage_emb _root_.Zygmund.DyadicFamilies.HalfOpen.Measures.measurableEmbedding_neg
    (fun y => U.1 (Function.update (-x) i y)) (J : Set (Fin (d i) → ℝ))
  rw [hpre, hzero] at hInt
  have hmeas : MeasurableSet (cubeIco (Q i)) := by
    rw [cubeIco_eq_pi]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
  refine (setIntegral_congr_fun hmeas fun y _ => ?_).trans hInt
  rw [← neg_update_coordinate]
  simpa only [neg_neg] using congrFun (reflect_fullDifference Q F) (-(Function.update x i y))

private theorem groupedReflection_preservesVolume :
    MeasurePreserving (Neg.neg : ProductPoint d → ProductPoint d) volume volume := by
  let e := flattenCoordinates d
  have he : MeasurePreserving e volume volume := volume_preserving_flattenCoordinates d
  have h : MeasurePreserving (Neg.neg : Point d → Point d) volume volume :=
    Measure.measurePreserving_neg volume
  convert (he.symm e).comp (h.comp he) using 1
  funext x
  apply e.injective
  change e (-x) = e (e.symm (-e x))
  rw [e.apply_symm_apply]
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
  simp only [e, flattenCoordinates_apply, Pi.neg_apply]

/-- The full coordinate average is the supported normalized half-open
rectangle integral on bounded measurable inputs. -/
public theorem fullAverageIco_eq_indicator_mean (R : Rectangle d) (F : boundedMeasurableFunctions d) :
    fullAverageIco R F.1 = (productRectangleIco R).indicator (fun _ =>
      (∫ y in productRectangleIco R, F.1 y) / volume.real (productRectangleIco R)) := by
  have hmp : MeasurePreserving (Neg.neg : ProductPoint d → ProductPoint d) volume volume :=
    groupedReflection_preservesVolume
  have hm : MeasurableEmbedding (Neg.neg : ProductPoint d → ProductPoint d) :=
    (MeasurableEquiv.neg (ProductPoint d)).measurableEmbedding
  have hpre : Neg.neg ⁻¹' productRectangle (reflectRect R) = productRectangleIco R :=
    Set.ext (neg_mem_reflectRect R)
  have hμ : volume (productRectangle (reflectRect R)) = volume (productRectangleIco R) := by
    calc
      _ = (Measure.map Neg.neg volume) (productRectangle (reflectRect R)) := by rw [hmp.map_eq]
      _ = _ := by rw [hm.map_apply, hpre]
  have hInt : (∫ y in productRectangle (reflectRect R), (reflectedBounded F).1 y) =
      ∫ y in productRectangleIco R, F.1 y := by
    have h := hmp.setIntegral_preimage_emb hm (fun y => F.1 (-y)) (productRectangle (reflectRect R))
    simpa only [hpre, neg_neg, reflectedBounded] using h.symm
  funext x
  rw [fullAverageIco_reflect]
  change fullAverage (reflectRect R) (reflectedBounded F).1 (-x) = _
  rw [fullAverage_eq_productAverageMap, productAverageMap_univ_eq_integral,
    hInt, Measure.real, Measure.real, hμ]
  by_cases hx : x ∈ productRectangleIco R
  · rw [indicator_of_mem ((neg_mem_reflectRect R x).2 hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (fun h => hx ((neg_mem_reflectRect R x).1 h)), indicator_of_notMem hx]

noncomputable section

/-- The grid indices in just the chosen coordinate blocks. -/
@[expose] public def selectedGridRectanglesIco (D : ∀ i, HalfOpenGrid (d i))
    (A : Finset (Fin m)) : Set (PartialRectangle d A) :=
  {K | ∀ i : A, ∃ n : ℤ, K i ∈ (D i).cubes n}

/-- A half-open rectangle in the selected-coordinate space. -/
@[expose] public def selectedRectangleIco {A : Finset (Fin m)} (K : PartialRectangle d A) :
    Set (∀ i : A, Fin (d i) → ℝ) := {x | ∀ i, x i ∈ cubeIco (K i)}

/-- The ordinary maximal function with the unselected coordinates fixed. -/
@[expose] public def selectedMaximalIco (D : ∀ i, HalfOpenGrid (d i)) (A : Finset (Fin m))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  ⨆ K ∈ selectedGridRectanglesIco D A, ⨆ (_ : (fun i : A => x i) ∈ selectedRectangleIco K),
    (∫⁻ y in selectedRectangleIco K, ENNReal.ofReal |g (Function.updateFinset x A y)|) /
      volume (selectedRectangleIco K)

/-- The signed maximal function with the unselected coordinates fixed. -/
@[expose] public def selectedSignedMaximalIco (D : ∀ i, HalfOpenGrid (d i)) (A : Finset (Fin m))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  ⨆ K ∈ selectedGridRectanglesIco D A, ⨆ (_ : (fun i : A => x i) ∈ selectedRectangleIco K),
    ENNReal.ofReal |(∫ y in selectedRectangleIco K, g (Function.updateFinset x A y)) /
      volume.real (selectedRectangleIco K)|

/-- The rectangular square function in the selected coordinates. -/
@[expose] public def selectedSquareFunctionIco (D : ∀ i, HalfOpenGrid (d i)) (A : Finset (Fin m))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  (∑' K : selectedGridRectanglesIco D A, ENNReal.ofReal |partialDifferenceIco A K.1 g x| ^ 2) ^
    (1 / 2 : ℝ)

end

end Zygmund.HalfOpen.Projection
