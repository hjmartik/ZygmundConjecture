module

public import Zygmund.MartingaleProjection.HalfOpen.DifferenceAlgebra
public import Zygmund.DyadicGeometry.GlobalDifferences
import Zygmund.DyadicGeometry.ProductMean
import Zygmund.DyadicGeometry.ComposedCoordinateDifferences
public import Zygmund.DyadicGeometry.LeafAverages
import Zygmund.DyadicGeometry.DifferenceStepFunctions

/-! # Pairings for rectangular martingale differences

The difference has a finite expansion in signed rectangle averages. A
rectangle average is a symmetric rank-one operator on real (L^2).
-/

open BoxIntegral MeasureTheory Set
open scoped Classical BigOperators ENNReal

namespace Zygmund.HalfOpen.Projection

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification Zygmund.Dyadic.Geometry
  Zygmund.DyadicFamilies.HalfOpen.Measures Zygmund.Dyadic.Projection

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

private def rectangleMeanTerm (R : Rectangle d) (f : ProductPoint d → ℝ) :
    ProductPoint d → ℝ :=
  (productRectangle R).indicator
    (fun _ => (∫ y in productRectangle R, f y) / volume.real (productRectangle R))

private theorem rectangleMeanTerm_memLp (R : Rectangle d) (f : ProductPoint d → ℝ) :
    MemLp (rectangleMeanTerm R f) 2 volume :=
  memLp_indicator_const _ (measurableSet_productRectangle R).nullMeasurableSet _
    (Or.inr (productRectangle_volume_lt_top R).ne)

private theorem integrableOn_rectangle_of_memLp {f : ProductPoint d → ℝ}
    (hf : MemLp f 2 volume) (R : Rectangle d) :
    IntegrableOn f (productRectangle R) volume := by
  let : IsFiniteMeasure (volume.restrict (productRectangle R)) :=
    isFiniteMeasure_restrict.mpr (productRectangle_volume_lt_top R).ne
  exact memLp_one_iff_integrable.mp ((hf.restrict _).mono_exponent (by norm_num))

private theorem rectangleMeanTerm_pairing_integrable (R : Rectangle d)
    (f g : ProductPoint d → ℝ) (hg : MemLp g 2 volume) :
    Integrable (fun x => rectangleMeanTerm R f x * g x) volume := by
  have hEq : (fun x => rectangleMeanTerm R f x * g x) =
      (productRectangle R).indicator
        (fun x => (∫ y in productRectangle R, f y) / volume.real (productRectangle R) * g x) := by
    funext x
    by_cases hx : x ∈ productRectangle R <;> simp [rectangleMeanTerm, hx]
  rw [hEq]
  exact IntegrableOn.integrable_indicator ((integrableOn_rectangle_of_memLp hg R).const_mul _)
    (measurableSet_productRectangle R)

private theorem rectangleMeanTerm_pairing (R : Rectangle d) (f g : ProductPoint d → ℝ) :
    (∫ x, rectangleMeanTerm R f x * g x) =
      (∫ x in productRectangle R, f x) * (∫ x in productRectangle R, g x) /
        volume.real (productRectangle R) := by
  have hEq : (fun x => rectangleMeanTerm R f x * g x) =
      (productRectangle R).indicator
        (fun x => (∫ y in productRectangle R, f y) / volume.real (productRectangle R) * g x) := by
    funext x
    by_cases hx : x ∈ productRectangle R <;> simp [rectangleMeanTerm, hx]
  rw [hEq, integral_indicator (measurableSet_productRectangle R), integral_const_mul,
    div_mul_eq_mul_div]

private theorem rawProductDifference_memLp (I : Rectangle d) (f : ProductPoint d → ℝ) :
    MemLp (rawProductDifference I f) 2 volume := by
  unfold rawProductDifference
  apply memLp_finsetSum
  intro A _
  apply MemLp.const_mul
  exact memLp_finsetSum _ (fun R _ => rectangleMeanTerm_memLp R f)

private theorem rawProductDifference_pairing (I : Rectangle d)
    (f g : ProductPoint d → ℝ) (hg : MemLp g 2 volume) :
    (∫ x, rawProductDifference I f x * g x) =
      ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
        (-1 : ℝ) ^ (m - A.card) * ∑ R ∈ differenceRectangles A I,
          (∫ x in productRectangle R, f x) * (∫ x in productRectangle R, g x) /
            volume.real (productRectangle R) := by
  have hEq : (fun x => rawProductDifference I f x * g x) =
      fun x => ∑ A ∈ (Finset.univ : Finset (Fin m)).powerset,
        (-1 : ℝ) ^ (m - A.card) *
          (∑ R ∈ differenceRectangles A I, rectangleMeanTerm R f x * g x) := by
    funext x
    simp only [rawProductDifference, Finset.sum_mul, mul_assoc, rectangleMeanTerm]
  rw [hEq, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro A _
    rw [integral_const_mul]
    rw [integral_finsetSum]
    · simp_rw [rectangleMeanTerm_pairing]
    · exact fun R _ => rectangleMeanTerm_pairing_integrable R f g hg
  · intro A _
    exact (integrable_finsetSum _ (fun R _ => rectangleMeanTerm_pairing_integrable R f g hg)).const_mul _

/-- The signed finite rectangle expansion is symmetric on real (L^2). -/
public theorem rawProductDifference_L2_symmetric (I : Rectangle d)
    (f g : ProductPoint d → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    MemLp (rawProductDifference I f) 2 volume ∧
    (∫ x, rawProductDifference I f x * g x) =
      ∫ x, f x * rawProductDifference I g x := by
  refine ⟨rawProductDifference_memLp I f, ?_⟩
  calc
    _ = ∫ x, rawProductDifference I g x * f x := by
      rw [rawProductDifference_pairing I f g hg, rawProductDifference_pairing I g f hf]
      apply Finset.sum_congr rfl
      intro A _
      congr 1
      apply Finset.sum_congr rfl
      intro R _
      rw [mul_comm]
    _ = _ := by simp only [mul_comm]

private def coordMeasure (R : Rectangle d) (i : Fin m) : Measure (Fin (d i) → ℝ) :=
  volume.restrict (R i : Set (Fin (d i) → ℝ))

private def sectionMeasure (R : Rectangle d) (A : Finset (Fin m)) :
    Measure ((i : A) → Fin (d i) → ℝ) := Measure.pi (fun i : A => coordMeasure R i)

private theorem finite_coordMeasure (R : Rectangle d) (i : Fin m) :
    IsFiniteMeasure (coordMeasure R i) :=
  isFiniteMeasure_restrict.mpr ((R i).measure_coe_lt_top volume).ne

private def sectionInput (A : Finset (Fin m)) (f : ProductPoint d → ℝ)
    (x : ProductPoint d) (y : (i : A) → Fin (d i) → ℝ) : ℝ :=
  f (Function.updateFinset x A y)

private def sectionIntegral (R : Rectangle d) (A : Finset (Fin m))
    (f : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ :=
  ∫ y, sectionInput A f x y ∂sectionMeasure R A

private theorem sectionIntegral_union (R : Rectangle d)
    (f : ProductPoint d → ℝ) (x : ProductPoint d)
    (S T : Finset (Fin m)) (hST : Disjoint S T)
    (hf : Integrable (sectionInput (S ∪ T) f x) (sectionMeasure R (S ∪ T))) :
    (∀ᵐ y ∂sectionMeasure R S,
      Integrable (sectionInput T f (Function.updateFinset x S y)) (sectionMeasure R T)) ∧
    Integrable (fun y => sectionIntegral R T f (Function.updateFinset x S y))
      (sectionMeasure R S) ∧
    sectionIntegral R (S ∪ T) f x =
      ∫ y, sectionIntegral R T f (Function.updateFinset x S y) ∂sectionMeasure R S := by
  let E := MeasurableEquiv.piFinsetUnion (fun i : Fin m => Fin (d i) → ℝ) hST
  let (i : Fin m) : IsFiniteMeasure (coordMeasure R i) := finite_coordMeasure R i
  let : IsFiniteMeasure (sectionMeasure R S) := Measure.pi.instIsFiniteMeasure _
  let : IsFiniteMeasure (sectionMeasure R T) := Measure.pi.instIsFiniteMeasure _
  have hE : MeasurePreserving E ((sectionMeasure R S).prod (sectionMeasure R T))
      (sectionMeasure R (S ∪ T)) := measurePreserving_piFinsetUnion hST (coordMeasure R)
  let h : ((i : S) → Fin (d i) → ℝ) × ((i : T) → Fin (d i) → ℝ) → ℝ :=
    fun y => sectionInput T f (Function.updateFinset x S y.1) y.2
  have hh : h = sectionInput (S ∪ T) f x ∘ E := by
    funext y
    simp only [h, sectionInput, Function.comp_apply, Function.updateFinset_updateFinset hST]
    rfl
  have hI : Integrable h ((sectionMeasure R S).prod (sectionMeasure R T)) := by
    rw [hh]
    exact (hE.integrable_comp_emb E.measurableEmbedding).2 hf
  refine ⟨hI.prod_right_ae, hI.integral_prod_left, ?_⟩
  change (∫ y, sectionInput (S ∪ T) f x y ∂sectionMeasure R (S ∪ T)) =
    ∫ y, ∫ z, h (y, z) ∂sectionMeasure R T ∂sectionMeasure R S
  rw [← integral_prod h hI, hh]
  exact (hE.integral_comp' (sectionInput (S ∪ T) f x)).symm

private theorem sectionIntegral_empty (R : Rectangle d) (f : ProductPoint d → ℝ)
    (x : ProductPoint d) :
    sectionIntegral R ∅ f x = f x := by
  simp only [sectionIntegral, sectionInput, Function.updateFinset_empty, integral_const, smul_eq_mul,
    sectionMeasure, measureReal_def]
  simp

private theorem sectionIntegral_insert (R : Rectangle d)
    (f : ProductPoint d → ℝ) (x : ProductPoint d)
    (A : Finset (Fin m)) (i : Fin m) (hi : i ∉ A)
    (hf : Integrable (sectionInput (insert i A) f x) (sectionMeasure R (insert i A))) :
    (∀ᵐ y ∂coordMeasure R i,
      Integrable (sectionInput A f (Function.update x i y)) (sectionMeasure R A)) ∧
    Integrable (fun y => sectionIntegral R A f (Function.update x i y)) (coordMeasure R i) ∧
    sectionIntegral R (insert i A) f x =
      ∫ y, sectionIntegral R A f (Function.update x i y) ∂coordMeasure R i := by
  let S : Finset (Fin m) := {i}
  let e : (Fin (d i) → ℝ) ≃ᵐ ((j : S) → Fin (d j) → ℝ) :=
    (MeasurableEquiv.piUnique (fun j : S => Fin (d j) → ℝ)).symm
  let (j : Fin m) : IsFiniteMeasure (coordMeasure R j) := finite_coordMeasure R j
  have he : MeasurePreserving e (coordMeasure R i) (sectionMeasure R S) :=
    (measurePreserving_piUnique (fun j : S => coordMeasure R j)).symm _
  have hupdate (y : Fin (d i) → ℝ) :
      Function.updateFinset x S (e y) = Function.update x i y := by
    simp [S, e, Function.update_eq_updateFinset]
  have hST : Disjoint S A := Finset.disjoint_singleton_left.mpr hi
  have hSA : insert i A = S ∪ A := Finset.insert_eq i A
  rw [hSA] at hf ⊢
  obtain ⟨hSlice, hInt, hEq⟩ := sectionIntegral_union R f x S A hST hf
  have h1 := he.quasiMeasurePreserving.ae hSlice
  have h2 := (he.integrable_comp_emb e.measurableEmbedding).2 hInt
  have h3 := he.integral_comp' (fun y => sectionIntegral R A f (Function.updateFinset x S y))
  have hcomp :
      (fun y => sectionIntegral R A f (Function.updateFinset x S y)) ∘ e =
        fun y => sectionIntegral R A f (Function.update x i y) := by
    funext y
    exact congrArg (sectionIntegral R A f) (hupdate y)
  rw [hcomp] at h2
  change (∫ y, ((fun z => sectionIntegral R A f (Function.updateFinset x S z)) ∘ e) y
    ∂coordMeasure R i) = _ at h3
  rw [hcomp] at h3
  exact ⟨h1.mono (fun y hy => by simpa only [hupdate] using hy), h2, hEq.trans h3.symm⟩

private theorem sectionIntegral_univ (R : Rectangle d)
    (f : ProductPoint d → ℝ) (x : ProductPoint d)
    (hf : IntegrableOn f (productRectangle R) volume) :
    Integrable (sectionInput Finset.univ f x) (sectionMeasure R Finset.univ) ∧
    sectionIntegral R Finset.univ f x = ∫ y in productRectangle R, f y := by
  let e : (Finset.univ : Finset (Fin m)) ≃ Fin m :=
    Equiv.subtypeUnivEquiv Finset.mem_univ
  let E := MeasurableEquiv.piCongrLeft (fun i : Fin m => Fin (d i) → ℝ) e
  let (i : Fin m) : IsFiniteMeasure (coordMeasure R i) := finite_coordMeasure R i
  have hE : MeasurePreserving E (sectionMeasure R Finset.univ)
      (volume.restrict (productRectangle R)) := by
    rw [restrict_volume_productRectangle]
    exact measurePreserving_piCongrLeft (coordMeasure R) e
  have hupdate :
      sectionInput Finset.univ f x = f ∘ E := by
    funext y
    apply congrArg f
    funext i
    rw [Function.updateFinset_univ_apply]
    exact (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun i : Fin m => Fin (d i) → ℝ) e y
      ⟨i, Finset.mem_univ i⟩).symm
  refine ⟨by rw [hupdate]; exact (hE.integrable_comp_emb E.measurableEmbedding).2 hf, ?_⟩
  unfold sectionIntegral
  rw [hupdate]
  exact hE.integral_comp' f

private theorem foldr_average_eq_sectionIntegral (R : Rectangle d)
    (f : ProductPoint d → ℝ) (L : List (Fin m)) (hL : L.Nodup) (x : ProductPoint d)
    (hf : Integrable (sectionInput L.toFinset f x) (sectionMeasure R L.toFinset)) :
    L.foldr (fun i g => coordinateAverage i (R i) g) f x =
      if ∀ i ∈ L, x i ∈ R i then
        sectionIntegral R L.toFinset f x /
          ∏ i ∈ L.toFinset, volume.real (R i : Set (Fin (d i) → ℝ))
      else 0 := by
  induction L generalizing x with
  | nil => simp [sectionIntegral_empty]
  | cons i L ih =>
    obtain ⟨hi, hL'⟩ := List.nodup_cons.mp hL
    have hi' : i ∉ L.toFinset := by simpa using hi
    rw [List.toFinset_cons] at hf
    obtain ⟨hSlice, _, hInt⟩ := sectionIntegral_insert R f x L.toFinset i hi' hf
    by_cases hx : x i ∈ R i
    · rw [List.foldr_cons, coordinateAverage_of_mem i (R i) _ x hx]
      change (∫ y, L.foldr (fun j g => coordinateAverage j (R j) g) f
        (Function.update x i y) ∂coordMeasure R i) / volume.real (R i : Set (Fin (d i) → ℝ)) = _
      by_cases htail : ∀ j ∈ L, x j ∈ R j
      · have hall : ∀ j ∈ i :: L, x j ∈ R j := by
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hx
          · exact htail j hj
        have heq : (fun y => L.foldr (fun j g => coordinateAverage j (R j) g) f
            (Function.update x i y)) =ᵐ[coordMeasure R i]
            fun y => sectionIntegral R L.toFinset f (Function.update x i y) /
              ∏ j ∈ L.toFinset, volume.real (R j : Set (Fin (d j) → ℝ)) := by
          filter_upwards [hSlice] with y hy
          have htail' : ∀ j ∈ L, Function.update x i y j ∈ R j := by
            intro j hj
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            simpa only [Function.update_of_ne hji] using htail j hj
          rw [ih hL' _ hy, ite_eq_left htail']
        rw [integral_congr_ae heq, integral_div, ite_eq_left hall, List.toFinset_cons,
          Finset.prod_insert hi', hInt, div_div, mul_comm]
      · have hn : ¬ ∀ j ∈ i :: L, x j ∈ R j :=
          fun h => htail (fun j hj => h j (List.mem_cons_of_mem _ hj))
        have heq : (fun y => L.foldr (fun j g => coordinateAverage j (R j) g) f
            (Function.update x i y)) =ᵐ[coordMeasure R i] fun _ => 0 := by
          filter_upwards [hSlice] with y hy
          have htail' : ¬ ∀ j ∈ L, Function.update x i y j ∈ R j := by
            intro h
            apply htail
            intro j hj
            have hji : j ≠ i := fun h' => hi (h' ▸ hj)
            simpa only [Function.update_of_ne hji] using h j hj
          rw [ih hL' _ hy, ite_eq_right htail']
        rw [integral_congr_ae heq, integral_zero, zero_div, ite_eq_right hn]
    · have hn : ¬ ∀ j ∈ i :: L, x j ∈ R j := fun h => hx (h i (List.mem_cons_self))
      rw [List.foldr_cons, coordinateAverage_of_notMem i (R i) _ x hx, ite_eq_right hn]

/-- The composition of all coordinate averages is the indicator times the full
normalized rectangle integral for every integrable input on the rectangle. -/
public theorem fullAverage_eq_rectangle_integral (R : Rectangle d)
    (f : ProductPoint d → ℝ) (hf : IntegrableOn f (productRectangle R) volume) :
    fullAverage R f =
      (productRectangle R).indicator
        (fun _ => (∫ y in productRectangle R, f y) / volume.real (productRectangle R)) := by
  let L := (Finset.univ : Finset (Fin m)).sort (· ≤ ·)
  have hL : L.Nodup := Finset.sort_nodup _ _
  have hset : L.toFinset = Finset.univ := by simp [L]
  funext x
  have hu := sectionIntegral_univ R f x hf
  have h := foldr_average_eq_sectionIntegral R f L hL x (by rw [hset]; exact hu.1)
  rw [hset, hu.2, ← productRectangle_volume_real] at h
  have hmem : (∀ i ∈ L, x i ∈ R i) ↔ x ∈ productRectangle R := by
    change (∀ i ∈ L, x i ∈ R i) ↔ (∀ i, x i ∈ R i)
    simp [L]
  rw [fullAverage, partialAverage_eq_foldr]
  by_cases hx : x ∈ productRectangle R
  · simpa only [ite_eq_left (hmem.mpr hx), Set.indicator_of_mem hx, L] using h
  · simpa only [ite_eq_right (hx ∘ hmem.mp), Set.indicator_of_notMem hx, L] using h

private def selectedRectangle (Q T : Rectangle d) (A : Finset (Fin m)) : Rectangle d :=
  fun i => if i ∈ A then T i else Q i

private theorem sectionMeasure_congr (Q R : Rectangle d) (A : Finset (Fin m))
    (h : ∀ i ∈ A, Q i = R i) : sectionMeasure Q A = sectionMeasure R A := by
  unfold sectionMeasure
  congr 1
  funext j
  simp only [coordMeasure, h j j.2]

private theorem sectionMeasure_mono (Q R : Rectangle d) (A : Finset (Fin m))
    (h : ∀ i ∈ A, Q i ≤ R i) : sectionMeasure Q A ≤ sectionMeasure R A := by
  unfold sectionMeasure coordMeasure
  rw [← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi]
  exact Measure.restrict_mono (Set.pi_mono fun (j : A) _ => Box.coe_subset_coe.mpr (h j j.2)) le_rfl

private def sectionMean (Q : Rectangle d) (A : Finset (Fin m))
    (f : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ :=
  sectionIntegral Q A f x / ∏ j ∈ A, volume.real (Q j : Set (Fin (d j) → ℝ))

private theorem sectionMean_congr (Q R : Rectangle d) (A : Finset (Fin m))
    (f : ProductPoint d → ℝ) (x : ProductPoint d)
    (h : ∀ i ∈ A, Q i = R i) : sectionMean Q A f x = sectionMean R A f x := by
  have hvol : (∏ j ∈ A, volume.real (Q j : Set (Fin (d j) → ℝ))) =
      ∏ j ∈ A, volume.real (R j : Set (Fin (d j) → ℝ)) :=
    Finset.prod_congr rfl (fun j hj => by rw [h j hj])
  unfold sectionMean sectionIntegral
  rw [sectionMeasure_congr _ _ _ h, hvol]

private theorem sectionMean_insert (R : Rectangle d) (A : Finset (Fin m))
    (i : Fin m) (hi : i ∉ A)
    (f : ProductPoint d → ℝ) (x : ProductPoint d)
    (hf : Integrable (sectionInput (insert i A) f x) (sectionMeasure R (insert i A))) :
    Integrable (fun y => sectionMean R A f (Function.update x i y)) (coordMeasure R i) ∧
    sectionMean R (insert i A) f x =
      (∫ y, sectionMean R A f (Function.update x i y) ∂coordMeasure R i) /
        volume.real (R i : Set (Fin (d i) → ℝ)) := by
  obtain ⟨_, hi', hEq⟩ := sectionIntegral_insert R f x A i hi hf
  refine ⟨?_, ?_⟩
  · simpa only [sectionMean, div_eq_mul_inv] using hi'.mul_const
      (∏ j ∈ A, volume.real (R j : Set (Fin (d j) → ℝ)))⁻¹
  · simp only [sectionMean, hEq, integral_div, Finset.prod_insert hi, div_div, mul_comm]

private def signedSectionMeans (Q T : Rectangle d) (A : Finset (Fin m))
    (f : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ :=
  ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) *
    sectionMean (selectedRectangle Q T B) A f x

private theorem signedSectionMeans_integral (Q T : Rectangle d)
    (hT : ∀ i, T i ≤ Q i) (A : Finset (Fin m)) (i : Fin m) (hi : i ∉ A)
    (P : Box (Fin (d i))) (hP : P ≤ Q i)
    (f : ProductPoint d → ℝ) (x : ProductPoint d)
    (hf : Integrable (sectionInput (insert i A) f x) (sectionMeasure Q (insert i A))) :
    (∫ y, signedSectionMeans Q T A f (Function.update x i y)
      ∂volume.restrict (P : Set (Fin (d i) → ℝ))) /
      volume.real (P : Set (Fin (d i) → ℝ)) =
    ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card - B.card) *
      sectionMean (Function.update (selectedRectangle Q T B) i P) (insert i A) f x := by
  have hterm (B : Finset (Fin m)) :
      Integrable (fun y => sectionMean (selectedRectangle Q T B) A f (Function.update x i y))
        (volume.restrict (P : Set (Fin (d i) → ℝ))) ∧
      sectionMean (Function.update (selectedRectangle Q T B) i P) (insert i A) f x =
        (∫ y, sectionMean (selectedRectangle Q T B) A f (Function.update x i y)
          ∂volume.restrict (P : Set (Fin (d i) → ℝ))) /
          volume.real (P : Set (Fin (d i) → ℝ)) := by
    let R := Function.update (selectedRectangle Q T B) i P
    have hr : ∀ j ∈ insert i A, R j ≤ Q j := by
      intro j _
      by_cases hj : j = i
      · subst j
        simpa [R] using hP
      · simp only [R, Function.update_of_ne hj, selectedRectangle]
        split_ifs <;> simp [hT]
    have hlocal := hf.mono_measure (sectionMeasure_mono _ _ _ hr)
    obtain ⟨hI, hM⟩ := sectionMean_insert R A i hi f x hlocal
    have hagree : ∀ j ∈ A, R j = selectedRectangle Q T B j := by
      intro j hj
      have hji : j ≠ i := by
        rintro rfl
        exact hi hj
      exact Function.update_of_ne hji _ _
    have hh : ∀ y, sectionMean R A f (Function.update x i y) =
        sectionMean (selectedRectangle Q T B) A f (Function.update x i y) :=
      fun y => sectionMean_congr _ _ _ _ _ hagree
    have hfun := funext hh
    rw [hfun] at hI hM
    simpa only [R, coordMeasure, Function.update_self] using And.intro hI hM
  have hI (B : Finset (Fin m)) (_ : B ∈ A.powerset) :
      Integrable (fun y => (-1 : ℝ) ^ (A.card - B.card) *
        sectionMean (selectedRectangle Q T B) A f (Function.update x i y))
          (volume.restrict (P : Set (Fin (d i) → ℝ))) :=
    (hterm B).1.const_mul _
  unfold signedSectionMeans
  rw [integral_finsetSum _ hI, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro B _
  rw [(hterm B).2, integral_const_mul, mul_div_assoc]

private theorem foldr_difference_eq_signedSectionMeans
    (Q T : Rectangle d) (hT : ∀ i, T i ∈ Prepartition.splitCenter (Q i))
    (f : ProductPoint d → ℝ) (L : List (Fin m)) (hL : L.Nodup)
    (x : ProductPoint d) (hx : ∀ i ∈ L, x i ∈ T i)
    (hf : Integrable (sectionInput L.toFinset f x) (sectionMeasure Q L.toFinset)) :
    L.foldr (fun i g => coordinateDifference i (Q i) g) f x =
      signedSectionMeans Q T L.toFinset f x := by
  have hsub (i : Fin m) : T i ≤ Q i := (Prepartition.splitCenter (Q i)).le_of_mem (hT i)
  induction L generalizing x with
  | nil => simp [signedSectionMeans, sectionMean, sectionIntegral_empty]
  | cons i L ih =>
    obtain ⟨hi, hL'⟩ := List.nodup_cons.mp hL
    let A := L.toFinset
    have hi' : i ∉ A := by simpa [A] using hi
    have hx' : ∀ j ∈ L, x j ∈ T j := fun j hj => hx j (List.mem_cons_of_mem _ hj)
    have hxT : x i ∈ T i := hx i List.mem_cons_self
    rw [List.toFinset_cons] at hf ⊢
    obtain ⟨hSlice, _, _⟩ := sectionIntegral_insert Q f x A i hi' hf
    have htail : (fun y => L.foldr (fun j g => coordinateDifference j (Q j) g) f
        (Function.update x i y)) =ᵐ[coordMeasure Q i]
        fun y => signedSectionMeans Q T A f (Function.update x i y) := by
      filter_upwards [hSlice] with y hy
      apply ih hL' _ ?_ hy
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simpa only [Function.update_of_ne hji] using hx' j hj
    have htailT : (fun y => L.foldr (fun j g => coordinateDifference j (Q j) g) f
        (Function.update x i y)) =ᵐ[coordMeasure T i]
        fun y => signedSectionMeans Q T A f (Function.update x i y) :=
      ae_mono (Measure.restrict_mono (Box.coe_subset_coe.mpr (hsub i)) le_rfl) htail
    rw [List.foldr_cons, coordinateDifference, cubeDifference_apply_child (hT i) _ hxT]
    change ((∫ y, L.foldr (fun j g => coordinateDifference j (Q j) g) f
        (Function.update x i y) ∂coordMeasure T i) / volume.real (T i : Set (Fin (d i) → ℝ))) -
      ((∫ y, L.foldr (fun j g => coordinateDifference j (Q j) g) f
        (Function.update x i y) ∂coordMeasure Q i) / volume.real (Q i : Set (Fin (d i) → ℝ))) = _
    rw [integral_congr_ae htailT, integral_congr_ae htail]
    change ((∫ y, signedSectionMeans Q T A f (Function.update x i y)
        ∂volume.restrict (T i : Set (Fin (d i) → ℝ))) / volume.real (T i : Set (Fin (d i) → ℝ))) -
      ((∫ y, signedSectionMeans Q T A f (Function.update x i y)
        ∂volume.restrict (Q i : Set (Fin (d i) → ℝ))) / volume.real (Q i : Set (Fin (d i) → ℝ))) = _
    rw [signedSectionMeans_integral Q T hsub A i hi' (T i) (hsub i) f x hf,
      signedSectionMeans_integral Q T hsub A i hi' (Q i) le_rfl f x hf,
      ← Finset.sum_sub_distrib]
    unfold signedSectionMeans
    rw [Finset.sum_powerset_insert hi', ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro B hB
    have hBA := Finset.mem_powerset.mp hB
    have hiB : i ∉ B := fun h => hi' (hBA h)
    have hcard := Finset.card_le_card hBA
    have hparent : (insert i A).card - B.card = A.card - B.card + 1 := by
      rw [Finset.card_insert_of_notMem hi']
      omega
    have hchild : (insert i A).card - (insert i B).card = A.card - B.card := by
      rw [Finset.card_insert_of_notMem hi', Finset.card_insert_of_notMem hiB]
      omega
    have hQ : Function.update (selectedRectangle Q T B) i (Q i) =
        selectedRectangle Q T B := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [selectedRectangle, hiB]
      · simp [Function.update_of_ne hji]
    have hT' : Function.update (selectedRectangle Q T B) i (T i) =
        selectedRectangle Q T (insert i B) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [selectedRectangle]
      · simp [selectedRectangle, hji]
    rw [hQ, hT', hparent, hchild, pow_succ]
    ring

private theorem fullDifference_eq_signedSectionMeans (Q T : Rectangle d)
    (hT : ∀ i, T i ∈ Prepartition.splitCenter (Q i))
    (f : ProductPoint d → ℝ) (hf : IntegrableOn f (productRectangle Q) volume)
    (x : ProductPoint d) (hx : x ∈ productRectangle T) :
    fullDifference Q f x =
      signedSectionMeans Q T Finset.univ f x := by
  let L := (Finset.univ : Finset (Fin m)).sort (· ≤ ·)
  have hL : L.Nodup := Finset.sort_nodup _ _
  have hset : L.toFinset = Finset.univ := by simp [L]
  have h := foldr_difference_eq_signedSectionMeans Q T hT f L hL x
    (fun j _ => hx j) (by rw [hset]; exact (sectionIntegral_univ Q f x hf).1)
  rw [hset] at h
  rw [fullDifference, partialDifference_eq_foldr]
  exact h

/-- The composed difference depends only on the integrals over its product
children. Averaging the input over those children leaves the difference unchanged. -/
public theorem fullDifference_eq_leafAverage_of_integrableOn (Q : Rectangle d)
    (f : ProductPoint d → ℝ) (hf : IntegrableOn f (productRectangle Q) volume) :
    fullDifference Q f = fullDifference Q (leafAverage Q (fun _ => 1) f) := by
  let g := leafAverage Q (fun _ => 1) f
  have hg : IntegrableOn g (productRectangle Q) volume :=
    integrableOn_productLeafConstant Q (fun _ => 1) g
      (productLeafConstant_leafAverage Q (fun _ => 1) f)
  funext x
  change fullDifference Q f x = fullDifference Q g x
  by_cases hx : x ∈ productRectangle Q
  · obtain ⟨T, hT, hxT⟩ := productLeaves_cover Q (fun _ => 1) x hx
    have hChild (i : Fin m) : T i ∈ Prepartition.splitCenter (Q i) := by
      have hi := Fintype.mem_piFinset.mp hT i
      simpa [leaves, level] using hi
    rw [fullDifference_eq_signedSectionMeans Q T hChild f hf x hxT,
      fullDifference_eq_signedSectionMeans Q T hChild g hg x hxT]
    unfold signedSectionMeans
    apply Finset.sum_congr rfl
    intro B _
    congr 1
    let R := selectedRectangle Q T B
    have hR : R ∈ productDescendants Q (fun _ => 1) := by
      have hQ : Q ∈ productInterior Q (fun _ => 1) := by
        apply Fintype.mem_piFinset.mpr
        intro i
        exact mem_interior.mpr ⟨0, Nat.zero_lt_succ _, by simp [level_zero]⟩
      apply differenceRectangles_mem_descendants Q (fun _ => 1) B Q R hQ
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases hi : i ∈ B
      · simpa only [R, selectedRectangle, ite_eq_left hi, Prepartition.mem_boxes] using hChild i
      · simp [R, selectedRectangle, hi]
    have hsub (i : Fin m) : R i ≤ Q i := by
      by_cases hi : i ∈ B
      · simpa only [R, selectedRectangle, ite_eq_left hi] using
          (Prepartition.splitCenter (Q i)).le_of_mem (hChild i)
      · simp [R, selectedRectangle, hi]
    have hsub' : productRectangle R ⊆ productRectangle Q :=
      fun _ hz i => (Box.coe_subset_coe.mpr (hsub i)) (hz i)
    have hfR := hf.mono_set hsub'
    have hgR := hg.mono_set hsub'
    unfold sectionMean
    change sectionIntegral R Finset.univ f x / _ = sectionIntegral R Finset.univ g x / _
    rw [(sectionIntegral_univ R f x hfR).2, (sectionIntegral_univ R g x hgR).2]
    rw [integral_leafAverage_descendant Q (fun _ => 1) R hR f hf]
  · rw [fullDifference_eq_zero_of_notMem Q f x hx, fullDifference_eq_zero_of_notMem Q g x hx]

private theorem groupedNeg_preservesVolume :
    MeasurePreserving (Neg.neg : ProductPoint d → ProductPoint d) volume volume :=
  volume_preserving_pi (f := fun _ => Neg.neg) fun _ => Measure.measurePreserving_neg volume

private theorem neg_mem_reflectedRectangle (R : Rectangle d) (x : ProductPoint d) :
    -x ∈ productRectangle (reflectRect R) ↔ x ∈ productRectangleIco R := by
  simp only [productRectangle, productRectangleIco, Set.mem_ofPred_eq, reflectRect,
    Box.mem_coe, mem_reflectBox_iff, Pi.neg_apply, neg_neg]

/-- The full half-open coordinate average is the supported normalized
rectangle integral for every input integrable on the rectangle. -/
public theorem fullAverageIco_eq_rectangle_integral (R : Rectangle d)
    (f : ProductPoint d → ℝ) (hf : IntegrableOn f (productRectangleIco R) volume) :
    fullAverageIco R f = (productRectangleIco R).indicator
      (fun _ => (∫ y in productRectangleIco R, f y) / volume.real (productRectangleIco R)) := by
  let g : ProductPoint d → ℝ := fun y => f (-y)
  have hmp : MeasurePreserving (Neg.neg : ProductPoint d → ProductPoint d) volume volume :=
    groupedNeg_preservesVolume
  have hm : MeasurableEmbedding (Neg.neg : ProductPoint d → ProductPoint d) :=
    (MeasurableEquiv.neg (ProductPoint d)).measurableEmbedding
  have hpre : Neg.neg ⁻¹' productRectangle (reflectRect R) = productRectangleIco R :=
    Set.ext (neg_mem_reflectedRectangle R)
  have hpre' : Neg.neg ⁻¹' productRectangleIco R = productRectangle (reflectRect R) := by
    ext x
    change -x ∈ productRectangleIco R ↔ x ∈ productRectangle (reflectRect R)
    simpa only [neg_neg] using (neg_mem_reflectedRectangle R (-x)).symm
  have hg : IntegrableOn g (productRectangle (reflectRect R)) volume := by
    rw [← hpre']
    exact (hmp.integrableOn_comp_preimage hm (f := f) (s := productRectangleIco R)).2 hf
  have hμ : volume (productRectangle (reflectRect R)) = volume (productRectangleIco R) := by
    calc
      _ = (Measure.map Neg.neg volume) (productRectangle (reflectRect R)) := by rw [hmp.map_eq]
      _ = _ := by rw [hm.map_apply, hpre]
  have hInt : (∫ y in productRectangle (reflectRect R), g y) =
      ∫ y in productRectangleIco R, f y := by
    have h := hmp.setIntegral_preimage_emb hm g (productRectangle (reflectRect R))
    simpa only [hpre, neg_neg, g] using h.symm
  funext x
  rw [fullAverageIco_reflect]
  change fullAverage (reflectRect R) g (-x) = _
  rw [fullAverage_eq_rectangle_integral (reflectRect R) g hg, hInt, Measure.real, Measure.real, hμ]
  by_cases hx : x ∈ productRectangleIco R
  · rw [indicator_of_mem ((neg_mem_reflectedRectangle R x).2 hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (hx ∘ (neg_mem_reflectedRectangle R x).1), indicator_of_notMem hx]

end

end Zygmund.HalfOpen.Projection
