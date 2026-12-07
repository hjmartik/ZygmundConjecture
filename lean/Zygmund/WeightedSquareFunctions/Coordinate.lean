module

public import Zygmund.DyadicGeometry.ProductIntegrability
public import Zygmund.DyadicGeometry.ProductIntegration
public import Zygmund.DyadicGeometry.ProductClosure
public import Zygmund.DyadicGeometry.ProductPartitions
public import Zygmund.DyadicGeometry.FiniteDifferenceAlgebra
public import Zygmund.WeightedSquareFunctions.OneCoordinate

/-! # The weighted square estimate in one product coordinate

Lift the one-coordinate estimate to integrals over the top rectangle. The input
conditions are imposed only there. This estimate is iterated in `Zygmund/WeightedSquareFunctions/Product.lean` to
obtain the product square-function inequality.

-/

open BoxIntegral MeasureTheory
open scoped BigOperators Classical

@[expose] public section

namespace Zygmund.Dyadic

open Geometry

variable {m : ℕ} {d : Fin m → ℕ}

private theorem update_mem_root (I : ∀ i, Box (Fin (d i)))
    {x : ProductPoint d} (hx : x ∈ productRectangle I) (j : Fin m)
    {y : Fin (d j) → ℝ} (hy : y ∈ I j) :
    Function.update x j y ∈ productRectangle I := by
  apply (mem_productRectangle I _).mpr
  intro i
  by_cases hij : i = j
  · subst i
    simpa using hy
  · simpa [hij] using (mem_productRectangle I x).mp hx i

private theorem product_leaf_slice (I : ∀ i, Box (Fin (d i)))
    (N : Fin m → ℕ) (f : ProductPoint d → ℝ) (hf : ProductLeafConstant I N f)
    (j : Fin m) {x : ProductPoint d} (hx : x ∈ productRectangle I) :
    ∀ Q ∈ leaves (I j) (N j), ∀ y ∈ Q, ∀ z ∈ Q,
      f (Function.update x j y) = f (Function.update x j z) := by
  intro Q hQ y hy z hz
  have hyI := (level (I j) (N j)).le_of_mem hQ hy
  have hzI := (level (I j) (N j)).le_of_mem hQ hz
  have h := productStep_coordinate_leafConstant I N f hf j x Q hQ y hy z hz
  simpa only [Set.indicator_of_mem (update_mem_root I hx j hyI),
    Set.indicator_of_mem (update_mem_root I hx j hzI)] using h

private theorem coordinateDifference_zero_off_parent (j : Fin m)
    (Q : Box (Fin (d j))) (f : ProductPoint d → ℝ) (x : ProductPoint d)
    (hx : x j ∉ Q) : coordinateDifference j Q f x = 0 := by
  rw [coordinateDifference_slice]
  exact DifferenceAlgebra.boxDifference_eq_zero_of_notMem Q _ hx

/-- On a fibre in coordinate `j`, the energy integral over `I^j` is the
one-coordinate energy integral over the cube `Q`. -/
private theorem coordinate_energy_slice_integral
    (I : ∀ i, Box (Fin (d i))) (j : Fin m) (Q : Box (Fin (d j)))
    (hQI : Q ≤ I j) (u v : ProductPoint d → ℝ) (p : ℝ) (x : ProductPoint d) :
    (∫ y in (I j : Set (Fin (d j) → ℝ)),
      (coordinateDifference j Q u (Function.update x j y)) ^ 2 /
        Real.rpow (coordinateAverage j Q v (Function.update x j y)) (2 - p)) =
    ∫ y in (Q : Set (Fin (d j) → ℝ)),
      (cubeDifference Q (fun z => u (Function.update x j z)) y) ^ 2 /
        Real.rpow ((∫ z in (Q : Set (Fin (d j) → ℝ)), v (Function.update x j z)) /
          volume.real (Q : Set (Fin (d j) → ℝ))) (2 - p) := by
  calc
    _ = ∫ y in (Q : Set (Fin (d j) → ℝ)),
        (coordinateDifference j Q u (Function.update x j y)) ^ 2 /
          Real.rpow (coordinateAverage j Q v (Function.update x j y)) (2 - p) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (I j).measurableSet_coe hQI
      intro y hy
      have hyQ0 : y ∉ Q := hy.2
      have hyQ : (Function.update x j y) j ∉ Q := by
        simpa only [Function.update_self] using hyQ0
      rw [coordinateDifference_zero_off_parent j Q u _ hyQ]
      simp
    _ = _ := by
      apply setIntegral_congr_fun Q.measurableSet_coe
      intro y hy
      simp only [coordinateDifference_slice, coordinateAverage, Function.update_self,
        Function.update_idem, cubeAverage, cubeMean, Set.indicator_of_mem hy]

private theorem quotient_leaf_constant (I : ∀ i, Box (Fin (d i)))
    (N : Fin m → ℕ) (u v : ProductPoint d → ℝ) (p : ℝ)
    (hu : ProductLeafConstant I N u) (hv : ProductLeafConstant I N v) :
    ProductLeafConstant I N (fun x => (u x) ^ 2 / Real.rpow (v x) (2 - p)) := by
  intro Q hQ x hx y hy
  change (u x) ^ 2 / Real.rpow (v x) (2 - p) =
    (u y) ^ 2 / Real.rpow (v y) (2 - p)
  rw [hu Q hQ x hx y hy, hv Q hQ x hx y hy]

private theorem coordinateAverage_pos_on_parent
    (I : ∀ i, Box (Fin (d i))) (N : Fin m → ℕ)
    (v : ProductPoint d → ℝ) (hv : ProductLeafConstant I N v)
    (hvpos : ∀ x ∈ productRectangle I, 0 < v x)
    (j : Fin m) (Q : Box (Fin (d j))) (hQI : Q ≤ I j)
    (x : ProductPoint d) (hx : x ∈ productRectangle I) (hxQ : x j ∈ Q) :
    0 < coordinateAverage j Q v x := by
  have hvi := integrableOn_of_leafConstant (I j) (N j)
    (fun y => v (Function.update x j y)) (product_leaf_slice I N v hv j hx)
  have hpos : ∀ y ∈ Q, 0 < v (Function.update x j y) :=
    fun y hy => hvpos _ (update_mem_root I hx j (hQI hy))
  have hnonneg : 0 ≤ᵐ[volume.restrict (Q : Set (Fin (d j) → ℝ))]
      (fun y => v (Function.update x j y)) :=
    (ae_restrict_iff' Q.measurableSet_coe).mpr
      (Filter.Eventually.of_forall (fun y hy => (hpos y hy).le))
  have hsupp : Function.support (fun y => v (Function.update x j y)) ∩
      (Q : Set (Fin (d j) → ℝ)) = Q := by
    apply Set.inter_eq_right.mpr
    intro y hy
    exact ne_of_gt (hpos y hy)
  rw [coordinateAverage_of_mem j Q v x hxQ]
  apply div_pos ?_ (box_volume_pos Q)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg (hvi.mono_set hQI)).mpr
  rw [hsupp]
  exact (ENNReal.toReal_pos_iff.mp (box_volume_pos Q)).1

private theorem coordinate_energy_nonneg
    (I : ∀ i, Box (Fin (d i))) (N : Fin m → ℕ)
    (u v : ProductPoint d → ℝ) (p : ℝ) (hv : ProductLeafConstant I N v)
    (hvpos : ∀ x ∈ productRectangle I, 0 < v x)
    (j : Fin m) (Q : Box (Fin (d j))) (hQI : Q ≤ I j)
    (x : ProductPoint d) (hx : x ∈ productRectangle I) :
    0 ≤ (coordinateDifference j Q u x) ^ 2 /
      Real.rpow (coordinateAverage j Q v x) (2 - p) := by
  by_cases hxQ : x j ∈ Q
  · exact div_nonneg (sq_nonneg _)
      (Real.rpow_pos_of_pos (coordinateAverage_pos_on_parent I N v hv hvpos j Q hQI x hx hxQ)
        (2 - p)).le
  · rw [coordinateDifference_zero_off_parent j Q u x hxQ]
    simp

/-- The exact one-coordinate weighted square estimate, lifted to
integrals over the top rectangle. -/
theorem coordinate_weighted_square
    (I : ∀ i, Box (Fin (d i))) (N : Fin m → ℕ) (j : Fin m) (hd : 0 < d j)
    (u v : ProductPoint d → ℝ) (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hu : ProductLeafConstant I N u) (hv : ProductLeafConstant I N v)
    (hvpos : ∀ x ∈ productRectangle I, 0 < v x) :
    (∑ Q ∈ interior (I j) (N j), ∫ x in productRectangle I,
      (coordinateDifference j Q u x) ^ 2 / Real.rpow (coordinateAverage j Q v x) (2 - p)) ≤
      Real.rpow 2 ((d j : ℝ) * (2 - p)) * ((3 - p) / (p - 1)) *
        ∫ x in productRectangle I, (u x) ^ 2 / Real.rpow (v x) (2 - p) := by
  let E : Box (Fin (d j)) → ProductPoint d → ℝ := fun Q x =>
    (coordinateDifference j Q u x) ^ 2 / Real.rpow (coordinateAverage j Q v x) (2 - p)
  let H : ProductPoint d → ℝ := fun x => ∑ Q ∈ interior (I j) (N j), E Q x
  let K : ProductPoint d → ℝ := fun x => (u x) ^ 2 / Real.rpow (v x) (2 - p)
  let C : ℝ := Real.rpow 2 ((d j : ℝ) * (2 - p)) * ((3 - p) / (p - 1))
  have hE (Q : Box (Fin (d j))) (hQ : Q ∈ interior (I j) (N j)) :
      ProductLeafConstant I N (E Q) :=
    quotient_leaf_constant I N (coordinateDifference j Q u) (coordinateAverage j Q v) p
      (productLeafConstant_coordinateDifference hu j Q hQ)
      (productLeafConstant_coordinateAverage hv j Q
        (interior_subset_descendants (I j) (N j) hQ))
  have hH : ProductLeafConstant I N H := by
    intro P hP x hx y hy
    change (∑ Q ∈ interior (I j) (N j), E Q x) =
      ∑ Q ∈ interior (I j) (N j), E Q y
    exact Finset.sum_congr rfl (fun Q hQ => hE Q hQ P hP x hx y hy)
  have hK : ProductLeafConstant I N K := quotient_leaf_constant I N u v p hu hv
  have hH0 : ∀ x ∈ productRectangle I, 0 ≤ H x := by
    intro x hx
    change 0 ≤ ∑ Q ∈ interior (I j) (N j), E Q x
    apply Finset.sum_nonneg
    intro Q hQ
    exact coordinate_energy_nonneg I N u v p hv hvpos j Q
      (le_of_mem_descendants (interior_subset_descendants (I j) (N j) hQ)) x hx
  have hK0 : ∀ x ∈ productRectangle I, 0 ≤ K x := by
    intro x hx
    exact div_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos (hvpos x hx) (2 - p)).le
  have hC : 0 ≤ C :=
    mul_nonneg (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
      (div_nonneg (by linarith) (by linarith))
  -- On each fibre in coordinate `j`, apply the one-coordinate estimate
  -- (the weighted square-function estimate) to the restricted functions.
  have hslice : ∀ x ∈ productRectangle I,
      (∫ y in (I j : Set (Fin (d j) → ℝ)), H (Function.update x j y)) ≤
        C * (∫ y in (I j : Set (Fin (d j) → ℝ)), K (Function.update x j y)) := by
    intro x hx
    have hEi (Q : Box (Fin (d j))) (hQ : Q ∈ interior (I j) (N j)) :
        IntegrableOn (fun y => E Q (Function.update x j y))
          (I j : Set (Fin (d j) → ℝ)) volume :=
      integrableOn_of_leafConstant (I j) (N j) _
        (product_leaf_slice I N (E Q) (hE Q hQ) j hx)
    calc
      _ = ∑ Q ∈ interior (I j) (N j), ∫ y in (I j : Set (Fin (d j) → ℝ)),
          E Q (Function.update x j y) :=
        integral_finsetSum (interior (I j) (N j)) hEi
      _ = ∑ Q ∈ interior (I j) (N j), ∫ y in (Q : Set (Fin (d j) → ℝ)),
          (cubeDifference Q (fun z => u (Function.update x j z)) y) ^ 2 /
            Real.rpow ((∫ z in (Q : Set (Fin (d j) → ℝ)), v (Function.update x j z)) /
              volume.real (Q : Set (Fin (d j) → ℝ))) (2 - p) := by
        apply Finset.sum_congr rfl
        intro Q hQ
        exact coordinate_energy_slice_integral I j Q
          (le_of_mem_descendants (interior_subset_descendants (I j) (N j) hQ)) u v p x
      _ ≤ _ := weighted_square (d j) hd (I j) (N j)
        (fun y => u (Function.update x j y)) (fun y => v (Function.update x j y)) p hp hp2
        (product_leaf_slice I N u hu j hx) (product_leaf_slice I N v hv j hx)
        (fun y hy => hvpos _ (update_mem_root I hx j hy))
  -- Fubini: integrate the fibre estimates over the remaining coordinates.
  have h := integral_product_le_of_coordinate_le I N H K hH hK hH0 hK0 C hC j hslice
  have hsum : (∫ x in productRectangle I, H x) =
      ∑ Q ∈ interior (I j) (N j), ∫ x in productRectangle I, E Q x :=
    integral_finsetSum (interior (I j) (N j))
      (fun Q hQ => integrableOn_productLeafConstant I N (E Q) (hE Q hQ))
  rw [hsum] at h
  exact h

end Zygmund.Dyadic
