module

public import Zygmund.MartingaleProjection.HalfOpen.DifferenceAlgebra
public import Zygmund.MartingaleProjection.HalfOpen.L2Algebra
import Zygmund.DyadicGeometry.LeafAverages
import Zygmund.DyadicGeometry.RectangleIntegralDifferences
import Zygmund.DyadicGeometry.DifferenceStepFunctions
import Zygmund.MartingaleProjection.FiniteIndices
import Zygmund.Measures.Constants

open BoxIntegral MeasureTheory Set
open scoped Classical BigOperators

namespace Zygmund.HalfOpen.Projection

open Zygmund.Dyadic.Geometry Zygmund.Dyadic.Specification Zygmund.Dyadic.Projection
open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.HalfOpen.Measures

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

private theorem rawProductDifference_leafAverage (Q : Rectangle d) (f : ProductPoint d → ℝ)
    (hf : IntegrableOn f (productRectangle Q) volume) :
    rawProductDifference Q (leafAverage Q (fun _ => 1) f) = rawProductDifference Q f := by
  have hQ : Q ∈ productInterior Q (fun _ => 1) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_interior.mpr ⟨0, Nat.zero_lt_succ _, by simp [level_zero]⟩
  funext x
  unfold rawProductDifference
  apply Finset.sum_congr rfl
  intro A _
  congr 1
  apply Finset.sum_congr rfl
  intro R hR
  rw [integral_leafAverage_descendant Q (fun _ => 1) R
    (differenceRectangles_mem_descendants Q (fun _ => 1) A Q R hQ hR) f hf]

private theorem leafAverage_boundedMeasurable (Q : Rectangle d) (f : ProductPoint d → ℝ) :
    leafAverage Q (fun _ => 1) f ∈ boundedMeasurableFunctions d := by
  have hEq : (productRectangle Q).indicator (leafAverage Q (fun _ => 1) f) =
      leafAverage Q (fun _ => 1) f := by
    funext x
    by_cases hx : x ∈ productRectangle Q
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, leafAverage_eq_zero_of_notMem Q _ f x hx]
  have hLeaf := productLeafConstant_leafAverage Q (fun _ => 1) f
  refine ⟨?_, ?_⟩
  · rw [← hEq]
    exact measurable_product_localization Q _ _ hLeaf
  · rw [← hEq]
    exact bounded_product_localization Q _ _ hLeaf

/-- The signed rectangle-integral formula for the full coordinate difference
on inputs integrable on the indexing rectangle. -/
public theorem fullDifference_eq_rawProductDifference_of_integrableOn
    (Q : Rectangle d) (f : ProductPoint d → ℝ)
    (hf : IntegrableOn f (productRectangle Q) volume) :
    fullDifference Q f = rawProductDifference Q f := by
  let F : boundedMeasurableFunctions d :=
    ⟨leafAverage Q (fun _ => 1) f, leafAverage_boundedMeasurable Q f⟩
  rw [fullDifference_eq_leafAverage_of_integrableOn Q f hf]
  exact (fullDifference_eq_rawProductDifference Q F).trans
    (rawProductDifference_leafAverage Q f hf)

private theorem reflectedDifference_of_bounded (Q : Rectangle d)
    (F : boundedMeasurableFunctions d) :
    (fun x => fullDifferenceIco Q (fun y => F.1 (-y)) x) =
      fun x => rawProductDifference (reflectRect Q) F.1 (-x) := by
  funext x
  rw [fullDifferenceIco_reflect]
  simp only [neg_neg]
  exact congrFun (fullDifference_eq_rawProductDifference (reflectRect Q) F) (-x)

private theorem preserve_neg :
    MeasurePreserving (Neg.neg : ProductPoint d → ProductPoint d) volume volume :=
  volume_preserving_pi (f := fun _ => Neg.neg) fun _ => Measure.measurePreserving_neg volume

private theorem reflectedRectangle_preimage (Q : Rectangle d) :
    Neg.neg ⁻¹' productRectangle (reflectRect Q) = productRectangleIco Q := by
  ext x
  simp only [mem_preimage, productRectangle, productRectangleIco, mem_ofPred_eq,
    reflectRect, Pi.neg_apply, Box.mem_coe, mem_reflectBox_iff, neg_neg]

private theorem integrable_reflected (Q : Rectangle d) (f : ProductPoint d → ℝ)
    (hf : IntegrableOn f (productRectangleIco Q) volume) :
    IntegrableOn (fun x => f (-x)) (productRectangle (reflectRect Q)) volume := by
  have hn := preserve_neg (d := d)
  have he := (MeasurableEquiv.neg (ProductPoint d)).measurableEmbedding
  apply (hn.integrableOn_comp_preimage he).1
  rw [reflectedRectangle_preimage]
  have hcomp : (fun x => f (-x)) ∘ Neg.neg = f := by
    funext x
    change f (-(-x)) = f x
    rw [neg_neg]
  rwa [hcomp]

private theorem integrableOnIco_of_memLp {f : ProductPoint d → ℝ} (hf : MemLp f 2 volume)
    (Q : Rectangle d) : IntegrableOn f (productRectangleIco Q) volume := by
  have hfinite : volume (productRectangleIco Q) ≠ ⊤ := by
    rw [measure_congr (productRectangleIco_ae_eq Q)]
    exact (productRectangle_volume_lt_top Q).ne
  let : IsFiniteMeasure (volume.restrict (productRectangleIco Q)) :=
    isFiniteMeasure_restrict.mpr hfinite
  exact memLp_one_iff_integrable.mp ((hf.restrict _).mono_exponent (by norm_num))

private theorem fullDifferenceIco_bounded_replacement (Q : Rectangle d)
    (f : ProductPoint d → ℝ) (hf : IntegrableOn f (productRectangleIco Q) volume) :
    ∃ F : boundedMeasurableFunctions d, fullDifferenceIco Q f = fullDifferenceIco Q F.1 := by
  let Q' := reflectRect Q
  let f' : ProductPoint d → ℝ := fun x => f (-x)
  let F : boundedMeasurableFunctions d :=
    ⟨leafAverage Q' (fun _ => 1) f', leafAverage_boundedMeasurable Q' f'⟩
  let G : boundedMeasurableFunctions d := ⟨fun x => F.1 (-x),
    F.2.1.comp measurable_neg, by
      obtain ⟨C, hC, hb⟩ := F.2.2
      exact ⟨C, hC, fun x => hb (-x)⟩⟩
  refine ⟨G, ?_⟩
  funext x
  rw [fullDifferenceIco_reflect,
    fullDifference_eq_rawProductDifference_of_integrableOn _ _ (integrable_reflected Q f hf)]
  exact (congrFun (rawProductDifference_leafAverage Q' f' (integrable_reflected Q f hf))
    (-x)).symm.trans (congrFun (reflectedDifference_of_bounded Q F) x).symm

/-- The rectangular average of a difference is its restriction to the averaging
rectangle under entirely strict nesting, and zero in every other case. -/
public theorem fullAverageIco_difference_of_integrableOn (D : ∀ i, HalfOpenGrid (d i))
    (R Q : Rectangle d) (hR : R ∈ halfOpenGridRectangles D) (hQ : Q ∈ halfOpenGridRectangles D)
    (hd : ∀ i, 0 < d i) (f : ProductPoint d → ℝ)
    (hf : IntegrableOn f (productRectangleIco Q) volume) :
    fullAverageIco R (fullDifferenceIco Q f) =
      if ∀ i, cubeIco (R i) ⊂ cubeIco (Q i) then
        (productRectangleIco R).indicator (fullDifferenceIco Q f) else 0 := by
  obtain ⟨F, hF⟩ := fullDifferenceIco_bounded_replacement Q f hf
  rw [hF]
  exact fullAverageIco_difference D R Q hR hQ hd F

/-- A product difference has zero integral in each block, with all other blocks fixed. -/
public theorem integral_coordinate_fullDifferenceIco_of_integrableOn
    (D : ∀ i, HalfOpenGrid (d i)) (Q : Rectangle d) (hQ : Q ∈ halfOpenGridRectangles D)
    (f : ProductPoint d → ℝ) (hf : IntegrableOn f (productRectangleIco Q) volume)
    (i : Fin m) (hi : 0 < d i) (x : ProductPoint d) :
    (∫ y in cubeIco (Q i), fullDifferenceIco Q f (Function.update x i y)) = 0 := by
  obtain ⟨F, hF⟩ := fullDifferenceIco_bounded_replacement Q f hf
  rw [hF]
  exact integral_coordinate_fullDifferenceIco D Q hQ F i hi x

/-- Product differences compose to the original difference for equal indices,
and to zero for distinct indices. -/
public theorem fullDifferenceIco_comp_of_integrableOn (D : ∀ i, HalfOpenGrid (d i))
    (R Q : Rectangle d) (hR : R ∈ halfOpenGridRectangles D) (hQ : Q ∈ halfOpenGridRectangles D)
    (hd : ∀ i, 0 < d i) (f : ProductPoint d → ℝ)
    (hf : IntegrableOn f (productRectangleIco Q) volume) :
    fullDifferenceIco R (fullDifferenceIco Q f) =
      if R = Q then fullDifferenceIco Q f else 0 := by
  obtain ⟨F, hF⟩ := fullDifferenceIco_bounded_replacement Q f hf
  rw [hF]
  exact fullDifferenceIco_comp D R Q hR hQ hd F

/-- The half-open rectangle difference maps real L² to itself and is self-adjoint. -/
public theorem fullDifferenceIco_L2_selfAdjoint (Q : Rectangle d)
    (f g : ProductPoint d → ℝ) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    MemLp (fullDifferenceIco Q f) 2 volume ∧
    (∫ x, fullDifferenceIco Q f x * g x) =
      ∫ x, f x * fullDifferenceIco Q g x := by
  let f' : ProductPoint d → ℝ := fun x => f (-x)
  let g' : ProductPoint d → ℝ := fun x => g (-x)
  have hn := preserve_neg (d := d)
  have he := (MeasurableEquiv.neg (ProductPoint d)).measurableEmbedding
  have hR := rawProductDifference_L2_symmetric (reflectRect Q) f' g'
    (hf.comp_measurePreserving hn) (hg.comp_measurePreserving hn)
  have hexp (u : ProductPoint d → ℝ) (hu : MemLp u 2 volume) :
      fullDifferenceIco Q u = fun x => rawProductDifference (reflectRect Q)
        (fun y => u (-y)) (-x) := by
    funext x
    rw [fullDifferenceIco_reflect, fullDifference_eq_rawProductDifference_of_integrableOn _ _
      (integrable_reflected Q u (integrableOnIco_of_memLp hu Q))]
  rw [hexp f hf, hexp g hg]
  refine ⟨hR.1.comp_measurePreserving hn, ?_⟩
  have hleft := hn.integral_comp he (fun x => rawProductDifference (reflectRect Q) f' x * g' x)
  have hright := hn.integral_comp he (fun x => f' x * rawProductDifference (reflectRect Q) g' x)
  calc
    _ = ∫ x, rawProductDifference (reflectRect Q) f' x * g' x := by
      simpa only [f', g', neg_neg] using hleft
    _ = ∫ x, f' x * rawProductDifference (reflectRect Q) g' x := hR.2
    _ = _ := by simpa only [f', g', neg_neg] using hright.symm

/-- Distinct rectangle differences are orthogonal on real L². -/
public theorem fullDifferenceIco_L2_orthogonal (D : ∀ i, HalfOpenGrid (d i))
    (R Q : Rectangle d) (hR : R ∈ halfOpenGridRectangles D) (hQ : Q ∈ halfOpenGridRectangles D)
    (hd : ∀ i, 0 < d i) (hneq : R ≠ Q) (f g : ProductPoint d → ℝ)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, fullDifferenceIco R f x * fullDifferenceIco Q g x) = 0 := by
  have hdf := (fullDifferenceIco_L2_selfAdjoint R f f hf hf).1
  rw [← (fullDifferenceIco_L2_selfAdjoint Q _ g hdf hg).2,
    fullDifferenceIco_comp_of_integrableOn D Q R hQ hR hd f
      (integrableOnIco_of_memLp hf R), ite_eq_right hneq.symm]
  simp

end

end Zygmund.HalfOpen.Projection
