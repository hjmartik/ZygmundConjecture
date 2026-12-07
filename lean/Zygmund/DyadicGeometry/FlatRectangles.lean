module

public import Zygmund.DyadicGeometry.Flatten
public import Mathlib.Analysis.BoxIntegral.Partition.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Rectangles and integrals under coordinate flattening

A product of cube factors is listed as one axis-parallel box in Euclidean
coordinates. Its points are the flattened points of the product rectangle, so
the common rectangle `Zygmund.RectangleGeometry.rectangle` is this box, and
Lebesgue measure and integrals agree under the coordinate map.
-/

open BoxIntegral MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Dyadic.Geometry

open Zygmund.Dyadic.Specification

variable {m : ℕ} {d : Fin m → ℕ}

/-- The axis-parallel box obtained by listing the product corners. -/
noncomputable def flatProductBox (Q : ∀ i, Box (Fin (d i))) : Box (Fin (∑ i, d i)) where
  lower := flattenCoordinates d (fun i => (Q i).lower)
  upper := flattenCoordinates d (fun i => (Q i).upper)
  lower_lt_upper j := by
    obtain ⟨⟨i, k⟩, rfl⟩ := (finSigmaFinEquiv (n := d)).surjective j
    simpa only [flattenCoordinates_apply] using (Q i).lower_lt_upper k

theorem mem_flatProductBox (Q : ∀ i, Box (Fin (d i))) (x : ProductPoint d) :
    flattenCoordinates d x ∈ flatProductBox Q ↔ x ∈ productRectangle Q := by
  change _ ↔ ∀ i, x i ∈ Q i
  change (∀ j, flattenCoordinates d (fun i => (Q i).lower) j < flattenCoordinates d x j ∧
    flattenCoordinates d x j ≤ flattenCoordinates d (fun i => (Q i).upper) j) ↔ _
  constructor
  · intro h i k
    simpa only [flattenCoordinates_apply, Set.mem_Ioc] using h (finSigmaFinEquiv ⟨i, k⟩)
  · intro h j
    obtain ⟨⟨i, k⟩, rfl⟩ := (finSigmaFinEquiv (n := d)).surjective j
    simpa only [flattenCoordinates_apply, Set.mem_Ioc] using h i k

/-- The scalar-coordinate rectangle is the box formed from its listed corners. -/
theorem rectangle_eq_flatProductBox (Q : ∀ i, Box (Fin (d i))) :
    Zygmund.RectangleGeometry.rectangle Q =
      (flatProductBox Q : Set (Fin (∑ i, d i) → ℝ)) := by
  ext x
  obtain ⟨y, rfl⟩ := (flattenCoordinates d).surjective x
  apply Iff.trans _ (mem_flatProductBox Q y).symm
  simp only [Zygmund.RectangleGeometry.rectangle, Set.mem_ofPred_eq, productRectangle,
    flattenCoordinates_apply]
  rfl

theorem preimage_flatProductBox (Q : ∀ i, Box (Fin (d i))) :
    flattenCoordinates d ⁻¹' (flatProductBox Q : Set (Fin (∑ i, d i) → ℝ)) =
      productRectangle Q := by
  ext x
  exact mem_flatProductBox Q x

theorem volume_flatProductBox (Q : ∀ i, Box (Fin (d i))) :
    volume (flatProductBox Q : Set (Fin (∑ i, d i) → ℝ)) = volume (productRectangle Q) := by
  rw [← (volume_preserving_flattenCoordinates d).map_eq,
    MeasurableEquiv.map_apply, preimage_flatProductBox]

/-- Set integrals agree under the measure-preserving coordinate map. -/
theorem integral_flatProductBox (Q : ∀ i, Box (Fin (d i)))
    (f : (Fin (∑ i, d i) → ℝ) → ℝ) :
    (∫ x in productRectangle Q, f (flattenCoordinates d x)) =
      ∫ y in (flatProductBox Q : Set (Fin (∑ i, d i) → ℝ)), f y := by
  have h := (volume_preserving_flattenCoordinates d).restrict_preimage
    (flatProductBox Q).measurableSet_coe
  rw [preimage_flatProductBox] at h
  exact h.integral_comp' f

theorem average_flatProductBox (Q : ∀ i, Box (Fin (d i)))
    (f : (Fin (∑ i, d i) → ℝ) → ℝ) :
    (∫ x in productRectangle Q, f (flattenCoordinates d x)) / volume.real (productRectangle Q) =
      (∫ y in (flatProductBox Q : Set (Fin (∑ i, d i) → ℝ)), f y) /
        volume.real (flatProductBox Q : Set (Fin (∑ i, d i) → ℝ)) := by
  rw [integral_flatProductBox]
  congr 1
  exact congrArg ENNReal.toReal (volume_flatProductBox Q).symm

theorem memLp_comp_flattenCoordinates
    (f : (Fin (∑ i, d i) → ℝ) → ℝ) (p : ℝ≥0∞)
    (hf : MemLp f p volume) :
    MemLp (fun x => f (flattenCoordinates d x)) p volume :=
  hf.comp_measurePreserving (volume_preserving_flattenCoordinates d)

theorem eLpNorm_comp_flattenCoordinates
    (f : (Fin (∑ i, d i) → ℝ) → ℝ) (p : ℝ≥0∞)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => f (flattenCoordinates d x)) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf (volume_preserving_flattenCoordinates d)

end Zygmund.Dyadic.Geometry
