module

public import Zygmund.DyadicGeometry.ProductClosure
public import Zygmund.DyadicGeometry.FiniteDifferenceAlgebra

/-! # Differences below the smallest scale

A function supported in the top rectangle and constant on the smallest product
cubes is constant in each coordinate on every smallest cube of that coordinate.
Hence its coordinate difference vanishes on such a cube and on every cube below it.
-/

@[expose] public section

open BoxIntegral MeasureTheory
open scoped BigOperators Classical

namespace Zygmund.Dyadic.Geometry

variable {m : ℕ} {d : Fin m → ℕ}

/-- On a smallest cube of one coordinate, a supported product step function is
constant in that coordinate. -/
theorem productLeafConstant_coordinate_slice
    (I : ∀ i, Box (Fin (d i))) (N : Fin m → ℕ)
    (f : ProductPoint d → ℝ) (hf : ProductLeafConstant I N f)
    (hs : ∀ x, x ∉ productRectangle I → f x = 0)
    (i : Fin m) (P : Box (Fin (d i))) (hP : P ∈ level (I i) (N i))
    (x : ProductPoint d) :
    ∀ y ∈ P, ∀ z ∈ P, f (Function.update x i y) = f (Function.update x i z) := by
  have hi : (productRectangle I).indicator f = f := Set.indicator_eq_self.mpr (by
    intro x hx
    by_contra hout
    exact hx (hs x hout))
  simpa only [hi] using productStep_coordinate_leafConstant I N f hf i x P hP

/-- Cancellation holds on the smallest cube itself and every cube below it. -/
theorem coordinateDifference_eq_zero_below_leaf
    (I : ∀ i, Box (Fin (d i))) (N : Fin m → ℕ)
    (f : ProductPoint d → ℝ) (hf : ProductLeafConstant I N f)
    (hs : ∀ x, x ∉ productRectangle I → f x = 0)
    (i : Fin m) (P Q : Box (Fin (d i))) (hP : P ∈ level (I i) (N i))
    (hQP : Q ≤ P) : coordinateDifference i Q f = 0 := by
  funext x
  rw [coordinateDifference_slice]
  have hconst : ∀ y ∈ Q, ∀ z ∈ Q,
      f (Function.update x i y) = f (Function.update x i z) := by
    intro y hy z hz
    exact productLeafConstant_coordinate_slice I N f hf hs i P hP x
      y (hQP hy) z (hQP hz)
  exact congrFun (DifferenceAlgebra.boxDifference_of_constant Q _ hconst) (x i)

end Zygmund.Dyadic.Geometry
