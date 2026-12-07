module

public import Zygmund.Continuous.PrescribedCover
public import Zygmund.DyadicFamilies.Containment

/-! # Lower bounds on the monomial and coupled families

The four assertions concern Lebesgue measure. Each positive lower constant is chosen
using the total dimension before choosing block dimensions, exponents, grids or maps. -/

open MeasureTheory
open Zygmund.RectangleGeometry
open scoped BigOperators

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds

/-- The continuous family of real monomials has a Lebesgue lower bound of power k for k free sides. -/
def RealMonomialLower : Prop :=
  ∀ N : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ k : ℕ, 1 ≤ k → k < m → ∀ (a : Fin m → Fin m → ℝ) (p : ℝ), 1 < p →
      Continuous.NormLowerBound volume Continuous.openRectangle
        (Continuous.scaleRectangles (d := d) (Continuous.monomialScales k a))
        p (c * (p / (p - 1)) ^ k)

/-- The same lower bound in each product grid for the integer exponent equations for the monomial family. -/
def IntegerMonomialLower : Prop :=
  ∀ N : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ k : ℕ, 1 ≤ k → k < m →
    ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)) (p : ℝ), 1 < p →
      Continuous.NormLowerBound volume rectangle
        (_root_.Zygmund.DyadicFamilies.scaleRectangles D {u | ∀ j : Fin m, k ≤ (j : ℕ) →
          u j = ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), a j i * u i})
        p (c * (p / (p - 1)) ^ k)

/-- The sides `s,t` in the coupled family give the lower bound of the four-parameter successive monotone bounds. -/
def CoupledLower : Prop :=
  ∀ N : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi → ∀ p : ℝ, 1 < p →
        Continuous.NormLowerBound volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d) (Continuous.soriaScales phi chi))
          p (c * (p / (p - 1)) ^ 2)

/-- In the continuous estimates with an independent side the adjoined independent side is last in the public family. -/
def CoupledIndependentLower : Prop :=
  ∀ N : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi → ∀ p : ℝ, 1 < p →
        Continuous.NormLowerBound volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d)
            {s | Fin.init s ∈ Continuous.soriaScales phi chi ∧ 0 < s (Fin.last 4)})
          p (c * (p / (p - 1)) ^ 3)

end Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds
