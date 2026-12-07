module

public import Zygmund.Counting.FiniteFamilies.Definitions

open MeasureTheory
open scoped ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies.LabelCounting

@[expose] public section

namespace Zygmund.HalfOpen.RectangularShadow

variable {m : ℕ} {d : Fin m → ℕ}

/-- The points of `F ∩ J` where the density in the `i`th fibre of `J` is
at most four times the density in the corresponding fibre of `Q`. -/
def fibreDensityGood (w : Point d → ℝ) (Q J : Rectangle d)
    (F : Set (Point d)) (i : Fin m) : Set (Point d) :=
  {x | x ∈ F ∧ x ∈ rectangle J ∧
    cubeAverage (fibreMeasure w i x) (fibreSet F i x) (J i) ≤
      4 * cubeAverage (fibreMeasure w i x) (fibreSet F i x) (Q i)}

/-- The union over the family of the sets where every coordinate comparison holds. -/
def densityGoodSet (w : Point d → ℝ) (Q : Rectangle d)
    (F : Set (Point d)) (𝒥 : Set (Rectangle d)) : Set (Point d) :=
  {x | x ∈ F ∧ ∃ J ∈ 𝒥, x ∈ rectangle J ∧ ∀ i,
    cubeAverage (fibreMeasure w i x) (fibreSet F i x) (J i) ≤
      4 * cubeAverage (fibreMeasure w i x) (fibreSet F i x) (Q i)}

/-- Upper comparison on the top cube of each coordinate fibre. -/
def TopFibreComparison (w : Point d → ℝ) (Q : Rectangle d) (B δ : ℝ) : Prop :=
  ∀ i, ∀ᵐ x ∂(volume.restrict (rectangle Q)),
    let ν := fibreMeasure w i x
    0 < ν (Q i) ∧ ν (Q i) ≠ ⊤ ∧
    ∀ H : Set (Fin (d i) → ℝ), MeasurableSet H → H ⊆ (Q i : Set (Fin (d i) → ℝ)) →
      ν H ≤ ENNReal.ofReal B * (volume H / volume (Q i : Set (Fin (d i) → ℝ))) ^ δ * ν (Q i)

/-- The fibre densities on a rectangular shadow with the given one-fibre upper comparison. -/
def DensityShadow (d : Fin m → ℕ) : Prop :=
  1 ≤ m → (∀ i, 0 < d i) →
  ∀ (w : Point d → ℝ), IsWeight w →
  ∀ (D : ∀ i, CubeGrid (d i)) (Q : Rectangle d), Q ∈ gridRectangles D →
  ∀ (B δ : ℝ), 1 ≤ B → 0 < δ → δ ≤ 1 → TopFibreComparison w Q B δ →
  ∀ (F : Set (Point d)), NullMeasurableSet F volume → F ⊆ rectangle Q →
  ∀ 𝒥 : Set (Rectangle d), (∀ J ∈ 𝒥, J ∈ gridRectangles D ∧ rectangle J ⊆ rectangle Q) →
    weightedMeasure w (densityGoodSet w Q F 𝒥) ≤
      ENNReal.ofReal (4 * (m : ℝ) * B) *
        (volume (shadow 𝒥) / volume (rectangle Q)) ^ (δ / m) * weightedMeasure w F

end Zygmund.HalfOpen.RectangularShadow
