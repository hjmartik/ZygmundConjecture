module

public import Zygmund.Continuous.PrescribedCover
public import Zygmund.Slicing.Statements
public import Zygmund.FixedFamily.HalfOpen.Halo
public import Zygmund.FixedFamily.Exhaustion.StrongRange

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Applications

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange

/-- The two estimates in the sparse overlap, with constants chosen before the block
dimensions, the weight, the grids, the sparse family, η and q. -/
@[expose] public def UniformWeightedSparseOverlap : Prop :=
  ∀ (m N : ℕ), 2 ≤ m → ∀ s : ℝ, 1 < s → ∀ A : ℝ,
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
        WeightedOverlapBound d s A C c

/-- A positive strong power gives exponential integrability for every sparse
subfamily of open rectangles. The coefficient is the one in the passage from strong L^p to sparse overlap. -/
@[expose] public def StrongToSparseOpen : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)), IsLocallyFiniteMeasure μ →
    ∀ (E : Set (Rectangle d)) (β B : ℝ), 0 < β → 0 < B →
    FullStrongEstimate μ Continuous.openRectangle E β B →
    ∀ G ⊆ E, ∀ η : ℝ, 0 < η → η ≤ 1 → Continuous.OpenSparse μ η G →
      Continuous.ExponentialOverlap μ G β
        (1 / 2 * (Real.exp 1 * B) ^ (-1 / β)) (Real.exp 1 + 1) η

/-- The full Lebesgue L² bound gives the finite-union halo of every subfamily.
The uniform converse transfers failure of any smaller strong power γ to
failure of the larger sparse exponential power 1/γ. -/
@[expose] public def SparseToStrongOpenVolume : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    let F := Continuous.scaleRectangles (d := d) {s | ∀ i, 0 < s i}
    ∃ K : ℝ, 0 < K ∧ StrongBound volume Continuous.openRectangle F 2 K ∧
      (∀ E ⊆ F, HaloEstimate volume Continuous.openRectangle E (4 * K ^ 2)) ∧
      (∀ γ c C : ℝ, 0 < γ → 0 < c → 0 < C → ∃ B : ℝ, 0 < B ∧
        ∀ E ⊆ F, HalfSparseExponential volume Continuous.openRectangle E γ c C →
          FullStrongEstimate volume Continuous.openRectangle E γ B)

end Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Applications
