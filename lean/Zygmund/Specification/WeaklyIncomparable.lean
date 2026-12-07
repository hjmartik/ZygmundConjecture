module
public import Zygmund.Specification.Main.WeaklyIncomparable

public import Zygmund.Definitions.Dyadic
public import Zygmund.Definitions.Weights

/-! # Maximal and overlap estimates for weakly incomparable families -/

open MeasureTheory Filter
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Specification

/-- A strong estimate on the short range used as a hypothesis for transfer. -/
def StrongEstimateUpToTwo {m : ℕ} {d : Fin m → ℕ} (G : Set (Rectangle d)) (β B : ℝ) : Prop :=
  ∀ p : ℝ, 1 < p → p ≤ 2 → StrongBound volume rectangleIco G p (B * (p / (p - 1)) ^ β)

/-- The change of measure. A bound through p = 2 on a dyadic subfamily gives a
weighted bound with the same power for all finite p > 1. -/
def WeightedMaximalTransfer : Prop :=
  ∀ m N : ℕ, 1 ≤ m → ∀ s A β B : ℝ, 1 < s → 0 ≤ β → 0 < B →
    ∃ C > (0 : ℝ), ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      StrongEstimateUpToTwo G β B → ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
        StrongEstimate (weightedMeasure w) rectangleIco G β C

/-- The uniform weighted bounds from the Lebesgue maximal estimate. The strong estimate uses the weighted averages and weighted norm. -/
def WeightedWeaklyIncomparableMaximal : Prop :=
  ∀ m N : ℕ, 2 ≤ m → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
    WeaklyIncomparable G → ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      StrongEstimate (weightedMeasure w) rectangleIco G (m - 1 : ℕ) C

/-- The sparse overlap. Both the moment and exponential bounds are uniform in sparsity. -/
def WeaklyIncomparableOverlap : Prop :=
  ∀ m N : ℕ, 2 ≤ m → ∀ s A : ℝ, 1 < s → ∃ B c C : ℝ, 0 < B ∧ 0 < c ∧ 0 < C ∧
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
    WeaklyIncomparable G → ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
    ∀ η : ℝ, 0 < η → η ≤ 1 →
      SparseMomentEstimate (weightedMeasure w) rectangleIco G η (m - 1 : ℕ) B ∧
      SparseExponentialEstimate (weightedMeasure w) rectangleIco G η (m - 1 : ℕ) c C

/-- The sharpness in the sum graph and sharpness of sparse overlap under weak incomparability. A single sequence of finite, incomparable
families on the additive scale graph works for every exponent above the threshold. -/
def AdditiveGraphSparseSharpness : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ η : ℝ, 0 < η → η < 1 →
      ∃ G : ℕ → Finset (Rectangle d),
        (∀ N : ℕ, 2 ≤ N → (G N : Set (Rectangle d)) ⊆ dyadicZygmundRectangles D (fun k => ∑ i, k i) ∧
          Incomparable (G N : Set (Rectangle d)) ∧ SetSparse volume rectangleIco η (G N : Set (Rectangle d)) ∧
          volume (setShadow rectangleIco (G N : Set (Rectangle d))) = 1) ∧
        ∀ c ξ : ℝ, 0 < c → 1 / (n : ℝ) < ξ →
          Tendsto (fun N : ℕ => ∫⁻ x in setShadow rectangleIco (G N : Set (Rectangle d)),
            exp (ENNReal.ofReal c * setOverlap rectangleIco (G N : Set (Rectangle d)) x ^ ξ)) atTop (nhds ⊤)

end Zygmund.Specification
