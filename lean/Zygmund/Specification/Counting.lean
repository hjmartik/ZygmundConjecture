module
public import Zygmund.Specification.Main.Counting

public import Zygmund.Definitions.LabelCounts
public import Zygmund.Definitions.Weights
public import Zygmund.Specification.DyadicContainment

/-! # Comparison of label counts and their maximal estimates -/

open MeasureTheory
open scoped BigOperators Classical ENNReal

@[expose] public section

namespace Zygmund.Specification

open _root_.Zygmund.Specification.LabelCounts

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- A finite nonempty pairwise intersecting family in a dyadic product has a common point. -/
def FiniteRectanglesCommonPoint : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i))
    (H : Finset (Rectangle d)), H.Nonempty →
    (H : Set (Rectangle d)) ⊆ halfOpenGridRectangles D →
    (PairwiseIntersecting H ↔ ∃ x : Point d, ∀ R ∈ H, x ∈ rectangleIco R)

/-- A strict increase in a coordinate label comes from strict coordinate containment. -/
def StrictLabelsGiveContainment : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i))
    (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ T H r, AdmissiblePairwiseLabels E T H r →
      ∀ I ∈ H, ∀ J ∈ H, ∀ i, r i (I i) < r i (J i) → FactorSSubset I J i

/-- The label vectors inherit every excluded pattern of a dyadic family. -/
def LabelVectorsInheritExclusions : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i))
    (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ T H r, AdmissiblePairwiseLabels E T H r →
      ∀ Ppos Pneg : Set (Fin m), ExcludesContainmentPattern E Ppos Pneg →
        TuplesExclude (labelImage r H : Set (Fin m → Fin (T + 1))) Ppos Pneg

/-- Width is bounded by cardinality, while the coordinate sums partition the label
vectors into at most `m T + 1` incomparable sets. -/
def LabelCountComparison : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ}, 2 ≤ m → ∀ (D : ∀ i, HalfOpenGrid (d i))
    (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D → ∀ T : ℕ,
      pairwiseWidthCount E T ≤ pairwiseDistinctCount E T ∧
      pairwiseDistinctCount E T ≤ (m * T + 1) * pairwiseWidthCount E T ∧
      pairwiseWidthCount E T ≤ (T + 1) ^ (m - 1)

/-- Comparing two label budgets costs at most the number of boxes needed to
partition the larger label box. -/
def LabelCountRescaling : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C > (0 : ℝ),
    ∀ {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)),
      E ⊆ halfOpenGridRectangles D → ∀ T L : ℝ, 0 ≤ T → T ≤ L →
      let factor := C * ((1 + L) / (1 + T)) ^ m
      (distinctCount E L : ℝ) ≤ factor * (distinctCount E T : ℝ) ∧
        (widthCount E L : ℝ) ≤ factor * (widthCount E T : ℝ)

/-- Incomparable labels are determined by their first coordinates on adjoining
an independent last side. -/
def IndependentSideWidthCount : Prop :=
  ∀ {n : ℕ} {d : Fin (n + 1) → ℕ}, 1 ≤ n → ∀ (D : ∀ i, HalfOpenGrid (d i))
    (E : Set (Rectangle (fun i : Fin n => d i.castSucc))),
    E ⊆ halfOpenGridRectangles (fun i => D i.castSucc) →
    ∀ T : ℕ,
      pairwiseWidthCount (independentLastRectangles E (⋃ k, (D (Fin.last n)).cubes k)) T ≤
        pairwiseDistinctCount E T

/-- A count with a power and a logarithmic power at all nonnegative budgets. -/
def CountGrowth (N : ℝ → ℕ) (B β θ : ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → (N T : ℝ) ≤ B * (1 + T) ^ β * Real.log (Real.exp 1 + T) ^ θ

/-- The weighted full-grid endpoint with the classical number of logarithms. -/
def WeightedFullGridEndpoint : Prop :=
  ∀ m totalDim : ℕ, 2 ≤ m → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (w : Point d → ℝ), HasRectangularWeightBound s A w →
    ∀ D : ∀ i, HalfOpenGrid (d i),
      EndpointEstimate (weightedMeasure w) rectangleIco (halfOpenGridRectangles D) (m - 1 : ℝ) C

end

end Zygmund.Specification
