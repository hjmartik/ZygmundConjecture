module
public import Zygmund.Specification.Main.SignedDyadic

public import Zygmund.Specification.Counting

/-! # Dyadic maximal estimates under weak incomparability with signs -/

open MeasureTheory
open scoped BigOperators Classical ENNReal

@[expose] public section

namespace Zygmund.Specification

open _root_.Zygmund.Specification.LabelCounts

noncomputable section

/-- The distinct label count under weak incomparability with any choice of signs. -/
def SignedDistinctLabelBound : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ}, 2 ≤ m → ∀ (D : ∀ i, HalfOpenGrid (d i))
    (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ P : Set (Fin m), SignedWeaklyIncomparable E P → ∀ T : ℕ,
      pairwiseDistinctCount E T ≤ (T + 1) ^ m - T ^ m

/-- With both signs present, the width saves one further power of the budget. -/
def MixedSignWidthLabelBound : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ}, 2 ≤ m → ∀ (D : ∀ i, HalfOpenGrid (d i))
    (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ P : Set (Fin m), WeaklyIncomparableWithMixedSigns E P → ∀ T : ℕ,
      pairwiseWidthCount E T ≤ (2 * T + 1) ^ (m - 2)

/-- The weighted dyadic endpoint for any mixed pattern. -/
def WeightedMixedSignDyadicEndpoint : Prop :=
  ∀ m totalDim : ℕ, 2 ≤ m → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (w : Point d → ℝ), HasRectangularWeightBound s A w →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ P : Set (Fin m), WeaklyIncomparableWithMixedSigns E P →
      EndpointEstimate (weightedMeasure w) rectangleIco E (m - 2 : ℝ) C

/-- The weighted dyadic endpoint for an integer scale graph with at least one
nondecreasing free coordinate. -/
def WeightedMonotoneDyadicCountingEndpoint : Prop :=
  ∀ n totalDim : ℕ, 1 ≤ n → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (w : Point d → ℝ), HasRectangularWeightBound s A w →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (Φ : (Fin n → ℤ) → ℤ),
      (∀ i, CoordinateMonotone Φ i ∨ CoordinateAntitone Φ i) →
      (∃ i, CoordinateMonotone Φ i) →
      EndpointEstimate (weightedMeasure w) rectangleIco (dyadicZygmundRectangles D Φ) (n - 1 : ℝ) C

/-- The integer scale map enclosing the volume-one dyadic family. -/
def volumeOneScaleMap {n : ℕ} (d : Fin (n + 1) → ℕ) (k : Fin n → ℤ) : ℤ :=
  ⌊-(∑ i : Fin n, (d i.castSucc : ℝ) * (k i : ℝ)) / (d (Fin.last n) : ℝ)⌋

/-- The graph with the volume-one scale relation, rounded down in the last coordinate. -/
def standardVolumeOneGraph {n : ℕ} (d : Fin (n + 1) → ℕ) : Set (Rectangle d) :=
  {R | ∃ k : Fin n → ℤ, ∀ i,
    R i ∈ standardDyadicCubes (d i) ((Fin.snoc k (volumeOneScaleMap d k) : Fin (n + 1) → ℤ) i)}

/-- The cube products of volume one, using open carriers. -/
def volumeOneOpenRectangles {m : ℕ} (d : Fin m → ℕ) : Set (Rectangle d) :=
  {R ∈ cubeRectangles d | volume (openRectangle R) = 1}

/-- Volume-one rectangles are incomparable and realize every mixed pattern.
Their endpoint lower bound also holds for the open family. -/
def VolumeOneRectangles : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    Incomparable (volumeOneDyadicRectangles d) ∧
    (∀ P : Set (Fin (n + 1)), IsMixedPattern P Pᶜ →
      FamilyRealizes (volumeOneDyadicRectangles d) P Pᶜ) ∧
    volumeOneDyadicRectangles d ⊆ standardVolumeOneGraph d ∧
    (∀ i, CoordinateAntitone (volumeOneScaleMap d) i) ∧
    (∀ R : Rectangle d, R ∈ volumeOneOpenRectangles d ↔
      ∃ s : Fin n → Set.Ioi (0 : ℝ),
        HasSides R (Fin.snoc (fun i => (s i : ℝ))
          ((∏ i : Fin n, (s i : ℝ) ^ d i.castSucc) ^ (-(1 : ℝ) / (d (Fin.last n) : ℝ))))) ∧
    (∀ α B : ℝ, 0 ≤ α → 0 < B →
      EndpointEstimate volume rectangleIco (volumeOneDyadicRectangles d) α B → (n : ℝ) ≤ α) ∧
    (∀ α B : ℝ, 0 ≤ α → 0 < B →
      EndpointEstimate volume openRectangle (volumeOneOpenRectangles d) α B → (n : ℝ) ≤ α)

/-- No smaller strong power works for an entire sign class. The mixed endpoint lower
bound is tested on the same class of dyadic grids and signs. -/
def SignedClassSharpPowers : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∀ P : Set (Fin m),
    (∀ β C : ℝ, 0 ≤ β → 0 < C →
      (∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)),
        E ⊆ halfOpenGridRectangles D → SignedWeaklyIncomparable E P →
        StrongEstimate volume rectangleIco E β C) → (m - 1 : ℝ) ≤ β) ∧
    (IsMixedPattern P Pᶜ → ∀ α C : ℝ, 0 ≤ α → 0 < C →
      (∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)),
        E ⊆ halfOpenGridRectangles D → SignedWeaklyIncomparable E P →
        EndpointEstimate volume rectangleIco E α C) → (m - 2 : ℝ) ≤ α)

/-- The ordinary weakly incomparable class has the full-grid endpoint power. -/
def OrdinaryDyadicEndpoint : Prop :=
  ∀ m totalDim : ℕ, 2 ≤ m → ∃ C > (0 : ℝ),
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)),
      E ⊆ halfOpenGridRectangles D → WeaklyIncomparable E →
      EndpointEstimate volume rectangleIco E (m - 1 : ℝ) C

end

end Zygmund.Specification
