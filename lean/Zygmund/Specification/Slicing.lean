module

public import Zygmund.Specification.WeaklyIncomparable
public import Zygmund.Specification.FixedFamily

/-! # Selection and endpoints by slicing -/

open MeasureTheory Filter
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- The slice measure `dμ_t(x') = ϱ(x', t) dx'` on the first `m - 1` factors. -/
def sliceMeasure (w : Point d → ℝ) (t : Fin (d (Fin.last n)) → ℝ) :
    Measure (Point (fun i : Fin n => d i.castSucc)) :=
  weightedMeasure fun x' => w (appendLastPoint x' t)

/-- The selected subfamily `G ⊆ F` is incomparable and Lebesgue half-sparse.
Every slice `G_t` is also half-sparse, and `sh(F_t) ⊆ {M_{𝒟′} 1_{sh(G_t)} ≥ 1/2}`,
where `𝒟′` is the product grid in the complementary coordinates. -/
def IsSliceSelection (D : ∀ i, HalfOpenGrid (d i)) (F G : Set (Rectangle d)) : Prop :=
  G ⊆ F ∧ Incomparable G ∧ SetSparse volume rectangleIco (1 / 2) G ∧
    ∀ t : Fin (d (Fin.last n)) → ℝ,
      SetSparse volume rectangleIco (1 / 2) (sliceFamilyIco G t) ∧
        setShadow rectangleIco (sliceFamilyIco F t) ⊆
          {x' | (2 : ℝ≥0∞)⁻¹ ≤ setAverageMaximal volume rectangleIco
            (halfOpenGridRectangles fun i : Fin n => D i.castSucc)
            ((setShadow rectangleIco (sliceFamilyIco G t)).indicator fun _ => (1 : ℝ)) x'}

/-- The Córdoba–Fefferman selection rule. Order the inclusion-maximal rectangles
by nonincreasing last side, breaking ties arbitrarily. Keep a rectangle when the
previously selected rectangles cover at most half its volume. -/
def ChosenBySliceSelection (F G : Set (Rectangle d)) : Prop :=
  ∃ (N : ℕ) (R : Fin N → Rectangle d) (kept : Finset (Fin N)),
    Function.Injective R ∧
    Set.range R = {I ∈ F | ∀ J ∈ F, rectangleIco I ⊆ rectangleIco J → I = J} ∧
    (∀ i j : Fin N, i < j → ∀ a : Fin (d (Fin.last n)),
      (R j (Fin.last n)).upper a - (R j (Fin.last n)).lower a ≤
        (R i (Fin.last n)).upper a - (R i (Fin.last n)).lower a) ∧
    (∀ j : Fin N, j ∈ kept ↔ volume (rectangleIco (R j) ∩ selectedPrefixShadow rectangleIco R kept j.val) ≤
      (1 / 2 : ℝ≥0∞) * volume (rectangleIco (R j))) ∧ G = R '' (kept : Set (Fin N))

/-- Córdoba–Fefferman selection for a finite dyadic family. An incomparable
half-sparse subfamily satisfies half-sparseness and the halo inclusion on every slice. -/
def OrderedSliceSelection : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ D : ∀ i, HalfOpenGrid (d i), 
    ∀ F : Set (Rectangle d), F.Finite → F ⊆ halfOpenGridRectangles D →
      ∃ G : Set (Rectangle d), IsSliceSelection D F G

/-- The greedy selection in decreasing order of last side satisfies `IsSliceSelection`. -/
def GreedySliceSelection : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ D : ∀ i, HalfOpenGrid (d i), 
    ∀ F : Set (Rectangle d), F.Finite → F ⊆ halfOpenGridRectangles D →
      ∃ G : Set (Rectangle d), ChosenBySliceSelection F G ∧ IsSliceSelection D F G

/-- Under a uniform rectangular weight bound on the complementary slices,
the selected slices are `2^{-s} A^{-1}`-sparse for the slice measure almost everywhere. -/
def SelectedSliceSparse : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
    ∀ D : ∀ i, HalfOpenGrid (d i), 
    ∀ w : Point d → ℝ, IsWeight w →
      SliceApBound s A w →
      ∀ F G : Set (Rectangle d), F.Finite → F ⊆ halfOpenGridRectangles D → ChosenBySliceSelection F G →
        ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
          SetSparse (sliceMeasure w t) rectangleIco ((2 : ℝ) ^ (-s) * A⁻¹)
            (sliceFamilyIco G t)

/-- The selected-slice estimate on one full-measure set of slices for all real `q ≥ 2`. -/
def SimultaneousSliceMomentBound {n : ℕ} {d : Fin (n + 1) → ℕ}
    (w : Point d → ℝ) (G : Set (Rectangle d)) (B β : ℝ) : Prop :=
  ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)), ∀ q : ℝ, 2 ≤ q →
    eLpNorm (setOverlap rectangleIco (sliceFamilyIco G t)) (ENNReal.ofReal q)
        (sliceMeasure w t) ≤
      ENNReal.ofReal (B * q ^ β) *
        sliceMeasure w t (setShadow rectangleIco (sliceFamilyIco G t)) ^ (1 / q)

/-- The selected slices are sparse for the slice measure. A uniform moment bound
on their overlaps gives the weighted endpoint estimate for the original dyadic family. -/
def SelectedSliceEndpoint : Prop :=
    SelectedSliceSparse ∧
    (∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, ∀ s A B β : ℝ, 1 < s → 0 < B → 0 ≤ β →
      ∃ C > (0 : ℝ), ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ D : ∀ i, HalfOpenGrid (d i), 
      ∀ w : Point d → ℝ, IsWeight w →
        SliceApBound s A w →
      ∀ E ⊆ halfOpenGridRectangles D,
        (∀ F ⊆ E, F.Finite → ∀ G : Set (Rectangle d), ChosenBySliceSelection F G →
          SimultaneousSliceMomentBound w G B β) →
        EndpointEstimate (weightedMeasure w) rectangleIco E β C)

/-- When the last coordinate is a singleton sign, each slice of an incomparable
subfamily is weakly incomparable in the complementary coordinates. -/
def WeakIncomparabilityOfSlices : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ E ⊆ halfOpenGridRectangles D,
      SignedWeaklyIncomparable E ({Fin.last n}ᶜ) →
      ∀ G ⊆ E, Incomparable G → ∀ t, WeaklyIncomparable (sliceFamilyIco G t)

/-- The weighted dyadic Zygmund endpoint. Either sign may be the singleton, and the weight is
controlled on slices perpendicular to that same coordinate. -/
def SingletonSignedEndpoint : Prop :=
  ∀ n N : ℕ, 2 ≤ n → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (j : Fin (n + 1)) (P : Set (Fin (n + 1))),
      (P = {j} ∨ Pᶜ = {j}) → ∀ E ⊆ halfOpenGridRectangles D, SignedWeaklyIncomparable E P →
      ∀ w : Point d → ℝ, IsWeight w → SliceApBoundAt j s A w →
        EndpointEstimate (weightedMeasure w) rectangleIco E (n - 1 : ℕ) C

/-- The dyadic Zygmund estimate by slicing. The last side is dependent. The distinguished free
coordinate, when present, has the opposite monotonicity to the others. -/
def DyadicGraphSlicingEndpoint : Prop :=
  ∀ n N : ℕ, 2 ≤ n → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (j : Fin (n + 1)) (Φ : (Fin n → ℤ) → ℤ),
      (∀ i : Fin n, (j = Fin.last n ∨ i.castSucc = j) → CoordinateMonotone Φ i) →
      (∀ i : Fin n, j ≠ Fin.last n → i.castSucc ≠ j → CoordinateAntitone Φ i) →
      ∀ w : Point d → ℝ, IsWeight w → SliceApBoundAt j s A w →
        EndpointEstimate (weightedMeasure w) rectangleIco (dyadicZygmundRectangles D Φ) (n - 1 : ℕ) C

/-- Exponential overlap for sparse dyadic families under the singleton slice-weight hypothesis. -/
def SingletonSignedSparseOverlap : Prop :=
  ∀ n N : ℕ, 2 ≤ n → ∀ s A : ℝ, 1 < s → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (j : Fin (n + 1)) (P : Set (Fin (n + 1))),
      (P = {j} ∨ Pᶜ = {j}) → ∀ E ⊆ halfOpenGridRectangles D, SignedWeaklyIncomparable E P →
      ∀ w : Point d → ℝ, IsWeight w → SliceApBoundAt j s A w →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
        SparseExponentialEstimate (weightedMeasure w) rectangleIco E η n c C

/-- The estimates after adjoining an independent side. The added factor is the whole final dyadic grid. -/
def IndependentFactorEndpoint : Prop :=
  ∀ n N : ℕ, 1 ≤ n → ∀ s A B β : ℝ, 1 < s → 0 < B → 0 ≤ β → ∃ C > (0 : ℝ),
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = N →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ E ⊆ halfOpenGridRectangles (fun i : Fin n => D i.castSucc),
      StrongEstimateUpToTwo E β B → ∀ w : Point d → ℝ, IsWeight w → SliceApBound s A w →
        EndpointEstimate (weightedMeasure w) rectangleIco
          (independentLastRectangles E (⋃ l, (D (Fin.last n)).cubes l)) β C

end

end Zygmund.Specification
