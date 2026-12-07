module

public import Zygmund.FixedFamily.Definitions
public import Zygmund.Weights.Specification.Statements

/-!
# Selection and the endpoint estimate on slices

The Córdoba–Fefferman selection is made on half-open rectangles. For a
locally integrable density positive almost everywhere, overlap bounds on the
selected slices give the weighted endpoint estimate.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.SingletonSlices

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.FixedFamily

noncomputable section

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- The slice measure `dμ_t(x') = ϱ(x', t) dx'` on the first `m - 1` factors. -/
def sliceMeasure (w : Point d → ℝ) (t : Fin (d (Fin.last n)) → ℝ) :
    Measure (Point (fun i : Fin n => d i.castSucc)) :=
  Weighted.weightedMeasure fun x' => w (appendLastPoint x' t)

/-- The conclusions of the Córdoba–Fefferman selection for `G ⊆ F`:
`G` is incomparable and `1/2`-sparse for Lebesgue measure, and for every `t` the slice `G_t`
is `1/2`-sparse for Lebesgue measure and satisfies the halo containment
`sh(F_t) ⊆ {M_{𝒟'} 1_{sh(G_t)} ≥ 1/2}`, where `𝒟'` consists of the
products of cubes of the first `m - 1` grids. -/
def IsSliceSelection (D : ∀ i, CubeGrid (d i)) (F G : Set (Rectangle d)) : Prop :=
  G ⊆ F ∧ Incomparable G ∧ SetSparse volume rectangleIco (1 / 2) G ∧
    ∀ t : Fin (d (Fin.last n)) → ℝ,
      SetSparse volume rectangleIco (1 / 2) (sliceFamilyIco G t) ∧
        setShadow rectangleIco (sliceFamilyIco F t) ⊆
          {x' | (2 : ℝ≥0∞)⁻¹ ≤ setAverageMaximal volume rectangleIco
            (gridRectangles fun i : Fin n => D i.castSucc)
            ((setShadow rectangleIco (sliceFamilyIco G t)).indicator fun _ => (1 : ℝ)) x'}

/-- **Córdoba–Fefferman selection**. Let `m ≥ 2` and let `F` be a finite
family of half-open dyadic rectangles. There is `G ⊆ F` with the conclusions of the lemma:
incomparable, `1/2`-sparse, with `1/2`-sparse slices and the halo containment
on each slice. -/
def OrderedSliceSelection : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ D : ∀ i, CubeGrid (d i), (∀ i, IcoGrid (D i)) →
    ∀ F : Set (Rectangle d), F.Finite → F ⊆ gridRectangles D →
      ∃ G : Set (Rectangle d), IsSliceSelection D F G

/-- **Weighted sparseness of the selected slices.** Under the uniform
rectangular weight condition on complementary slices with
`j = m`, every family `G` with the conclusions of the Córdoba–Fefferman selection has slices `G_t` that are
`η`-sparse for `μ_t`, `η = 2^{-s} A^{-1}`, for almost every `t`. -/
def SelectedSliceSparse : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
    ∀ D : ∀ i, CubeGrid (d i), (∀ i, IcoGrid (D i)) →
    ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      SliceApBound s A w →
      ∀ F G : Set (Rectangle d), F ⊆ gridRectangles D → IsSliceSelection D F G →
        ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
          SetSparse (sliceMeasure w t) rectangleIco ((2 : ℝ) ^ (-s) * A⁻¹)
            (sliceFamilyIco G t)

/-- The overlap moment estimate on selected slices:
`‖h_{G_t}‖_{L^q(μ_t)} ≤ B q^β μ_t(sh(G_t))^{1/q}` for `2 ≤ q < ∞`. For each `q` the bound
is required for almost every `t`; a bound holding for almost every `t` simultaneously for
all `q` implies it. -/
def SliceMomentBound (w : Point d → ℝ) (G : Set (Rectangle d)) (B β : ℝ) : Prop :=
  ∀ q : ℝ, 2 ≤ q → ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
    eLpNorm (setOverlap rectangleIco (sliceFamilyIco G t)) (ENNReal.ofReal q)
        (sliceMeasure w t) ≤
      ENNReal.ofReal (B * q ^ β) *
        sliceMeasure w t (setShadow rectangleIco (sliceFamilyIco G t)) ^ (1 / q)

/-- **Endpoint from overlap on the selected slices**. Let
`m ≥ 2`, let `E` be a family of half-open dyadic rectangles and let `dμ = ϱ dx` satisfy
the uniform rectangular weight condition on complementary slices with `j = m`, with `s > 1` and `A`. Let `B > 0` and `β ≥ 0`.
If for every finite `F ⊆ E` every `G` with the conclusions of the Córdoba–Fefferman selection satisfies
the overlap moment estimate on selected slices, then `M_{E,μ}` satisfies the logarithmic endpoint inequality with `α = β`.
The constant depends only on `m`, the total dimension, `s`, `A`, `B` and `β`. -/
def SelectedSliceEndpoint : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, ∀ s A B β : ℝ, 1 < s → 0 < B → 0 ≤ β → ∃ C : ℝ,
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ D : ∀ i, CubeGrid (d i), (∀ i, IcoGrid (D i)) →
    ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      SliceApBound s A w →
      ∀ E ⊆ gridRectangles D,
        (∀ F ⊆ E, F.Finite → ∀ G : Set (Rectangle d), IsSliceSelection D F G →
          SliceMomentBound w G B β) →
        EndpointEstimate (Weighted.weightedMeasure w) rectangleIco E β C

end

end Zygmund.SingletonSlices
