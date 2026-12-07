module

public import Zygmund.FixedFamily.Definitions
public import Zygmund.Slicing.Statements

/-!
# The two uses of the selected-slice endpoint

Slicing gives the weighted dyadic endpoint and its counterpart for families
with an independent side. Both estimates concern half-open dyadic rectangles. We use
`m = n + 1` factors of positive dimensions `d i` with total dimension `N`, grids
`D i : CubeGrid (d i)` with half-open cubes (`IcoGrid`), families of half-open rectangles
`rectangleIco I`, `dμ = ϱ dx` with `ϱ` locally integrable and positive almost everywhere,
and the endpoint estimate `EndpointEstimate μ rectangleIco E α C` of the logarithmic endpoint inequality.
In addition:

* `Slicing.SliceCoordinateWeight j s A w` is the rectangular weight bound on the slices
  `x_j = t`: for almost every `t ∈ ℝ^{d_j}`, `[ϱ(·, t)]_{A_s} ≤ A` in the complementary
  factors. For `j = m` it is `Endpoint.Specification.SliceApBound s A w`, written with
  `appendLastPoint`.
* `Slicing.SignedWeaklyIncomparable P E` is weak incomparability with signs `(P, Pᶜ)`
  (the dyadic containment conditions): no members `I, J` satisfy `I^i ⊊ J^i` for `i ∈ P` and
  `J^i ⊊ I^i` for `i ∉ P`. Such a pair intersects, since its factors are nested. Strict
  inclusion of factor cubes does not depend on the boundary convention.
* `StrongEstimate volume rectangleIco E' β B` is the Lebesgue bound
  `‖M_{E'}‖_{L^p → L^p} ≤ B (p')^β` for `1 < p ≤ 2`.

| Lean | Mathematical meaning |
| --- | --- |
| `WeightedDyadicZygmundEndpoint` | the weighted dyadic Zygmund endpoint |
| `independentSideFamily E' D_m` | `E' × 𝒟^m` |
| `IndependentSideEndpoint` | the estimates after adjoining an independent side |

-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.SingletonSlices

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.FixedFamily Zygmund.DyadicFamilies

noncomputable section

/-- **The weighted dyadic Zygmund endpoint**. Let `m ≥ 3` and
`1 ≤ j ≤ m`. Suppose `dμ = ϱ dx` satisfies the uniform rectangular weight condition on the slices
`x_j = t`, with `s > 1` and `A`, and let `E` be a family of half-open dyadic rectangles that
is weakly incomparable with signs `(P₊, P₋)`, where `P₊ = {j}` or `P₋ = {j}`. Then for every
`f ∈ L¹_loc(μ)` and `λ > 0`,
`μ{M_{E,μ} f > λ} ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^{m-2} dμ`. The constant depends only on
`m`, the total dimension, `s` and `A`. Here `m - 2 = n - 1`. -/
def WeightedDyadicZygmundEndpoint : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ N : ℕ, ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (j : Fin (n + 1)) (D : ∀ i, CubeGrid (d i)), (∀ i, IcoGrid (D i)) →
    ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
      Slicing.SliceCoordinateWeight j s A w →
      ∀ E ⊆ gridRectangles D,
        (Slicing.SignedWeaklyIncomparable {j} E ∨
          Slicing.SignedWeaklyIncomparable ({j}ᶜ) E) →
        EndpointEstimate (Weighted.weightedMeasure w) rectangleIco E ((n : ℝ) - 1) C

/-- The family `E' × 𝒟^m`: rectangles whose first `m - 1` factors form a member of `E'` and
whose last factor is any cube of the grid `D_m`. -/
def independentSideFamily {n : ℕ} {d : Fin (n + 1) → ℕ}
    (E' : Set (Rectangle (fun i : Fin n => d i.castSucc)))
    (Dm : CubeGrid (d (Fin.last n))) : Set (Rectangle d) :=
  {R | initialProjection R ∈ E' ∧ ∃ k : ℤ, R (Fin.last n) ∈ Dm.cubes k}

/-- **Adjoining an independent side** (the estimates after adjoining an independent side). Let `m ≥ 2`, let `E'` be a
family of half-open dyadic rectangles in the first `m - 1` factors and `β ≥ 0`. Suppose the
Lebesgue maximal operator satisfies `‖M_{E'}‖_{L^p → L^p} ≤ B (p')^β` for `1 < p ≤ 2`.
Then for every `dμ = ϱ dx` satisfying the uniform rectangular weight condition on complementary slices with `j = m`, every
`f ∈ L¹_loc(μ)` and every `λ > 0`,
`μ{M_{E' × 𝒟^m, μ} f > λ} ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^β dμ`.
The constant depends only on `m`, the total dimension, `s`, `A`, `B` and `β`. -/
def IndependentSideEndpoint : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, ∀ s A B β : ℝ, 1 < s → 0 ≤ β → ∃ C : ℝ,
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ D : ∀ i, CubeGrid (d i), (∀ i, IcoGrid (D i)) →
    ∀ E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc),
      StrongEstimate volume rectangleIco E' β B →
      ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
        SliceApBound s A w →
        EndpointEstimate (Weighted.weightedMeasure w) rectangleIco
          (independentSideFamily E' (D (Fin.last n))) β C

end

end Zygmund.SingletonSlices
