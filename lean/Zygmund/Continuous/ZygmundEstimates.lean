module

public import Zygmund.Continuous.GridTransport
public import Zygmund.Continuous.SliceTransport
public import Zygmund.Slicing.Endpoint
public import Zygmund.Continuous.SoriaEstimates

/-!
# The continuous Zygmund estimate with a singleton sign group

The maximal estimates for separately monotone maps, singleton case. Let `m = n + 1 ≥ 3` and let `φ` admit monotonicity signs
with a singleton group `{j}` after the dependent coordinate is placed in the minus group. The
proof of the theorem takes `S = {(s, φ(s))}`: every rounded family `𝓔^τ(S)` is signed weakly
incomparable with groups `({j}ᶜ, {j})` (`signedWeaklyIncomparable_roundedFamily_singleton`),
the weighted dyadic Zygmund endpoint gives the endpoint with power `m - 2` on each of the `3^d` shifted grids
under the uniform rectangular weight condition on complementary slices off `j`, and the transfer of dyadic maximal estimates with the doubling
hypothesis transfers it to the open family `𝓡_φ`
(`continuousZygmundSingleton_of_dyadicSlicing`).

This file supplies the weighted dyadic Zygmund endpoint on the shifted grids (`singletonShiftedGridEndpoint`) from the slicing
theorem of the maximal and sparse overlap estimates (`Slicing.slicingEndpoint`), applied in the grids
`Endpoint.shiftedGrid (τ i)` with the distinguished coordinate `j` itself. The identifications
used are those of `GridTransport` and `SliceTransport`: the shifted rectangles are the
rectangles of these grids, the two formulations of the signed class and of the slice
hypothesis coincide, and for `dμ = ϱ dx` the maximal level sets over the `[lower, upper)` and
the `(lower, upper]` rectangles of a countable family differ by a `μ`-null set. The real power
`m - 2 = n - 1` is the natural logarithmic power of the slicing theorem
(`endpointBound_iff_logEndpointBound`).

The weight `ϱ` is a weight in the sense of `Weighted.IsWeight`: a locally integrable function
that is positive everywhere, the representative of the density used throughout.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace Zygmund.DyadicFamilies.Continuous

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

/-- The weighted dyadic Zygmund endpoint on the shifted grids, with the quantitative dependence of the slicing
theorem: for `m = n + 1 ≥ 3` factors, total dimension `d₁ + ⋯ + d_m`, `s > 1` and `A`, a single
constant serves every vector of positive block dimensions with that total, every shift `τ`,
every distinguished coordinate `j`, every family `G ⊆ 𝒟_τ` signed weakly incomparable with
groups `({j}ᶜ, {j})` and every weight `ϱ` satisfying the uniform rectangular weight condition on complementary slices off `j`. -/
theorem singletonShiftedGridEndpoint_uniform (n : ℕ) (hn : 2 ≤ n) (totalDim : ℕ) (s A : ℝ) (hs : 1 < s) :
    ∃ C₀ : ℝ, ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      SingletonShiftedGridEndpoint d s A C₀ := by
  obtain ⟨C₀, hC₀⟩ := Slicing.slicingEndpoint n hn totalDim s A hs
  refine ⟨C₀, fun d hd hsum tau j G hG hsigned w hw hslice => ?_⟩
  -- `𝒟_τ` is the product of the grids `shiftedGrid (τ i)`.
  have hG' : G ⊆ gridRectangles fun i => Endpoint.shiftedGrid (tau i) := by
    rwa [← shiftedRectangles_eq_gridRectangles]
  -- The slicing theorem in these grids, with sign groups `({j}ᶜ, {j})`.
  have hlog := hC₀ d hd hsum j (fun i => Endpoint.shiftedGrid (tau i)) w hw
    (sliceCoordinateWeight_of_sliceApBoundAt hslice) G hG'
    (Or.inr (signedWeaklyIncomparable_singleton_iff_slicing.1 hsigned))
  -- Pass to the `[lower, upper)` rectangles and to the real power `m - 2`.
  rw [endpointBound_rectangleIco_iff_of_grid hG' w,
    endpointBound_iff_logEndpointBound (by omega)]
  exact hlog

/-- The weighted dyadic Zygmund endpoint on the shifted grids (`SingletonShiftedGridEndpoint`), with a constant depending only
on `m`, `d`, `s` and `A`. -/
theorem singletonShiftedGridEndpoint (n : ℕ) (hn : 2 ≤ n) (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (s A : ℝ) (hs : 1 < s) : ∃ C₀ : ℝ, SingletonShiftedGridEndpoint d s A C₀ := by
  obtain ⟨C₀, hC₀⟩ := singletonShiftedGridEndpoint_uniform n hn (∑ i, d i) s A hs
  exact ⟨C₀, hC₀ d hd rfl⟩

/-- **The continuous Zygmund estimate, singleton case** (the maximal estimates for separately monotone maps). Let `m ≥ 3` and
let `φ : (0, ∞)^{m-1} → (0, ∞)` admit monotonicity signs with a singleton group `{j}` after
including the dependent coordinate. Let `dμ = ϱ dx`, where `ϱ` is positive everywhere and
locally integrable, satisfies the uniform rectangular weight condition on complementary slices off coordinate `j` with `s > 1` and `A`,
and `μ` is doubling on `𝓡_φ` with constant `D`. Then the open family `𝓡_φ` satisfies
the continuous Zygmund endpoint inequality with power `m - 2`, with a constant depending only on `m, d, s, A, D` and
uniform in `φ`, `j` and `ϱ`. -/
theorem continuousZygmundSingleton : ContinuousZygmundSingleton :=
  continuousZygmundSingleton_of_dyadicSlicing singletonShiftedGridEndpoint

/-- An endpoint estimate persists when the constant is enlarged. -/
theorem endpointBound_of_le_const {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)}
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)} {α C C' : ℝ}
    (h : EndpointBound μ S G α C) (hC : C ≤ C') : EndpointBound μ S G α C' :=
  fun f hf lam hlam =>
    (h f hf lam hlam).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)

/-- **The continuous Zygmund estimate, singleton case**
(the maximal estimates for separately monotone maps: "the constants depend only on `m, d` and the indicated measure data").
For `m = n + 1 ≥ 3` factors, total dimension `d₁ + ⋯ + d_m`, `s > 1`, `A` and the doubling
constant `D`, one constant `C` serves every vector of positive block dimensions with that total,
every `φ` with a singleton sign group `{j}`, and every weight `ϱ` (positive everywhere and locally
integrable) satisfying the uniform rectangular weight condition on complementary slices off `j` and the family doubling condition on `𝓡_φ`. Every such
dimension vector has entries at most the total dimension, so it is a vector
`e : Fin m → Fin (totalDim + 1)`. The constant `C` is the sum, over all of the finitely many
vectors `e : Fin m → Fin (totalDim + 1)` (whatever their total), of the nonnegative part of the constant of `continuousZygmundSingleton` for `e` when all
entries of `e` are positive, and of `0` otherwise. -/
theorem continuousZygmundSingleton_uniform (n : ℕ) (hn : 2 ≤ n) (totalDim : ℕ) (s A Dc : ℝ)
    (hs : 1 < s) :
    ∃ C : ℝ, ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (j : Fin (n + 1)),
      SingletonGroup phi j →
      ∀ w : Point d → ℝ, Weighted.IsWeight w → SliceApBoundAt j s A w →
        FamilyDoubling (Weighted.weightedMeasure w) Dc (zygmundRectangles d phi) →
        EndpointBound (Weighted.weightedMeasure w) openRectangle (zygmundRectangles d phi)
          ((n : ℝ) - 1) C := by
  classical
  -- The constant for each dimension vector with entries at most the total dimension.
  let Cof : (Fin (n + 1) → Fin (totalDim + 1)) → ℝ := fun e =>
    if h : ∀ i, 0 < (e i : ℕ) then
      Classical.choose (continuousZygmundSingleton n hn (fun i => (e i : ℕ)) h s A Dc hs)
    else 0
  refine ⟨∑ e, max (Cof e) 0, fun d hd hsum phi j hj w hw hslice hD => ?_⟩
  have hle : ∀ i, d i < totalDim + 1 := fun i =>
    Nat.lt_succ_of_le ((Finset.single_le_sum (fun k _ => Nat.zero_le (d k))
      (Finset.mem_univ i)).trans hsum.le)
  let e : Fin (n + 1) → Fin (totalDim + 1) := fun i => ⟨d i, hle i⟩
  have he : ∀ i, 0 < (e i : ℕ) := hd
  have hspec := Classical.choose_spec
    (continuousZygmundSingleton n hn (fun i => (e i : ℕ)) he s A Dc hs)
  have hCe : Cof e = Classical.choose
      (continuousZygmundSingleton n hn (fun i => (e i : ℕ)) he s A Dc hs) := dite_eq_left he
  have hbound : Cof e ≤ ∑ e, max (Cof e) 0 :=
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun e => max (Cof e) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ e))
  exact endpointBound_of_le_const (hspec phi j hj w hw hslice hD) (by rw [← hCe]; exact hbound)

/-- The equivalent formulation `Endpoint.Specification.ContinuousZygmund` (nondecreasing `φ`, slices
in the first `m - 1` factors, doubling on `𝓡_φ`, `L log^{m-2} L` over the interiors of the
rectangles) is the case `j = m` of `continuousZygmundSingleton`. -/
theorem endpointContinuousZygmund : Zygmund.Endpoint.Specification.ContinuousZygmund :=
  endpointContinuousZygmund_of_singleton continuousZygmundSingleton

/-- The endpoint lower bound after the maximal estimates for separately monotone maps. For Lebesgue measure the
`m - 1` free scales force strong power at least `m - 1` for each full graph `𝓡_φ`
(the lower bound from the free sides), so by the passage from the endpoint to strong L^p an endpoint estimate with power `α` for
`𝓡_φ` requires `α + 1 ≥ m - 1`, that is `α ≥ m - 2`. The endpoint-to-strong passage for open
rectangle families is `openEndpointImpliesStrong`. -/
theorem continuousZygmundEndpointLower (n : ℕ) (hn : 2 ≤ n) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (α C : ℝ)
    (hα : 0 ≤ α)
    (hE : EndpointBound volume openRectangle (zygmundRectangles d phi) α C) :
    (n : ℝ) - 1 ≤ α :=
  continuousZygmundEndpointLowerFromStrongGrowth n hn d hd (openEndpointImpliesStrong d) phi α C hα hE

end Zygmund.DyadicFamilies.Continuous
