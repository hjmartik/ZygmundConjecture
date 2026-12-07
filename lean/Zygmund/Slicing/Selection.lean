module

public import Zygmund.Slicing.SliceStatements
import Zygmund.MartingaleProjection.HalfOpen.Selection
import Zygmund.DyadicFamilies.EstimateImplications

/-!
# Córdoba–Fefferman selection on half-open dyadic grids

For a finite family of half-open dyadic rectangles:

1. pass to the inclusion-maximal members `I_j = I_j' × I_j^m` of `F`; they are
   incomparable, and they cover the shadow of `F` and of each slice `F_t`;
2. list them by nonincreasing `ℓ(I_j^m)`;
3. select along the list: `I_j` is kept exactly when `|A_j| ≤ |I_j'| / 2`, where
   `A_j = I_j' ∩ ⋃ {I_i' : i < j, I_i kept, I_j^m ⊆ I_i^m}`. Since intersecting dyadic cubes
   are nested and the earlier last factors are at least as large, `I_j ∩ U_{j-1} = A_j × I_j^m`,
   so this is the rule of the selection in a prescribed order with Lebesgue measure.

The pieces `I_j' \ A_j` of the kept rectangles give the `1/2`-sparseness of `G` and of every
slice `G_t`. For `t ∈ I_j^m`, either `I_j' ⊆ sh(G_t)` (kept) or `A_j ⊆ sh(G_t)` with
`|A_j| > |I_j'| / 2` (discarded). In either case `⟨1_{sh(G_t)}⟩_{I_j'} ≥ 1/2`,
which gives the halo containment on the slice.

The construction is carried out in `Zygmund.Weights.OrderedSelection` for the
`(lower, upper]` convention, and is transported to half-open grids by the reflection
`x ↦ -x` in `Zygmund.HalfOpen.Projection.cordobaFeffermanSelectionIco`. The reflection
sends `[lower, upper)` to `(-upper, -lower]`, sends a grid satisfying `IcoGrid` to a
`CubeGrid`, and preserves Lebesgue measure, slices, shadows, sparseness and dyadic averages.

Two identifications connect that statement with `IsSliceSelection`:

* incomparability. `Incomparable` is phrased with the `(lower, upper]` sets `rectangle I`.
  For nondegenerate boxes, both `rectangle I ⊆ rectangle J` and
  `rectangleIco I ⊆ rectangleIco J` are the comparison of corners `I i ≤ J i` in every
  factor (`Zygmund.DyadicFamilies.rectangleInclusionInBothConventions`), so incomparability of the half-open members is
  `Incomparable` (`Zygmund.DyadicFamilies.incomparable_iff_rectangleIco`);
* the dyadic maximal function. `maximalIco` over the products of the first `m - 1` grids is
  by definition `setAverageMaximal volume rectangleIco`, and `1/2 = 2⁻¹` in `[0, ∞]`.
-/

open MeasureTheory
open scoped ENNReal

namespace Zygmund.SingletonSlices

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.FixedFamily

/-! ## Boundary conventions -/

section Conventions

variable {m : ℕ} {d : Fin m → ℕ}

/-- Incomparability of the half-open members of a family is `Incomparable`: inclusion of
half-open rectangles and inclusion of `(lower, upper]` rectangles are both the comparison of
corners in every factor. -/
theorem incomparable_of_incomparableIco {G : Set (Rectangle d)}
    (h : _root_.Zygmund.DyadicFamilies.HalfOpen.Measures.IncomparableIco G) : Incomparable G :=
  _root_.Zygmund.DyadicFamilies.incomparable_iff_rectangleIco.2 h

/-- The half-open dyadic maximal function is `setAverageMaximal` with Lebesgue measure and
half-open rectangles, so a halo containment at level `1/2` for `maximalIco` is the slice
halo containment at level `2⁻¹`. -/
theorem halo_of_maximalIco {A : Set (Point d)} {E : Set (Rectangle d)} {f : Point d → ℝ}
    (h : A ⊆ {x | (1 / 2 : ℝ≥0∞) ≤ maximalIco E f x}) :
    A ⊆ {x | (2 : ℝ≥0∞)⁻¹ ≤ setAverageMaximal volume rectangleIco E f x} := by
  intro x hx
  have hx' : (1 / 2 : ℝ≥0∞) ≤ maximalIco E f x := h hx
  rw [one_div] at hx'
  exact hx'

end Conventions

/-! ## The selection -/

/-- **Córdoba–Fefferman selection** for half-open dyadic rectangles: every
finite family `F` of rectangles of a product of `m ≥ 2` dyadic grids contains an incomparable
`1/2`-sparse subfamily `G` whose slices `G_t` are `1/2`-sparse and satisfy the slice halo
`sh(F_t) ⊆ {M_{𝒟'} 1_{sh(G_t)} ≥ 1/2}` for every `t`. -/
public theorem orderedSliceSelection : _root_.Zygmund.SingletonSlices.OrderedSliceSelection := by
  intro n hn d hd D hD F hF hFD
  -- The ordered selection along the maximal members of `F`, by nonincreasing last side.
  obtain ⟨G, hGF, hinc, hsparse, hslice, hsliceHalo, -⟩ :=
    _root_.Zygmund.HalfOpen.Projection.cordobaFeffermanSelectionIco hn d hd D hD F hFD hF
  exact ⟨G, hGF, incomparable_of_incomparableIco hinc, hsparse,
    fun t => ⟨hslice t, halo_of_maximalIco (hsliceHalo t)⟩⟩

end Zygmund.SingletonSlices
