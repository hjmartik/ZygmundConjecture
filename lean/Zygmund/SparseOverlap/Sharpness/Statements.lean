module

public import Zygmund.Rectangles.Definitions
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Zygmund.Rey.Sharpness

/-!
# The sparse-overlap sharpness argument: sharpness for sparse `Φ`-Zygmund families

The statement of sharpness of sparse overlap under weak incomparability, built from Mathlib and the common
definitions of `Zygmund.Rectangles.Definitions` (cube grids, the dyadic
`Φ`-Zygmund rectangles `𝒵_Φ`, incomparability, Lebesgue sparseness and shadows).

All measures are Lebesgue measure. For a finite family `G`, the overlap
`h_G(x) = ∑_{R ∈ G} 1_R(x)` is the real indicator sum, and the integral of
`exp(c h_G^β) - 1` over the shadow is the real (Bochner) integral; the integrand is bounded
on a shadow of finite measure.

The statement `PhiSparseSharpness` uses only these definitions. The theorem
`phiSparseSharpness` proving it imports the construction of
`Zygmund.Rey.Sharpness`.
-/

open MeasureTheory Filter
open scoped BigOperators Topology

@[expose] public section

namespace Zygmund.DyadicFamilies.SparseOverlapSharpness

open Zygmund.RectangleGeometry

noncomputable section

/-- **Sharpness under incomparability** (sharpness of sparse overlap under weak incomparability). Let `m = n + 1 ≥ 3`,
`0 < η < 1` and `Φ(k₁, …, k_{m-1}) = k₁ + ⋯ + k_{m-1}`. For all block dimensions and all grids
there are finite incomparable `η`-sparse families `G_N ⊆ 𝒵_Φ`, `N ≥ 2`, with
`|sh(G_N)| = 1`, such that `∫_{sh(G_N)} [exp(c h_{G_N}^β) - 1] → ∞` as `N → ∞` for every
`c > 0` and `β > 1/(m-1)`. The sequence is chosen before `c` and `β`; its terms with
`N < 2` play no role. -/
def PhiSparseSharpness : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (eta : ℝ), 0 < eta → eta < 1 →
      ∃ G : ℕ → Finset (Rectangle d),
        (∀ N : ℕ, 2 ≤ N →
          (G N : Set (Rectangle d)) ⊆
              dyadicZygmundRectangles D (fun k : Fin n → ℤ => ∑ i, k i) ∧
            Incomparable (G N : Set (Rectangle d)) ∧
            Sparse eta (G N : Set (Rectangle d)) ∧
            volume (shadow (G N : Set (Rectangle d))) = 1) ∧
        ∀ c beta : ℝ, 0 < c → 1 / (n : ℝ) < beta →
          Tendsto (fun N : ℕ =>
            ∫ x in shadow (G N : Set (Rectangle d)),
              (Real.exp (c * (∑ R ∈ G N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ beta)
                - 1)) atTop atTop

/-- Sharpness of sparse overlap under weak incomparability. The construction (nested retained
sets in each generation, the spatial partitions with their sparse witnesses, and the lower
bound `N^(m-1)` for the overlap on a set of mass `δ^((m-1)(N-1))`) is carried out in
`Zygmund.Dyadic.Sharpness`; `Zygmund.Dyadic.Main.phi_sparse_sharpness` states it
for the same families, the same incomparability, sparseness and shadow conditions and the
same real integrals. -/
theorem phiSparseSharpness : PhiSparseSharpness :=
  Zygmund.Dyadic.Main.phi_sparse_sharpness

end

end Zygmund.DyadicFamilies.SparseOverlapSharpness
