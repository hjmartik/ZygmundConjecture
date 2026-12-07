module

public import Zygmund.Endpoint.Specification.Statements

/-!
# Fixed-family estimates: definitions

Definitions for fixed-family endpoint, strong and sparse overlap estimates.

A family is given by a set `E` of corner data `R : Rectangle d` together with the map
`S` sending `R` to the actual set. The two geometric cases are
recorded by `DyadicOrOpenFamily`: half-open dyadic rectangles `S = rectangleIco` from a product
of dyadic grids, and open rectangles `S R = interior (rectangle R)` with cube factors.

| Lean | Mathematical meaning |
| --- | --- |
| `setAverageMaximal μ S E f` | `M_{E,μ} f(x) = sup_{I ∈ E, x ∈ I} ⟨|f|⟩^μ_I` |
| `setShadow S G` | the shadow `sh(G) = ⋃_{I ∈ G} I` |
| `setOverlap S G` | the overlap `h_G = ∑_{I ∈ G} 1_I` |
| `SetSparse μ S η G` | `G` is `η`-sparse with respect to `μ` |
| `logPowerOrlicz α u` | `u [log(e + u)]^α` |
| `EndpointEstimate μ S E α C` | the logarithmic endpoint inequality with power `α` and constant `C` |
| `StrongEstimate μ S E β C` | the strong bound with power growth in p′ with power `β` and constant `C` |
| `HalfSparseExponential μ S E γ c C` | the sparse exponential overlap bound with power `1/γ` |

Averages over sets of `μ`-measure zero are zero: `0 / 0 = 0` in `[0, ∞]`.
The norm `eLpNorm F (ENNReal.ofReal p) μ` is the `Lᵖ(μ)` norm `(∫ |F|ᵖ dμ)^{1/p}`
with values in `[0, ∞]`, and `p / (p - 1)` is the conjugate exponent `p'`.
`exp` is the exponential on `[0, ∞]` from `Zygmund.RectangleGeometry`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.FixedFamily

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-!
## Half-open dyadic families and open rectangle families
-/

/-- The geometric families are either half-open rectangles `rectangleIco R` from a
product of dyadic grids whose half-open cubes partition and nest (`IcoGrid`), or open
rectangles `interior (rectangle R)` whose factors are cubes. -/
def DyadicOrOpenFamily (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)) : Prop :=
  (S = rectangleIco ∧
    ∃ D : ∀ i, CubeGrid (d i), (∀ i, IcoGrid (D i)) ∧ E ⊆ gridRectangles D) ∨
  ((S = fun R => interior (rectangle R)) ∧ ∀ R ∈ E, IsCubeProduct R)

/-! ## Shadows, overlaps and sparseness -/

/-- The shadow `sh(G) = ⋃_{I ∈ G} I`. For `S = rectangle` this is `shadow G`. -/
def setShadow (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) : Set (Point d) :=
  ⋃ R : G, S R.1

/-- The overlap `h_G = ∑_{I ∈ G} 1_I`, with values in `[0, ∞]`. For `S = rectangle` this
is `overlap G`. -/
def setOverlap (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (x : Point d) :
    ℝ≥0∞ :=
  ∑' R : G, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x

/-- `G` is `η`-sparse with respect to `μ`: there are pairwise disjoint `μ`-measurable sets
`E_I ⊆ I` with `μ(E_I) ≥ η μ(I)`. -/
def SetSparse (μ : Measure (Point d)) (S : Rectangle d → Set (Point d)) (eta : ℝ)
    (G : Set (Rectangle d)) : Prop :=
  ∃ E : Rectangle d → Set (Point d),
    (∀ R ∈ G, NullMeasurableSet (E R) μ ∧ E R ⊆ S R ∧
      ENNReal.ofReal eta * μ (S R) ≤ μ (E R)) ∧
    G.Pairwise (fun R R' => Disjoint (E R) (E R'))

/-! ## The three estimates -/

/-- The Orlicz function `u [log(e + u)]^α` with a real power `α`.
For natural `α = k` it is `logOrlicz k`. -/
def logPowerOrlicz (α u : ℝ) : ℝ :=
  u * Real.log (Real.exp 1 + u) ^ α

/-- The logarithmic endpoint inequality with power `α` and constant `C`:
`μ{M_{E,μ} f > λ} ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^α dμ` for locally integrable `f` and
`λ > 0`. -/
def EndpointEstimate (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (α C : ℝ) : Prop :=
  ∀ f : Point d → ℝ, LocallyIntegrable f μ → ∀ lam : ℝ, 0 < lam →
    μ {x | ENNReal.ofReal lam < setAverageMaximal μ S E f x} ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz α (|f x| / lam)) ∂μ

/-- The norm inequality `‖M_{E,μ} f‖_{Lᵖ(μ)} ≤ B ‖f‖_{Lᵖ(μ)}` for every almost everywhere measurable input `f`.
In Mathlib, `eLpNorm` is `∞` for a function that is not almost everywhere strongly
measurable. Hence, whenever the right side is finite, the inequality includes the a.e.
measurability of `M_{E,μ} f`; the same applies to `StrongEstimate`. -/
def StrongBound (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (p B : ℝ) : Prop :=
  ∀ f : Point d → ℝ, AEMeasurable f μ →
    eLpNorm (setAverageMaximal μ S E f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ

/-- The strong estimate with power `β` and constant `C`:
`‖M_{E,μ} f‖_{Lᵖ(μ)} ≤ C (p')^β ‖f‖_{Lᵖ(μ)}` for `1 < p ≤ 2`. -/
def StrongEstimate (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (β C : ℝ) : Prop :=
  ∀ p : ℝ, 1 < p → p ≤ 2 → StrongBound μ S E p (C * (p / (p - 1)) ^ β)

/-- Sparse moments, as in the passage from strong L^p to sparse overlap: every finite `η`-sparse `G ⊆ E`
satisfies `‖η h_G‖_{L^q(μ)} ≤ B q^β μ(sh G)^{1/q}` for `q ≥ 2`. -/
def SparseMomentEstimate (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (eta β B : ℝ) : Prop :=
  ∀ G ⊆ E, G.Finite → SetSparse μ S eta G → ∀ q : ℝ, 2 ≤ q →
    eLpNorm (fun x => ENNReal.ofReal eta * setOverlap S G x) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)

/-- Sparse exponential integrability, as in the passage from strong L^p to sparse overlap: every finite
`η`-sparse `G ⊆ E` satisfies `∫_{sh G} exp(c (η h_G)^{1/β}) dμ ≤ C μ(sh G)`. -/
def SparseExponentialEstimate (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (eta β c C : ℝ) : Prop :=
  ∀ G ⊆ E, G.Finite → SetSparse μ S eta G →
    ∫⁻ x in setShadow S G,
        exp (ENNReal.ofReal c * (ENNReal.ofReal eta * setOverlap S G x) ^ (1 / β)) ∂μ ≤
      ENNReal.ofReal C * μ (setShadow S G)

/-- The sparse exponential overlap bound with power `1/γ`: every finite
`1/2`-sparse `G ⊆ E` satisfies `∫_{sh G} exp(c h_G^{1/γ}) dμ ≤ C μ(sh G)`. -/
def HalfSparseExponential (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (γ c C : ℝ) : Prop :=
  ∀ G ⊆ E, G.Finite → SetSparse μ S (1 / 2) G →
    ∫⁻ x in setShadow S G, exp (ENNReal.ofReal c * setOverlap S G x ^ (1 / γ)) ∂μ ≤
      ENNReal.ofReal C * μ (setShadow S G)

/-! ## Passage from finite subfamilies -/

/-- The maximal function over `E` is, `μ`-almost everywhere, the supremum of the maximal
functions over an increasing sequence of finite subfamilies of `E`. -/
def FiniteExhaustion (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) : Prop :=
  ∀ f : Point d → ℝ, ∃ F : ℕ → Set (Rectangle d), Monotone F ∧
    (∀ N, F N ⊆ E ∧ (F N).Finite) ∧
    ∀ᵐ x ∂μ, setAverageMaximal μ S E f x = ⨆ N, setAverageMaximal μ S (F N) f x

/-! ## Optimal exponents -/

/-- The logarithmic powers `α ≥ 0` for which the logarithmic endpoint inequality holds with some constant. -/
def endpointPowers (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) : Set ℝ :=
  {α | 0 ≤ α ∧ ∃ C : ℝ, EndpointEstimate μ S E α C}

/-- The powers `β ≥ 0` for which the strong bound with power growth in p′ holds with some constant. -/
def strongPowers (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) : Set ℝ :=
  {β | 0 ≤ β ∧ ∃ C : ℝ, StrongEstimate μ S E β C}

/-- The numbers `γ > 0` for which the sparse exponential overlap bound holds with power `1/γ` and some
constants `c > 0` and `C`. -/
def exponentialPowers (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) : Set ℝ :=
  {γ | 0 < γ ∧ ∃ c C : ℝ, 0 < c ∧ HalfSparseExponential μ S E γ c C}

end

end Zygmund.DyadicFamilies.FixedFamily
