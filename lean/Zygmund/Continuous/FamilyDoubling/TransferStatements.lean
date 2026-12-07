module

public import Zygmund.Continuous.PrescribedCover

/-!
# Transfer of dyadic maximal estimates to continuous families: statements

Statements for adjacent-grid comparison, preservation of excluded patterns under rounding,
and transfer of dyadic maximal estimates. This module imports only the
specification modules behind `Zygmund.Continuous.PrescribedCover`; it
imports no proof module.

Setting. `ℝ^d = ℝ^{d₁} × ⋯ × ℝ^{d_m}` with `d = d₁ + ⋯ + d_m`; a point is
`x : Point d` and a rectangle `R : Rectangle d` is a tuple of boxes. For a measure `μ`,
`setAverageMaximal μ S G f x` is `M_{G,μ} f(x) = sup_{R ∈ G, x ∈ S R} ⟨|f|⟩^μ_{S R}`,
with average zero over a null set.

* `scaleRectangles S` is `𝓡(S)`; its members are read as open rectangles
  (`openRectangle`).
* `roundedFamily τ S` is the rounded family `𝓔^τ(S)` of the rounded side lengths in the shifted
  grid `𝒟_τ`, `τ ∈ {0, 1/3, 2/3}^d` (written `Fin 3`); its members are `[lower, upper)`
  rectangles (`rectangleIco`). There are `3^d` such grids.
* `FamilyDoubling μ D (scaleRectangles S)` is the family doubling condition, `μ(2R) ≤ D μ(R)` for
  `R ∈ 𝓡(S)` only.
* `comparisonConstant d D = 33^d max(D, 1)^16` is the constant `K` of
  domination by the shifted-grid maximal operators produced by the proof: `33^d` translates of `R` cover `16R`,
  and each is reached from `R` by sixteen doubling steps.
* `OrliczEndpointBound μ S G Θ C` is the endpoint estimate
  `μ{M_{G,μ} f > λ} ≤ C ∫ Θ(|f|/λ) dμ` for `f ∈ L¹_loc(μ)` and `λ > 0`. For
  `Θ = logOrliczReal α` it is `EndpointBound μ S G α C`, the logarithmic endpoint inequality.

The integral is the lower Lebesgue integral `∫⁻` of `ENNReal.ofReal (Θ (|f|/λ))`, which is
the ordinary integral whenever the integrand is measurable (for instance for measurable `f`
and nondecreasing `Θ`); the left side is the measure of the strict superlevel set.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.FamilyDoubling

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
  Zygmund.DyadicFamilies.Continuous

noncomputable section

/-! ## The comparison constant and the general endpoint estimate -/

/-- The domination constant `K = 33^d max(D, 1)^16` of domination by the shifted-grid maximal operators, where
`d = d₁ + ⋯ + d_m` is the total dimension and `D` the doubling constant. -/
def comparisonConstant {m : ℕ} (d : Fin m → ℕ) (D : ℝ) : ℝ :=
  (33 : ℝ) ^ (∑ i, d i) * max D 1 ^ 16

/-- The endpoint estimate with growth function `Θ` and constant `C`: for `f ∈ L¹_loc(μ)`
and `λ > 0`, `μ{M_{G,μ} f > λ} ≤ C ∫ Θ(|f|/λ) dμ`. -/
def OrliczEndpointBound {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (Θ : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ f : Point d → ℝ, LocallyIntegrable f μ → ∀ lam : ℝ, 0 < lam →
    μ {x | ENNReal.ofReal lam < setAverageMaximal μ S G f x} ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (Θ (|f x| / lam)) ∂μ

/-- The dilation inequality `Θ(Kt) ≤ C Θ(t)` for all `t ≥ 0`. -/
def DilationBound (Θ : ℝ → ℝ) (K C : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → Θ (K * t) ≤ C * Θ t

/-- The `L^p(μ)` bound `‖M_{G,μ} f‖_{L^p(μ)} ≤ B ‖f‖_{L^p(μ)}` for all `f ∈ L^p(μ)`, with
`B ∈ [0, ∞]`. The least such `B` is the operator norm `‖M_{G,μ}‖_{L^p(μ) → L^p(μ)}`. -/
def MaximalLpBound {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (p : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) μ →
    eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ ≤
      B * eLpNorm f (ENNReal.ofReal p) μ

/-! ## The transfer of dyadic maximal estimates -/

/-- The comparison constant satisfies `K ≥ 1`. -/
def ComparisonConstantOneLe : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (D : ℝ), 1 ≤ comparisonConstant d D

/-- Domination by the shifted-grid maximal operators: if `μ(2R) ≤ D μ(R)` for every `R ∈ 𝓡(S)`, then
`M_{𝓡(S),μ} f ≤ K max_τ M_{𝓔^τ(S),μ} f` pointwise, with `K = 33^d max(D, 1)^16`. -/
def ContinuousDomination : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (D : ℝ) (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
    ∀ μ : Measure (Point d), FamilyDoubling μ D (scaleRectangles S) →
    ∀ (f : Point d → ℝ) (x : Point d),
      setAverageMaximal μ openRectangle (scaleRectangles S) f x ≤
        ENNReal.ofReal (comparisonConstant d D) *
          ⨆ tau : ∀ i, Fin (d i) → Fin 3,
            setAverageMaximal μ rectangleIco (roundedFamily tau S) f x

/-- Transfer of the modular endpoint estimate: let `Θ` be nonnegative and
nondecreasing on `[0, ∞)` with `Θ(Kt) ≤ C_K Θ(t)` at the comparison constant `K`. If every
rounded family satisfies the `Θ` endpoint estimate with constant `C₀`, then `𝓡(S)`
satisfies it with constant `3^d C₀ C_K`. -/
def OrliczEndpointTransfer : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (D : ℝ) (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
    ∀ μ : Measure (Point d), FamilyDoubling μ D (scaleRectangles S) →
    ∀ (Θ : ℝ → ℝ) (C₀ CK : ℝ), (∀ t : ℝ, 0 ≤ t → 0 ≤ Θ t) → MonotoneOn Θ (Set.Ici 0) →
      DilationBound Θ (comparisonConstant d D) CK →
      (∀ tau : ∀ i, Fin (d i) → Fin 3,
        OrliczEndpointBound μ rectangleIco (roundedFamily tau S) Θ C₀) →
      OrliczEndpointBound μ openRectangle (scaleRectangles S) Θ
        ((3 : ℝ) ^ (∑ i, d i) * C₀ * CK)

/-- The log-power case of the endpoint transfer, the logarithmic endpoint inequality with
`C_K = K (1 + log K)^α`: rounded endpoint estimates with power `α ≥ 0` and constant `C₀`
give the estimate for `𝓡(S)` with constant `3^d C₀ K (1 + log K)^α`. -/
def LogPowerEndpointTransfer : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (D : ℝ) (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
    ∀ μ : Measure (Point d), FamilyDoubling μ D (scaleRectangles S) →
    ∀ α C₀ : ℝ, 0 ≤ α →
      (∀ tau : ∀ i, Fin (d i) → Fin 3,
        EndpointBound μ rectangleIco (roundedFamily tau S) α C₀) →
      EndpointBound μ openRectangle (scaleRectangles S) α
        ((3 : ℝ) ^ (∑ i, d i) * C₀ *
          (comparisonConstant d D * (1 + Real.log (comparisonConstant d D)) ^ α))

/-- Transfer of the strong maximal bound: for `1 < p < ∞`,
`‖M_{𝓡(S),μ}‖_{L^p(μ) → L^p(μ)} ≤ 3^{d/p} K max_τ ‖M_{𝓔^τ(S),μ}‖_{L^p(μ) → L^p(μ)}`,
stated for every common bound `B` of the rounded operator norms. -/
def StrongTransfer : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (D : ℝ) (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
    ∀ μ : Measure (Point d), FamilyDoubling μ D (scaleRectangles S) →
    ∀ p : ℝ, 1 < p → ∀ B : ℝ≥0∞,
      (∀ tau : ∀ i, Fin (d i) → Fin 3,
        MaximalLpBound μ rectangleIco (roundedFamily tau S) p B) →
      MaximalLpBound μ openRectangle (scaleRectangles S) p
        (ENNReal.ofReal ((3 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) / p) * comparisonConstant d D) * B)

/-! ## Prescribed exclusions -/

/-- The rounding preserves exclusions: if no two tuples `s, t ∈ S ⊆ (0, ∞)^m` realize the strict
sign pattern `σ` on the coordinates `T` (sign `+` in coordinate `i` meaning `sᵢ < tᵢ`),
then no intersecting pair in the rounded family `𝓔^τ(S)` realizes it. -/
def RoundingExclusions : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (tau : ∀ i, Fin (d i) → Fin 3) (S : Set (Fin m → ℝ)),
    (∀ s ∈ S, ∀ i, 0 < s i) → ∀ (T : Set (Fin m)) (σ : Fin m → Bool),
      (∀ s ∈ S, ∀ t ∈ S, ¬ ∀ i ∈ T, if σ i then s i < t i else t i < s i) →
      ExcludesPattern T σ (roundedFamily tau S)

/-- Preservation of the excluded pattern under rounding: if `S` excludes the prescribed
patterns `(T a, σ a)`, a uniform endpoint or `L^p` estimate for the rounded families
excluding those patterns applies to `𝓡(S)` with the same growth function, with the
constants `3^d C₀ C_K` and `3^{d/p} K B`. -/
def PatternTransfer : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (D : ℝ) (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
    ∀ μ : Measure (Point d), FamilyDoubling μ D (scaleRectangles S) →
    ∀ (ι : Type) (T : ι → Set (Fin m)) (σ : ι → Fin m → Bool),
      (∀ a, ∀ s ∈ S, ∀ t ∈ S, ¬ ∀ i ∈ T a, if σ a i then s i < t i else t i < s i) →
      (∀ (Θ : ℝ → ℝ) (C₀ CK : ℝ), (∀ t : ℝ, 0 ≤ t → 0 ≤ Θ t) → MonotoneOn Θ (Set.Ici 0) →
        DilationBound Θ (comparisonConstant d D) CK →
        (∀ tau : ∀ i, Fin (d i) → Fin 3,
          (∀ a, ExcludesPattern (T a) (σ a) (roundedFamily tau S)) →
          OrliczEndpointBound μ rectangleIco (roundedFamily tau S) Θ C₀) →
        OrliczEndpointBound μ openRectangle (scaleRectangles S) Θ
          ((3 : ℝ) ^ (∑ i, d i) * C₀ * CK)) ∧
      (∀ p : ℝ, 1 < p → ∀ B : ℝ≥0∞,
        (∀ tau : ∀ i, Fin (d i) → Fin 3,
          (∀ a, ExcludesPattern (T a) (σ a) (roundedFamily tau S)) →
          MaximalLpBound μ rectangleIco (roundedFamily tau S) p B) →
        MaximalLpBound μ openRectangle (scaleRectangles S) p
          (ENNReal.ofReal ((3 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) / p) * comparisonConstant d D) * B))

end

end Zygmund.FamilyDoubling
