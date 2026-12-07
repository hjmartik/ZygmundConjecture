module

public import Zygmund.DyadicFamilies.Containment
public import Zygmund.Counting.FiniteFamilies.Definitions
public import Zygmund.FixedFamily.Definitions

/-!
# Estimates for signed and successive dyadic families

The statements cover the counting principle under excluded coordinate
patterns, the mixed-sign endpoint and its two-parameter case, and the
maximal and sparse overlap estimates for signed families. The case with
two distinguished coordinates uses the count of incomparable vectors.

| Lean | Meaning |
| --- | --- |
| `SignedWeaklyIncomparable E P` | Weak incomparability with signs `(P,Pᶜ)` |
| `CoupledWeaklyIncomparable E` | Coupled weak incomparability in the order `(1,3,4,2)` |
| `Zygmund.DyadicFamilies.ExcludesOnSubsets E k` | An excluded strict pattern on each set of `k+1` coordinates |
| `distinctCount E T`, `widthCount E T` | The distinct-label and width counts |
| `measureMaximal μ E f` | The maximal function with averages for `μ` |
| `MeasureSparse μ η G` | Sparseness with parameter `η` for the measure `μ` |

For `dμ = w dx`, the two half-open boundary conventions agree up to
null sets. The two-parameter weak `(1,1)` estimate for arbitrary measures
uses `rectangleIco R`. Weighted constants are uniform over the weights
with `[w]_{A_s} ≤ A`, the grids, subfamilies, functions, levels and norm exponents after
the dimensions, `s`, `A` and the growth exponents are fixed.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies

open Zygmund.RectangleGeometry Zygmund.Weighted

noncomputable section

variable {m : ℕ}

/-! ## The counting principle: signed exclusions on coordinate projections -/

namespace LabelCounting

/-- **Signed exclusions on coordinate projections, count** (the label count under exclusions on every set of k + 1 coordinates).
Let `1 ≤ k ≤ m`. If on each set of `k + 1` coordinates there is a strict sign pattern,
fixed for that set, which no intersecting pair of `ℰ` realizes, then
`N_ℰ(T) ≤ ∑_{j=0}^{k} C(m, j) T^j` for every integer `T ≥ 0`. -/
def LabelProjections (d : Fin m → ℕ) : Prop :=
  ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    ∀ k : ℕ, 1 ≤ k → k ≤ m → _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k →
    ∀ T : ℕ, distinctCount E T ≤ ∑ j ∈ Finset.range (k + 1), m.choose j * T ^ j

/-- **Signed exclusions on coordinate projections, strong estimate**
(the label count under exclusions on every set of k + 1 coordinates, "in particular"). Under the hypothesis of
`LabelProjections`, the strong bound with power growth in p′ holds with `β = k` for `dμ = w dx`,
`[w]_{A_s} ≤ A`: `‖M_{ℰ,μ} f‖_{L^p(μ)} ≤ C (p')^k ‖f‖_{L^p(μ)}` for `1 < p ≤ 2`, with
`C` depending on `m, d, s, A, k`. -/
def LabelProjectionsStrong (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∀ k : ℕ, 1 ≤ k → k ≤ m → ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k →
    ∀ p : ℝ, 1 < p → p ≤ 2 →
      MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ (k : ℝ))

end LabelCounting

/-! ## The dyadic signed endpoint -/

namespace Signed

open LabelCounting

/-- **Signed count** (the weak incomparability with mixed signs). Let `𝒢 ⊆ 𝒟` be a finite family, weakly
incomparable with signs `(P, Pᶜ)`, whose members contain a common point, with labels
`rᵢ(Iⁱ) ∈ {0, …, T}` nondecreasing under inclusion. If the vectors `r(I)`, `I ∈ 𝒢`, are
pairwise incomparable, then `|𝒢| ≤ (2T + 1)^{m-2}`. -/
def SignedCount (d : Fin m → ℕ) : Prop :=
  ∀ (D : ∀ i, CubeGrid (d i)) (P : Finset (Fin m)) (T : ℕ) (G : Finset (Rectangle d))
    (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)),
    (G : Set (Rectangle d)) ⊆ gridRectangles D →
    SignedWeaklyIncomparable (G : Set (Rectangle d)) P →
    AdmissibleLabels (G : Set (Rectangle d)) T G r →
    (G : Set (Rectangle d)).Pairwise (fun I J => ¬ labelVector r I ≤ labelVector r J) →
      G.card ≤ (2 * T + 1) ^ (m - 2)

/-- **The width bound used for the dyadic endpoint under weak incomparability with mixed signs**: a family weakly incomparable with
signs satisfies `W_ℰ(T) ≤ (2T + 1)^{m-2}` for every integer `T ≥ 0`. -/
def SignedWidthCount (d : Fin m → ℕ) : Prop :=
  ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m)),
    E ⊆ gridRectangles D → SignedWeaklyIncomparable E P →
    ∀ T : ℕ, widthCount E T ≤ (2 * T + 1) ^ (m - 2)

/-- **The two-parameter signed estimate** (source preceding the dyadic endpoint under weak incomparability with mixed signs). For
`m = 2`, intersecting rectangles of a family weakly incomparable with signs are nested,
and `M_{ℰ,μ}` is of weak type `(1,1)` with constant one for every measure `μ`:
`μ{M_{ℰ,μ} f > λ} ≤ ∫ |f|/λ dμ`, with the half-open dyadic rectangles. -/
def SignedNestedWeak : Prop :=
  ∀ (d : Fin 2 → ℕ) (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin 2)),
    E ⊆ gridRectangles D → SignedWeaklyIncomparable E P →
    ∀ μ : Measure (Point d), FixedFamily.EndpointEstimate μ rectangleIco E 0 1

/-- **The dyadic signed estimate** (the dyadic endpoint under weak incomparability with mixed signs). Let `m ≥ 3`, `dμ = w dx` with
`[w]_{A_s} ≤ A`, and let `ℰ ⊆ 𝒟` be weakly incomparable with signs `(P, Pᶜ)`. Then
`μ{M_{ℰ,μ} f > λ} ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^{m-2} dμ` for every
`f ∈ L¹_loc(μ)` and `λ > 0`, with `C` depending on `m, d, s, A`. -/
def SignedDyadic (d : Fin m → ℕ) : Prop :=
  3 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m)),
    E ⊆ gridRectangles D → SignedWeaklyIncomparable E P →
    ∀ f : Point d → ℝ, LocallyIntegrable f (weightedMeasure w) → ∀ lam : ℝ, 0 < lam →
      weightedMeasure w {x | ENNReal.ofReal lam < measureMaximal (weightedMeasure w) E f x} ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
          Real.log (Real.exp 1 + |f x| / lam) ^ ((m : ℝ) - 2)) ∂(weightedMeasure w)

/-- **Small mutual overlap** (the sparse overlap for mixed signs). Let `m ≥ 3` and `dμ = w dx` with
`[w]_{A_s} ≤ A`. There are `0 < ρ_μ < 1/2` (as in the signed small-overlap condition) and constants
`a, c > 0`, `C`, depending on `m, d, s, A`, such that every finite `𝒢 ⊆ 𝒟` weakly
incomparable with signs and satisfying the small mutual overlap condition with `ρ_μ` has
`μ{h_𝒢 > t} ≤ C exp(-a t^{1/(m-2)}) μ(sh 𝒢)` for `t > 0` and
`∫_{sh 𝒢} exp(c h_𝒢^{1/(m-2)}) dμ ≤ C μ(sh 𝒢)`. -/
def SignedOverlap (d : Fin m → ℕ) : Prop :=
  3 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ,
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (G : Finset (Rectangle d)) (P : Finset (Fin m)),
    (G : Set (Rectangle d)) ⊆ gridRectangles D →
    SignedWeaklyIncomparable (G : Set (Rectangle d)) P →
    SmallOverlap ρ (G : Set (Rectangle d)) →
      (∀ t : ℝ, 0 < t →
        weightedMeasure w {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} ≤
          ENNReal.ofReal (C * Real.exp (-a * t ^ (1 / ((m : ℝ) - 2)))) *
            weightedMeasure w (shadow (G : Set (Rectangle d)))) ∧
      ∫⁻ x in shadow (G : Set (Rectangle d)),
          exp (ENNReal.ofReal c * overlap (G : Set (Rectangle d)) x ^ (1 / ((m : ℝ) - 2)))
          ∂(weightedMeasure w) ≤
        ENNReal.ofReal C * weightedMeasure w (shadow (G : Set (Rectangle d)))

/-- **Maximal estimates and sparse overlap** (the maximal and sparse overlap estimates for signed families). Let `m ≥ 2`,
`dμ = w dx` with `[w]_{A_s} ≤ A`, and let `𝒢 ⊆ 𝒟` be weakly incomparable with signs.
Then `‖M_{𝒢,μ} f‖_{L^p(μ)} ≤ C (p')^{m-1} ‖f‖_{L^p(μ)}` for `1 < p < ∞`. If `𝒢` is
`η`-sparse with respect to `μ`, `0 < η ≤ 1`, then
`‖h_𝒢‖_{L^q(μ)} ≤ C η⁻¹ q^{m-1} μ(sh 𝒢)^{1/q}` for `1 ≤ q < ∞` and
`∫_{sh 𝒢} exp(c (η h_𝒢)^{1/(m-1)}) dμ ≤ C μ(sh 𝒢)`. The family need not be finite;
`c > 0` and `C` depend on `m, d, s, A`. -/
def SignedMaximalOverlap (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∃ c C : ℝ, 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)) (P : Finset (Fin m)),
    G ⊆ gridRectangles D → SignedWeaklyIncomparable G P →
      (∀ p : ℝ, 1 < p →
        MaximalBound (weightedMeasure w) G p (C * (p / (p - 1)) ^ ((m : ℝ) - 1))) ∧
      ∀ eta : ℝ, 0 < eta → eta ≤ 1 → MeasureSparse (weightedMeasure w) eta G →
        (∀ q : ℝ, 1 ≤ q →
          eLpNorm (overlap G) (ENNReal.ofReal q) (weightedMeasure w) ≤
            ENNReal.ofReal (C * eta⁻¹ * q ^ ((m : ℝ) - 1)) *
              weightedMeasure w (shadow G) ^ (1 / q)) ∧
        ∫⁻ x in shadow G,
            exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ (1 / ((m : ℝ) - 1)))
            ∂(weightedMeasure w) ≤
          ENNReal.ofReal C * weightedMeasure w (shadow G)

end Signed

/-! ## The four-parameter Soria estimate -/

namespace Soria

open LabelCounting

/-- **Soria count** (the incomparable vectors with two distinguished coordinates). Every coupled weakly incomparable `ℰ ⊆ 𝒟` in four
parameters satisfies `W_ℰ(T) ≤ 2T + 1 + T √(2T + 1)` for every integer `T ≥ 0`. -/
def SoriaCount : Prop :=
  ∀ (d : Fin 4 → ℕ) (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)),
    E ⊆ gridRectangles D → CoupledWeaklyIncomparable E →
    ∀ T : ℕ, (widthCount E T : ℝ) ≤ 2 * T + 1 + T * Real.sqrt (2 * T + 1)

/-- **The distinct-label count for coupled families** (proof of the endpoint with two distinguished coordinates): the
triple exclusions give `N_ℰ(T) ≤ 1 + 4T + 6T²` by the label count under exclusions on every set of k + 1 coordinates with `k = 2`. -/
def SoriaDistinctCount : Prop :=
  ∀ (d : Fin 4 → ℕ) (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)),
    E ⊆ gridRectangles D → CoupledWeaklyIncomparable E →
    ∀ T : ℕ, distinctCount E T ≤ 1 + 4 * T + 6 * T ^ 2

/-- **The dyadic Soria estimate** (the endpoint with two distinguished coordinates). Let `ℰ ⊆ 𝒟` be coupled weakly
incomparable in four parameters and `dμ = w dx` with `[w]_{A_s} ≤ A`. Then
the logarithmic endpoint inequality holds with `α = 3/2`, the strong bound with power growth in p′ holds with `β = 2`, and every
finite `𝒢 ⊆ ℰ` that is `η`-sparse with respect to `μ` satisfies
`∫_{sh 𝒢} exp(c (η h_𝒢)^{1/2}) dμ ≤ C μ(sh 𝒢)`. The constants `c > 0` and `C` depend on
`d, s, A`. -/
def DyadicSoria : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∃ c C : ℝ, 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    CoupledWeaklyIncomparable E →
      (∀ f : Point d → ℝ, LocallyIntegrable f (weightedMeasure w) → ∀ lam : ℝ, 0 < lam →
        weightedMeasure w {x | ENNReal.ofReal lam < measureMaximal (weightedMeasure w) E f x} ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
            Real.log (Real.exp 1 + |f x| / lam) ^ (3 / 2 : ℝ)) ∂(weightedMeasure w)) ∧
      (∀ p : ℝ, 1 < p → p ≤ 2 →
        MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ (2 : ℝ))) ∧
      ∀ (eta : ℝ) (G : Finset (Rectangle d)), (G : Set (Rectangle d)) ⊆ E → 0 < eta →
        MeasureSparse (weightedMeasure w) eta (G : Set (Rectangle d)) →
        ∫⁻ x in shadow (G : Set (Rectangle d)),
            exp (ENNReal.ofReal c *
              (ENNReal.ofReal eta * overlap (G : Set (Rectangle d)) x) ^ (1 / 2 : ℝ))
            ∂(weightedMeasure w) ≤
          ENNReal.ofReal C * weightedMeasure w (shadow (G : Set (Rectangle d)))

end Soria

end

end Zygmund.DyadicFamilies
