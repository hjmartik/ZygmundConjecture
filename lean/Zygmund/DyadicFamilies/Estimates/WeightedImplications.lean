module

public import Zygmund.Counting.FiniteFamilies.Definitions
public import Zygmund.DyadicFamilies.Containment
public import Zygmund.DependentSides.Soria.Rectangles.RestrictedGraphs
public import Zygmund.Endpoint.ShiftedGrid

/-!
# Estimates for the dyadic classes: statements for all exponents

The estimates include the
strong estimate for every `1 < p < ∞`, and the exponential estimate for every sparse
subfamily `𝒢 ⊆ ℰ`, finite or not.

**Endpoint with two distinguished coordinates**. The class is
`CoupledWeaklyIncomparable`: in the coordinate order `(1, 3, 4, 2)` the family excludes
`(+, -, +)` on every ordered triple (at most one sign change). Besides the endpoint and strong
estimates, the corollary gives the exponential estimate for every `η`-sparse subfamily with
`0 < η ≤ 1` and the small-overlap exponential estimate for every subfamily with small mutual
overlap. The last sentence of the corollary is stated for the dyadic graph families
`scaleRectangles D Γ` with `Γ` among the tuples `(a, b, Φ(a, b), Ψ(Φ(a, b), b))`, `Φ, Ψ`
nondecreasing on their domains (the common exclusion for successive monotone dependence).

**Estimates for the dyadic classes.** For each containment condition, the table
gives a logarithmic endpoint inequality, a strong bound with power growth in `p'`,
and a sparse exponential overlap estimate. For `m ≥ 2` and Lebesgue measure:

| class `ℰ` | endpoint `α` | strong `β` | exponential `1/γ` |
| --- | --- | --- | --- |
| all dyadic rectangles | `m - 1` | `m` | `1/m` |
| incomparable or weakly incomparable | `m - 1` | `m - 1` | `1/(m - 1)` |
| weakly incomparable with mixed signs | `m - 2` | `m - 1` | `1/(m - 1)` |
| at most one sign change (`m = 4`) | `3/2` | `2` | `1/2` |
| no `k + 1` coordinates shattered, `1 ≤ k < m` | `k` | `k` | `1/k` |

The fourth row uses the order `(1, 3, 4, 2)` up to a permutation of the coordinates, that is,
some order of the four coordinates (`OneSignChangeSomeOrder`). A power is *admissible* for a
class when the estimate holds with constants uniform over every product of dyadic grids and
every family of its rectangles in the class. The theorem is stated in three
parts:

* `DyadicClassesUniformEstimates`: the table for Lebesgue measure, constants depending only
  on `m, d`;
* `DyadicClassesWeightedUpperBounds`: the same upper bounds for `dμ = w dx` with `w`
  rectangular `A_∞` (the paragraph *Measures*), with averages, norms and the
  sparse sets taken for `μ`; the constants depend on `d, s` and an upper bound for `[w]_{A_s}`;
* `DyadicClassesSharpness`: for Lebesgue measure, no smaller power is admissible, except that
  in the fourth row the endpoint lower bound is `1`. The optimal
  endpoint power of the fourth row lies in `[1, 3/2]`; its value is open.

Notation as in `Zygmund.Counting.FiniteFamilies.Definitions`: `μ = weightedMeasure w` is
`dμ = w dx`, `[w]_{A_s}` is `rectangularCharacteristic s w`, `M_{ℰ,μ}` is `measureMaximal μ ℰ`,
`sh 𝒢` is `shadow 𝒢` and `h_𝒢` is `overlap 𝒢`. Lebesgue measure is `volume`. Dyadic rectangles
use the `(lower, upper]` sets `rectangle R` of the common geometry; the class predicates of
`Zygmund.DyadicFamilies.Containment` compare the same corners.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies
  Zygmund.DyadicFamilies.LabelCounting

noncomputable section

/-- The four conclusions of the bounds for families with two distinguished coordinates for `dμ = w dx`, a family `ℰ`, the small-overlap
threshold `ρ` and constants `c, C`:
`μ({M_{ℰ,μ} f > λ}) ≤ C ∫ (|f|/λ)[log(e + |f|/λ)]^{3/2} dμ`;
`‖M_{ℰ,μ} f‖_{L^p(μ)} ≤ C (p')² ‖f‖_{L^p(μ)}` for `1 < p < ∞`;
`∫_{sh 𝒢} exp(c (η h_𝒢)^{1/2}) dμ ≤ C μ(sh 𝒢)` for `η`-sparse `𝒢 ⊆ ℰ`, `0 < η ≤ 1`;
`∫_{sh 𝒢} exp(c h_𝒢^{2/3}) dμ ≤ C μ(sh 𝒢)` for `𝒢 ⊆ ℰ` with small mutual overlap `ρ`. -/
def SoriaConclusionsAllExponents {d : Fin 4 → ℕ} (w : Point d → ℝ) (E : Set (Rectangle d))
    (ρ c C : ℝ) : Prop :=
  (∀ f : Point d → ℝ, LocallyIntegrable f (weightedMeasure w) → ∀ lam : ℝ, 0 < lam →
    weightedMeasure w {x | ENNReal.ofReal lam < measureMaximal (weightedMeasure w) E f x} ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
        Real.log (Real.exp 1 + |f x| / lam) ^ (3 / 2 : ℝ)) ∂(weightedMeasure w)) ∧
  (∀ p : ℝ, 1 < p →
    MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ (2 : ℝ))) ∧
  (∀ (eta : ℝ) (G : Set (Rectangle d)), G ⊆ E → 0 < eta → eta ≤ 1 →
    MeasureSparse (weightedMeasure w) eta G →
    ∫⁻ x in shadow G, exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ (1 / 2 : ℝ))
        ∂(weightedMeasure w) ≤
      ENNReal.ofReal C * weightedMeasure w (shadow G)) ∧
  (∀ G : Set (Rectangle d), G ⊆ E → SmallOverlap ρ G →
    ∫⁻ x in shadow G, exp (ENNReal.ofReal c * overlap G x ^ (2 / 3 : ℝ)) ∂(weightedMeasure w) ≤
      ENNReal.ofReal C * weightedMeasure w (shadow G))

/-- **Maximal and overlap estimates** (the endpoint with two distinguished coordinates, the bounds for families with two distinguished coordinates). Let `ℰ ⊆ 𝒟` have at
most one sign change in the order `(1, 3, 4, 2)` and `dμ = w dx` with `[w]_{A_s} ≤ A`. There
are `0 < ρ_μ < 1/2` and `c_μ > 0`, `C_μ`, depending only on `d, s, A`, such that the four
conclusions hold. -/
def DyadicSoriaAllExponents : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ,
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ c C : ℝ, 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      CoupledWeaklyIncomparable E → SoriaConclusionsAllExponents w E ρ c C

/-- **The graph families on their domains** (the endpoint with two distinguished coordinates, last sentence, with
the common exclusion for successive monotone dependence). The four conclusions hold, with `ρ, c, C` depending only on `d, s, A`,
for the rectangles of `D` whose scale tuples lie among `(a, b, Φ(a, b), Ψ(Φ(a, b), b))`, for
all maps `Φ, Ψ` nondecreasing on their domains `A₁, A₂ ⊆ ℝ²`. -/
def DyadicSoriaRestrictedGraphsAllExponents : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ,
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ c C : ℝ, 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (A₁ A₂ : Set (ℝ × ℝ)) (Phi Psi : ℝ × ℝ → ℝ),
      MonotoneOn Phi A₁ → MonotoneOn Psi A₂ →
      ∀ Γ : Set (Fin 4 → ℤ),
        (∀ γ ∈ Γ, (fun i => (γ i : ℝ)) ∈ Soria.coupledTuples A₁ A₂ Phi Psi) →
        SoriaConclusionsAllExponents w (scaleRectangles D Γ) ρ c C

/-! ## The three estimates for one family and one measure -/

section ThreeEstimates

variable {m : ℕ} {d : Fin m → ℕ}

/-- The logarithmic endpoint inequality with power `α` and constant `C`:
`μ({M_{ℰ,μ} f > λ}) ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^α dμ` for every `f ∈ L¹_loc(μ)` and
`λ > 0`. -/
def EndpointBound (μ : Measure (Point d)) (E : Set (Rectangle d)) (α C : ℝ) : Prop :=
  ∀ f : Point d → ℝ, LocallyIntegrable f μ → ∀ lam : ℝ, 0 < lam →
    μ {x | ENNReal.ofReal lam < measureMaximal μ E f x} ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
        Real.log (Real.exp 1 + |f x| / lam) ^ α) ∂μ

/-- The strong estimate with power `β` and constant `C`:
`‖M_{ℰ,μ} f‖_{L^p(μ)} ≤ C (p')^β ‖f‖_{L^p(μ)}` for every `1 < p < ∞`. -/
def StrongBoundAllExponents (μ : Measure (Point d)) (E : Set (Rectangle d)) (β C : ℝ) :
    Prop :=
  ∀ p : ℝ, 1 < p → MaximalBound μ E p (C * (p / (p - 1)) ^ β)

/-- The sparse exponential overlap bound with power `1/γ` and constants
`c, C`: every subfamily `𝒢 ⊆ ℰ`, finite or not, that is `1/2`-sparse with respect to `μ`
satisfies `∫_{sh 𝒢} exp(c h_𝒢^{1/γ}) dμ ≤ C μ(sh 𝒢)`. -/
def SparseExponentialBound (μ : Measure (Point d)) (E : Set (Rectangle d)) (γ c C : ℝ) :
    Prop :=
  ∀ G : Set (Rectangle d), G ⊆ E → MeasureSparse μ (1 / 2) G →
    ∫⁻ x in shadow G, exp (ENNReal.ofReal c * overlap G x ^ (1 / γ)) ∂μ ≤
      ENNReal.ofReal C * μ (shadow G)

/-- The three estimates of one row of the table for the family `ℰ` and the measure `μ`:
endpoint power `α`, strong power `β` and exponential power `1/γ`, with constants `c, C`. -/
def TableRowBounds (μ : Measure (Point d)) (E : Set (Rectangle d)) (α β γ c C : ℝ) : Prop :=
  EndpointBound μ E α C ∧ StrongBoundAllExponents μ E β C ∧ SparseExponentialBound μ E γ c C

end ThreeEstimates

/-! ## Admissible powers for a class

A class of dyadic families is a condition `𝒞` on families of rectangles. A power is
admissible for `𝒞` when one constant serves every product `D` of dyadic grids and every family
`ℰ ⊆ 𝒟` in the class. -/

section Admissible

variable {m : ℕ}

/-- The endpoint power `α` is admissible for Lebesgue measure on the class `𝒞`. -/
def LebesgueEndpointAdmissible (d : Fin m → ℕ) (𝒞 : Set (Rectangle d) → Prop) (α : ℝ) :
    Prop :=
  ∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    𝒞 E → EndpointBound volume E α C

/-- The strong power `β` is admissible for Lebesgue measure on the class `𝒞`. -/
def LebesgueStrongAdmissible (d : Fin m → ℕ) (𝒞 : Set (Rectangle d) → Prop) (β : ℝ) :
    Prop :=
  ∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    𝒞 E → StrongBoundAllExponents volume E β C

/-- The exponential power `1/γ` is admissible for Lebesgue measure on the class `𝒞`: one pair
`c > 0`, `C` serves every `1/2`-sparse subfamily of every family of the class. -/
def LebesgueExponentialAdmissible (d : Fin m → ℕ) (𝒞 : Set (Rectangle d) → Prop) (γ : ℝ) :
    Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)),
    E ⊆ gridRectangles D → 𝒞 E → SparseExponentialBound volume E γ c C

/-- One row of the table for Lebesgue measure: the powers `α`, `β` and `1/γ` are admissible
for the class `𝒞`. -/
def LebesgueTableRow (d : Fin m → ℕ) (𝒞 : Set (Rectangle d) → Prop) (α β γ : ℝ) : Prop :=
  LebesgueEndpointAdmissible d 𝒞 α ∧ LebesgueStrongAdmissible d 𝒞 β ∧
    LebesgueExponentialAdmissible d 𝒞 γ

/-- One row of the table for `dμ = w dx` with `w` rectangular `A_∞`: for every `s > 1` and
every bound `A`, one choice of constants `c > 0`, `C` serves every weight with
`[w]_{A_s} ≤ A`, every product of dyadic grids and every family of the class. -/
def WeightedTableRow (d : Fin m → ℕ) (𝒞 : Set (Rectangle d) → Prop) (α β γ : ℝ) : Prop :=
  ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∃ c C : ℝ, 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D → 𝒞 E →
      TableRowBounds (weightedMeasure w) E α β γ c C

/-- The standard dyadic grid in every block: the cubes `2^k ((0,1]^{dᵢ} + z)`, `k ∈ ℤ`,
`z ∈ ℤ^{dᵢ}` (the shifted grid with zero shift). The examples behind the lower bounds of the
table are families of this grid. -/
def standardGrid (d : Fin m → ℕ) : ∀ i, CubeGrid (d i) :=
  fun i => Endpoint.shiftedGrid (d := d i) fun _ => 0

/-- For Lebesgue measure and the families of the class `𝒞` inside the standard dyadic grid,
no endpoint power `0 ≤ α' < α`, no strong power `0 ≤ β' < β` and no exponential power `1/γ'`
with `0 < γ' < γ` holds with one constant for all these families. Since the class of families
of one fixed grid is smaller than the class over all grids, this is not weaker than
non-admissibility over all grids. -/
def LebesgueLowerBounds (d : Fin m → ℕ) (𝒞 : Set (Rectangle d) → Prop) (α β γ : ℝ) : Prop :=
  (∀ α' : ℝ, 0 ≤ α' → α' < α → ¬ ∃ C : ℝ, ∀ E : Set (Rectangle d),
    E ⊆ gridRectangles (standardGrid d) → 𝒞 E → EndpointBound volume E α' C) ∧
  (∀ β' : ℝ, 0 ≤ β' → β' < β → ¬ ∃ C : ℝ, ∀ E : Set (Rectangle d),
    E ⊆ gridRectangles (standardGrid d) → 𝒞 E → StrongBoundAllExponents volume E β' C) ∧
  (∀ γ' : ℝ, 0 < γ' → γ' < γ → ¬ ∃ c C : ℝ, 0 < c ∧ ∀ E : Set (Rectangle d),
    E ⊆ gridRectangles (standardGrid d) → 𝒞 E → SparseExponentialBound volume E γ' c C)

end Admissible

/-! ## The classes of the table -/

/-- Weak incomparability with mixed signs (the dyadic containment conditions (2)): `ℰ` excludes a pattern
`(P₊, P₋)` on all `m` coordinates with both parts nonempty. -/
def MixedSignsWeaklyIncomparable {m : ℕ} {d : Fin m → ℕ} (E : Set (Rectangle d)) : Prop :=
  ∃ P : Finset (Fin m), SignedWeaklyIncomparable E P

/-- At most one sign change in some order of the four coordinates (the dyadic containment conditions (3)):
the order `(1, 3, 4, 2)` up to a permutation `σ` of the coordinates. Every order of the four
coordinates is `coupledOrder.map σ` for exactly one `σ`. -/
def OneSignChangeSomeOrder {d : Fin 4 → ℕ} (E : Set (Rectangle d)) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), ExcludesAlternatingTriples E (coupledOrder.map σ)

/-! ## The estimates for the dyadic classes -/

/-- **Estimates for the dyadic classes**, Lebesgue measure. For `m ≥ 2` and positive block dimensions, the powers of the table are admissible,
with constants depending only on `m, d`:

* all dyadic rectangles: `m - 1`, `m`, `1/m`;
* weakly incomparable families, and hence incomparable ones: `m - 1`, `m - 1`, `1/(m - 1)`;
* weakly incomparable with mixed signs: `m - 2`, `m - 1`, `1/(m - 1)`;
* no set of `k + 1` coordinates shattered, `1 ≤ k < m`: `k`, `k`, `1/k`;
* at most one sign change in some order of the coordinates, `m = 4`: `3/2`, `2`, `1/2`. -/
def DyadicClassesUniformEstimates : Prop :=
  (∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    LebesgueTableRow d (fun _ => True) ((m : ℝ) - 1) m m ∧
    LebesgueTableRow d (fun E => WeaklyIncomparable E)
      ((m : ℝ) - 1) ((m : ℝ) - 1) ((m : ℝ) - 1) ∧
    LebesgueTableRow d (fun E => MixedSignsWeaklyIncomparable E)
      ((m : ℝ) - 2) ((m : ℝ) - 1) ((m : ℝ) - 1) ∧
    ∀ k : ℕ, 1 ≤ k → k < m → LebesgueTableRow d (fun E => ExcludesOnSubsets E k) k k k) ∧
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) →
    LebesgueTableRow d (fun E => OneSignChangeSomeOrder E) (3 / 2) 2 2

/-- **The upper bounds for rectangular `A_∞` densities** (the estimates for the dyadic classes, paragraph
*Measures*). Every upper bound of the table holds for `dμ = w dx` with `w` rectangular `A_∞`,
with averages, norms and the measures of the sparse sets taken for `μ`; the constants depend
on `d, s` and an upper bound `A` for `[w]_{A_s}`. -/
def DyadicClassesWeightedUpperBounds : Prop :=
  (∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    WeightedTableRow d (fun _ => True) ((m : ℝ) - 1) m m ∧
    WeightedTableRow d (fun E => WeaklyIncomparable E)
      ((m : ℝ) - 1) ((m : ℝ) - 1) ((m : ℝ) - 1) ∧
    WeightedTableRow d (fun E => MixedSignsWeaklyIncomparable E)
      ((m : ℝ) - 2) ((m : ℝ) - 1) ((m : ℝ) - 1) ∧
    ∀ k : ℕ, 1 ≤ k → k < m → WeightedTableRow d (fun E => ExcludesOnSubsets E k) k k k) ∧
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) →
    WeightedTableRow d (fun E => OneSignChangeSomeOrder E) (3 / 2) 2 2

/-- **Sharpness of the table** (the estimates for the dyadic classes), Lebesgue
measure. For `m ≥ 2` and positive block dimensions, no smaller power than the one in the table
holds with one constant for the families of its class inside the standard dyadic grid
(`LebesgueLowerBounds`), the grid of the examples (the volume-one rectangle example, the examples of
Rey, the fixed-factor reductions). The second row is stated for incomparable families, which
are weakly incomparable. The fourth row is stated for the fixed order `(1, 3, 4, 2)`
(`coupledOrder`): the strong power `2` and the exponential power `1/2` are sharp, and no
endpoint power below `1` is admissible; together with the upper bound `3/2` this places the
optimal endpoint power in `[1, 3/2]`. -/
def DyadicClassesSharpness : Prop :=
  (∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    LebesgueLowerBounds d (fun _ => True) ((m : ℝ) - 1) m m ∧
    LebesgueLowerBounds d (fun E => Incomparable E)
      ((m : ℝ) - 1) ((m : ℝ) - 1) ((m : ℝ) - 1) ∧
    LebesgueLowerBounds d (fun E => MixedSignsWeaklyIncomparable E)
      ((m : ℝ) - 2) ((m : ℝ) - 1) ((m : ℝ) - 1) ∧
    ∀ k : ℕ, 1 ≤ k → k < m → LebesgueLowerBounds d (fun E => ExcludesOnSubsets E k) k k k) ∧
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) →
    LebesgueLowerBounds d (fun E => ExcludesAlternatingTriples E coupledOrder) 1 2 2

end

end Zygmund.DyadicFamilies.HalfOpen
