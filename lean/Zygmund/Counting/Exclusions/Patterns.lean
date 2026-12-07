module

public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.Counting.FiniteFamilies.RectangleTransport

/-!
# Restrictions on strict coordinate containment

For intersecting dyadic rectangles `I, J`, let
`a(I,J) = #{i : Iⁱ ⊊ Jⁱ}`. A symmetric, coordinatewise downward closed
set `Λ ⊆ {(a,b) ∈ {0,…,m}² : a+b ≤ m}` containing `(0,0)` restricts
the family when `(a(I,J),a(J,I)) ∈ Λ` for the pairs considered.
The pair condition may apply to all intersecting pairs or to intersecting
incomparable pairs.

| Lean | Meaning |
| --- | --- |
| `IsPairRestriction m Λ` | The closure and symmetry conditions on `Λ` |
| `allPairsMax m Λ` | Largest `k ≤ m` such that all `(a,b)` with `a+b ≤ k` belong to `Λ` |
| `incomparablePairsMax m Λ` | Largest `k_* ≤ m` with the same condition for `a,b ≥ 1` |
| `strictCount I J` | `a(I,J)` |
| `IncomparablePair I J` | Neither rectangle contains the other |
| `RestrictedOnIntersecting Λ ℰ` | Restriction on all intersecting pairs |
| `RestrictedOnIncomparable Λ ℰ` | Restriction on intersecting incomparable pairs |
| `labelLtCount u v` | `#{i : uᵢ < vᵢ}` |
| `distinctCount ℰ T`, `widthCount ℰ T` | Distinct-label and width counts |

The uniform Lebesgue endpoint and strong estimates use half-open dyadic
rectangles. The strong estimates cover `1 < p < ∞`. The corresponding
weighted statements use the density measure `dμ = w dx` with
`[w]_{A_s} ≤ A`.
-/

open MeasureTheory
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Classification

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies.LabelCounting
  Zygmund.DyadicFamilies.FixedFamily

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## The set of allowed pairs and its two maxima -/

/-- `Λ ⊆ {(a, b) ∈ {0, …, m}² : a + b ≤ m}` is symmetric, coordinatewise downward closed and
contains `(0, 0)`. -/
structure IsPairRestriction (m : ℕ) (Λ : Set (ℕ × ℕ)) : Prop where
  sum_le : ∀ p ∈ Λ, p.1 + p.2 ≤ m
  symm : ∀ a b : ℕ, (a, b) ∈ Λ → (b, a) ∈ Λ
  down : ∀ a b a' b' : ℕ, (a, b) ∈ Λ → a' ≤ a → b' ≤ b → (a', b') ∈ Λ
  zero_mem : ((0 : ℕ), (0 : ℕ)) ∈ Λ

/-- `k = max {j ∈ {0, …, m} : (a, b) ∈ Λ for all a, b ∈ {0, …, j} with a + b ≤ j}`.
`Nat.findGreatest P m` is the largest `j ≤ m` with `P j`; here `j = 0` qualifies because
`(0, 0) ∈ Λ`. -/
def allPairsMax (m : ℕ) (Λ : Set (ℕ × ℕ)) : ℕ :=
  Nat.findGreatest (fun j => ∀ a b : ℕ, a + b ≤ j → (a, b) ∈ Λ) m

/-- `k_* = max {j ∈ {0, …, m} : (a, b) ∈ Λ for all a, b ∈ {1, …, j} with a + b ≤ j}`.
The condition is empty for `j ≤ 1`. -/
def incomparablePairsMax (m : ℕ) (Λ : Set (ℕ × ℕ)) : ℕ :=
  Nat.findGreatest (fun j => ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ j → (a, b) ∈ Λ) m

/-! ## Strict containments of an ordered pair -/

/-- `a(I, J) = #{i : Iⁱ ⊊ Jⁱ}`, the number of coordinates in which the half-open cube of `I`
lies strictly inside that of `J`. -/
def strictCount (I J : Rectangle d) : ℕ :=
  (Finset.univ.filter fun i => FactorSSubset I J i).card

/-- The rectangles `I, J` are incomparable: neither half-open rectangle contains the other. -/
def IncomparablePair (I J : Rectangle d) : Prop :=
  ¬ rectangleIco I ⊆ rectangleIco J ∧ ¬ rectangleIco J ⊆ rectangleIco I

/-- `(a(I, J), a(J, I)) ∈ Λ` for every ordered pair of intersecting members of `ℰ`. -/
def RestrictedOnIntersecting (Λ : Set (ℕ × ℕ)) (E : Set (Rectangle d)) : Prop :=
  ∀ I ∈ E, ∀ J ∈ E, RectanglesIntersect I J → (strictCount I J, strictCount J I) ∈ Λ

/-- `(a(I, J), a(J, I)) ∈ Λ` for every ordered pair of intersecting incomparable members of
`ℰ`. -/
def RestrictedOnIncomparable (Λ : Set (ℕ × ℕ)) (E : Set (Rectangle d)) : Prop :=
  ∀ I ∈ E, ∀ J ∈ E, RectanglesIntersect I J → IncomparablePair I J →
    (strictCount I J, strictCount J I) ∈ Λ

/-- The class of families restricted by `Λ` on all intersecting pairs. -/
def intersectingClass (d : Fin m → ℕ) (Λ : Set (ℕ × ℕ)) : FamilyClass d :=
  fun E => RestrictedOnIntersecting Λ E

/-- The class of families restricted by `Λ` on intersecting incomparable pairs. -/
def incomparablePairsClass (d : Fin m → ℕ) (Λ : Set (ℕ × ℕ)) : FamilyClass d :=
  fun E => RestrictedOnIncomparable Λ E

/-- For label vectors, `a(u, v) = #{i : uᵢ < vᵢ}`. -/
def labelLtCount {α : Type*} [LT α] (u v : Fin m → α) : ℕ :=
  (Finset.univ.filter fun i => u i < v i).card

/-- The binomial count `∑_{j < n} C(m, j) T^j`; `∑_{j=0}^{k} C(m, j) T^j` is
`binomialCount m (k + 1) T`. -/
def binomialCount (m n T : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, m.choose j * T ^ j

/-! ## Statements: counts -/

/-- **Intersecting incomparable pairs** (part of the paragraph before
the uniform label bounds under coordinate exclusions). For intersecting rectangles of one product of dyadic grids,
`I` and `J` are incomparable exactly when `a(I, J)` and `a(J, I)` are both positive. -/
def IncomparableIffCountsPos (d : Fin m → ℕ) : Prop :=
  ∀ (D : ∀ i, CubeGrid (d i)) (I J : Rectangle d), I ∈ gridRectangles D → J ∈ gridRectangles D →
    RectanglesIntersect I J → (IncomparablePair I J ↔ 1 ≤ strictCount I J ∧ 1 ≤ strictCount J I)

/-- **Coordinate projections on an antichain** (the endpoint step of the proof of
the uniform label bounds under coordinate exclusions). Let `𝒜 ⊆ {0, …, T}^m` be an antichain such that
`(a(u, v), a(v, u)) ∈ Λ` for all distinct `u, v ∈ 𝒜`. Then
`|𝒜| ≤ ∑_{j=0}^{k_*-1} C(m, j) T^j`. -/
def AntichainProjectionCount : Prop :=
  ∀ (m T : ℕ) (Λ : Set (ℕ × ℕ)), 1 ≤ m → IsPairRestriction m Λ →
    ∀ A : Finset (Fin m → Fin (T + 1)), IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1))) →
    (∀ u ∈ A, ∀ v ∈ A, u ≠ v → (labelLtCount u v, labelLtCount v u) ∈ Λ) →
      A.card ≤ binomialCount m (incomparablePairsMax m Λ) T

/-- **The number of strict containments** (the uniform label bounds under coordinate exclusions). Let `m ≥ 2`, let
`Λ` be as above and `ℰ ⊆ 𝒟`. If `(a(I,J), a(J,I)) ∈ Λ` for all intersecting incomparable
pairs of `ℰ`, then `W_ℰ(T) ≤ ∑_{j=0}^{k_*-1} C(m, j) T^j` and
`N_ℰ(T) ≤ ∑_{j=0}^{k_*} C(m, j) T^j`. If the restriction holds on all intersecting pairs,
then `N_ℰ(T) ≤ ∑_{j=0}^{k} C(m, j) T^j`. -/
def CoordinateLabelCounts (d : Fin m → ℕ) : Prop :=
  2 ≤ m → ∀ Λ : Set (ℕ × ℕ), IsPairRestriction m Λ →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      (RestrictedOnIncomparable Λ E → ∀ T : ℕ,
        widthCount E T ≤ binomialCount m (incomparablePairsMax m Λ) T ∧
        distinctCount E T ≤ binomialCount m (incomparablePairsMax m Λ + 1) T) ∧
      (RestrictedOnIntersecting Λ E → ∀ T : ℕ,
        distinctCount E T ≤ binomialCount m (allPairsMax m Λ + 1) T)

/-! ## Statements: maximal estimates -/

/-- The strong bound with power growth in p′ with power `β` for **every** `1 < p < ∞`, for Lebesgue measure and the
half-open rectangles, with one constant `K` for all half-open grids and all families of the
class: `‖M_ℰ f‖_{L^p} ≤ K (p')^β ‖f‖_{L^p}`. (`UniformStrong` of `DyadicTable` is the same
assertion restricted to `1 < p ≤ 2`.) -/
def UniformStrongAll (C : FamilyClass d) (β : ℝ) : Prop :=
  ∃ K : ℝ, ∀ G : ∀ i, HalfOpenGrid (d i), ∀ E ⊆ halfOpenGridRectangles G, C E →
    ∀ p : ℝ, 1 < p → StrongBound volume rectangleIco E p (K * (p / (p - 1)) ^ β)

/-- The powers `α` (endpoint) and `β` (strong) are the sharp uniform Lebesgue powers of the
class: both estimates hold uniformly, the strong one for all `1 < p < ∞`; no endpoint power
`0 ≤ α' < α` and no strong power `β' < β` holds uniformly. -/
def SharpPowers (C : FamilyClass d) (α β : ℝ) : Prop :=
  UniformEndpoint C α ∧ UniformStrongAll C β ∧
    (∀ α' : ℝ, 0 ≤ α' → α' < α → ¬ UniformEndpoint C α') ∧
    (∀ β' : ℝ, β' < β → ¬ UniformStrongAll C β')

/-- **Weighted upper bounds** (the maximal bounds under coordinate exclusions, last sentence). For `m ≥ 2`,
`dμ = w dx` with `[w]_{A_s} ≤ A` and a family `ℰ` of half-open rectangles of a product of
half-open dyadic grids: if `ℰ` is restricted by `Λ` on intersecting incomparable pairs, then
`μ{M_{ℰ,μ} f > λ} ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^{k_*-1} dμ` for `f ∈ L¹_loc(μ)` and
`‖M_{ℰ,μ} f‖_{L^p(μ)} ≤ C (p')^{k_*} ‖f‖_{L^p(μ)}` for every `1 < p < ∞`; if it is restricted
on all intersecting pairs, the same endpoint estimate holds and the strong estimate holds with
power `k`. Here `M_{ℰ,μ}` averages over the half-open rectangles (`setAverageMaximal`, as in
`EndpointEstimate` and `StrongBound`). The constant depends on `m, d, s, A` and `Λ`. -/
def CoordinateCountsWeighted (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∀ Λ : Set (ℕ × ℕ),
    IsPairRestriction m Λ → ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (G : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles G →
      (RestrictedOnIncomparable Λ E →
        EndpointEstimate (weightedMeasure w) rectangleIco E
          ((incomparablePairsMax m Λ : ℝ) - 1) C ∧
        ∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) rectangleIco E p
          (C * (p / (p - 1)) ^ (incomparablePairsMax m Λ : ℝ))) ∧
      (RestrictedOnIntersecting Λ E →
        EndpointEstimate (weightedMeasure w) rectangleIco E
          ((incomparablePairsMax m Λ : ℝ) - 1) C ∧
        ∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) rectangleIco E p
          (C * (p / (p - 1)) ^ (allPairsMax m Λ : ℝ)))

/-- **Uniform Lebesgue upper bounds** (the maximal bounds under coordinate exclusions). Endpoint power `k_* - 1`
for both classes, strong power `k` for the restriction on all intersecting pairs and `k_*`
for the restriction on intersecting incomparable pairs, the strong estimates for every
`1 < p < ∞`. -/
def CoordinateCountsUpper : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) → ∀ Λ : Set (ℕ × ℕ),
    IsPairRestriction m Λ →
      UniformEndpoint (intersectingClass d Λ) ((incomparablePairsMax m Λ : ℝ) - 1) ∧
      UniformStrongAll (intersectingClass d Λ) (allPairsMax m Λ) ∧
      UniformEndpoint (incomparablePairsClass d Λ) ((incomparablePairsMax m Λ : ℝ) - 1) ∧
      UniformStrongAll (incomparablePairsClass d Λ) (incomparablePairsMax m Λ)

/-- **Strong lower bounds by fixed factors** (proof of the maximal bounds under coordinate exclusions). No uniform
strong power below `k` for the restriction on all intersecting pairs, and none below `k_*`
for the restriction on intersecting incomparable pairs. -/
def CoordinateCountsStrongLower : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) → ∀ Λ : Set (ℕ × ℕ),
    IsPairRestriction m Λ →
      (∀ β : ℝ, β < allPairsMax m Λ → ¬ UniformStrongAll (intersectingClass d Λ) β) ∧
      (∀ β : ℝ, β < incomparablePairsMax m Λ →
        ¬ UniformStrongAll (incomparablePairsClass d Λ) β)

/-- **Endpoint lower bounds** (proof of the maximal bounds under coordinate exclusions). No uniform endpoint power
`0 ≤ α < k_* - 1` for either class. -/
def CoordinateCountsEndpointLower : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) → ∀ Λ : Set (ℕ × ℕ),
    IsPairRestriction m Λ → ∀ α : ℝ, 0 ≤ α → α < (incomparablePairsMax m Λ : ℝ) - 1 →
      ¬ UniformEndpoint (intersectingClass d Λ) α ∧
      ¬ UniformEndpoint (incomparablePairsClass d Λ) α

/-- **The sharp uniform Lebesgue powers** (the maximal bounds under coordinate exclusions):

| pairs tested | endpoint `α` | strong `β` |
| --- | --- | --- |
| all intersecting pairs | `k_* - 1` | `k` |
| intersecting incomparable pairs | `k_* - 1` | `k_*` | -/
def CoordinateCounts : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) → ∀ Λ : Set (ℕ × ℕ),
    IsPairRestriction m Λ →
      SharpPowers (intersectingClass d Λ) ((incomparablePairsMax m Λ : ℝ) - 1)
        (allPairsMax m Λ) ∧
      SharpPowers (incomparablePairsClass d Λ) ((incomparablePairsMax m Λ : ℝ) - 1)
        (incomparablePairsMax m Λ)

/-! ## Statements: the restrictions after the proposition -/

/-- Families with `#{i : Iⁱ ≠ Jⁱ} ≤ k` for every intersecting pair. -/
def unequalFactorsClass (d : Fin m → ℕ) (k : ℕ) : FamilyClass d :=
  fun E => ∀ I ∈ E, ∀ J ∈ E, RectanglesIntersect I J →
    (Finset.univ.filter fun i => I i ≠ J i).card ≤ k

/-- Families with `#{i : Iⁱ ⊊ Jⁱ} ≤ k` for every ordered intersecting pair. -/
def strictFactorsClass (d : Fin m → ℕ) (k : ℕ) : FamilyClass d :=
  fun E => ∀ I ∈ E, ∀ J ∈ E, RectanglesIntersect I J → strictCount I J ≤ k

/-- Families with `#{i : Iⁱ ⊊ Jⁱ} ≤ k` for every ordered intersecting incomparable pair. -/
def strictFactorsIncomparableClass (d : Fin m → ℕ) (k : ℕ) : FamilyClass d :=
  fun E => ∀ I ∈ E, ∀ J ∈ E, RectanglesIntersect I J → IncomparablePair I J →
    strictCount I J ≤ k

/-- **The three restrictions after the maximal bounds under coordinate exclusions**, `1 ≤ k < m`: the sharp
uniform Lebesgue powers `(α, β)` are `(k - 1, k)` for `#{i : Iⁱ ≠ Jⁱ} ≤ k`, `(k, k)` for
`#{i : Iⁱ ⊊ Jⁱ} ≤ k`, and `(k, k + 1)` for `#{i : Iⁱ ⊊ Jⁱ} ≤ k` imposed only on
incomparable pairs. -/
def RestrictionExamples : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
    SharpPowers (unequalFactorsClass d k) ((k : ℝ) - 1) k ∧
    SharpPowers (strictFactorsClass d k) k k ∧
    SharpPowers (strictFactorsIncomparableClass d k) k ((k : ℝ) + 1)

/-! ## Statements: binary labels -/

/-- **Binary patterns** (before the label count under exclusions on every set of k + 1 coordinates). Encode `-` and `+` by `0` and `1`.
A set `V ⊆ {0, 1}^m` realizes the pattern `ε` on `S` (some ordered pair `u, v ∈ V` has
`uᵢ < vᵢ` where `εᵢ = +` and `vᵢ < uᵢ` where `εᵢ = -`, for `i ∈ S`) exactly when its
projection onto `S` contains `ε` and `1 - ε`. Consequently `V` shatters `S` (realizes every
pattern on `S`) exactly when its projection onto `S` is `{0, 1}^S`. -/
def BinaryPatterns : Prop :=
  ∀ (m : ℕ) (V : Set (Fin m → Fin 2)) (S : Finset (Fin m)),
    (∀ ε : Fin m → Fin 2,
      (∃ u ∈ V, ∃ v ∈ V, ∀ i ∈ S, if ε i = 1 then u i < v i else v i < u i) ↔
        (∃ v ∈ V, ∀ i ∈ S, v i = ε i) ∧ (∃ u ∈ V, ∀ i ∈ S, u i = 1 - ε i)) ∧
    ((∀ ε : Fin m → Fin 2,
        ∃ u ∈ V, ∃ v ∈ V, ∀ i ∈ S, if ε i = 1 then u i < v i else v i < u i) ↔
      ∀ ε : Fin m → Fin 2, ∃ v ∈ V, ∀ i ∈ S, v i = ε i)

/-- **The Sauer–Shelah bound** (the label count under exclusions on every set of k + 1 coordinates for `T = 1`). If `V ⊆ {0, 1}^m` has
on every set `S` of `k + 1` coordinates a point `ε ∈ {0, 1}^S` missing from its projection,
then `|V| ≤ ∑_{j=0}^{k} C(m, j)`. -/
def BinarySauerShelah : Prop :=
  ∀ (m k : ℕ) (V : Finset (Fin m → Fin 2)),
    (∀ S : Finset (Fin m), S.card = k + 1 → ∃ ε : Fin m → Fin 2, ∀ v ∈ V, ∃ i ∈ S, v i ≠ ε i) →
      V.card ≤ ∑ j ∈ Finset.range (k + 1), m.choose j

end

end Zygmund.DyadicFamilies.HalfOpen.Classification
