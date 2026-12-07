module

public import Zygmund.FixedFamily.Statements

/-!
# The halo hypothesis and the strengthened fixed-family statements

The fixed-family converses hold under
the fixed-family halo bound: for some `K < ∞` and every finite union `U` of
members of `E`,

  `μ{M_{E,μ} 1_U ≥ 1/2} ≤ K μ(U)`.

An `L²(μ)` bound `A` for `M_{E,μ}` gives this with `K = 4 A²` by Chebyshev's inequality,
but the halo estimate itself is the input of the selection lemma and of the converses.
This module defines the halo estimate and states, with explicit constants, the results
of the fixed-family estimates in their strengthened form. It imports only the definitions and the statements
of `Zygmund.FixedFamily.Statements`, and no proofs.

| Lean | Mathematical meaning |
| --- | --- |
| `HaloEstimate μ S E K` | the fixed-family halo bound with constant `K` |
| `FixedEndpointStrongPower` | the passage from the endpoint to strong L^p, constant `C_α A^{1/p} (p')^{α+1}` |
| `MomentsToExponentialSharp` | the moments and exponential integrability (1), `c = ½ (eB)^{-1/β}`, factor `e + 1` |
| `ExponentialToMomentsSharp` | the moments and exponential integrability (2), `max(1, C) (β/(ec))^β`, `q ≥ 1` |
| `FixedStrongOverlapSharp` | the passage from strong L^p to sparse overlap with both conclusions |
| `HaloOfStrongBound` | the sufficient condition `K = 4 ‖M_{E,μ}‖²_{2→2}` for the fixed-family halo bound |
| `HaloSelection` | the selection in a prescribed order |
| `FixedFiniteReduction` | the reduction to finite families |
| `HaloOverlapStrong` | the passage from sparse overlap to strong L^p, constant `C_{β,K} B` |
| `HaloOverlapEndpoint` | the passage from sparse overlap to the endpoint, constant depending on `γ, c, C, K` |

As in `Zygmund.FixedFamily.Statements`, the estimates for a family `E`
assume that its members `S R` are measurable sets of finite measure and, where the
argument uses finite subfamilies (the reduction to finite families), that the
maximal function is exhausted by finite subfamilies (`FiniteExhaustion`).
`FixedFiniteReduction` itself assumes only that `E` is countable or has open members, and
measurability of the members for its transfer of estimates.
-/

open MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.FixedFamily

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

universe u

noncomputable section

/-! ## The halo hypothesis -/

/-- The fixed-family halo bound with constant `K`: every finite union `U` of members of
`E` satisfies `μ{M_{E,μ} 1_U ≥ 1/2} ≤ K μ(U)`. -/
def HaloEstimate {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)) (K : ℝ) : Prop :=
  ∀ U ⊆ E, U.Finite →
    μ {x | 1 / 2 ≤ setAverageMaximal μ S E ((setShadow S U).indicator fun _ => 1) x} ≤
      ENNReal.ofReal K * μ (setShadow S U)

/-! ## From the endpoint to the strong bound, with the power of the constant -/

/-- **Endpoint to strong bound** (the passage from the endpoint to strong L^p). For `α ≥ 0` there is `C_α`
such that an endpoint estimate with logarithmic power `α` and constant `A ≥ 0` gives
`‖M_{E,μ} f‖_{Lᵖ(μ)} ≤ C_α A^{1/p} (p')^{α+1} ‖f‖_{Lᵖ(μ)}` for `1 < p ≤ 2`. -/
def FixedEndpointStrongPower : Prop :=
  ∀ α : ℝ, 0 ≤ α → ∃ Cα : ℝ, ∀ A : ℝ, 0 ≤ A →
    ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
      (E : Set (Rectangle d)),
      IsLocallyFiniteMeasure μ → (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
      FiniteExhaustion μ S E → EndpointEstimate μ S E α A →
        ∀ p : ℝ, 1 < p → p ≤ 2 →
          StrongBound μ S E p (Cα * A ^ (1 / p) * (p / (p - 1)) ^ (α + 1))

/-! ## Moments and exponential integrability -/

/-- **Moments give exponential integrability** (the moments and exponential integrability (1)). Let `ν` be a
finite measure, `H ≥ 0` measurable, `β > 0` and `B > 0`. If
`‖H‖_{L^q(ν)} ≤ B q^β ν(X)^{1/q}` for every `q ≥ 2`, then
`∫ exp(c H^{1/β}) dν ≤ (e + 1) ν(X)` with `c = ½ (eB)^{-1/β}`. -/
def MomentsToExponentialSharp : Prop :=
  ∀ β B : ℝ, 0 < β → 0 < B →
    ∀ (X : Type u) [MeasurableSpace X] (ν : Measure X), IsFiniteMeasure ν →
    ∀ H : X → ℝ, Measurable H → (∀ x, 0 ≤ H x) →
      (∀ q : ℝ, 2 ≤ q →
        eLpNorm H (ENNReal.ofReal q) ν ≤ ENNReal.ofReal (B * q ^ β) * ν univ ^ (1 / q)) →
      ∫⁻ x, ENNReal.ofReal
          (Real.exp (1 / 2 * (Real.exp 1 * B) ^ (-1 / β) * H x ^ (1 / β))) ∂ν ≤
        ENNReal.ofReal (Real.exp 1 + 1) * ν univ

/-- **Exponential integrability gives moments** (the moments and exponential integrability (2)). Let `ν` be a
finite measure, `H ≥ 0` measurable and `β > 0`. If `∫ exp(c H^{1/β}) dν ≤ C ν(X)` with
`c, C > 0`, then `‖H‖_{L^q(ν)} ≤ max(1, C) (β/(ec))^β q^β ν(X)^{1/q}` for every `q ≥ 1`. -/
def ExponentialToMomentsSharp : Prop :=
  ∀ β c C : ℝ, 0 < β → 0 < c → 0 < C →
    ∀ (X : Type u) [MeasurableSpace X] (ν : Measure X), IsFiniteMeasure ν →
    ∀ H : X → ℝ, Measurable H → (∀ x, 0 ≤ H x) →
      ∫⁻ x, ENNReal.ofReal (Real.exp (c * H x ^ (1 / β))) ∂ν ≤ ENNReal.ofReal C * ν univ →
      ∀ q : ℝ, 1 ≤ q →
        eLpNorm H (ENNReal.ofReal q) ν ≤
          ENNReal.ofReal (max 1 C * (β / (Real.exp 1 * c)) ^ β * q ^ β) * ν univ ^ (1 / q)

/-- **Strong bound to sparse overlap** (the passage from strong L^p to sparse overlap). If
`‖M_{E,μ}‖_{Lᵖ(μ) → Lᵖ(μ)} ≤ B (p')^β` for `1 < p ≤ 2`, with `β > 0` and `B > 0`, then for
`0 < η ≤ 1` every finite `η`-sparse `G ⊆ E` satisfies
`‖η h_G‖_{L^q(μ)} ≤ B q^β μ(sh G)^{1/q}` for `q ≥ 2`, and
`∫_{sh G} exp(c (η h_G)^{1/β}) dμ ≤ (e + 1) μ(sh G)` with `c = ½ (eB)^{-1/β}`. -/
def FixedStrongOverlapSharp : Prop :=
  ∀ β B : ℝ, 0 < β → 0 < B → ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    IsLocallyFiniteMeasure μ → (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
    FiniteExhaustion μ S E → StrongEstimate μ S E β B →
      ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
        SparseMomentEstimate μ S E eta β B ∧
        SparseExponentialEstimate μ S E eta β (1 / 2 * (Real.exp 1 * B) ^ (-1 / β))
          (Real.exp 1 + 1)

/-! ## The halo estimate and the selection -/

/-- **The `L²` sufficient condition for the halo estimate** (after the fixed-family halo bound). If
`‖M_{E,μ}‖_{L²(μ) → L²(μ)} ≤ A`, then the fixed-family halo bound holds with `K = 4 A²`. -/
def HaloOfStrongBound : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (A : ℝ),
    (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) → FiniteExhaustion μ S E →
    StrongBound μ S E 2 A → HaloEstimate μ S E (4 * A ^ 2)

/-- **Selection under a halo bound** (the selection in a prescribed order). Assume the fixed-family halo bound with
constant `K`. List distinct members `I₀, I₁, …` of `E` and keep `I_k` exactly when
`μ(I_k ∩ U_k) ≤ ½ μ(I_k)`, where `U_k` is the union of the members kept before `I_k`.
The kept family is `1/2`-sparse, and for every initial segment `I₀, …, I_{n-1}`, with `U_n`
the union of its kept members, `μ(I₀ ∪ ⋯ ∪ I_{n-1}) ≤ K μ(U_n)`. -/
def HaloSelection : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (K : ℝ),
    (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) → HaloEstimate μ S E K →
    ∀ l : List (Rectangle d), l.Nodup → (∀ R ∈ l, R ∈ E) →
      ∃ keep : Rectangle d → Prop,
        (∀ (k : ℕ) (hk : k < l.length),
          keep l[k] ↔
            μ (S l[k] ∩ setShadow S {R | R ∈ l.take k ∧ keep R}) ≤ 1 / 2 * μ (S l[k])) ∧
        SetSparse μ S (1 / 2) {R | R ∈ l ∧ keep R} ∧
        ∀ n : ℕ,
          μ (setShadow S {R | R ∈ l.take n}) ≤
            ENNReal.ofReal K * μ (setShadow S {R | R ∈ l.take n ∧ keep R})

/-- **Reduction to finite families**. Let `E` be a countable
family or a family of open sets. For every `f` there are increasing finite `F_n ⊆ E` with
`M_{F_n,μ} f ↑ M_{E,μ} f` at every point. In particular, when the members are measurable,
an `Lᵖ(μ)` bound or an endpoint estimate holding with the same constant for every finite
subfamily of `E` holds for `E`. -/
def FixedFiniteReduction : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)), (E.Countable ∨ ∀ R ∈ E, IsOpen (S R)) →
    (∀ f : Point d → ℝ, ∃ F : ℕ → Set (Rectangle d), Monotone F ∧
      (∀ N, F N ⊆ E ∧ (F N).Finite) ∧
      (∀ x, Monotone fun N => setAverageMaximal μ S (F N) f x) ∧
      ∀ x, setAverageMaximal μ S E f x = ⨆ N, setAverageMaximal μ S (F N) f x) ∧
    ((∀ R ∈ E, MeasurableSet (S R)) →
      (∀ p B : ℝ, 0 < p → (∀ F ⊆ E, F.Finite → StrongBound μ S F p B) →
        StrongBound μ S E p B) ∧
      (∀ α C : ℝ, (∀ F ⊆ E, F.Finite → EndpointEstimate μ S F α C) →
        EndpointEstimate μ S E α C))

/-! ## From sparse overlap back to the maximal estimates, under the halo hypothesis -/

/-- **Sparse overlap to the strong bound** (the passage from sparse overlap to strong L^p). Assume
the fixed-family halo bound with constant `K`. If every finite `1/2`-sparse `G ⊆ E` satisfies
`‖h_G‖_q ≤ B q^β μ(sh G)^{1/q}` for `q ≥ 2`, with `β > 0` and `B > 0`, then
`‖M_{E,μ}‖_{Lᵖ(μ) → Lᵖ(μ)} ≤ C B (p')^β` for `1 < p ≤ 2`, with `C` depending only on `β`
and `K`. -/
def HaloOverlapStrong : Prop :=
  ∀ β K : ℝ, 0 < β → ∃ C : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)) (B : ℝ), 0 < B →
    IsLocallyFiniteMeasure μ → (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
    FiniteExhaustion μ S E → HaloEstimate μ S E K →
    (∀ G ⊆ E, G.Finite → SetSparse μ S (1 / 2) G → ∀ q : ℝ, 2 ≤ q →
      eLpNorm (setOverlap S G) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)) →
      StrongEstimate μ S E β (C * B)

/-- **Sparse exponential integrability to the endpoint** (the passage from sparse overlap to the endpoint).
Assume the fixed-family halo bound with constant `K`. If the sparse exponential overlap bound holds with power `1/γ`
and constants `c > 0`, `C` for every finite `1/2`-sparse subfamily of `E`, then
the logarithmic endpoint inequality holds with logarithmic power `γ` and a constant depending only on
`γ`, `c`, `C` and `K`. -/
def HaloOverlapEndpoint : Prop :=
  ∀ γ c C K : ℝ, 0 < γ → 0 < c → ∃ C' : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ)
    (μ : Measure (Point d)) (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    IsLocallyFiniteMeasure μ → (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
    FiniteExhaustion μ S E →
    HaloEstimate μ S E K → HalfSparseExponential μ S E γ c C →
      EndpointEstimate μ S E γ C'

end

end Zygmund.DyadicFamilies.FixedFamily
