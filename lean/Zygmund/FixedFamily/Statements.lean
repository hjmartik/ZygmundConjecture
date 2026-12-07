module

public import Zygmund.FixedFamily.Definitions

/-!
# Fixed-family estimates: statements

The statements relate the endpoint, strong maximal and sparse overlap estimates
for a fixed family. Their definitions are in `Zygmund.FixedFamily.Definitions`.

Throughout, `μ` is a measure on `Point d = ℝ^{d₁+⋯+dₘ}` and the family consists of the
sets `S R` for `R ∈ E`. The implications are stated for families whose members are
measurable sets of finite measure and whose maximal function is exhausted by finite
subfamilies (`FiniteExhaustion`). For a locally finite measure, half-open dyadic and open rectangle families have these properties (`DyadicOrOpenFamilyData`); so do all countable families
of measurable bounded sets (`CountableFiniteExhaustion`). The standing assumption of
the fixed-family estimates that `M_{E,μ}` is bounded on `L²(μ)` is written `StrongBound μ S E 2 A`; then
`K = 4 A²` bounds the constant `4 ‖M_{E,μ}‖²_{L²(μ) → L²(μ)}` of the fixed-family halo bound.

The constants are uniform: each statement fixes the exponents and the constants of its
hypotheses, then asserts one constant valid for every dimension, measure and family.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.FixedFamily

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

noncomputable section

/-! ## Passage from finite subfamilies -/

/-- Countable families, in particular families of dyadic rectangles, satisfy
`FiniteExhaustion`. -/
def CountableFiniteExhaustion : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)), E.Countable → FiniteExhaustion μ S E

/-- Families of open sets satisfy `FiniteExhaustion`: at every rational level, the union of
the members with larger average has a countable subcover. -/
def OpenFiniteExhaustion : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)), (∀ R ∈ E, IsOpen (S R)) → FiniteExhaustion μ S E

/-- For a locally finite measure, the members of a dyadic or open rectangle family are measurable
sets of finite measure, and the family satisfies `FiniteExhaustion`. -/
def DyadicOrOpenFamilyData : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)), IsLocallyFiniteMeasure μ → DyadicOrOpenFamily S E →
      (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) ∧ FiniteExhaustion μ S E

/-! ## Powers above two -/

/-- **Hölder for `p > 2`** (the strong estimate with power growth in p′). For `p > 2`,
`M_{E,μ} f ≤ [M_{E,μ}(|f|^{p/2})]^{2/p}` pointwise, and an `L²(μ)` bound `A` gives the
`Lᵖ(μ)` bound `A^{2/p}`. -/
def FixedPower : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (p A : ℝ), 2 < p → 0 ≤ A →
    (∀ f : Point d → ℝ, AEMeasurable f μ → ∀ x,
      setAverageMaximal μ S E f x ≤
        setAverageMaximal μ S E (fun y => |f y| ^ (p / 2)) x ^ (2 / p)) ∧
    (StrongBound μ S E 2 A → StrongBound μ S E p (A ^ (2 / p)))

/-! ## From the endpoint to the strong bound -/

/-- **Endpoint to strong bound** (the passage from the endpoint to strong L^p). An endpoint estimate with
logarithmic power `α ≥ 0` and constant `C` gives the strong estimate with power `α + 1`,
with a constant depending only on `α` and `C`. -/
def FixedEndpointStrong : Prop :=
  ∀ α C : ℝ, 0 ≤ α → ∃ C' : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    IsLocallyFiniteMeasure μ → (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
    FiniteExhaustion μ S E →
    EndpointEstimate μ S E α C → StrongEstimate μ S E (α + 1) C'

/-! ## From the strong bound to sparse overlap -/

/-- **Strong bound to sparse moments** (the passage from strong L^p to sparse overlap). If
`‖M_{E,μ}‖_{Lᵖ(μ) → Lᵖ(μ)} ≤ B (p')^β` for `1 < p ≤ 2`, with `β > 0`, then every finite
`η`-sparse `G ⊆ E` satisfies `‖η h_G‖_{L^q(μ)} ≤ B q^β μ(sh G)^{1/q}` for `q ≥ 2`. -/
def FixedStrongOverlap : Prop :=
  ∀ β B : ℝ, 0 < β → ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    IsLocallyFiniteMeasure μ → (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
    FiniteExhaustion μ S E → StrongEstimate μ S E β B →
      ∀ eta : ℝ, 0 < eta → eta ≤ 1 → SparseMomentEstimate μ S E eta β B

/-- **Moments to exponential integrability** (the passage from strong L^p to sparse overlap, first half of the
equivalence). Sparse moment bounds `‖η h_G‖_q ≤ B q^β μ(sh G)^{1/q}`, `q ≥ 2`, give
`∫_{sh G} exp(c (η h_G)^{1/β}) dμ ≤ C μ(sh G)`, with `c > 0` and `C` depending only on
`β` and `B`. -/
def SparseMomentsExponential : Prop :=
  ∀ β B : ℝ, 0 < β → ∃ c C : ℝ, 0 < c ∧ ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
    ∀ eta : ℝ, 0 < eta →
      SparseMomentEstimate μ S E eta β B → SparseExponentialEstimate μ S E eta β c C

/-- **Exponential integrability to moments** (the passage from strong L^p to sparse overlap, second half of the
equivalence). The bound `∫_{sh G} exp(c (η h_G)^{1/β}) dμ ≤ C μ(sh G)` gives
`‖η h_G‖_q ≤ B q^β μ(sh G)^{1/q}` for `q ≥ 2`, with `B` depending only on `β`, `c` and `C`. -/
def SparseExponentialMoments : Prop :=
  ∀ β c C : ℝ, 0 < β → 0 < c → ∃ B : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
    ∀ eta : ℝ, 0 < eta →
      SparseExponentialEstimate μ S E eta β c C → SparseMomentEstimate μ S E eta β B

/-! ## The ordered selection -/

/-- **The halo estimate** (the fixed-family halo bound). If `‖M_{E,μ}‖_{L²(μ) → L²(μ)} ≤ A`, then for
every finite union `U` of members of `E`, `μ{M_{E,μ} 1_U ≥ 1/2} ≤ 4 A² μ(U)`. -/
def FixedHalo : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (A : ℝ),
    (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) → FiniteExhaustion μ S E →
    StrongBound μ S E 2 A →
    ∀ U ⊆ E, U.Finite →
      μ {x | 1 / 2 ≤ setAverageMaximal μ S E ((setShadow S U).indicator fun _ => 1) x} ≤
        ENNReal.ofReal (4 * A ^ 2) * μ (setShadow S U)

/-- **The ordered half-sparse selection** (the selection preceding
the passage from sparse overlap to strong L^p). List a finite subfamily of `E` in any order `I₀, I₁, …`
and keep `I_k` exactly when at least half of its measure lies outside the union `U_k` of
the members kept before it. The kept family is `1/2`-sparse. For every initial segment
`I₀, …, I_{k-1}`, with `U_k` the union of its kept members, the shadow of the segment
lies, up to a `μ`-null set, in `{M 1_{U_k} ≥ 1/2}` for the maximal function of the listed
family, and `μ(I₀ ∪ ⋯ ∪ I_{k-1}) ≤ 4 A² μ(U_k)` when `‖M_{E,μ}‖_{L²(μ) → L²(μ)} ≤ A`. -/
def OrderedHalfSparseSelection : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (A : ℝ),
    (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) → FiniteExhaustion μ S E →
    StrongBound μ S E 2 A →
    ∀ l : List (Rectangle d), l.Nodup → (∀ R ∈ l, R ∈ E) →
      ∃ keep : Rectangle d → Prop,
        (∀ (k : ℕ) (hk : k < l.length),
          keep l[k] ↔
            μ (S l[k]) ≤ 2 * μ (S l[k] \ setShadow S {R | R ∈ l.take k ∧ keep R})) ∧
        SetSparse μ S (1 / 2) {R | R ∈ l ∧ keep R} ∧
        ∀ k : ℕ,
          (∀ᵐ x ∂μ, x ∈ setShadow S {R | R ∈ l.take k} →
            1 / 2 ≤ setAverageMaximal μ S {R | R ∈ l}
              ((setShadow S {R | R ∈ l.take k ∧ keep R}).indicator fun _ => 1) x) ∧
          μ (setShadow S {R | R ∈ l.take k}) ≤
            ENNReal.ofReal (4 * A ^ 2) * μ (setShadow S {R | R ∈ l.take k ∧ keep R})

/-! ## From sparse overlap back to the maximal estimates -/

/-- **The coefficient inequality** (the coefficient estimate from sparse overlap). Let `G` be a finite
`1/2`-sparse family such that every subfamily `G' ⊆ G` satisfies
`‖h_{G'}‖_r ≤ B r^β μ(sh G')^{1/r}` for `r ≥ 2`, with `β > 0` and `B > 0`. Then for
coefficients `c_I ≥ 0` and `q ≥ 2`,
`‖∑_{I ∈ G} c_I 1_I‖_{L^q(μ)} ≤ C_β B q^β (∑_{I ∈ G} c_I^q μ(I))^{1/q}`,
with `C_β` depending only on `β`. -/
def FixedCoefficients : Prop :=
  ∀ β : ℝ, 0 < β → ∃ Cβ : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (B : ℝ), 0 < B →
    (∀ R ∈ G, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
    G.Finite → SetSparse μ S (1 / 2) G →
    (∀ G' ⊆ G, ∀ r : ℝ, 2 ≤ r →
      eLpNorm (setOverlap S G') (ENNReal.ofReal r) μ ≤
        ENNReal.ofReal (B * r ^ β) * μ (setShadow S G') ^ (1 / r)) →
    ∀ c : Rectangle d → ℝ, (∀ R, 0 ≤ c R) → ∀ q : ℝ, 2 ≤ q →
      eLpNorm (fun x => ∑' R : G, ENNReal.ofReal (c R.1) * (S R.1).indicator (fun _ => 1) x)
          (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (Cβ * B * q ^ β) *
          (∑' R : G, ENNReal.ofReal (c R.1 ^ q) * μ (S R.1)) ^ (1 / q)

/-- **Half-sparse moments to the strong bound** (the passage from sparse overlap to strong L^p). If
`‖M_{E,μ}‖_{L²(μ) → L²(μ)} ≤ A` and every finite `1/2`-sparse `G ⊆ E` satisfies
`‖h_G‖_q ≤ B q^β μ(sh G)^{1/q}` for `q ≥ 2`, with `β > 0` and `B > 0`, then
`‖M_{E,μ}‖_{Lᵖ(μ) → Lᵖ(μ)} ≤ C B (p')^β` for `1 < p ≤ 2`, with `C` depending only on `β`
and `A`. -/
def FixedOverlapStrong : Prop :=
  ∀ β A : ℝ, 0 < β → ∃ C : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)) (B : ℝ), 0 < B →
    IsLocallyFiniteMeasure μ → (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
    FiniteExhaustion μ S E → StrongBound μ S E 2 A →
    (∀ G ⊆ E, G.Finite → SetSparse μ S (1 / 2) G → ∀ q : ℝ, 2 ≤ q →
      eLpNorm (setOverlap S G) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)) →
      StrongEstimate μ S E β (C * B)

/-- **Young's inequality for the endpoint** (the logarithmic Young function). For `γ > 0`, `c > 0` and
`ε > 0` there is `C_ε` such that `u v ≤ C_ε u [log(e + u)]^γ + ε exp(c v^{1/γ})` for all
`u, v ≥ 0`. -/
def FixedYoung : Prop :=
  ∀ γ c ε : ℝ, 0 < γ → 0 < c → 0 < ε → ∃ Cε : ℝ, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
    u * v ≤ Cε * logPowerOrlicz γ u + ε * Real.exp (c * v ^ (1 / γ))

/-- **Sparse exponential integrability to the endpoint** (the passage from sparse overlap to the endpoint).
If `‖M_{E,μ}‖_{L²(μ) → L²(μ)} ≤ A` and the sparse exponential overlap bound holds with power `1/γ` and
constants `c > 0`, `C` for every finite `1/2`-sparse subfamily of `E`, then
the logarithmic endpoint inequality holds with logarithmic power `γ` and a constant depending only on
`γ`, `c`, `C` and `A`. -/
def FixedOverlapEndpoint : Prop :=
  ∀ γ c C A : ℝ, 0 < γ → 0 < c → ∃ C' : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ)
    (μ : Measure (Point d)) (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    IsLocallyFiniteMeasure μ → (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
    FiniteExhaustion μ S E →
    StrongBound μ S E 2 A → HalfSparseExponential μ S E γ c C →
      EndpointEstimate μ S E γ C'

/-! ## Optimal exponents -/

/-- **Relations between the optimal exponents**. For a fixed dyadic or open rectangle family and a locally finite measure `μ` with
`M_{E,μ}` bounded on `L²(μ)`, if the optimal endpoint, strong and sparse exponential powers
`α`, `β`, `γ` (infima) are finite, then `α ≤ β = γ ≤ α + 1`. -/
def OptimalExponents : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (A : ℝ),
    IsLocallyFiniteMeasure μ → DyadicOrOpenFamily S E → StrongBound μ S E 2 A →
    (endpointPowers μ S E).Nonempty → (strongPowers μ S E).Nonempty →
    (exponentialPowers μ S E).Nonempty →
      sInf (endpointPowers μ S E) ≤ sInf (strongPowers μ S E) ∧
      sInf (strongPowers μ S E) = sInf (exponentialPowers μ S E) ∧
      sInf (exponentialPowers μ S E) ≤ sInf (endpointPowers μ S E) + 1

end

end Zygmund.DyadicFamilies.FixedFamily
