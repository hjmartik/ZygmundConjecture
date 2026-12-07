module

public import Zygmund.Counting.FiniteFamilies.Definitions
public import Zygmund.DyadicFamilies.Containment
public import Zygmund.FixedFamily.Definitions
public import Zygmund.Continuous.PrescribedCover
public import Zygmund.DyadicFamilies.Estimates.WeightedImplications

/-!
# Maximal estimates for graph families and Soria families

The propositions below describe bounds for dyadic families and for open
rectangles with prescribed side lengths.

This module imports definition and statement modules only.

Notation.

* `m ≥ 2` parameters, block dimensions `d i > 0`, `Point d = ℝ^{d₁+⋯+d_m}`. Where the last
  coordinate is distinguished, `m = n + 1` and the free coordinates are `Fin n`.
* Dyadic families: `ℰ ⊆ gridRectangles D` for a product `D` of dyadic grids, with the sets
  `rectangle R`; the containment classes use `SignedWeaklyIncomparable E P` (weak
  incomparability with signs `(P₊, P₋) = (P, Pᶜ)`, both nonempty) and `WeaklyIncomparable`.
  A sign set may be empty, in which case the condition is ordinary weak
  incomparability; this is written as the disjunction of the two predicates.
* Continuous families: `zygmundRectangles d φ` is `𝓡_φ` and `scaleRectangles S` is `𝓡(S)`,
  both with the open sets `Continuous.openRectangle R`, for continuous families.
* `FixedFamily.EndpointEstimate μ S ℰ α C` is the logarithmic endpoint inequality with power `α`;
  `FixedFamily.StrongBound μ S ℰ p B` is `‖M_{ℰ,μ} f‖_{L^p(μ)} ≤ B ‖f‖_{L^p(μ)}`, and
  the strong bound with power growth in p′ with power `β` is this bound with `B = C (p')^β` for every `1 < p < ∞`;
  `Continuous.NormLowerBound volume S ℰ p c` says that the `L^p` operator norm is at least
  `c`. Here `p' = p / (p - 1)`.
* "Endpoint power `α` is sharp" is stated as: `α` is admissible, and every admissible power
  `α' ≥ 0` satisfies `α' ≥ α`.
* `μ = weightedMeasure w` is `dμ = w dx`; a rectangular `A_∞` density is a weight `w` with
  `[w]_{A_s} ≤ A` for some `s > 1` and `A`, and constants indexed by `μ` depend on `s, A`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies.LabelCounting

noncomputable section

/-! ## Auxiliary families -/

/-- The dyadic rectangles of volume one in the product grid `D`
(the volume-one rectangle example). -/
def volumeOneRectangles {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i)) :
    Set (Rectangle d) :=
  {R | R ∈ gridRectangles D ∧ volume (rectangle R) = 1}

/-- The side-length tuples `S × (0, ∞)`: a tuple of `S` followed by a free last side
(an independent side, the k free sides and successive monotone dependence). -/
def adjoinFreeSide {m : ℕ} (S : Set (Fin m → ℝ)) : Set (Fin (m + 1) → ℝ) :=
  {s | Fin.init s ∈ S ∧ 0 < s (Fin.last m)}

/-- The side-length tuples `(s, t, φ(s,t), ψ(s,t))` of two uncoupled dependent sides
(the example with two dependent sides sharing one free side). -/
def uncoupledScales (phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) :
    Set (Fin 4 → ℝ) :=
  Set.range fun st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) =>
    ![(st.1 : ℝ), st.2, phi st, psi st]

/-! ## The Zygmund conjecture -/

/-- **The Zygmund conjecture**. Let
`m = n + 1 ≥ 3`. There is `C_{m,d}` such that for every `φ : (0,∞)^{m-1} → (0,∞)`
nondecreasing in each variable, `|{M_{𝓡_φ} f > λ}| ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^{m-2} dx`
for `f ∈ L¹_loc` and `λ > 0`; the constant is independent of `φ`. For every such `φ`, the
power `m - 2` is sharp: no endpoint power `α < m - 2` is admissible for `𝓡_φ`. -/
def LebesgueMonotoneGraphEndpointAndSharpness : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    (∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      (∀ i, Continuous.MonotoneIn phi i) →
        FixedFamily.EndpointEstimate volume Continuous.openRectangle (zygmundRectangles d phi)
          ((n : ℝ) - 1) C) ∧
    ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), (∀ i, Continuous.MonotoneIn phi i) →
      ∀ α C : ℝ, 0 ≤ α →
        FixedFamily.EndpointEstimate volume Continuous.openRectangle (zygmundRectangles d phi)
          α C →
        (n : ℝ) - 1 ≤ α

/-! ## Rey’s conjecture -/

/-- **A strengthening of Rey's conjecture** (Rey’s conjecture and the associated maximal and sparse overlap estimates, Rey’s conjecture). Let
`m ≥ 2` and `𝒢 ⊆ 𝒟` weakly incomparable. Then `‖M_𝒢 f‖_p ≤ C_{m,d} (p')^{m-1} ‖f‖_p` for
`1 < p < ∞`. If `𝒢` is in addition `1/2`-sparse, then
`∫_{sh 𝒢} exp(c h_𝒢^{1/(m-1)}) dx ≤ C |sh 𝒢|`, with `c > 0` and `C` depending only on
`m, d`. -/
def LebesgueReyMaximalAndOverlapEstimates : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    (∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      WeaklyIncomparable G → ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound volume rectangle G p (C * (p / (p - 1)) ^ ((m : ℝ) - 1))) ∧
    ∃ c C : ℝ, 0 < c ∧ ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)),
      G ⊆ gridRectangles D → WeaklyIncomparable G → MeasureSparse volume (1 / 2) G →
        ∫⁻ x in shadow G, exp (ENNReal.ofReal c * overlap G x ^ (1 / ((m : ℝ) - 1))) ≤
          ENNReal.ofReal C * volume (shadow G)

/-- **Sharpness in Rey’s conjecture** (Rey’s conjecture and the associated maximal and sparse overlap estimates, last sentence). Already for
incomparable families of the standard dyadic grid (`standardGrid`), neither power can be
lowered: no strong power `β < m - 1` and no sparse exponential power `1/γ` with
`γ < m - 1` holds uniformly over the incomparable (respectively `1/2`-sparse incomparable)
families. This lower bound comes from Rey’s simplex example (`[Rey, Section 3.2.2]`). -/
def LebesgueWeaklyIncomparableOptimalPowers : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    (∀ β C : ℝ, β < (m : ℝ) - 1 →
      ¬ ∀ G ⊆ gridRectangles (standardGrid d), Incomparable G → ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound volume rectangle G p (C * (p / (p - 1)) ^ β)) ∧
    (∀ γ c C : ℝ, 0 < γ → γ < (m : ℝ) - 1 → 0 < c →
      ¬ ∀ G ⊆ gridRectangles (standardGrid d), Incomparable G → MeasureSparse volume (1 / 2) G →
        ∫⁻ x in shadow G, exp (ENNReal.ofReal c * overlap G x ^ (1 / γ)) ≤
          ENNReal.ofReal C * volume (shadow G))

/-! ## Dyadic endpoint and maximal estimates -/

/-- **Dyadic Zygmund endpoint** (the dyadic Zygmund endpoint with the last sign distinguished, the dyadic Zygmund endpoint). Let
`m = n + 1 ≥ 3` and let `ℰ ⊆ 𝒟` be weakly incomparable with signs
`P₊ = {1, …, m-1}`, `P₋ = {m}`. Then `M_ℰ` is of weak type `L(log L)^{m-2}`, with a
constant depending only on `m, d`. -/
def LebesgueLastSignDyadicGraphEndpoint : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∃ C : ℝ,
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      SignedWeaklyIncomparable E ({Fin.last n}ᶜ : Finset (Fin (n + 1))) →
        FixedFamily.EndpointEstimate volume rectangle E ((n : ℝ) - 1) C

/-- **Dyadic endpoint by slicing**.
Let `m ≥ 3` and let `ℰ ⊆ 𝒟` be weakly incomparable with signs `(P₊, P₋)`, where
`P₊ = {j}` or `P₋ = {j}`. Then `M_ℰ` is of weak type `L(log L)^{m-2}`, with a constant
depending only on `m, d`. -/
def LebesgueSingletonSignEndpointBySlicing : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 3 ≤ m → (∀ i, 0 < d i) → ∃ C : ℝ,
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      ∀ j : Fin m,
        (SignedWeaklyIncomparable E ({j} : Finset (Fin m)) ∨
          SignedWeaklyIncomparable E ({j}ᶜ : Finset (Fin m))) →
        FixedFamily.EndpointEstimate volume rectangle E ((m : ℝ) - 2) C

/-- **Maximal estimates under weak incomparability with signs** (the maximal estimates under weak incomparability with signs,
the maximal estimates for signed dyadic families). Let `m ≥ 3`.

1. If `ℰ ⊆ 𝒟` is weakly incomparable with signs `(P₊, P₋)` (one sign set may be empty),
   then `‖M_ℰ f‖_p ≤ C_{m,d} (p')^{m-1} ‖f‖_p` for `1 < p < ∞`.
2. If the signs are mixed, `M_ℰ` is of weak type `L(log L)^{m-2}`, with a constant depending
   only on `m, d`.
3. The rectangles of volume one in the standard dyadic grid form a weakly incomparable family
   for which every admissible endpoint power is at least `m - 1`. This is
   the volume-one rectangle example, stated and proved there for the standard grid
   (`standardGrid`). -/
def LebesgueSignedDyadicEstimatesAndObstruction : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 3 ≤ m → (∀ i, 0 < d i) →
    (∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      ((∃ P : Finset (Fin m), SignedWeaklyIncomparable E P) ∨ WeaklyIncomparable E) →
      ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound volume rectangle E p (C * (p / (p - 1)) ^ ((m : ℝ) - 1))) ∧
    (∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      ∀ P : Finset (Fin m), SignedWeaklyIncomparable E P →
        FixedFamily.EndpointEstimate volume rectangle E ((m : ℝ) - 2) C) ∧
    WeaklyIncomparable (volumeOneRectangles (standardGrid d)) ∧
      ∀ α C : ℝ, 0 ≤ α →
        FixedFamily.EndpointEstimate volume rectangle (volumeOneRectangles (standardGrid d)) α C →
        (m : ℝ) - 1 ≤ α

/-! ## The Zygmund estimates for separately monotone maps -/

/-- **Zygmund conjecture with separately monotone `φ`**. Let `m = n + 1 ≥ 3` and let `φ` be separately monotone: in each variable it
is nondecreasing or nonincreasing.

1. `‖M_{𝓡_φ} f‖_p ≤ C_{m,d} (p')^{m-1} ‖f‖_p` for `1 < p < ∞`.
2. If `φ` is moreover nondecreasing in at least one variable (`Continuous.SeparatelyMonotone`),
   the weak `L(log L)^{m-2}` estimate holds, and the power `m - 2` is sharp.
3. If `φ` is nonincreasing in every variable, the endpoint power `m - 1` is admissible, and
   it is required by the volume-one rectangles, `φ(s) = (∏_{i<m} sᵢ^{dᵢ})^{-1/d_m}`.

The upper bounds are uniform in `φ`. For each `φ`, the `m - 1` free sides give
`‖M_{𝓡_φ}‖_{L^p → L^p} ≥ c (p')^{m-1}` for `1 < p ≤ 2`, with `c > 0` depending on `m, d`.
-/
def LebesgueSeparateMonotonicityBounds : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    (∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      (∀ i, Continuous.MonotoneIn phi i ∨ Continuous.AntitoneIn phi i) → ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound volume Continuous.openRectangle (zygmundRectangles d phi) p
          (C * (p / (p - 1)) ^ n)) ∧
    (∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      Continuous.SeparatelyMonotone phi →
        FixedFamily.EndpointEstimate volume Continuous.openRectangle (zygmundRectangles d phi)
          ((n : ℝ) - 1) C) ∧
    (∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), Continuous.SeparatelyMonotone phi →
      ∀ α C : ℝ, 0 ≤ α →
        FixedFamily.EndpointEstimate volume Continuous.openRectangle (zygmundRectangles d phi)
          α C →
        (n : ℝ) - 1 ≤ α) ∧
    (∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      (∀ i, Continuous.AntitoneIn phi i) →
        FixedFamily.EndpointEstimate volume Continuous.openRectangle (zygmundRectangles d phi)
          (n : ℝ) C) ∧
    (∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      (∀ s, (phi s : ℝ) =
        (∏ i, (s i : ℝ) ^ (d i.castSucc : ℝ)) ^ (-(d (Fin.last n) : ℝ)⁻¹)) →
      ∀ α C : ℝ, 0 ≤ α →
        FixedFamily.EndpointEstimate volume Continuous.openRectangle (zygmundRectangles d phi)
          α C →
        (n : ℝ) ≤ α) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      (∀ i, Continuous.MonotoneIn phi i ∨ Continuous.AntitoneIn phi i) →
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        Continuous.NormLowerBound volume Continuous.openRectangle (zygmundRectangles d phi) p
          (c * (p / (p - 1)) ^ n)

/-! ## The estimates for several dependent sides -/

/-- **Two coupled dependent sides** (the estimates for several dependent sides (1)). For the open
rectangles with sides `(s, t, φ(s,t), χ(φ(s,t), t))`, `s, t ∈ (0,∞)`, and `φ, χ`
nondecreasing in each variable: `‖M_ℰ‖_{L^p → L^p} ∼_d (p')²` for `1 < p < ∞`, and `M_ℰ`
has endpoint power at most `3/2`; the upper bounds are uniform in `φ, χ`. -/
def LebesgueFourParameterSuccessiveBounds : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) →
    (∃ C : ℝ, ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi →
        (∀ p : ℝ, 1 < p →
          FixedFamily.StrongBound volume Continuous.openRectangle
            (Continuous.scaleRectangles (d := d) (Continuous.soriaScales phi chi)) p
            (C * (p / (p - 1)) ^ 2)) ∧
        FixedFamily.EndpointEstimate volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d) (Continuous.soriaScales phi chi)) (3 / 2) C) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi → ∀ p : ℝ, 1 < p →
        Continuous.NormLowerBound volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d) (Continuous.soriaScales phi chi)) p
          (c * (p / (p - 1)) ^ 2)

/-- **An independent side** (the estimates for several dependent sides (2)). Adjoining a free fifth
side `u` to any family of `LebesgueFourParameterSuccessiveBounds` gives the endpoint power `2` and the strong
power `3`, both sharp: the upper bounds hold uniformly in `φ, χ`, every admissible endpoint
power is at least `2`, and `‖M_ℰ‖_{L^p → L^p} ≥ c (p')³` for `1 < p < ∞`. -/
def LebesgueSuccessiveBoundsWithIndependentSide : Prop :=
  ∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) →
    (∃ C : ℝ, ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi →
        (∀ p : ℝ, 1 < p →
          FixedFamily.StrongBound volume Continuous.openRectangle
            (Continuous.scaleRectangles (d := d) (adjoinFreeSide (Continuous.soriaScales phi chi)))
            p (C * (p / (p - 1)) ^ 3)) ∧
        FixedFamily.EndpointEstimate volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d) (adjoinFreeSide (Continuous.soriaScales phi chi)))
          2 C) ∧
    (∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi → ∀ α C : ℝ, 0 ≤ α →
        FixedFamily.EndpointEstimate volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d) (adjoinFreeSide (Continuous.soriaScales phi chi)))
          α C →
        2 ≤ α) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi → ∀ p : ℝ, 1 < p →
        Continuous.NormLowerBound volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d) (adjoinFreeSide (Continuous.soriaScales phi chi)))
          p (c * (p / (p - 1)) ^ 3)

/-- **Soria's uncoupled pair** (the estimates for several dependent sides (3)). There is one fixed
pair `φ, ψ`, both nondecreasing in each variable, such that in every dimension the open
rectangles with sides `(s, t, φ(s,t), ψ(s,t))` have sharp endpoint power `2` and sharp
strong power `3`. -/
def LebesgueSharedFreeSideCounterexample : Prop :=
  ∃ phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
    Monotone phi ∧ Monotone psi ∧ ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) →
      (∃ C : ℝ,
        (∀ p : ℝ, 1 < p →
          FixedFamily.StrongBound volume Continuous.openRectangle
            (Continuous.scaleRectangles (d := d) (uncoupledScales phi psi)) p
            (C * (p / (p - 1)) ^ 3)) ∧
        FixedFamily.EndpointEstimate volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d) (uncoupledScales phi psi)) 2 C) ∧
      (∀ α C : ℝ, 0 ≤ α →
        FixedFamily.EndpointEstimate volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d) (uncoupledScales phi psi)) α C →
        2 ≤ α) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 1 < p →
        Continuous.NormLowerBound volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d) (uncoupledScales phi psi)) p
          (c * (p / (p - 1)) ^ 3)

/-- **Monomial dependent sides** (the estimates for several dependent sides (4)). Let `1 ≤ k < m`, the
first `k` sides free and the others monomials `s_j = ∏_{i<k} sᵢ^{a_{ji}}` with real
exponents. Then `‖M_ℰ‖_{L^p → L^p} ∼_{m,d} (p')^k` for `1 < p < ∞`, uniformly in the
exponents. If one free side occurs in no monomial, the endpoint power `k - 1` is admissible,
uniformly in the exponents, and sharp. -/
def LebesgueMonomialBoundsAndGridVariants : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
    (∃ C : ℝ, ∀ a : Fin m → Fin m → ℝ, ∀ p : ℝ, 1 < p →
      FixedFamily.StrongBound volume Continuous.openRectangle
        (Continuous.scaleRectangles (d := d) (Continuous.monomialScales k a)) p
        (C * (p / (p - 1)) ^ k)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ a : Fin m → Fin m → ℝ, ∀ p : ℝ, 1 < p →
      Continuous.NormLowerBound volume Continuous.openRectangle
        (Continuous.scaleRectangles (d := d) (Continuous.monomialScales k a)) p
        (c * (p / (p - 1)) ^ k)) ∧
    (∃ C : ℝ, ∀ a : Fin m → Fin m → ℝ,
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
        FixedFamily.EndpointEstimate volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d) (Continuous.monomialScales k a))
          ((k : ℝ) - 1) C) ∧
    ∀ a : Fin m → Fin m → ℝ,
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ α C : ℝ, 0 ≤ α →
        FixedFamily.EndpointEstimate volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d) (Continuous.monomialScales k a)) α C →
        (k : ℝ) - 1 ≤ α

/-- **Estimates for several dependent sides.** The four assertions are collected below.
The optimal endpoint power for `(s, t, st, st²)` (the Problem after the theorem) is not
asserted. -/
def LebesgueDependentSideEstimates : Prop :=
  LebesgueFourParameterSuccessiveBounds ∧ LebesgueSuccessiveBoundsWithIndependentSide ∧ LebesgueSharedFreeSideCounterexample ∧ LebesgueMonomialBoundsAndGridVariants

/-! ## The monomial families with k free sides -/

/-- **Monomial families with `k` free sides** (the monomial families with k free sides). Let
`1 ≤ k < m`, real exponents `a_{ji}` (`i < k ≤ j`) and
`S = {s ∈ (0,∞)^m : s_j = ∏_{i<k} sᵢ^{a_{ji}}, j ≥ k}`. For `dμ = ϱ dx` with `ϱ ∈ A_∞`:

* `‖M_{𝓡(S),μ}‖_{L^p(μ) → L^p(μ)} ≲_μ (p')^k` for `1 < p < ∞`, uniformly in the exponents,
  and `‖M_{𝓡(S)}‖_{L^p → L^p} ≳_{m,d} (p')^k`;
* if `a_{ji} = 0` for some `i < k` and all `j ≥ k`, then the logarithmic endpoint inequality holds with
  `α = k - 1` (uniformly in the exponents), sharply for Lebesgue measure;
* for integer exponents the same estimates hold in each product grid for the family
  `𝒟_Γ`, `Γ = {u ∈ ℤ^m : u_j = ∑_{i<k} a_{ji} uᵢ, j ≥ k}`, which is the family of grid
  rectangles whose side-length tuple lies in `S`. -/
def MonomialStrongRealAndIntegerExponents : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
    -- real exponents, open rectangles
    (∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ a : Fin m → Fin m → ℝ,
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound (weightedMeasure w) Continuous.openRectangle
          (Continuous.scaleRectangles (Continuous.monomialScales k a)) p
          (C * (p / (p - 1)) ^ k)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ a : Fin m → Fin m → ℝ, ∀ p : ℝ, 1 < p →
      Continuous.NormLowerBound volume Continuous.openRectangle
        (Continuous.scaleRectangles (d := d) (Continuous.monomialScales k a)) p
        (c * (p / (p - 1)) ^ k)) ∧
    (∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ a : Fin m → Fin m → ℝ,
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
          (Continuous.scaleRectangles (Continuous.monomialScales k a)) ((k : ℝ) - 1) C) ∧
    (∀ a : Fin m → Fin m → ℝ,
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ α C : ℝ, 0 ≤ α →
        FixedFamily.EndpointEstimate volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d) (Continuous.monomialScales k a)) α C →
        (k : ℝ) - 1 ≤ α) ∧
    -- integer exponents, the family `𝒟_Γ` of each product grid
    (∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)),
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound (weightedMeasure w) rectangle
          (Continuous.dyadicScaleRectangles D (Continuous.monomialScales k fun j i => (a j i : ℝ)))
          p (C * (p / (p - 1)) ^ k)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)), ∀ p : ℝ, 1 < p →
      Continuous.NormLowerBound volume rectangle
        (Continuous.dyadicScaleRectangles D (Continuous.monomialScales k fun j i => (a j i : ℝ)))
        p (c * (p / (p - 1)) ^ k)) ∧
    (∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)),
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        FixedFamily.EndpointEstimate (weightedMeasure w) rectangle
          (Continuous.dyadicScaleRectangles D (Continuous.monomialScales k fun j i => (a j i : ℝ)))
          ((k : ℝ) - 1) C) ∧
    ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)),
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ α C : ℝ, 0 ≤ α →
        FixedFamily.EndpointEstimate volume rectangle
          (Continuous.dyadicScaleRectangles D (Continuous.monomialScales k fun j i => (a j i : ℝ)))
          α C →
        (k : ℝ) - 1 ≤ α

/-! ## Measures -/

/-- **Rectangular `A_∞` densities, dyadic theorems**. For `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`, with constants depending
only on `m, d, s, A`:

* for weakly incomparable `𝒢 ⊆ 𝒟`, or `𝒢` weakly incomparable with signs,
  `‖M_{𝒢,μ} f‖_{L^p(μ)} ≤ C (p')^{m-1} ‖f‖_{L^p(μ)}` for `1 < p < ∞`;
* if `𝒢` is weakly incomparable and `1/2`-sparse with respect to `μ`,
  `∫_{sh 𝒢} exp(c h_𝒢^{1/(m-1)}) dμ ≤ C μ(sh 𝒢)`;
* for `m ≥ 3` and `ℰ` weakly incomparable with mixed signs (the direct label proof, with
  `A_∞` in all coordinates), `M_{ℰ,μ}` satisfies the logarithmic endpoint inequality with power `m - 2`.
-/
def MeasuresDyadic : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
    (∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      ((∃ P : Finset (Fin m), SignedWeaklyIncomparable G P) ∨ WeaklyIncomparable G) →
      ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound (weightedMeasure w) rectangle G p
          (C * (p / (p - 1)) ^ ((m : ℝ) - 1))) ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
      WeaklyIncomparable G → MeasureSparse (weightedMeasure w) (1 / 2) G →
        ∫⁻ x in shadow G, exp (ENNReal.ofReal c * overlap G x ^ (1 / ((m : ℝ) - 1)))
            ∂(weightedMeasure w) ≤
          ENNReal.ofReal C * weightedMeasure w (shadow G)) ∧
    (3 ≤ m → ∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      ∀ P : Finset (Fin m), SignedWeaklyIncomparable E P →
        FixedFamily.EndpointEstimate (weightedMeasure w) rectangle E ((m : ℝ) - 2) C)

/-- **Continuous estimates for rectangular `A_∞` densities.** For `dμ = ϱ dx` with
`[ϱ]_{A_s} ≤ A`, the constants depend only on `d, s, A` and are uniform in the maps
and exponents:

* `𝓡_φ`, `φ` separately monotone: strong power `m - 1` for `1 < p < ∞`; if `φ` is
  nondecreasing in some variable, endpoint power `m - 2` (`Continuous.ContinuousZygmund`);
  if `φ` is nonincreasing in every variable, endpoint power `m - 1`;
* two coupled sides: endpoint power `3/2`, strong power `2`;
* an independent side adjoined to two coupled sides, and two uncoupled nondecreasing sides
  `(s, t, φ(s,t), ψ(s,t))` (the example with two dependent sides sharing one free side): endpoint power `2`, strong power `3`;
* monomial sides: strong power `k`; endpoint power `k - 1` when one free side occurs in no
  monomial (`MonomialStrongRealAndIntegerExponents`). -/
def MeasuresContinuous : Prop :=
  Continuous.ContinuousZygmund ∧
  (∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ((∀ i, Continuous.MonotoneIn phi i ∨ Continuous.AntitoneIn phi i) → ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound (weightedMeasure w) Continuous.openRectangle
          (zygmundRectangles d phi) p (C * (p / (p - 1)) ^ n)) ∧
      ((∀ i, Continuous.AntitoneIn phi i) →
        FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
          (zygmundRectangles d phi) (n : ℝ) C)) ∧
  (∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      (Monotone phi → Monotone chi →
        (∀ p : ℝ, 1 < p →
          FixedFamily.StrongBound (weightedMeasure w) Continuous.openRectangle
            (Continuous.scaleRectangles (Continuous.soriaScales phi chi)) p
            (C * (p / (p - 1)) ^ 2)) ∧
        FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
          (Continuous.scaleRectangles (Continuous.soriaScales phi chi)) (3 / 2) C) ∧
      (Monotone phi → Monotone chi →
        (∀ p : ℝ, 1 < p →
          FixedFamily.StrongBound (weightedMeasure w) Continuous.openRectangle
            (Continuous.scaleRectangles (uncoupledScales phi chi)) p
            (C * (p / (p - 1)) ^ 3)) ∧
        FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
          (Continuous.scaleRectangles (uncoupledScales phi chi)) 2 C)) ∧
  (∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      (∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound (weightedMeasure w) Continuous.openRectangle
          (Continuous.scaleRectangles (adjoinFreeSide (Continuous.soriaScales phi chi))) p
          (C * (p / (p - 1)) ^ 3)) ∧
      FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
        (Continuous.scaleRectangles (adjoinFreeSide (Continuous.soriaScales phi chi))) 2 C) ∧
  MonomialStrongRealAndIntegerExponents

/-- **Slicing with coordinate weights, dyadic** ("Measures";
the weighted dyadic Zygmund endpoint). Let `m = n + 1 ≥ 3` and `ℰ ⊆ 𝒟` weakly incomparable with signs
`(P₊, P₋)` where `P₊ = {j}` or `P₋ = {j}`. If the density `ϱ > 0` is locally integrable and
`[ϱ(·, t)]_{A_s} ≤ A` in the coordinates other than `j` for almost every `t ∈ ℝ^{d_j}`
(the uniform rectangular weight condition on complementary slices), then `M_{ℰ,μ}` satisfies the logarithmic endpoint inequality with power
`m - 2`, with a constant depending only on `m, d, s, A`. -/
def MeasuresSlicingDyadic : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → ∀ j : Fin (n + 1), Continuous.SliceApBoundAt j s A w →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      (SignedWeaklyIncomparable E ({j} : Finset (Fin (n + 1))) ∨
        SignedWeaklyIncomparable E ({j}ᶜ : Finset (Fin (n + 1)))) →
      FixedFamily.EndpointEstimate (weightedMeasure w) rectangle E ((n : ℝ) - 1) C

/-- **Slicing with coordinate weights, continuous** ("Measures";
the endpoint under the slice-weight hypothesis). Let `m = n + 1 ≥ 3` and either `j = m` with `φ` nondecreasing in
every variable, or `j < m` with `φ` nondecreasing in `s_j` and nonincreasing in the others
(`Continuous.SingletonGroup`). If `ϱ` satisfies the uniform rectangular weight condition on complementary slices on the slices
`x_j = t` and `μ` is doubling on `𝓡_φ` (the family doubling condition), then `M_{𝓡_φ,μ}` satisfies
the logarithmic endpoint inequality with power `m - 2` (`Continuous.ContinuousZygmundSingleton`) and
`‖M_{𝓡_φ,μ} f‖_{L^p(μ)} ≤ C (p')^{m-1} ‖f‖_{L^p(μ)}` for `1 < p < ∞`, with constants
depending only on `m, d` and the slice and doubling constants. -/
def MeasuresSlicingContinuous : Prop :=
  Continuous.ContinuousZygmundSingleton ∧
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A Dc : ℝ, 1 < s → ∃ C : ℝ,
    ∀ (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (j : Fin (n + 1)),
      Continuous.SingletonGroup phi j →
    ∀ w : Point d → ℝ, IsWeight w → Continuous.SliceApBoundAt j s A w →
      Continuous.FamilyDoubling (weightedMeasure w) Dc (zygmundRectangles d phi) →
      ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound (weightedMeasure w) Continuous.openRectangle
          (zygmundRectangles d phi) p (C * (p / (p - 1)) ^ n)

/-- **Product measures** ("Measures"; the product-measure maximal estimate). Let `m ≥ 2` and
`μ = μ¹ × ⋯ × μ^m` a product of locally finite Borel measures `μ^i` on `ℝ^{dᵢ}`, realized on
`Point d` through the block coordinates `ofBlocks`. For every weakly incomparable family of
half-open dyadic rectangles, `‖M_{𝒢,μ} f‖_{L^p(μ)} ≤ C_m (p')^{m-1} ‖f‖_{L^p(μ)}` for
`1 < p < ∞`; the constant depends only on `m`. The maximal operator uses the half-open sets `rectangleIco R`. Its averages include the atoms on the retained boundaries. -/
def MeasuresProductMaximal : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ (μs : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, SigmaFinite (μs i)],
      (∀ i, IsLocallyFiniteMeasure (μs i)) →
    ∀ (D : ∀ i, CubeGrid (d i)), (∀ i, IcoGrid (D i)) →
    ∀ G : Set (Rectangle d), G ⊆ gridRectangles D → WeaklyIncomparable G →
      ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound ((Measure.pi μs).map ofBlocks) rectangleIco G p
          (C * (p / (p - 1)) ^ ((m : ℝ) - 1))

end

end Zygmund.DyadicFamilies.HalfOpen
