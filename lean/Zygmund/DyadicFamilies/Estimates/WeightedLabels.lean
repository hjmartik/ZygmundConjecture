module

public import Zygmund.Counting.FiniteFamilies.Definitions

/-!
# Dyadic label counts and maximal estimates

Local overlap under small mutual overlap gives the endpoint bound from the
width count. Local overlap on sparse families and the label tail estimate
give the strong and sparse bounds from the distinct-label count.
-/

open MeasureTheory
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies.LabelCounting

noncomputable section

variable {m : ℕ}

/-! ## The density subfamily of an arbitrary family -/

/-- The subfamily `𝒢_K(E) = {I ∈ 𝒢 : μ(E ∩ I) ≥ 2^{-K} μ(I)}` of an arbitrary family `𝒢`,
for a real `K`. For finite `𝒢` it is `densityFamily μ E K 𝒢`. -/
def densitySubfamily {d : Fin m → ℕ} (μ : Measure (Point d)) (E : Set (Point d)) (K : ℝ)
    (G : Set (Rectangle d)) : Set (Rectangle d) :=
  {I | I ∈ G ∧ ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangle I) ≤ μ (E ∩ rectangle I)}

/-! ## Counting estimates for countable subfamilies -/

/-- **Local overlap** (the local overlap estimate, the local overlap bound) for an arbitrary subfamily
`𝒢 ⊆ ℰ` of a dyadic grid. There are `0 < ρ_μ < 1/2` and constants `C_μ, C` such that, with
`T = ⌊C_μ (K + 1)⌋`, for every measurable `E` of finite `μ`-measure and real `K ≥ 0`,
`∑_{I ∈ 𝒢_K(E)} μ(E ∩ I) ≤ C W_ℰ(T) μ(E)` if `𝒢` has small mutual overlap
(the small mutual overlap condition) with `ρ_μ`, and `∑_{I ∈ 𝒢_K(E)} μ(E ∩ I) ≤ C N_ℰ(T) μ(E)` if `𝒢` is
`1/2`-sparse with respect to `μ`. -/
def CountableLocalOverlap (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ,
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ Cμ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    ∀ G : Set (Rectangle d), G ⊆ E →
    ∀ S : Set (Point d), MeasurableSet S → weightedMeasure w S < ⊤ →
    ∀ K : ℝ, 0 ≤ K →
      (SmallOverlap ρ G →
        ∑' I : densitySubfamily (weightedMeasure w) S K G,
            weightedMeasure w (S ∩ rectangle I.1) ≤
          ENNReal.ofReal C * (widthCount E ⌊Cμ * (K + 1)⌋₊ : ℝ≥0∞) * weightedMeasure w S) ∧
      (MeasureSparse (weightedMeasure w) (1 / 2) G →
        ∑' I : densitySubfamily (weightedMeasure w) S K G,
            weightedMeasure w (S ∩ rectangle I.1) ≤
          ENNReal.ofReal C * (distinctCount E ⌊Cμ * (K + 1)⌋₊ : ℝ≥0∞) * weightedMeasure w S)

/-- **Total mass** (the total mass bound for the labels). For `0 < ρ < 1` there is `C_μ` such that every
subfamily `𝒢` of a dyadic grid that has small mutual overlap with `ρ`, or is `1/2`-sparse
with respect to `μ`, satisfies `∑_{I ∈ 𝒢} μ(I) ≤ C_μ μ(sh 𝒢)`. -/
def CountableTotalMass (d : Fin m → ℕ) : Prop :=
  (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
    (SmallOverlap ρ G ∨ MeasureSparse (weightedMeasure w) (1 / 2) G) →
      ∑' I : G, weightedMeasure w (rectangle I.1) ≤
        ENNReal.ofReal C * weightedMeasure w (shadow G)

/-- **From a local bound to exponential overlap** (the passage from local overlap to L^q). Let `σ ≥ 0`,
`B₁ > 0` and `C₀ > 0`. There are `a, c, C > 0`, depending only on `σ, B₁, C₀`, with the
following property. Let `dμ = w dx` with `w ∈ A_∞`, and let `𝒢` be a subfamily of a dyadic
grid with `∑_{I ∈ 𝒢} μ(I) ≤ C₀ μ(sh 𝒢)`, such that every real `K ≥ 0` and every measurable
`E` of finite `μ`-measure satisfy `∑_{I ∈ 𝒢_K(E)} μ(E ∩ I) ≤ B₁ (K+1)^σ μ(E)`. If `σ > 0`,
then `μ({h_𝒢 > λ}) ≤ C e^{-a λ^{1/σ}} μ(sh 𝒢)` for `λ > 0` and
`∫_{sh 𝒢} exp(c h_𝒢^{1/σ}) dμ ≤ C μ(sh 𝒢)`. If `σ = 0`, then `h_𝒢 ≤ B₁` `μ`-almost
everywhere. -/
def CountableLabelTail : Prop :=
  ∀ σ B₁ C₀ : ℝ, 0 ≤ σ → 0 < B₁ → 0 < C₀ → ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
    ∀ (m : ℕ) (d : Fin m → ℕ) (w : Point d → ℝ), RectangularAInfty w →
    ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
    ∑' I : G, weightedMeasure w (rectangle I.1) ≤
      ENNReal.ofReal C₀ * weightedMeasure w (shadow G) →
    (∀ S : Set (Point d), MeasurableSet S → weightedMeasure w S < ⊤ → ∀ K : ℝ, 0 ≤ K →
      ∑' I : densitySubfamily (weightedMeasure w) S K G,
          weightedMeasure w (S ∩ rectangle I.1) ≤
        ENNReal.ofReal (B₁ * (K + 1) ^ σ) * weightedMeasure w S) →
    (0 < σ →
      (∀ lam : ℝ, 0 < lam →
        weightedMeasure w {x | ENNReal.ofReal lam < overlap G x} ≤
          ENNReal.ofReal (C * Real.exp (-a * lam ^ (1 / σ))) * weightedMeasure w (shadow G)) ∧
      ∫⁻ x in shadow G, exp (ENNReal.ofReal c * overlap G x ^ (1 / σ)) ∂(weightedMeasure w) ≤
        ENNReal.ofReal C * weightedMeasure w (shadow G)) ∧
    (σ = 0 → ∀ᵐ x ∂(weightedMeasure w), overlap G x ≤ ENNReal.ofReal B₁)

/-! ## The counting principle -/

/-- **Dyadic label counts, strong part** (the counting principle for geometric maximal operators (2)) for every exponent. If
`N_ℰ(T) ≤ B (T+1)^β` for every integer `T ≥ 0`, with `β ≥ 0`, then
`‖M_{ℰ,μ} f‖_{L^p(μ)} ≤ C (p')^β ‖f‖_{L^p(μ)}` for every `1 < p < ∞`, with `C` depending on
`m, d, s, A, B, β`. -/
def LabelCountStrongAllExponents (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A B β : ℝ, 0 ≤ β → ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    (∀ T : ℕ, (distinctCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ β) →
    ∀ p : ℝ, 1 < p → MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ β)

/-- **Dyadic label counts, exponential overlap** (the counting principle for geometric maximal operators (2), second part) for
arbitrary sparse subfamilies. If `N_ℰ(T) ≤ B (T+1)^β` for every integer `T ≥ 0`, with
`β > 0`, then for `0 < η ≤ 1` every `𝒢 ⊆ ℰ` that is `η`-sparse with respect to `μ`
satisfies `∫_{sh 𝒢} exp(c (η h_𝒢)^{1/β}) dμ ≤ C μ(sh 𝒢)`, with `c, C` depending only on
`m, d, s, A, B, β`. -/
def LabelCountExponentialCountable (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A B β : ℝ, 0 < β →
    ∃ c C : ℝ, 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    (∀ T : ℕ, (distinctCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ β) →
    ∀ (eta : ℝ) (G : Set (Rectangle d)), G ⊆ E → 0 < eta → eta ≤ 1 →
      MeasureSparse (weightedMeasure w) eta G →
      ∫⁻ x in shadow G, exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ (1 / β))
          ∂(weightedMeasure w) ≤
        ENNReal.ofReal C * weightedMeasure w (shadow G)

/-- **Dyadic label counts** (the counting principle for geometric maximal operators, the counting principle): the endpoint part
`LabelCountEndpoint` from the width count, and the strong part for every `1 < p < ∞` with the
exponential overlap estimate for every sparse subfamily from the distinct-label count. -/
def LabelCounts (d : Fin m → ℕ) : Prop :=
  LabelCountEndpoint d ∧ LabelCountStrongAllExponents d ∧ LabelCountExponentialCountable d

/-! ## From sparse overlap to the strong estimate for every exponent -/

/-- **From sparse overlap to strong `L^p`** (the passage from sparse overlap to strong L^p, with the halo
condition the fixed-family halo bound), for a family `ℰ` of rectangles of a dyadic grid. Let `μ` be
locally finite and suppose that `μ({M_{ℰ,μ} 1_U ≥ 1/2}) ≤ K μ(U)` for every finite union `U`
of members of `ℰ`. If `β, B > 0` and every finite `1/2`-sparse `𝒢 ⊆ ℰ` satisfies
`‖h_𝒢‖_{L^q(μ)} ≤ B q^β μ(sh 𝒢)^{1/q}` for `q ≥ 2`, then
`‖M_{ℰ,μ} f‖_{L^p(μ)} ≤ C B (p')^β ‖f‖_{L^p(μ)}` for every `1 < p < ∞`, with `C` depending
only on `β` and `K`. -/
def FixedOverlapStrongAllExponents : Prop :=
  ∀ β K : ℝ, 0 < β → ∃ C : ℝ,
    ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) (D : ∀ i, CubeGrid (d i))
      (E : Set (Rectangle d)), E ⊆ gridRectangles D → IsLocallyFiniteMeasure μ →
    (∀ U : Finset (Rectangle d), (U : Set (Rectangle d)) ⊆ E →
      μ {x | (1 / 2 : ℝ≥0∞) ≤
          measureMaximal μ E ((shadow (U : Set (Rectangle d))).indicator fun _ => (1 : ℝ)) x} ≤
        ENNReal.ofReal K * μ (shadow (U : Set (Rectangle d)))) →
    ∀ B : ℝ, 0 < B →
    (∀ G : Finset (Rectangle d), (G : Set (Rectangle d)) ⊆ E →
      MeasureSparse μ (1 / 2) (G : Set (Rectangle d)) → ∀ q : ℝ, 2 ≤ q →
        eLpNorm (overlap (G : Set (Rectangle d))) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (B * q ^ β) * μ (shadow (G : Set (Rectangle d))) ^ (1 / q)) →
    ∀ p : ℝ, 1 < p → MaximalBound μ E p (C * B * (p / (p - 1)) ^ β)

/-! ## The counting principle -/

/-- **Maximal estimates from dyadic label counts** (the counting principle for geometric maximal operators, the counting principle),
the Lebesgue case of the counting principle. Let `ℰ ⊆ 𝒟` and `B > 0`; the constants depend only on
`m, d, B` and the exponent in the respective hypothesis.

1. If `W_ℰ(T) ≤ B (T+1)^α` for every integer `T ≥ 0`, with `α ≥ 0`, then
   `|{M_ℰ f > λ}| ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^α dx` for every `f ∈ L¹_loc` and `λ > 0`.
2. If `N_ℰ(T) ≤ B (T+1)^β` for every integer `T ≥ 0`, with `β ≥ 0`, then
   `‖M_ℰ‖_{L^p → L^p} ≤ C (p')^β` for `1 < p < ∞`. If `β > 0`, every `η`-sparse
   `𝒢 ⊆ ℰ`, `0 < η ≤ 1`, satisfies `∫_{sh 𝒢} exp(c (η h_𝒢)^{1/β}) dx ≤ C |sh 𝒢|`. -/
def LebesgueCountGrowthMaximalEstimates (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ B : ℝ, 0 < B →
    (∀ α : ℝ, 0 ≤ α → ∃ C : ℝ,
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      (∀ T : ℕ, (widthCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ α) →
      ∀ f : Point d → ℝ, LocallyIntegrable f volume → ∀ lam : ℝ, 0 < lam →
        volume {x | ENNReal.ofReal lam < measureMaximal volume E f x} ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
            Real.log (Real.exp 1 + |f x| / lam) ^ α)) ∧
    (∀ β : ℝ, 0 ≤ β → ∃ C : ℝ,
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      (∀ T : ℕ, (distinctCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ β) →
      ∀ p : ℝ, 1 < p → MaximalBound volume E p (C * (p / (p - 1)) ^ β)) ∧
    (∀ β : ℝ, 0 < β → ∃ c C : ℝ, 0 < c ∧
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      (∀ T : ℕ, (distinctCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ β) →
      ∀ (eta : ℝ) (G : Set (Rectangle d)), G ⊆ E → 0 < eta → eta ≤ 1 →
        MeasureSparse volume eta G →
        ∫⁻ x in shadow G, exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ (1 / β)) ≤
          ENNReal.ofReal C * volume (shadow G))

end

end Zygmund.DyadicFamilies.HalfOpen
