module

public import Zygmund.Specification.SignedDyadic
public import Zygmund.Specification.FixedFamily

/-! # Local overlap estimates for the counting principle -/

open MeasureTheory
open scoped BigOperators Classical ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The part of a dyadic family on which the density of `F` is at least `2⁻ᴷ`. -/
def densitySubfamily (μ : Measure (Point d)) (G : Set (Rectangle d))
    (F : Set (Point d)) (K : ℝ) : Set (Rectangle d) :=
  {R ∈ G | ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco R) ≤ μ (F ∩ rectangleIco R)}

/-- Each member has small Lebesgue intersection with the union of the other members. -/
def SmallMutualOverlap (G : Set (Rectangle d)) (ρ : ℝ) : Prop :=
  ∀ R ∈ G, volume (rectangleIco R ∩ setShadow rectangleIco (G \ {R})) ≤
    ENNReal.ofReal ρ * volume (rectangleIco R)

/-- The sum of the masses of the intersections passing the density cutoff. -/
def densityMassSum (μ : Measure (Point d)) (G : Set (Rectangle d))
    (F : Set (Point d)) (K : ℝ) : ℝ≥0∞ :=
  ∑' R : densitySubfamily μ G F K, μ (F ∩ rectangleIco R.val)

/-- The maximizing subfamily for the Córdoba–Fefferman selection has small
mutual overlap and its shadow controls the original weighted shadow. -/
def SmallMutualOverlapSelection : Prop :=
  ∀ m totalDim : ℕ, 2 ≤ m → ∀ s A ρ : ℝ, 1 < s → 0 < ρ → ρ < 1 / 2 →
    ∃ C > (0 : ℝ), ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ (w : Point d → ℝ), HasRectangularWeightBound s A w →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (F : Finset (Rectangle d)),
        (F : Set (Rectangle d)) ⊆ halfOpenGridRectangles D →
        let objective (G : Finset (Rectangle d)) :=
          (volume (setShadow rectangleIco (G : Set (Rectangle d)))).toReal -
            (1 - ρ) * ∑ R ∈ G, (volume (rectangleIco R)).toReal
        ∃ G ⊆ F, (∀ H ⊆ F, objective H ≤ objective G) ∧
          SmallMutualOverlap (G : Set (Rectangle d)) ρ ∧
          (∀ R ∈ F \ G, ENNReal.ofReal ρ * volume (rectangleIco R) ≤
            volume (rectangleIco R ∩ setShadow rectangleIco (G : Set (Rectangle d)))) ∧
          setShadow rectangleIco (F : Set (Rectangle d)) ⊆
            {x | ENNReal.ofReal ρ ≤ setAverageMaximal volume rectangleIco (halfOpenGridRectangles D)
              ((setShadow rectangleIco (G : Set (Rectangle d))).indicator fun _ => 1) x} ∧
          weightedMeasure w (setShadow rectangleIco (F : Set (Rectangle d))) ≤
            ENNReal.ofReal C * weightedMeasure w (setShadow rectangleIco (G : Set (Rectangle d)))

/-- The local width estimate on a fixed grid at a prescribed small-overlap threshold. -/
def LocalWidthOverlapAt (μ : Measure (Point d)) (D : ∀ i, HalfOpenGrid (d i))
    (ρ budget C : ℝ) : Prop :=
  ∀ E G : Set (Rectangle d), E ⊆ halfOpenGridRectangles D →
    G ⊆ E → G.Finite → SmallMutualOverlap G ρ →
    ∀ F : Set (Point d), NullMeasurableSet F μ → μ F < ⊤ → ∀ K : ℝ, 0 ≤ K →
      densityMassSum μ G F K ≤ ENNReal.ofReal C *
        (widthCount E (budget * (K + 1)) : ℝ≥0∞) * μ F

/-- The local width bound under small mutual overlap. The label budget coefficient
depends only on the number of factors. -/
def LocalWidthOverlap : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ budget : ℝ, 0 < budget ∧
    ∀ totalDim : ℕ, ∀ s A : ℝ, 1 < s →
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ 0 < C ∧
      ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ (w : Point d → ℝ), HasRectangularWeightBound s A w →
      ∀ D : ∀ i, HalfOpenGrid (d i), LocalWidthOverlapAt (weightedMeasure w) D ρ budget C

/-- The local width estimate at the explicit Lebesgue small-overlap threshold. -/
def LebesgueLocalWidthOverlap : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ budget : ℝ, 0 < budget ∧
    ∀ totalDim : ℕ, ∃ C > (0 : ℝ),
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ D : ∀ i, HalfOpenGrid (d i),
      LocalWidthOverlapAt volume D ((16 * m : ℝ) ^ (-(m : ℝ))) budget C

/-- A local overlap bound at every density threshold controls the norm of the overlap. -/
def LocalOverlapToMoments : Prop :=
  ∀ m totalDim : ℕ, 1 ≤ m → ∃ C > (0 : ℝ),
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
      (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
    ∀ η : ℝ, 0 < η → η ≤ 1 → SetSparse μ rectangleIco η G →
    ∀ A : ℝ → ℝ, Monotone A → (∀ K : ℝ, 0 ≤ K → 1 ≤ A K) →
    (∀ K : ℝ, 0 ≤ K → ∀ F : Set (Point d), NullMeasurableSet F μ → μ F < ⊤ →
      densityMassSum μ G F K ≤ ENNReal.ofReal (A K) * μ F) →
    ∀ q : ℝ, 1 ≤ q →
      eLpNorm (setOverlap rectangleIco G) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (C * η ^ (-(1 / q))) * μ (setShadow rectangleIco G) ^ (1 / q) *
          ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(j + 1 : ℝ)) * A ((j + 1 : ℝ) * q))

/-- The local distinct-label estimate for finite half-sparse subfamilies. -/
def LocalSparseOverlap : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ budget : ℝ, 0 < budget ∧
    ∀ totalDim : ℕ, ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (w : Point d → ℝ), HasRectangularWeightBound s A w →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E G : Set (Rectangle d)),
      E ⊆ halfOpenGridRectangles D → G ⊆ E → G.Finite → SetSparse (weightedMeasure w) rectangleIco (1 / 2) G →
      ∀ F : Set (Point d), NullMeasurableSet F (weightedMeasure w) →
        weightedMeasure w F < ⊤ → ∀ K : ℝ, 0 ≤ K →
        densityMassSum (weightedMeasure w) G F K ≤ ENNReal.ofReal C *
          (distinctCount E (budget * (K + 1)) : ℝ≥0∞) * weightedMeasure w F

/-- The mixed-sign overlap estimate for the small mutual-overlap selection.
For Lebesgue measure the threshold can be chosen as `(16 m)⁻ᵐ`. -/
def MixedSignSmallOverlap : Prop :=
  ∀ m totalDim : ℕ, 3 ≤ m →
  (∀ s A : ℝ, 1 < s → ∃ ρ budget B c C : ℝ,
    0 < ρ ∧ ρ < 1 / 2 ∧ 0 < budget ∧ 0 < B ∧ 0 < c ∧ 0 < C ∧
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (w : Point d → ℝ), HasRectangularWeightBound s A w →
    ∀ D : ∀ i, HalfOpenGrid (d i),
    LocalWidthOverlapAt (weightedMeasure w) D ρ budget B ∧
      ∀ G ⊆ halfOpenGridRectangles D, ∀ P : Set (Fin m),
      WeaklyIncomparableWithMixedSigns G P → SmallMutualOverlap G ρ →
        let μ := weightedMeasure w
        (∫⁻ x in setShadow rectangleIco G,
          exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (1 / (m - 2 : ℝ))) ∂μ) ≤
          ENNReal.ofReal C * μ (setShadow rectangleIco G)) ∧
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
    ∀ P : Set (Fin m), WeaklyIncomparableWithMixedSigns G P →
      SmallMutualOverlap G ((16 * m : ℝ) ^ (-(m : ℝ))) →
      (∫⁻ x in setShadow rectangleIco G,
        exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (1 / (m - 2 : ℝ)))) ≤
        ENNReal.ofReal C * volume (setShadow rectangleIco G))

/-- The ordinary exponent remains necessary on volume-one subfamilies with arbitrarily
small fixed mutual overlap. -/
def OrdinarySmallOverlapSharpPower : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ ρ γ c C : ℝ, 0 < ρ → ρ < 1 / 2 → 0 < γ → 0 < c → 0 < C →
      (∀ G ⊆ volumeOneDyadicRectangles d, G.Finite → SmallMutualOverlap G ρ →
        (∫⁻ x in setShadow rectangleIco G,
          exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (1 / γ))) ≤
            ENNReal.ofReal C * volume (setShadow rectangleIco G)) →
      (m - 1 : ℝ) ≤ γ

end

end Zygmund.Specification
