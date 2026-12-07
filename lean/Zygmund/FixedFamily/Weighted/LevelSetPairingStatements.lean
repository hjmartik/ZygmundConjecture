module

public import Zygmund.FixedFamily.Weighted.PrescribedOrderAndMoments

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.HalfOpen.FixedFamily

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.FixedFamily

/-- The three steps of the level-set pairing on the selected shadow. -/
@[expose] public def CountableLevelsetPairing : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)),
    G.Countable → (∀ R ∈ G, MeasurableSet (S R)) → μ (setShadow S G) < ⊤ →
    ∀ (f : Point d → ℝ), AEMeasurable f μ → (∀ x, 0 ≤ f x) →
      ∀ lam : ℝ, 0 < lam →
        (∀ R ∈ G,
          ENNReal.ofReal lam < (∫⁻ x in S R, ENNReal.ofReal (f x) ∂μ) / μ (S R)) →
        let u := fun x => ENNReal.ofReal (f x / lam)
        μ (setShadow S G) ≤ ∑' R : G, μ (S R.1) ∧
          (∑' R : G, μ (S R.1)) ≤ ∑' R : G, ∫⁻ x in S R.1, u x ∂μ ∧
          (∑' R : G, ∫⁻ x in S R.1, u x ∂μ) =
            ∫⁻ x in setShadow S G, u x * setOverlap S G x ∂μ

/-- The countable-family endpoint pairing. Its constant depends only on the
three exponential parameters and applies to the shadow of the given family. -/
@[expose] public def CountableSelectedPairing : Prop :=
  ∀ c C γ : ℝ, 0 < c → 0 < C → 0 < γ →
    ∃ B : ℝ, 0 < B ∧
      ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
        (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)),
        G.Countable → (∀ R ∈ G, MeasurableSet (S R)) → μ (setShadow S G) < ⊤ →
        ∀ (f : Point d → ℝ), AEMeasurable f μ → (∀ x, 0 ≤ f x) →
          ∀ lam : ℝ, 0 < lam →
            (∀ R ∈ G,
              ENNReal.ofReal lam < (∫⁻ x in S R, ENNReal.ofReal (f x) ∂μ) / μ (S R)) →
            (∫⁻ x in setShadow S G,
              exp (ENNReal.ofReal c * setOverlap S G x ^ (1 / γ)) ∂μ) ≤
                ENNReal.ofReal C * μ (setShadow S G) →
            μ (setShadow S G) ≤ ENNReal.ofReal B *
              ∫⁻ x in setShadow S G, ENNReal.ofReal (logPowerOrlicz γ (f x / lam)) ∂μ

/-- A polynomial bound for the sparse moments yields the strong estimate at
every finite exponent greater than one, with the halo constant to the power 1/p. -/
@[expose] public def PolynomialMomentStrong : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    (E.Countable ∨ ∀ R ∈ E, IsOpen (S R)) →
    (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
    ∀ K B β : ℝ, 0 ≤ K → 0 < B → 0 ≤ β → HaloEstimate μ S E K →
      (∀ G ⊆ E, G.Finite → SetSparse μ S (1 / 2) G → ∀ q : ℝ, 2 ≤ q →
        eLpNorm (setOverlap S G) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)) →
      ∀ p : ℝ, 1 < p →
        StrongBound μ S E p ((4 * (2 : ℝ) ^ β) * K ^ (1 / p) * B * (p / (p - 1)) ^ β)

end Zygmund.HalfOpen.FixedFamily
