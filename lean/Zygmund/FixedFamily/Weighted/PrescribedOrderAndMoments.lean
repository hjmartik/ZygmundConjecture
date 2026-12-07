module

public import Zygmund.FixedFamily.HalfOpen.Halo

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.HalfOpen.FixedFamily

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.FixedFamily

/-- The selection in a prescribed order. The prescribed order is a list of distinct members of the family.
At every prefix, the positive-measure members lie in the half-level halo of the
kept union. The prefix measure comparison uses the separate halo hypothesis. -/
@[expose] public def PrescribedOrderSelection : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)),
    (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
    ∀ l : List (Rectangle d), l.Nodup → (∀ R ∈ l, R ∈ E) →
      ∃ keep : Rectangle d → Prop,
        (∀ (k : ℕ) (hk : k < l.length),
          keep l[k] ↔
            μ (S l[k] ∩ setShadow S {R | R ∈ l.take k ∧ keep R}) ≤ 1 / 2 * μ (S l[k])) ∧
        SetSparse μ S (1 / 2) {R | R ∈ l ∧ keep R} ∧
        (∀ n : ℕ,
          setShadow S {R | R ∈ l.take n ∧ 0 < μ (S R)} ⊆
            {x | 1 / 2 ≤ setAverageMaximal μ S E
              ((setShadow S {R | R ∈ l.take n ∧ keep R}).indicator fun _ => 1) x}) ∧
        ∀ K : ℝ, HaloEstimate μ S E K → ∀ n : ℕ,
          μ (setShadow S {R | R ∈ l.take n}) ≤
            ENNReal.ofReal K * μ (setShadow S {R | R ∈ l.take n ∧ keep R})

/-- The passage from sparse overlap to strong L^p. At each fixed p greater than one, the single overlap moment
at twice its conjugate exponent and the half-level halo give the displayed strong bound. -/
@[expose] public def SingleMomentStrong : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
    (E.Countable ∨ ∀ R ∈ E, IsOpen (S R)) →
    (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
    ∀ p : ℝ, 1 < p → ∀ K A : ℝ, 0 ≤ K → 0 < A → HaloEstimate μ S E K →
      (∀ G ⊆ E, G.Finite → SetSparse μ S (1 / 2) G →
        eLpNorm (setOverlap S G) (ENNReal.ofReal (2 * (p / (p - 1)))) μ ≤
          ENNReal.ofReal A * μ (setShadow S G) ^ (1 / (2 * (p / (p - 1))))) →
      StrongBound μ S E p (4 * K ^ (1 / p) * A)

end Zygmund.HalfOpen.FixedFamily
