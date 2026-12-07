module

public import Zygmund.FixedFamily.Definitions
public import Zygmund.Counting.Moments.Statement
import Zygmund.Counting.Moments.Estimate
import Zygmund.FixedFamily.Forward

/-! Applying the local overlap estimate to a countable family of half-open
rectangles. The density subfamily is indexed by the original rectangles. -/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.HalfOpen

open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies.FixedFamily

variable {m : ℕ} {d : Fin m → ℕ}

private def densityIndexEquiv (μ : Measure (Point d)) (G : Set (Rectangle d))
    (E : Set (Point d)) (K : ℝ) :
    densityIndices μ (fun R : G => rectangleIco R.1) E K ≃
      {R : Rectangle d // R ∈ G ∧
        ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco R) ≤ μ (E ∩ rectangleIco R)} where
  toFun R := ⟨R.1.1, R.1.2, R.2⟩
  invFun R := ⟨⟨R.1, R.2.1⟩, R.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The passage from local overlap to L^q for a countable family of half-open rectangles, with a real
density threshold and real moment exponent. -/
theorem localOverlapMoment_rectangles (μ : Measure (Point d)) (G : Set (Rectangle d))
    (hG : G.Countable) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hSparse : SetSparse μ rectangleIco η G) {A : ℝ → ℝ}
    (hA : ∀ K : ℝ, 0 ≤ K → 1 ≤ A K) (hAm : MonotoneOn A (Set.Ici 0))
    (hLocal : ∀ (E : Set (Point d)), NullMeasurableSet E μ → μ E < ⊤ → ∀ K : ℝ, 0 ≤ K →
      ∑' R : {R : Rectangle d // R ∈ G ∧
          ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangleIco R) ≤ μ (E ∩ rectangleIco R)},
          μ (E ∩ rectangleIco R.1) ≤ ENNReal.ofReal (A K) * μ E)
    {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (setOverlap rectangleIco G) (ENNReal.ofReal q) μ ≤
      4 * (ENNReal.ofReal η) ^ (-(1 / q)) * (μ (setShadow rectangleIco G)) ^ (1 / q) *
        momentSeries A q := by
  let _ : Countable G := hG.to_subtype
  let I : G → Set (Point d) := fun R => rectangleIco R.1
  have hs : SparsePieces μ I η := by
    obtain ⟨S, hS, hd⟩ := hSparse
    refine ⟨fun R => S R.1, fun R => hS R.1 R.2, ?_⟩
    intro R T hRT
    exact hd R.2 T.2 (fun he => hRT (Subtype.ext he))
  have hloc : LocalOverlapBound μ I A := by
    intro E hE hfin K hK
    have heq := (densityIndexEquiv μ G E K).tsum_eq
      (fun R => μ (E ∩ rectangleIco R.1))
    exact heq.trans_le (hLocal E hE hfin K hK)
  exact localOverlapMoment μ I (fun R => measurableSet_rectangleIco R.1)
    η hη hη1 hs A hA hAm hloc q hq

end Zygmund.HalfOpen
