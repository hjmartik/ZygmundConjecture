module

public import Zygmund.DependentSides.IndependentSide.EndpointStatements
public import Zygmund.FixedFamily.ProductFactors.TensorUpper

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

public section

namespace Zygmund.DyadicFamilies.HalfOpen.IndependentSide

open Factors.TensorUpper

/-- In every shift, the rounded family after adjoining a free side is exactly
the rounded base family times the entire last grid. -/
theorem roundedFamily_adjoinFreeSide {n : ℕ} {d : Fin (n + 1) → ℕ}
    (τ : ∀ i, Fin (d i) → Fin 3) (S' : Set (Fin n → ℝ)) :
    _root_.Zygmund.DyadicFamilies.Continuous.roundedFamily τ (adjoinFreeSide S') =
      productFamily
        (_root_.Zygmund.DyadicFamilies.Continuous.roundedFamily (fun i : Fin n => τ i.castSucc) S')
        (allGridCubes (Endpoint.shiftedGrid (τ (Fin.last n)))) := by
  ext R
  constructor
  · rintro ⟨s, ⟨hs', -⟩, hR⟩
    exact ⟨⟨Fin.init s, hs', fun i => hR i.castSucc⟩,
      ⟨rounding (s (Fin.last n)), hR (Fin.last n)⟩⟩
  · rintro ⟨⟨t, ht, hR'⟩, ⟨j, hRj⟩⟩
    let s : Fin (n + 1) → ℝ := Fin.snoc t ((2 : ℝ) ^ (j - 2 : ℤ))
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (j - 2 : ℤ) := by positivity
    have hround : rounding ((2 : ℝ) ^ (j - 2 : ℤ)) = j :=
      (Endpoint.rounding_eq_iff hpos j).2
        ⟨zpow_lt_zpow_right₀ (by norm_num) (by omega), le_rfl⟩
    refine ⟨s, ⟨by simpa [s] using ht, by simpa [s] using hpos⟩, fun i => ?_⟩
    induction i using Fin.lastCases with
    | cast i =>
      simp only [s, Fin.snoc_castSucc]
      exact hR' i
    | last =>
      simp only [s, Fin.snoc_last, hround]
      exact hRj

end Zygmund.DyadicFamilies.HalfOpen.IndependentSide
