module

public import Zygmund.DependentSides.Soria.Rectangles.HalfOpenWidth
public import Zygmund.Counting.SignedCounts.Intersection
public import Zygmund.DyadicFamilies.Estimates.WeightedImplications
import Zygmund.DyadicFamilies.Estimates.Selection

/-! The incomparable label count in a common order of four coordinates. -/

namespace Zygmund.WeightedFamilies.Dyadic

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.HalfOpen
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.LabelCounting

variable {d : Fin 4 → ℕ}

/-- In a common coordinate order with at most one sign change, the incomparable
count in the incomparable vectors with two distinguished coordinates is at most `2T + 1 + T √(2T + 1)`. The pairwise-intersection
count has the same bound on the original half-open grid. -/
public theorem oneSignChangeWidth (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d))
    (hE : E ⊆ halfOpenGridRectangles D) (horder : OneSignChangeSomeOrder E) (T : ℕ) :
    (widthCountIco E T : ℝ) ≤ 2 * T + 1 + T * Real.sqrt (2 * T + 1) ∧
    (pairwiseWidthCount E T : ℝ) ≤ 2 * T + 1 + T * Real.sqrt (2 * T + 1) := by
  have hgrid : E ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hE
  obtain ⟨σ, hσ⟩ := horder
  rw [widthCountIco_eq, pairwiseWidthCount_eq_widthCount hgrid]
  have h := widthCount_le_of_excludesAlternatingTriples hgrid σ hσ T
  exact ⟨h, h⟩

/-- The growth bound used for the endpoint and the local overlap estimate. -/
public theorem oneSignChangeWidth_growth {D : ∀ i, HalfOpenGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ halfOpenGridRectangles D)
    (horder : OneSignChangeSomeOrder E) (T : ℕ) :
    (pairwiseWidthCount E T : ℝ) ≤ 4 * ((T : ℝ) + 1) ^ (3 / 2 : ℝ) :=
  (oneSignChangeWidth D E hE horder T).2.trans (Soria.soria_width_le T)

end Zygmund.WeightedFamilies.Dyadic
