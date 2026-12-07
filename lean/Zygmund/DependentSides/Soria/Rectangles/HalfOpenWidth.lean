module

public import Zygmund.DependentSides.Soria.Rectangles.LocalSharpness

/-! # The width count for left-closed dyadic rectangles -/

@[expose] public section

namespace Zygmund.DyadicFamilies.LabelCounting

open Zygmund.RectangleGeometry

variable {m : ℕ} {d : Fin m → ℕ}

/-- Admissible labels with the common point and factor inclusions both read in
the half-open convention of the local overlap lower bound for the Soria example. -/
def AdmissibleLabelsIco (E : Set (Rectangle d)) (T : ℕ) (H : Finset (Rectangle d))
    (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)) : Prop :=
  (↑H ⊆ E) ∧ (∃ x, ∀ I ∈ H, x ∈ rectangleIco I) ∧
    ∀ i, ∀ I ∈ H, ∀ J ∈ H, cubeIco (I i) ⊆ cubeIco (J i) → r i (I i) ≤ r i (J i)

theorem admissibleLabelsIco_iff {E : Set (Rectangle d)} {T : ℕ} {H : Finset (Rectangle d)}
    {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)} :
    AdmissibleLabelsIco E T H r ↔ AdmissibleLabels E T H r := by
  simp only [AdmissibleLabelsIco, AdmissibleLabels, cubeIco_subset_iff,
    BoxIntegral.Box.coe_subset_coe, Soria.exists_common_mem_rectangle_iff_rectangleIco]

/-- The largest width of the label image over left-closed admissible families. -/
noncomputable def widthCountIco (E : Set (Rectangle d)) (T : ℕ) : ℕ :=
  sSup {n | ∃ H r, AdmissibleLabelsIco E T H r ∧ _root_.Zygmund.IncomparableLabelVectors.width (labelImage r H) = n}

theorem widthCountIco_eq (E : Set (Rectangle d)) (T : ℕ) :
    widthCountIco E T = widthCount E T := by
  simp only [widthCountIco, widthCount, admissibleLabelsIco_iff]

end Zygmund.DyadicFamilies.LabelCounting

namespace Zygmund.DyadicFamilies.Soria

open LabelCounting

/-- The width clause of the local overlap lower bound for the Soria example for the same left-closed convention as its
local estimates and normalized limit. -/
theorem soriaWidthLowerIco (N : ℕ) (hN : 2 ≤ N) :
    N ^ 3 ≤ widthCountIco soriaStandardFamily (N ^ 2 - 1) := by
  rw [widthCountIco_eq]
  exact soriaWidthLower N hN

end Zygmund.DyadicFamilies.Soria
