module

public import Zygmund.SparseOverlap.FiniteFamilies.MomentEstimates

/-! # Finite families in the extended overlap notation

For a finite family, the common shadow `Zygmund.RectangleGeometry.shadow` is the
finite union of the flattened boxes, and the common overlap
`Zygmund.RectangleGeometry.overlap` is the finite indicator sum, a finite value
in `[0, ∞]`.
-/

open BoxIntegral MeasureTheory
open scoped BigOperators Classical ENNReal

@[expose] public section

namespace Zygmund.Dyadic.Overlap

open Geometry Zygmund.RectangleGeometry

variable {m : ℕ} {d : Fin m → ℕ}

theorem shadow_finset (G : Finset (∀ i, Box (Fin (d i)))) :
    shadow (↑G : Set (∀ i, Box (Fin (d i)))) = finiteShadow G :=
  (finiteShadow_eq_shadow G).symm

/-- The extended overlap of a finite family equals its finite sum. -/
theorem overlap_finset (G : Finset (∀ i, Box (Fin (d i))))
    (x : Fin (∑ i, d i) → ℝ) :
    overlap (↑G : Set (∀ i, Box (Fin (d i)))) x = ENNReal.ofReal (finiteOverlap G x) := by
  rw [overlap, tsum_fintype]
  simp only [rectangle_eq_flatProductBox]
  rw [Finset.sum_finset_coe (fun Q : ∀ i, Box (Fin (d i)) =>
    (flatProductBox Q : Set (Fin (∑ i, d i) → ℝ)).indicator
      (fun _ => (1 : ℝ≥0∞)) x) G, finiteOverlap,
    ENNReal.ofReal_sum_of_nonneg (fun Q _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) x)]
  apply Finset.sum_congr rfl
  intro Q _
  by_cases hx : x ∈ (flatProductBox Q : Set (Fin (∑ i, d i) → ℝ))
  · simp only [Set.indicator_of_mem hx, ENNReal.ofReal_one]
  · simp only [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]

theorem toReal_overlap_finset (G : Finset (∀ i, Box (Fin (d i))))
    (x : Fin (∑ i, d i) → ℝ) :
    (overlap (↑G : Set (∀ i, Box (Fin (d i)))) x).toReal = finiteOverlap G x := by
  rw [overlap_finset, ENNReal.toReal_ofReal (finiteOverlap_nonneg G x)]

/-- The finite overlap is the real indicator sum of the common rectangles. -/
theorem finiteOverlap_eq_sum_rectangle (G : Finset (∀ i, Box (Fin (d i))))
    (x : Fin (∑ i, d i) → ℝ) :
    finiteOverlap G x = ∑ R ∈ G, (rectangle R).indicator (fun _ => (1 : ℝ)) x := by
  simp only [finiteOverlap, rectangle_eq_flatProductBox]

end Zygmund.Dyadic.Overlap
