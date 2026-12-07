module

public import Zygmund.Endpoint.Specification.Statements
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Correspondence checks for the dyadic slicing statements

Identifications of the local notation in `Zygmund.Endpoint.Specification.Statements` with the common
definitions, the boundary conventions behind the open rectangles, and non-vacuity of the
weight hypothesis. The coordinate box `rectangle R` is the product over all scalar
coordinates `k ↔ (i, j)` of the intervals `((R i).lower j, (R i).upper j]`.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Zygmund.Endpoint.Specification

open Zygmund.RectangleGeometry

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- Lower corner of `R` in scalar coordinates. -/
def lowerCoord (R : Rectangle d) (k : Fin (∑ i, d i)) : ℝ :=
  (R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2

/-- Upper corner of `R` in scalar coordinates. -/
def upperCoord (R : Rectangle d) (k : Fin (∑ i, d i)) : ℝ :=
  (R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2

theorem lowerCoord_lt_upperCoord (R : Rectangle d) (k : Fin (∑ i, d i)) :
    lowerCoord R k < upperCoord R k :=
  (R _).lower_lt_upper _

/-- `rectangle R` is the coordinate product of half-open intervals `(lower, upper]`. -/
theorem rectangle_eq_pi (R : Rectangle d) :
    rectangle R = univ.pi fun k => Ioc (lowerCoord R k) (upperCoord R k) := by
  ext x
  simp only [rectangle, mem_ofPred_eq, mem_pi, mem_univ, true_implies, mem_Ioc,
    lowerCoord, upperCoord]
  constructor
  · intro h k
    simpa using h (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  · intro h i j
    have := h (finSigmaFinEquiv ⟨i, j⟩)
    rw [Equiv.symm_apply_apply] at this
    exact this

/-- The Lebesgue measure of a rectangle is the product of its side lengths. -/
theorem volume_rectangle (R : Rectangle d) :
    volume (rectangle R) = ∏ k, ENNReal.ofReal (upperCoord R k - lowerCoord R k) := by
  rw [rectangle_eq_pi, Real.volume_pi_Ioc]

theorem volume_rectangle_pos (R : Rectangle d) : 0 < volume (rectangle R) := by
  rw [volume_rectangle]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun k _ =>
    (ENNReal.ofReal_pos.2 (sub_pos.2 (lowerCoord_lt_upperCoord R k))).ne')

theorem volume_rectangle_ne_top (R : Rectangle d) : volume (rectangle R) ≠ ∞ := by
  rw [volume_rectangle]
  exact ENNReal.prod_ne_top fun k _ => ENNReal.ofReal_ne_top

/-- The open rectangle used for `R_φ`: the coordinate product of open intervals. -/
theorem interior_rectangle (R : Rectangle d) :
    interior (rectangle R) = univ.pi fun k => Ioo (lowerCoord R k) (upperCoord R k) := by
  rw [rectangle_eq_pi, interior_pi_set finite_univ]
  simp only [interior_Ioc]

/-- The open concentric dilate by `1` is the open rectangle. -/
theorem concentricDilate_one (R : Rectangle d) :
    concentricDilate 1 R = interior (rectangle R) := by
  rw [interior_rectangle]
  ext x
  simp only [concentricDilate, one_mul, mem_ofPred_eq, mem_pi, mem_univ, true_implies,
    mem_Ioo, lowerCoord, upperCoord, abs_sub_lt_iff]
  constructor
  · intro h k
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    have := h i j
    rw [Equiv.symm_apply_apply]
    dsimp only
    constructor <;> linarith [this.1, this.2]
  · intro h i j
    have := h (finSigmaFinEquiv ⟨i, j⟩)
    rw [Equiv.symm_apply_apply] at this
    dsimp only at this
    constructor <;> linarith [this.1, this.2]

/-- For Lebesgue measure and closed-above rectangles, `setAverageMaximal` is the common
`maximal`. -/
theorem setAverageMaximal_volume_rectangle (G : Set (Rectangle d)) (f : Point d → ℝ) :
    setAverageMaximal volume rectangle G f = maximal G f := rfl

/-- For Lebesgue measure and `[lower, upper)` rectangles, `setAverageMaximal` is the common
`maximalIco`. -/
theorem setAverageMaximal_volume_rectangleIco (G : Set (Rectangle d)) (f : Point d → ℝ) :
    setAverageMaximal volume rectangleIco G f = maximalIco G f := rfl

/-- Sparseness with respect to Lebesgue measure is the common `Sparse`. -/
theorem measureSparse_volume_iff (eta : ℝ) (G : Set (Rectangle d)) :
    MeasureSparse volume eta G ↔ Sparse eta G := Iff.rfl

/-- The normalized average `⟨|f|⟩_R^μ` is zero when `μ(R) = 0`. -/
theorem average_eq_zero_of_measure_eq_zero (μ : Measure (Point d)) (S : Set (Point d))
    (f : Point d → ℝ) (h : μ S = 0) :
    (∫⁻ y in S, ENNReal.ofReal |f y| ∂μ) / μ S = 0 := by
  rw [Measure.restrict_zero_set h, lintegral_zero_measure, ENNReal.zero_div]

/-- Non-vacuity: the constant weight `1` satisfies the rectangular `A_s` bound with `A = 1`. -/
theorem apBound_one {s : ℝ} (_hs : 1 < s) : ApBound (d := d) s 1 (fun _ => 1) := by
  intro R _
  have h0 := (volume_rectangle_pos R).ne'
  have h1 := volume_rectangle_ne_top R
  simp only [ENNReal.ofReal_one, Real.one_rpow, setLIntegral_const, one_mul,
    ENNReal.div_self h0 h1, ENNReal.one_rpow, le_refl]

/-- Non-vacuity: the constant weight `1` satisfies the slice hypothesis with `A = 1`. -/
theorem sliceApBound_one {n : ℕ} {d : Fin (n + 1) → ℕ} {s : ℝ} (hs : 1 < s) :
    SliceApBound (d := d) s 1 (fun _ => 1) :=
  Filter.Eventually.of_forall fun _ => apBound_one hs

end

end Zygmund.Endpoint.Specification
