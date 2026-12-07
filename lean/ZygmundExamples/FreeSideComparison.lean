module
public import Zygmund.Specification.DependentSides
import Zygmund.Proofs.ClassicalFromDyadic
import Zygmund.Proofs.MixedSignEndpoint
import Zygmund.Proofs.RectangularCharacteristic
import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds
import Mathlib.Tactic

/-! # A five-side family with four free sides -/

namespace Zygmund.Examples

open Zygmund.Specification Zygmund.Proofs MeasureTheory
open scoped ENNReal

/-- The rectangles with side lengths `(s, t, u, Y, s*t*u)` satisfy the
weak Lebesgue endpoint estimate with logarithmic power three. -/
public theorem freeFourthSideEndpoint :
    ∃ C > (0 : ℝ),
      let S := monomialSideLengths (k := 4) (r := 1) ![![1, 1, 1, 0]]
      EndpointEstimate volume openRectangle (scaleRectangles (d := fun _ : Fin 5 => 1) S) 3 C := by
  let d : Fin 5 → ℕ := fun _ => 1
  let φ : SideLengthMap 4 := fun s =>
    ⟨(s 0 : ℝ) * (s 1 : ℝ) * (s 2 : ℝ), mul_pos (mul_pos (s 0).2 (s 1).2) (s 2).2⟩
  have hφ : Monotone φ := fun s t h =>
    mul_le_mul (mul_le_mul (h 0) (h 1) (s 1).2.le (t 0).2.le)
      (h 2) (s 2).2.le (mul_pos (t 0).2 (t 1).2).le
  have hs : monomialSideLengths (k := 4) (r := 1) ![![1,1,1,0]] = graphSideLengths φ := by
    apply congrArg Set.range
    funext a i
    fin_cases i <;> simp [Fin.append, Fin.snoc, Fin.addCases, Fin.prod_univ_succ, φ, mul_assoc]
  obtain ⟨C, hC, h⟩ := (zygmundConjectureOfDyadic dyadicZygmundEndpointByCounting).endpoint 4 5 (by decide) 2 1 one_lt_two
  refine ⟨C, hC, ?_⟩
  change EndpointEstimate volume openRectangle (scaleRectangles (d := d)
    (monomialSideLengths ![![1,1,1,0]])) 3 C
  rw [hs]
  have hw : IsWeight (fun _ : Point d => 1) :=
    ⟨Zygmund.Weighted.isWeight_one.2, ae_of_all _ (fun _ => zero_lt_one)⟩
  have hA : ApBound 2 1 (fun _ : Point d => 1) := by
    unfold ApBound
    rw [rectangularCharacteristic_eq_library]
    exact Zygmund.DyadicFamilies.HalfOpen.rectangularCharacteristic_one_le_ofReal_one
  have hweight := h d (fun _ => Nat.zero_lt_one) (by decide) φ (fun i s t hfix hle => hφ (by
    intro j
    by_cases hij : j = i
    · simpa [hij] using hle
    · exact (hfix j hij).le)) (fun _ => 1) hw hA
  have hm : weightedMeasure (fun _ : Point d => 1) = volume := Zygmund.Weighted.weightedMeasure_one
  rw [hm] at hweight
  exact hweight

end Zygmund.Examples
