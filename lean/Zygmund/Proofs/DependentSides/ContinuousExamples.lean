module

public import Zygmund.Specification.ConcreteDependentSideExamples
import Zygmund.Proofs.SuccessiveSides
import Zygmund.Proofs.MainBounds
import Zygmund.FixedFamily.Exhaustion.StrongRange
import Zygmund.Continuous.Slicing.WeightNorm
import Zygmund.Continuous.Slicing.SliceCriteria
import Zygmund.Continuous.DependentSides.FreeSideSharpness
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! # Continuous examples with successive and monomial sides -/

namespace Zygmund.Proofs
open Zygmund.Specification MeasureTheory
open scoped ENNReal BigOperators

private def productSide : SideLengthMap 2 :=
  fun a => ⟨(a 0 : ℝ) * (a 1 : ℝ), mul_pos (a 0).2 (a 1).2⟩

private def productNext : PositiveSide → PositiveSide → PositiveSide :=
  fun c t => ⟨(c : ℝ) * (t : ℝ), mul_pos c.2 t.2⟩

private noncomputable def originalSide : SideLengthMap 2 :=
  fun a => ⟨((a 0 : ℝ) * (a 1 : ℝ)) ^ (1 / 2 : ℝ),
      Real.rpow_pos_of_pos (mul_pos (a 0).2 (a 1).2) _⟩

private noncomputable def originalNext : PositiveSide → PositiveSide → PositiveSide :=
  fun c t => ⟨(c : ℝ) ^ (2 / 3 : ℝ) * (t : ℝ) ^ (1 / 3 : ℝ),
      mul_pos (Real.rpow_pos_of_pos c.2 _) (Real.rpow_pos_of_pos t.2 _)⟩

public theorem originalSoriaSideLengths_identity : OriginalSoriaSideLengths := by
  intro s t hs ht
  rw [← Real.rpow_mul (mul_pos hs ht).le, show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num,
    ← Real.mul_rpow (mul_pos hs ht).le ht.le, mul_assoc, ← sq]

public theorem positiveMonomialOrder : PositiveMonomialOrder := by
  refine ⟨fun r a b _ _ => ⟨Tuple.sort (fun j => b j / a j), Tuple.monotone_sort (fun j => b j / a j)⟩, ?_⟩
  intro a b a' b' s t ha _ ha' _ hs ht hratio
  refine ⟨by positivity, mul_nonneg ha'.le (sub_nonneg.2 hratio), ?_⟩
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hs _).le (Real.rpow_pos_of_pos ht _).le,
    ← Real.rpow_mul hs.le, ← Real.rpow_mul ht.le, mul_assoc, ← Real.rpow_add ht]
  congr 2
  · field_simp
  · field_simp
    ring

public theorem soriaSuccessiveRealizations : SoriaSuccessiveRealizations := by
  change Monotone productSide ∧ Monotone (Function.uncurry productNext) ∧
    soriaSideLengths = twoDependentSideLengths productSide productNext ∧
    Monotone originalSide ∧ Monotone (Function.uncurry originalNext) ∧
    originalSoriaSideLengths = twoDependentSideLengths originalSide originalNext
  have hprod : Monotone productSide := fun p q hpq =>
    mul_le_mul (hpq 0) (hpq 1) (p 1).2.le (q 0).2.le
  refine ⟨hprod, fun p q hpq => mul_le_mul hpq.1 hpq.2 p.2.2.le q.1.2.le, ?_, ?_, ?_, ?_⟩
  · rw [twoDependentSideLengths, realSideLengths, successiveSideLengths, ← Set.range_comp]
    apply congrArg Set.range
    funext s i
    fin_cases i <;> simp [Fin.prod_univ_two,
      Fin.append, Fin.addCases, successiveSide, productSide, productNext, pow_two,
      mul_assoc]
  · intro p q hpq
    exact Real.rpow_le_rpow (mul_pos (p 0).2 (p 1).2).le (hprod hpq) (by norm_num)
  · intro p q hpq
    exact mul_le_mul (Real.rpow_le_rpow p.1.2.le hpq.1 (by norm_num))
      (Real.rpow_le_rpow p.2.2.le hpq.2 (by norm_num))
      (Real.rpow_pos_of_pos p.2.2 _).le (Real.rpow_pos_of_pos q.1.2 _).le
  · rw [twoDependentSideLengths, realSideLengths, successiveSideLengths, ← Set.range_comp]
    apply congrArg Set.range
    funext s i
    fin_cases i <;> simp [Fin.prod_univ_two,
      Fin.append, Fin.addCases, successiveSide, originalSide, originalNext,
      Real.mul_rpow (s 0).2.le (s 1).2.le]
    rw [← Real.mul_rpow (s 0).2.le (s 1).2.le]
    have h := originalSoriaSideLengths_identity _ _ (s 0).2 (s 1).2
    rw [one_div (2 : ℝ), one_div (3 : ℝ)] at h
    rw [h,
      Real.mul_rpow (s 0).2.le (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (s 1).2.le]
    norm_num

private theorem soriaFamilies_successive (S : Set (Fin 4 → ℝ))
    (hS : S = soriaSideLengths ∨ S = originalSoriaSideLengths) :
    ∃ φ : SideLengthMap 2, ∃ χ : PositiveSide → PositiveSide → PositiveSide,
      Monotone φ ∧ Monotone (Function.uncurry χ) ∧ S = twoDependentSideLengths φ χ := by
  obtain ⟨hp, hp', hpS, ho, ho', hoS⟩ := soriaSuccessiveRealizations
  rcases hS with rfl | rfl
  · exact ⟨productSide, productNext, hp, hp', hpS⟩
  · exact ⟨originalSide, originalNext, ho, ho', hoS⟩

private theorem upperStrong_mono {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {E : Set (Rectangle d)} {k C C' : ℝ} (hC : C ≤ C')
    (h : StrongEstimate μ openRectangle E k C) : StrongEstimate μ openRectangle E k C' := by
  intro p hp
  exact Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)) (h p hp)

private theorem oneIsWeight {m : ℕ} {d : Fin m → ℕ} :
    IsWeight (fun _ : Point d => 1) :=
  ⟨Zygmund.Weighted.isWeight_one.2, ae_of_all _ (fun _ => zero_lt_one)⟩

private theorem oneApBound {m : ℕ} {d : Fin m → ℕ} :
    ApBound 2 1 (fun _ : Point d => 1) := by
  unfold ApBound
  rw [rectangularCharacteristic_eq_library]
  exact Zygmund.DyadicFamilies.HalfOpen.rectangularCharacteristic_one_le_ofReal_one

public theorem continuousSoriaExamples : ContinuousSoriaExamples := by
  let d : Fin 4 → ℕ := fun _ => 1
  have hd : ∀ i, 0 < d i := fun _ => Nat.zero_lt_one
  have hupper : ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
      ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      ∀ S : Set (Fin 4 → ℝ), S = soriaSideLengths ∨ S = originalSoriaSideLengths →
      StrongEstimate (weightedMeasure w) openRectangle (scaleRectangles (d := d) S) 2 C ∧
      EndpointEstimate (weightedMeasure w) openRectangle (scaleRectangles (d := d) S) (3 / 2) C := by
    intro s A hs
    obtain ⟨Cs, hCs, hstrong⟩ := weightedSuccessiveSideStrongBounds 2 2 4 (by decide) (by decide) (by decide) s A hs
    obtain ⟨Ce, _, hend⟩ := weightedTwoSuccessiveSideEndpoint 2 4 (by decide) (by decide) s A hs
    refine ⟨max Cs Ce, hCs.trans_le (le_max_left _ _), fun w hw hA S hS => ?_⟩
    obtain ⟨φ, χ, hφ, hχ, rfl⟩ := soriaFamilies_successive S hS
    have h := hstrong d hd (by decide) φ (fun _ => χ) hφ (fun _ _ => hχ) w hw hA
    have he := hend d hd (by decide) φ (fun _ => χ) hφ (fun _ _ => hχ) w hw hA
    norm_num at he h
    exact ⟨upperStrong_mono (le_max_left _ _) h, fun f hf lam hlam => (he f hf lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)⟩
  refine ⟨?_, hupper⟩
  obtain ⟨C, hC, h⟩ := hupper 2 1 one_lt_two
  obtain ⟨c, hc, hlower⟩ := successiveMonotoneLowerBoundsFromFreeSides 2 2 4 (by decide) (by decide) (by decide)
  refine ⟨C, c, hC, hc, fun S hS => ?_⟩
  have hup := h (fun _ => 1) oneIsWeight oneApBound S hS
  have hm : weightedMeasure (fun _ : Point d => 1) = volume := Zygmund.Weighted.weightedMeasure_one
  rw [hm] at hup
  obtain ⟨φ, χ, _, _, rfl⟩ := soriaFamilies_successive S hS
  have hlo := hlower d hd (by decide) φ (fun _ => χ)
  norm_num at hlo
  exact ⟨hup.1, hlo.1, hup.2, hlo.2⟩

public theorem continuousSoriaIndependentExamples : ContinuousSoriaIndependentExamples := by
  let d : Fin 5 → ℕ := fun _ => 1
  have hd : ∀ i, 0 < d i := fun _ => Nat.zero_lt_one
  obtain ⟨C, hC, hupper⟩ := weightedSuccessiveEndpointWithIndependentSide 2 2 5 (by decide) (by decide) (by decide) 2 1 one_lt_two
  obtain ⟨c, hc, hlower⟩ := successiveLowerBoundsWithIndependentSide 2 2 5 (by decide) (by decide) (by decide)
  refine ⟨C, c, hC, hc, fun S hS => ?_⟩
  obtain ⟨φ, χ, hφ, hχ, rfl⟩ := soriaFamilies_successive S hS
  have h := hupper d hd (by decide) φ (fun _ => χ) hφ (fun _ _ => hχ) (fun _ => 1) oneIsWeight oneApBound
  have hm : weightedMeasure (fun _ : Point d => 1) = volume := Zygmund.Weighted.weightedMeasure_one
  rw [hm] at h
  have hlo := hlower d hd (by decide) φ (fun _ => χ)
  norm_num at h hlo
  exact ⟨h.2, hlo.1, h.1, hlo.2⟩

public theorem threeFreeMonomialStrongBound : ThreeFreeMonomialStrongBound := by
  obtain ⟨C, hC, hU⟩ := weightedMonomialStrongBounds 3 2 5 (by decide) (by decide) 2 1 one_lt_two
  obtain ⟨c, hc, hL⟩ := monomialLowerBoundsFromFreeSides 3 2 5 (by decide) (by decide)
  let d : Fin 5 → ℕ := fun _ => 1
  have h := hU d (fun _ => Nat.zero_lt_one) (by decide) ![![1,1,1], ![1,2,3]]
    (fun _ => 1) oneIsWeight oneApBound
  have hm : weightedMeasure (fun _ : Point d => 1) = volume := Zygmund.Weighted.weightedMeasure_one
  rw [hm] at h
  exact ⟨C, c, hC, hc, h, hL d (fun _ => Nat.zero_lt_one) (by decide) _⟩

end Zygmund.Proofs
