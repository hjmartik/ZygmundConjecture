module

public import Zygmund.Continuous.Monomial
public import Zygmund.Continuous.Soria

/-! # Soria's rooted monomial side set as a coupled graph of nondecreasing functions. -/

open BoxIntegral MeasureTheory
open scoped ENNReal BigOperators
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted
open Zygmund.DyadicFamilies.Continuous

namespace Zygmund.WeightedFamilies.Continuous

/-- Soria's rooted monomial side set as a coupled graph of nondecreasing functions. -/
public theorem rootedSoria_coupled :
  ∃ φ χ : (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
    Monotone φ ∧ Monotone χ ∧
      (∀ st, (φ st : ℝ) = ((st.1 : ℝ) * (st.2 : ℝ)) ^ (1 / 2 : ℝ)) ∧
      (∀ ct, (χ ct : ℝ) = (ct.1 : ℝ) ^ (2 / 3 : ℝ) * (ct.2 : ℝ) ^ (1 / 3 : ℝ)) ∧
      soriaScales φ χ =
        Set.range (fun st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) =>
          ![(st.1 : ℝ), (st.2 : ℝ), ((st.1 : ℝ) * (st.2 : ℝ)) ^ (1 / 2 : ℝ),
            ((st.1 : ℝ) * (st.2 : ℝ) ^ 2) ^ (1 / 3 : ℝ)]) := by
  -- Positivity of the rational exponents and the exponent identity (1/2) * (2/3) = 1/3.
  have h2pos : (0 : ℝ) < (2 : ℝ) := by
    have h : (0 : ℝ) < ((2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_succ 1)
    rw [Nat.cast_ofNat] at h
    exact h
  have h3pos : (0 : ℝ) < (3 : ℝ) := by
    have h : (0 : ℝ) < ((3 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_succ 2)
    rw [Nat.cast_ofNat] at h
    exact h
  have h12 : (0 : ℝ) ≤ (1 / 2 : ℝ) := div_nonneg zero_le_one h2pos.le
  have h23 : (0 : ℝ) ≤ (2 / 3 : ℝ) := div_nonneg h2pos.le h3pos.le
  have h13 : (0 : ℝ) ≤ (1 / 3 : ℝ) := div_nonneg zero_le_one h3pos.le
  have hexp : (1 / 2 : ℝ) * (2 / 3 : ℝ) = (1 / 3 : ℝ) := by
    rw [one_div, div_eq_mul_inv (2 : ℝ) (3 : ℝ), ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt h2pos), one_mul, one_div]
  -- Define φ(s, t) = (s * t)^(1/2) and χ(c, t) = c^(2/3) * t^(1/3) on (0, ∞)².
  let φ : (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ) := fun st =>
    ⟨((st.1 : ℝ) * (st.2 : ℝ)) ^ (1 / 2 : ℝ),
      Set.mem_Ioi.mpr
        (Real.rpow_pos_of_pos (mul_pos (Set.mem_Ioi.mp st.1.2) (Set.mem_Ioi.mp st.2.2))
          (1 / 2 : ℝ))⟩
  let χ : (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ) := fun ct =>
    ⟨(ct.1 : ℝ) ^ (2 / 3 : ℝ) * (ct.2 : ℝ) ^ (1 / 3 : ℝ),
      Set.mem_Ioi.mpr
        (mul_pos (Real.rpow_pos_of_pos (Set.mem_Ioi.mp ct.1.2) (2 / 3 : ℝ))
          (Real.rpow_pos_of_pos (Set.mem_Ioi.mp ct.2.2) (1 / 3 : ℝ)))⟩
  refine ⟨φ, χ, ?_, ?_, ?_, ?_, ?_⟩
  · -- φ is nondecreasing on (0, ∞)².
    intro p q hpq
    have hp1 : (0 : ℝ) < (p.1 : ℝ) := Set.mem_Ioi.mp p.1.2
    have hp2 : (0 : ℝ) < (p.2 : ℝ) := Set.mem_Ioi.mp p.2.2
    have hq1 : (0 : ℝ) < (q.1 : ℝ) := Set.mem_Ioi.mp q.1.2
    have hs : (p.1 : ℝ) ≤ (q.1 : ℝ) := hpq.1
    have ht : (p.2 : ℝ) ≤ (q.2 : ℝ) := hpq.2
    have hmul : (p.1 : ℝ) * (p.2 : ℝ) ≤ (q.1 : ℝ) * (q.2 : ℝ) :=
      mul_le_mul hs ht hp2.le hq1.le
    exact Real.rpow_le_rpow (mul_pos hp1 hp2).le hmul h12
  · -- χ is nondecreasing on (0, ∞)².
    intro p q hpq
    have hp1 : (0 : ℝ) < (p.1 : ℝ) := Set.mem_Ioi.mp p.1.2
    have hp2 : (0 : ℝ) < (p.2 : ℝ) := Set.mem_Ioi.mp p.2.2
    have hq1 : (0 : ℝ) < (q.1 : ℝ) := Set.mem_Ioi.mp q.1.2
    have hc_le : (p.1 : ℝ) ≤ (q.1 : ℝ) := hpq.1
    have ht_le : (p.2 : ℝ) ≤ (q.2 : ℝ) := hpq.2
    have hc : (p.1 : ℝ) ^ (2 / 3 : ℝ) ≤ (q.1 : ℝ) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hp1.le hc_le h23
    have ht : (p.2 : ℝ) ^ (1 / 3 : ℝ) ≤ (q.2 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hp2.le ht_le h13
    exact mul_le_mul hc ht
      (Real.rpow_pos_of_pos hp2 (1 / 3 : ℝ)).le
      (Real.rpow_pos_of_pos hq1 (2 / 3 : ℝ)).le
  · -- Formula for φ.
    intro _
    rfl
  · -- Formula for χ.
    intro _
    rfl
  · -- Identify soriaScales φ χ with Soria's monomial side set via u^(2/3) * t^(1/3) = (s * t^2)^(1/3).
    change (Set.range fun st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) =>
      ![(st.1 : ℝ), (st.2 : ℝ), (φ st : ℝ), (χ (φ st, st.2) : ℝ)]) = _
    refine congrArg Set.range (funext fun st => ?_)
    have hs : (0 : ℝ) < (st.1 : ℝ) := Set.mem_Ioi.mp st.1.2
    have ht : (0 : ℝ) < (st.2 : ℝ) := Set.mem_Ioi.mp st.2.2
    have hst : (0 : ℝ) ≤ (st.1 : ℝ) * (st.2 : ℝ) := (mul_pos hs ht).le
    have h4 : (χ (φ st, st.2) : ℝ) = ((st.1 : ℝ) * (st.2 : ℝ) ^ 2) ^ (1 / 3 : ℝ) := by
      calc
        (χ (φ st, st.2) : ℝ)
            = (((st.1 : ℝ) * (st.2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) *
                (st.2 : ℝ) ^ (1 / 3 : ℝ) := rfl
        _ = ((st.1 : ℝ) * (st.2 : ℝ)) ^ ((1 / 2 : ℝ) * (2 / 3 : ℝ)) *
              (st.2 : ℝ) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_mul hst]
        _ = ((st.1 : ℝ) * (st.2 : ℝ)) ^ (1 / 3 : ℝ) * (st.2 : ℝ) ^ (1 / 3 : ℝ) := by
            rw [hexp]
        _ = (((st.1 : ℝ) * (st.2 : ℝ)) * (st.2 : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.mul_rpow hst ht.le]
        _ = ((st.1 : ℝ) * (st.2 : ℝ) ^ 2) ^ (1 / 3 : ℝ) := by
            rw [mul_assoc, ← sq]
    rw [h4]

end Zygmund.WeightedFamilies.Continuous
