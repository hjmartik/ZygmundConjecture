module

public import Zygmund.FixedFamily.Weighted.LevelSetPairingStatements
public import Zygmund.FixedFamily.Weighted.SingleMoment

namespace Zygmund.HalfOpen.FixedFamily

/-- The single-moment estimate at twice the conjugate exponent gives the polynomial bound. -/
public theorem polynomialMomentStrong :
    PolynomialMomentStrong := by
  intro m d μ _ S E hEcov hE K B β hK hB _ hhalo hmom p hp
  -- Specialize the polynomial sparse-moment bound at `2 p'` with `A = B (2 p')^β`.
  set q : ℝ := p / (p - 1) with hq_def
  have hq1 : 1 ≤ q := by
    rw [hq_def, one_le_div (by linarith)]
    linarith
  have hq0 : 0 < q := by linarith
  have h2q2 : 2 ≤ 2 * q := by linarith
  set A : ℝ := B * (2 * q) ^ β with hA_def
  have hA : 0 < A := by
    rw [hA_def]
    positivity
  have hstrong := singleMomentStrong μ S E hEcov hE p hp K A hK hA hhalo
    (fun G hGE hG hsp => hmom G hGE hG hsp (2 * q) h2q2)
  have hconst : 4 * K ^ (1 / p) * A = (4 * (2 : ℝ) ^ β) * K ^ (1 / p) * B * q ^ β := by
    rw [hA_def, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq0.le]
    ring
  rwa [hconst] at hstrong

end Zygmund.HalfOpen.FixedFamily
