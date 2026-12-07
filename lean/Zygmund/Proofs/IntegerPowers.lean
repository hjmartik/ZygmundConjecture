module

public import Zygmund.Statements.IntegerPowers
public import Zygmund.Proofs.IntegerPowers.InfiniteScales
import Zygmund.Proofs.MainTheorems
import Zygmund.Proofs.IntegerPowers.DistinctScaleCounts
import Zygmund.Proofs.IntegerPowers.ContinuousStrong
import Zygmund.Proofs.IntegerPowers.OneParameter

/-! # Integer powers in the strong estimate

The dyadic label count gives matching bounds for the dyadic maximal norm and for the
maximal norm over all translates in arbitrary positive block dimensions.
The corollary `integerStrongGrowth` specializes to one-dimensional factors.
-/

namespace Zygmund.Statements.IntegerPowers
open _root_.Zygmund.Specification
private theorem dyadicStrongAt_two_or_more {m : ℕ} (hm : 2 ≤ m)
    (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (Γ : Set (Fin m → ℤ)) (hΓ : Γ.Nonempty) :
    DyadicStrongAt d Γ :=
  dyadicStrongAt_of_count Zygmund.Proofs.countingPrincipleForDyadicMaximalOperators hm d hd Γ (dyadicCount (by omega) d hd Γ hΓ)

private theorem dyadicStrongAt {m : ℕ} (hm : 0 < m)
    (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (Γ : Set (Fin m → ℤ)) (hΓ : Γ.Nonempty) :
    DyadicStrongAt d Γ := by
  by_cases h : 2 ≤ m
  · exact dyadicStrongAt_two_or_more h d hd Γ hΓ
  · obtain rfl : m = 1 := by omega
    exact dyadicStrongAt_one (dyadicStrongAt_two_or_more (by decide : 2 ≤ 2)) d hd Γ hΓ

/-- The same integer computed from the scales is the exponent of the dyadic
label count, the dyadic maximal norm, and the maximal norm over all translates. -/
public theorem sideLengthPowerTheorem : SideLengthPowerTheorem where
  dyadicCount := dyadicCount
  dyadicStrong := dyadicStrongAt
  continuousStrong hm d hd := continuousStrong_of_dyadic d (dyadicStrongAt hm d hd)

/-- Every nonempty translation-invariant family of axis-parallel rectangles in
Euclidean space has integer strong growth between zero and the dimension. -/
public theorem integerStrongGrowth : _root_.Zygmund.Statements.IntegerStrongGrowth :=
  integerStrongGrowth_of_sideLengthPower sideLengthPowerTheorem

end Zygmund.Statements.IntegerPowers
