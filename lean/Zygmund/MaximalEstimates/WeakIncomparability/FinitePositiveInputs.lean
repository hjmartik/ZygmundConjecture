module

public import Zygmund.DyadicGeometry.ProductContainment
public import Zygmund.MaximalEstimates.WeaklyIncomparableFinite
public import Zygmund.MaximalEstimates.UpperExponent

/-!
# The finite maximal estimate under weak incomparability

The equal-factor formulation follows from the weak-incomparability argument
in `WeaklyIncomparableFinite`: the enlarged family has the same projection, its
averages are represented, and the weighted square estimate is absorbed.
That argument covers `1 < p ≤ 3/2`. For `p ≥ 3/2` the ordinary finite-family
estimate suffices, since `(p')^m ≤ 3 (p')^(m-1)` there (the finite maximal estimate).
-/

open BoxIntegral MeasureTheory
open scoped BigOperators Classical

@[expose] public section

namespace Zygmund.Dyadic

open Geometry Projection

variable {m : ℕ} {d : Fin m → ℕ}

/-- The finite union estimate for strictly positive input, in the equal-factor
form of weak incomparability. -/
theorem finite_weaker_union_maximal_norm
    (hm : 2 ≤ m)
    (I : ∀ i, Box (Fin (d i))) (N : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (G : Finset (∀ i, Box (Fin (d i)))) (hG : G ⊆ productDescendants I N)
    (hweak : ∀ R ∈ G, ∀ J ∈ G,
      (∀ i, R i ≤ J i) → ∃ i, R i = J i)
    (f : ProductPoint d → ℝ) (hf : ProductLeafConstant I N f)
    (hfpos : ∀ x ∈ productRectangle I, 0 < f x)
    (p : ℝ) (hp : 1 < p) (hp3 : p ≤ (3 : ℝ) / 2) :
    Real.rpow (∫ x in productRectangle I,
      Real.rpow (finiteFamilyMaximal (G ∪ averagingRectangles I N G)
        (finiteInput I N f hf) x) p) (1 / p) ≤
      maximalDimensionConstant d * (p / (p - 1)) ^ (m - 1) *
        Real.rpow (∫ x in productRectangle I, Real.rpow (f x) p) (1 / p) := by
  apply finite_weakly_incomparable_union_maximal_norm hm I N hd G hG ?_
    f hf hfpos p hp hp3
  exact (weaklyIncomparable_iff_equal_factor
    (G : Set (∀ i, Box (Fin (d i))))).mpr hweak

/-- The original-family finite bound follows from inclusion into the union,
not from inclusion into the averaging family. -/
theorem finite_weaker_maximal_norm
    (hm : 2 ≤ m)
    (I : ∀ i, Box (Fin (d i))) (N : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (G : Finset (∀ i, Box (Fin (d i)))) (hG : G ⊆ productDescendants I N)
    (hweak : ∀ R ∈ G, ∀ J ∈ G,
      (∀ i, R i ≤ J i) → ∃ i, R i = J i)
    (f : ProductPoint d → ℝ) (hf : ProductLeafConstant I N f)
    (hfpos : ∀ x ∈ productRectangle I, 0 < f x)
    (p : ℝ) (hp : 1 < p) (hp3 : p ≤ (3 : ℝ) / 2) :
    Real.rpow (∫ x in productRectangle I,
      Real.rpow (finiteFamilyMaximal G (finiteInput I N f hf) x) p) (1 / p) ≤
      maximalDimensionConstant d * (p / (p - 1)) ^ (m - 1) *
        Real.rpow (∫ x in productRectangle I, Real.rpow (f x) p) (1 / p) := by
  apply finite_weakly_incomparable_maximal_norm hm I N hd G hG ?_
    f hf hfpos p hp hp3
  exact (weaklyIncomparable_iff_equal_factor
    (G : Set (∀ i, Box (Fin (d i))))).mpr hweak

/-- The dimension constant dominates the coefficient `3` of the upper range. -/
theorem three_le_maximalDimensionConstant (d : Fin m → ℕ) :
    (3 : ℝ) ≤ maximalDimensionConstant d := by
  unfold maximalDimensionConstant
  have ha : 0 ≤ (m : ℝ) * (2 : ℝ) ^ m *
      ((2 : ℝ) ^ (6 * (∑ i, d i) + 10) + (2 : ℝ) ^ (m - 1)) := by positivity
  have hb : 0 ≤ 1 + Real.sqrt ((m : ℝ) * (2 : ℝ) ^ ((∑ i, d i) + (m - 1))) := by positivity
  have hx : 2 ≤ 2 * (1 + ((m : ℝ) * (2 : ℝ) ^ m *
      ((2 : ℝ) ^ (6 * (∑ i, d i) + 10) + (2 : ℝ) ^ (m - 1))) *
    (1 + Real.sqrt ((m : ℝ) * (2 : ℝ) ^ ((∑ i, d i) + (m - 1))))) := by
    nlinarith [mul_nonneg ha hb]
  nlinarith

/-- The finite weakly incomparable estimate for every `1 < p < ∞`
(the finite maximal estimate). For `p ≤ 3/2` it is the absorption argument;
for `p ≥ 3/2` it is the ordinary finite-family estimate. -/
theorem finite_weakly_incomparable_maximal_norm_all
    (hm : 2 ≤ m)
    (I : ∀ i, Box (Fin (d i))) (N : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (G : Finset (∀ i, Box (Fin (d i)))) (hG : G ⊆ productDescendants I N)
    (hweak : Zygmund.RectangleGeometry.WeaklyIncomparable (G : Set (∀ i, Box (Fin (d i)))))
    (f : ProductPoint d → ℝ) (hf : ProductLeafConstant I N f)
    (hfpos : ∀ x ∈ productRectangle I, 0 < f x)
    (p : ℝ) (hp : 1 < p) :
    Real.rpow (∫ x in productRectangle I,
      Real.rpow (finiteFamilyMaximal G (finiteInput I N f hf) x) p) (1 / p) ≤
      maximalDimensionConstant d * (p / (p - 1)) ^ (m - 1) *
        Real.rpow (∫ x in productRectangle I, Real.rpow (f x) p) (1 / p) := by
  by_cases hp3 : p ≤ (3 : ℝ) / 2
  · exact finite_weakly_incomparable_maximal_norm hm I N hd G hG hweak f hf hfpos p hp hp3
  · have hp3' : (3 : ℝ) / 2 ≤ p := (lt_of_not_ge hp3).le
    let F := finiteInput I N f hf
    have hF : ProductLeafConstant I N F.1 := productLeafConstant_indicator hf
    have hFs : ∀ x, x ∉ productRectangle I → F.1 x = 0 :=
      fun x hx => Set.indicator_of_notMem hx f
    have hupper := finite_family_maximal_norm_upper (by omega : 1 ≤ m) I N G hG hd
      F hF hFs p hp3'
    have hYeq : Real.rpow (∫ x in productRectangle I, Real.rpow |F.1 x| p) (1 / p) =
        Real.rpow (∫ x in productRectangle I, Real.rpow (f x) p) (1 / p) := by
      congr 1
      apply setIntegral_congr_fun (measurableSet_productRectangle I)
      intro x hx
      change Real.rpow |(productRectangle I).indicator f x| p = Real.rpow (f x) p
      rw [Set.indicator_of_mem hx, abs_of_nonneg (hfpos x hx).le]
    rw [hYeq] at hupper
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hY : 0 ≤ Real.rpow (∫ x in productRectangle I, Real.rpow (f x) p) (1 / p) :=
      Real.rpow_nonneg (integral_nonneg_of_ae (ae_restrict_of_forall_mem
        (measurableSet_productRectangle I) (fun x hx => Real.rpow_nonneg (hfpos x hx).le p))) _
    have hq : 0 ≤ (p / (p - 1)) ^ (m - 1) :=
      pow_nonneg (div_nonneg hp0.le (sub_pos.mpr hp).le) _
    exact hupper.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (three_le_maximalDimensionConstant d) hq) hY)

end Zygmund.Dyadic
