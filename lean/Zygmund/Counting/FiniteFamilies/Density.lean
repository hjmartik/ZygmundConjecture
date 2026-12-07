module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Zygmund.DyadicGeometry.CubeGridChildren
public import Zygmund.DyadicGeometry.GridDescendants
public import Zygmund.Counting.FiniteFamilies.Definitions
public import Zygmund.Weights.SetDensity
public import Zygmund.Weights.SliceSelection
public import Zygmund.Endpoint.SliceIntegration
public import Zygmund.Weights.ExponentialIntegral
public import Zygmund.Weights.ReverseHolder

/-!
# Weighted dyadic density estimates

The quadratic estimate for signed overlap uses
`(t - 1)² ≤ (2/c)(t log t - t + 1)` for `0 ≤ t ≤ c⁻¹` and `0 < c ≤ 1`.
For `φ(t) = t log t - t + 1`, one has `φ(1) = φ'(1) = 0` and
`φ''(t) = 1/t ≥ c` on `(0,c⁻¹]`. Thus `(2/c)φ(t) - (t - 1)²` is convex
there and is minimized at `t = 1`. The one-coordinate signed cover also
uses `e^{-b}(1+b) ≤ 1` for `b ≥ 0`.
-/

open Real Set
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.LabelCounting

/-- The entropy integrand `t log t - t + 1` is nonnegative for `t ≥ 0`. -/
theorem entropy_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ t * log t - t + 1 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have h := one_sub_inv_le_log_of_pos ht
  have h' : t * (1 - t⁻¹) ≤ t * log t := mul_le_mul_of_nonneg_left h ht.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ ht.ne'] at h'
  linarith

/-- **The child convexity bound** in the proof of the quadratic estimate for signed overlap:
`(t - 1)² ≤ (2/c) (t log t - t + 1)` for `0 ≤ t ≤ c⁻¹`, when `0 < c ≤ 1`.
Write `ψ(t) = (2/c) φ(t) - (t - 1)²` with `φ(t) = t log t - t + 1`. Then
`ψ'(t) = (2/c) log t - 2(t - 1)` and `ψ''(t) = (2/c) φ''(t) - 2 = 2/(ct) - 2 ≥ 0` on
`(0, c⁻¹]`, since `φ''(t) = 1/t ≥ c`. Thus `ψ'` is nondecreasing with `ψ'(1) = 0`, so `ψ`
decreases on `[0, 1]`, increases on `[1, c⁻¹]`, and `ψ ≥ ψ(1) = 0`. -/
theorem sq_sub_one_le_entropy {c t : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (ht0 : 0 ≤ t)
    (ht : t ≤ c⁻¹) : (t - 1) ^ 2 ≤ 2 / c * (t * log t - t + 1) := by
  have hinv : 1 ≤ c⁻¹ := one_le_inv₀ hc |>.mpr hc1
  set ψ : ℝ → ℝ := fun t => 2 / c * (t * log t - t + 1) - (t - 1) ^ 2 with hψ
  set ψ' : ℝ → ℝ := fun t => 2 / c * (log t + 1 - 1) - 2 * (t - 1) with hψ'
  -- First and second derivatives on `(0, ∞)`.
  have hd1 : ∀ x : ℝ, 0 < x → HasDerivAt ψ (ψ' x) x := by
    intro x hx
    have h1 := hasDerivAt_mul_log hx.ne'
    have h2 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (x - 1)) x :=
      (((hasDerivAt_id x).sub_const 1).pow 2).congr_deriv (by norm_num)
    exact (((h1.sub (hasDerivAt_id x)).add_const 1).const_mul (2 / c)).sub h2
  have hd2 : ∀ x : ℝ, 0 < x → HasDerivAt ψ' (2 / c * x⁻¹ - 2) x := by
    intro x hx
    have h1 := ((Real.hasDerivAt_log hx.ne').add_const 1).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ => 2 * (t - 1)) 2 x := by
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
    exact (h1.const_mul (2 / c)).sub h2
  -- `ψ'' ≥ 0` on `(0, c⁻¹]`: `ψ'` is nondecreasing there.
  have hmono' : MonotoneOn ψ' (Ioc 0 c⁻¹) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 c⁻¹) ?_ ?_ ?_
    · exact fun x hx => (hd2 x hx.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      exact fun x hx => (hd2 x hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(hd2 x hx.1).deriv]
      -- `φ''(x) = x⁻¹ ≥ c`.
      have hx' : c ≤ x⁻¹ := by
        rw [le_inv_comm₀ hc hx.1]; exact hx.2.le
      have : 2 ≤ 2 / c * x⁻¹ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
      linarith
  have hψ'1 : ψ' 1 = 0 := by simp [hψ']
  have hψ1 : ψ 1 = 0 := by simp [hψ]
  have hcontψ : Continuous ψ := by
    exact (continuous_const.mul ((continuous_mul_log.sub continuous_id).add
      continuous_const)).sub ((continuous_id.sub continuous_const).pow 2)
  rcases le_total t 1 with h1 | h1
  · -- `ψ' ≤ ψ'(1) = 0` on `(0, 1)`: `ψ` decreases on `[0, 1]`.
    have hanti : AntitoneOn ψ (Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcontψ.continuousOn ?_ ?_
      · rw [interior_Icc]
        exact fun x hx => (hd1 x hx.1).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hd1 x hx.1).deriv, ← hψ'1]
        exact hmono' ⟨hx.1, hx.2.le.trans hinv⟩ ⟨one_pos, hinv⟩ hx.2.le
    have h := hanti ⟨ht0, h1⟩ ⟨zero_le_one, le_rfl⟩ h1
    rw [hψ1] at h
    simp only [hψ] at h
    linarith
  · -- `ψ' ≥ ψ'(1) = 0` on `(1, c⁻¹)`: `ψ` increases on `[1, c⁻¹]`.
    have hmono : MonotoneOn ψ (Icc 1 c⁻¹) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 c⁻¹) hcontψ.continuousOn ?_ ?_
      · rw [interior_Icc]
        exact fun x hx => (hd1 x (zero_lt_one.trans hx.1)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hd1 x (zero_lt_one.trans hx.1)).deriv, ← hψ'1]
        exact hmono' ⟨one_pos, hinv⟩ ⟨zero_lt_one.trans hx.1, hx.2.le⟩ hx.1.le
    have h := hmono ⟨le_rfl, hinv⟩ ⟨h1, ht⟩ h1
    rw [hψ1] at h
    simp only [hψ] at h
    linarith

/-- `e^{-b} (1 + b) ≤ 1` for every real `b`. -/
theorem exp_neg_mul_one_add_le_one (b : ℝ) : exp (-b) * (1 + b) ≤ 1 := by
  have h := add_one_le_exp b
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos b), mul_one]
  linarith

/-- Orthogonality to constants for a weighted finite family: if `∑ pⱼ = A` and
`∑ pⱼ aⱼ = A b`, then `∑ pⱼ (aⱼ - b)² = ∑ pⱼ aⱼ² - A b²`. -/
theorem sum_mul_sq_sub_eq {ι : Type*} (s : Finset ι) (p a : ι → ℝ) (A b : ℝ)
    (hsum : ∑ i ∈ s, p i = A) (hmean : ∑ i ∈ s, p i * a i = A * b) :
    ∑ i ∈ s, p i * (a i - b) ^ 2 = ∑ i ∈ s, p i * a i ^ 2 - A * b ^ 2 := by
  have h : ∀ i, p i * (a i - b) ^ 2 = p i * a i ^ 2 - 2 * b * (p i * a i) + b ^ 2 * p i :=
    fun i => by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hmean]
  ring

/-! ## Children of a grid cube

The children of a grid cube `P` of scale `k`, namely the grid cubes of scale `k - 1`
contained in `P`, are the `2ⁿ` boxes obtained by bisecting every side of `P`. They
partition `P`, so every measure of `S ∩ P` is the sum over the children. -/

section Children

open BoxIntegral MeasureTheory Zygmund.RectangleGeometry

variable {n : ℕ}

/-- The children of a grid cube are the boxes of `splitCenter P`. -/
theorem childSet_eq_splitCenter (D : CubeGrid n) {k : ℤ} {P : Box (Fin n)}
    (hP : P ∈ D.cubes k) :
    {J | J ∈ D.cubes (k - 1) ∧ (J : Set (Fin n → ℝ)) ⊆ P} =
      {J | J ∈ Prepartition.splitCenter P} := by
  ext J
  constructor
  · rintro ⟨hJ, hJP⟩
    exact D.mem_splitCenter_of_halfScale hP hJ (Box.coe_subset_coe.1 hJP)
  · intro hJ
    exact ⟨D.child_mem hP hJ, Box.coe_subset_coe.2 ((Prepartition.splitCenter P).le_of_mem hJ)⟩

theorem measurableSet_box_coe (P : Box (Fin n)) : MeasurableSet (P : Set (Fin n → ℝ)) := by
  rw [Box.coe_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- A box is the union of the boxes of `splitCenter`. -/
theorem coe_eq_biUnion_splitCenter (P : Box (Fin n)) :
    (P : Set (Fin n → ℝ)) = ⋃ J ∈ (Prepartition.splitCenter P).boxes, (J : Set (Fin n → ℝ)) := by
  have h := (Prepartition.isPartition_splitCenter P).iUnion_eq
  rw [Prepartition.iUnion_def] at h
  rw [← h]
  rfl

/-- `ν(S ∩ P) = ∑_{J ∈ ch(P)} ν(S ∩ J)` for measurable `S`. -/
theorem measure_inter_eq_sum_splitCenter (ν : Measure (Fin n → ℝ)) {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) (P : Box (Fin n)) :
    ν (S ∩ P) = ∑ J ∈ (Prepartition.splitCenter P).boxes, ν (S ∩ J) := by
  rw [coe_eq_biUnion_splitCenter P, Set.inter_iUnion₂]
  refine measure_biUnion_finset ?_ fun J _ => hS.inter (measurableSet_box_coe J)
  intro J hJ J' hJ' hne
  exact ((Prepartition.splitCenter P).disjoint_coe_of_mem hJ hJ' hne).mono
    Set.inter_subset_right Set.inter_subset_right

end Children

/-! ## Lower density

The lower rectangular weight density bound is
`(|H|/|R|)^s ≤ [w]_{A_s} μ(H)/μ(R)` for measurable `H ⊆ R`, with `R` a product of cubes. -/

section LowerDensity

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted

/-- **Lower density** (the signed lower density). -/
theorem signedLowerDensity {m : ℕ} (d : Fin m → ℕ) : SignedLowerDensity d := by
  intro s hs A hA w hw hchar R hR H hH hHR
  have h := volume_div_rpow_le_rectangularCharacteristic_mul hw hs hR hH hHR
  have hW0 := weightedMeasure_rectangle_ne_zero hw R
  have hWt := weightedMeasure_rectangle_ne_top hw.2 R
  set X := (MeasureTheory.volume H / MeasureTheory.volume (rectangle R)) ^ s
  have hA' : ENNReal.ofReal A⁻¹ * ENNReal.ofReal A = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hA.le), inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one]
  calc ENNReal.ofReal A⁻¹ * X * weightedMeasure w (rectangle R)
      ≤ ENNReal.ofReal A⁻¹ * (ENNReal.ofReal A *
          (weightedMeasure w H / weightedMeasure w (rectangle R))) *
          weightedMeasure w (rectangle R) := by
        gcongr
        exact h.trans (mul_le_mul' hchar le_rfl)
    _ = weightedMeasure w H := by
        rw [← mul_assoc, hA', one_mul, ENNReal.div_mul_cancel hW0 hWt]

end LowerDensity

/-! ## One dyadic grid: masses, scales and path sums -/

section OneGrid

open BoxIntegral MeasureTheory Zygmund.RectangleGeometry

variable {n : ℕ}

/-- A density measure gives every box positive mass. -/
theorem IsDensityMeasure.box_pos {ν : Measure (Fin n → ℝ)} (hν : IsDensityMeasure ν)
    (P : Box (Fin n)) : 0 < ν P := by
  obtain ⟨w, hw0, hloc, rfl⟩ := hν
  refine pos_iff_ne_zero.2 fun h0 => ?_
  rw [withDensity_apply_eq_zero' hloc.aestronglyMeasurable.aemeasurable.ennreal_ofReal] at h0
  have hset : {x | ENNReal.ofReal (w x) ≠ 0} = Set.univ := by
    ext x; simp [hw0 x]
  rw [hset, Set.univ_inter] at h0
  have hpos : 0 < volume (Box.Ioo P : Set (Fin n → ℝ)) := by
    refine (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).measure_pos _ ?_
    refine ⟨fun i => (P.lower i + P.upper i) / 2, fun i _ => ?_⟩
    have := P.lower_lt_upper i
    constructor <;> linarith
  exact absurd (measure_mono_null (Box.Ioo_subset_coe P) h0) hpos.ne'

/-- A density measure gives every box finite mass. -/
theorem IsDensityMeasure.box_ne_top {ν : Measure (Fin n → ℝ)} (hν : IsDensityMeasure ν)
    (P : Box (Fin n)) : ν P ≠ ⊤ := by
  obtain ⟨w, -, hloc, rfl⟩ := hν
  have hint : IntegrableOn w (Set.Icc P.lower P.upper) volume :=
    hloc.integrableOn_isCompact isCompact_Icc
  rw [withDensity_apply _ (measurableSet_box_coe P)]
  exact ((hint.mono_set Box.coe_subset_Icc).lintegral_lt_top).ne

/-- A grid cube strictly inside another has a strictly smaller scale. -/
theorem scale_lt_of_ssubset (D : CubeGrid n) {a b : ℤ} {A B : Box (Fin n)}
    (hA : A ∈ D.cubes a) (hB : B ∈ D.cubes b)
    (hAB : (A : Set (Fin n → ℝ)) ⊂ B) : a < b := by
  by_contra h
  have hba : b ≤ a := not_lt.1 h
  have hne : ((B : Set (Fin n → ℝ)) ∩ A).Nonempty :=
    ⟨A.upper, hAB.1 A.upper_mem, A.upper_mem⟩
  have hBA := Zygmund.Weighted.CubeGrid.subset_of_le D hB hA hba hne
  exact hAB.2 hBA

/-- A grid cube of scale `k` is not equal to its children. -/
theorem children_ssubset (D : CubeGrid n) (hn : 0 < n) {k : ℤ} {P J : Box (Fin n)}
    (hP : P ∈ D.cubes k) (hJ : J ∈ children D k P) : (J : Set (Fin n → ℝ)) ⊂ P := by
  refine ⟨hJ.2, fun hPJ => ?_⟩
  have heq : J = P := Box.injective_coe (subset_antisymm hJ.2 hPJ)
  have := Zygmund.Weighted.CubeGrid.scale_unique D hn hJ.1 (heq ▸ hP)
  omega

/-- **Additivity of path sums** (additivity of the signed overlap for a child): if `J` is a child
of `P ⊆ Q`, then `τ_F(J, Q) = τ_F(P, Q) + b_P(F)`. -/
theorem pathSum_child (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (hn : 0 < n)
    (F : Set (Fin n → ℝ)) {k : ℤ} {P J Q : Box (Fin n)} (hP : P ∈ D.cubes k)
    (hJ : J ∈ children D k P) (hPQ : (P : Set (Fin n → ℝ)) ⊆ Q) :
    pathSum ν D F J Q = pathSum ν D F P Q + relativeVariance ν D k P F := by
  have hJP := children_ssubset D hn hP hJ
  have hset : cubesAbove D J Q = cubesAbove D P Q ∪ {(k, P)} := by
    ext ⟨l, R⟩
    simp only [cubesAbove, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hR, hJR, hRQ⟩
      have hne : ((R : Set (Fin n → ℝ)) ∩ P).Nonempty :=
        ⟨J.upper, hJR.1 J.upper_mem, hJP.1 J.upper_mem⟩
      rcases D.nested l k R P hR hP with hd | hRP | hPR
      · exact absurd hne (Set.not_nonempty_iff_eq_empty.2 (Set.disjoint_iff_inter_eq_empty.1 hd))
      · -- `J ⊊ R ⊆ P` forces `R = P`.
        by_cases hRP' : (R : Set (Fin n → ℝ)) = P
        · right
          have hRPb : R = P := Box.injective_coe hRP'
          exact ⟨Zygmund.Weighted.CubeGrid.scale_unique D hn hR (hRPb ▸ hP), hRPb⟩
        · exfalso
          have h1 := scale_lt_of_ssubset D hR hP ⟨hRP, fun h => hRP' (subset_antisymm hRP h)⟩
          have h2 := scale_lt_of_ssubset D hJ.1 hR hJR
          omega
      · by_cases hRP' : (R : Set (Fin n → ℝ)) = P
        · right
          have hRPb : R = P := Box.injective_coe hRP'
          exact ⟨Zygmund.Weighted.CubeGrid.scale_unique D hn hR (hRPb ▸ hP), hRPb⟩
        · left
          exact ⟨hR, ⟨hPR, fun h => hRP' (subset_antisymm h hPR)⟩, hRQ⟩
    · rintro (⟨hR, hPR, hRQ⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hR, hJP.trans hPR, hRQ⟩
      · exact ⟨hP, hJP, hPQ⟩
  have hdisj : Disjoint (cubesAbove D P Q) {(k, P)} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨-, hPP, -⟩
    exact hPP.2 le_rfl
  unfold pathSum
  rw [hset, Summable.tsum_union_of_disjoint
      (f := fun p : ℤ × Box (Fin n) => relativeVariance ν D p.1 p.2 F) hdisj
      CompleteLattice.summable CompleteLattice.summable,
    tsum_singleton (f := fun p : ℤ × Box (Fin n) => relativeVariance ν D p.1 p.2 F)]

/-- The children of a grid cube as a finite set of boxes. -/
theorem children_eq_boxes (D : CubeGrid n) {k : ℤ} {P : Box (Fin n)} (hP : P ∈ D.cubes k) :
    children D k P = ((Prepartition.splitCenter P).boxes : Set (Box (Fin n))) := by
  unfold children
  rw [childSet_eq_splitCenter D hP]
  rfl

/-- **The child variance identity** behind the signed cover in one coordinate: for `ν(F ∩ P) > 0`,
`∑_{J ∈ ch(P)} ν(F ∩ J)² / ν(J) = (ν(F ∩ P)² / ν(P)) (1 + b^ν_P(F))`, all in real numbers,
by orthogonality to constants. Here `pX = ν(X)`, `fX = ν(F ∩ X)`. -/
theorem sum_children_sq_eq {ν : Measure (Fin n → ℝ)} (hν : IsDensityMeasure ν)
    (D : CubeGrid n) {k : ℤ} {P : Box (Fin n)} (hP : P ∈ D.cubes k)
    {F : Set (Fin n → ℝ)} (hF : MeasurableSet F) (hFP : 0 < ν (F ∩ P)) :
    ∑ J ∈ (Prepartition.splitCenter P).boxes,
        (ν (F ∩ J)).toReal ^ 2 / (ν J).toReal =
      (ν (F ∩ P)).toReal ^ 2 / (ν P).toReal * (1 + (relativeVariance ν D k P F).toReal) := by
  set ch := (Prepartition.splitCenter P).boxes with hch
  have hpos : ∀ X : Box (Fin n), 0 < (ν X).toReal := fun X =>
    ENNReal.toReal_pos (hν.box_pos X).ne' (hν.box_ne_top X)
  have hfin : ∀ X : Box (Fin n), ν (F ∩ X) ≠ ⊤ := fun X =>
    measure_ne_top_of_subset Set.inter_subset_right (hν.box_ne_top X)
  set pP := (ν P).toReal
  set fP := (ν (F ∩ P)).toReal
  have hfP : 0 < fP := ENNReal.toReal_pos hFP.ne' (hfin P)
  set aP := fP / pP
  have hsum : ∑ J ∈ ch, (ν J).toReal = pP := by
    have h := measure_inter_eq_sum_splitCenter ν MeasurableSet.univ P
    simp only [Set.univ_inter] at h
    show ∑ J ∈ ch, (ν J).toReal = (ν P).toReal
    rw [h, ENNReal.toReal_sum fun J _ => hν.box_ne_top J]
  have hmean : ∑ J ∈ ch, (ν J).toReal * ((ν (F ∩ J)).toReal / (ν J).toReal) = pP * aP := by
    have h := measure_inter_eq_sum_splitCenter ν hF P
    have h' : fP = ∑ J ∈ ch, (ν (F ∩ J)).toReal := by
      simp only [fP]; rw [h, ENNReal.toReal_sum fun J _ => hfin J]
    have hpP : 0 < pP := hpos P
    rw [show pP * aP = fP by simp only [aP]; field_simp]
    rw [h']
    exact Finset.sum_congr rfl fun J _ => by field_simp [(hpos J).ne']
  have horth := sum_mul_sq_sub_eq ch (fun J => (ν J).toReal)
    (fun J => (ν (F ∩ J)).toReal / (ν J).toReal) pP aP hsum hmean
  -- The relative variance in real form.
  have hb : (relativeVariance ν D k P F).toReal =
      (∑ J ∈ ch, (ν J).toReal * ((ν (F ∩ J)).toReal / (ν J).toReal - aP) ^ 2) /
        (pP * aP ^ 2) := by
    unfold relativeVariance
    simp only [hFP.ne', ↓reduceIte]
    rw [children_eq_boxes D hP, Finset.tsum_subtype' ch (fun J => ν J * ENNReal.ofReal
      (((cubeAverage ν F J).toReal - (cubeAverage ν F P).toReal) ^ 2))]
    have havg : ∀ X : Box (Fin n), (cubeAverage ν F X).toReal =
        (ν (F ∩ X)).toReal / (ν X).toReal := fun X => by
      rw [cubeAverage, ENNReal.toReal_div]
    rw [ENNReal.toReal_div, ENNReal.toReal_sum fun J _ =>
        ENNReal.mul_ne_top (hν.box_ne_top J) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), havg P]
    congr 1
    · refine Finset.sum_congr rfl fun J _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), havg J]
  rw [hb]
  have hpP : 0 < pP := hpos P
  have hden : 0 < pP * aP ^ 2 := by positivity
  have hlhs : ∑ J ∈ ch, (ν (F ∩ J)).toReal ^ 2 / (ν J).toReal =
      ∑ J ∈ ch, (ν J).toReal * ((ν (F ∩ J)).toReal / (ν J).toReal) ^ 2 :=
    Finset.sum_congr rfl fun J _ => by field_simp [(hpos J).ne']
  rw [hlhs, ← eq_sub_iff_add_eq.1 horth]
  set V := ∑ J ∈ ch, (ν J).toReal * ((ν (F ∩ J)).toReal / (ν J).toReal - aP) ^ 2
  have haP : aP = fP / pP := rfl
  rw [haP]
  field_simp
  ring

/-- The relative variance of a grid cube is finite. -/
theorem relativeVariance_ne_top {ν : Measure (Fin n → ℝ)} (hν : IsDensityMeasure ν)
    (D : CubeGrid n) {k : ℤ} {P : Box (Fin n)} (hP : P ∈ D.cubes k) (F : Set (Fin n → ℝ)) :
    relativeVariance ν D k P F ≠ ⊤ := by
  unfold relativeVariance
  split_ifs with h0
  · exact ENNReal.zero_ne_top
  refine ENNReal.div_ne_top ?_ ?_
  · rw [children_eq_boxes D hP, Finset.tsum_subtype' _ (fun J : Box (Fin n) => ν J * ENNReal.ofReal
      (((cubeAverage ν F J).toReal - (cubeAverage ν F P).toReal) ^ 2))]
    exact ENNReal.sum_ne_top.2 fun J _ =>
      ENNReal.mul_ne_top (hν.box_ne_top J) ENNReal.ofReal_ne_top
  · have hfin : ν (F ∩ P) ≠ ⊤ :=
      measure_ne_top_of_subset Set.inter_subset_right (hν.box_ne_top P)
    have havg : 0 < (cubeAverage ν F P).toReal := by
      rw [cubeAverage, ENNReal.toReal_div]
      exact div_pos (ENNReal.toReal_pos h0 hfin)
        (ENNReal.toReal_pos (hν.box_pos P).ne' (hν.box_ne_top P))
    exact mul_ne_zero (hν.box_pos P).ne' (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- `e^{a + b} = e^a e^b` on `[0, ∞]`. -/
theorem exp_add_ennreal (a b : ℝ≥0∞) : exp (a + b) = exp a * exp b := by
  unfold Zygmund.RectangleGeometry.exp
  rw [EReal.coe_ennreal_add, EReal.exp_add]

theorem one_le_exp_ennreal (a : ℝ≥0∞) : 1 ≤ exp a := by
  unfold Zygmund.RectangleGeometry.exp
  have : (1 : ℝ≥0∞) = EReal.exp 0 := by simp
  rw [this]
  exact EReal.exp_monotone (EReal.coe_ennreal_nonneg a)

/-- **The supermartingale step** of the signed cover in one coordinate: with
`z_X = e^{-τ_F(X, Q)} ν(F ∩ X)² / ν(X)`, the children of a grid cube `P ⊆ Q` satisfy
`∑_{J ∈ ch(P)} z_J = z_P e^{-b_P(F)} (1 + b_P(F)) ≤ z_P`. -/
theorem sum_children_stopped_le {ν : Measure (Fin n → ℝ)} (hν : IsDensityMeasure ν)
    (D : CubeGrid n) (hn : 0 < n) {k : ℤ} {P Q : Box (Fin n)} (hP : P ∈ D.cubes k)
    (hPQ : (P : Set (Fin n → ℝ)) ⊆ Q) {F : Set (Fin n → ℝ)} (hF : MeasurableSet F) :
    ∑ J ∈ (Prepartition.splitCenter P).boxes,
        (exp (pathSum ν D F J Q))⁻¹ * ν (F ∩ J) ^ 2 / ν J ≤
      (exp (pathSum ν D F P Q))⁻¹ * ν (F ∩ P) ^ 2 / ν P := by
  set ch := (Prepartition.splitCenter P).boxes with hch
  set b := relativeVariance ν D k P F with hbdef
  have hbtop : b ≠ ⊤ := relativeVariance_ne_top hν D hP F
  have hchild : ∀ J ∈ ch, J ∈ children D k P := fun J hJ => by
    rw [children_eq_boxes D hP]; exact hJ
  -- Factor out `e^{-τ_F(P, Q)}`.
  have hterm : ∀ J ∈ ch, (exp (pathSum ν D F J Q))⁻¹ * ν (F ∩ J) ^ 2 / ν J =
      (exp (pathSum ν D F P Q))⁻¹ * ((exp b)⁻¹ * (ν (F ∩ J) ^ 2 / ν J)) := by
    intro J hJ
    have hexpb : exp b ≠ ⊤ := by
      rw [← ENNReal.ofReal_toReal hbtop, Zygmund.Weighted.exp_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_ne_top
    have hexpb0 : exp b ≠ 0 := (lt_of_lt_of_le one_pos (one_le_exp_ennreal b)).ne'
    rw [pathSum_child ν D hn F hP (hchild J hJ) hPQ, exp_add_ennreal,
      ENNReal.mul_inv (Or.inr hexpb) (Or.inr hexpb0), mul_div_assoc, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum, mul_div_assoc]
  refine mul_le_mul' le_rfl ?_
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ ν (F ∩ P)) with h0 | hpos
  · -- No mass of `F` in `P`.
    have hzero : ∀ J ∈ ch, ν (F ∩ J) = 0 := fun J hJ =>
      measure_mono_null (Set.inter_subset_inter_right F
        (Box.coe_subset_coe.2 ((Prepartition.splitCenter P).le_of_mem hJ))) h0.symm
    rw [Finset.sum_eq_zero fun J hJ => by rw [hzero J hJ]; simp]
    simp
  -- Real form of both sides.
  have hfin : ∀ X : Box (Fin n), ν (F ∩ X) ≠ ⊤ := fun X =>
    measure_ne_top_of_subset Set.inter_subset_right (hν.box_ne_top X)
  have hposX : ∀ X : Box (Fin n), 0 < (ν X).toReal := fun X =>
    ENNReal.toReal_pos (hν.box_pos X).ne' (hν.box_ne_top X)
  have hreal : ∀ X : Box (Fin n), ν (F ∩ X) ^ 2 / ν X =
      ENNReal.ofReal ((ν (F ∩ X)).toReal ^ 2 / (ν X).toReal) := fun X => by
    rw [ENNReal.ofReal_div_of_pos (hposX X), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hfin X), ENNReal.ofReal_toReal (hν.box_ne_top X)]
  have hsumR : ∑ J ∈ ch, ν (F ∩ J) ^ 2 / ν J =
      ENNReal.ofReal (∑ J ∈ ch, (ν (F ∩ J)).toReal ^ 2 / (ν J).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun J _ => by positivity]
    exact Finset.sum_congr rfl fun J _ => hreal J
  set β := b.toReal with hβ
  have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
  have hexpb : (exp b)⁻¹ = ENNReal.ofReal (Real.exp (-β)) := by
    rw [← ENNReal.ofReal_toReal hbtop, Zygmund.Weighted.exp_ofReal hβ0, ← ENNReal.ofReal_inv_of_pos
      (Real.exp_pos _), Real.exp_neg]
  rw [hsumR, sum_children_sq_eq hν D hP hF hpos, hexpb, hreal P, ← hβ,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  set T := (ν (F ∩ P)).toReal ^ 2 / (ν P).toReal
  have hT : 0 ≤ T := by positivity
  have h := exp_neg_mul_one_add_le_one β
  calc Real.exp (-β) * (T * (1 + β)) = T * (Real.exp (-β) * (1 + β)) := by ring
    _ ≤ T * 1 := mul_le_mul_of_nonneg_left h hT
    _ = T := mul_one T

/-- The stopped quantity `z_X = e^{-τ_F(X, Q)} ν(F ∩ X)² / ν(X)` of the signed cover in one coordinate. -/
noncomputable def stopped (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (F : Set (Fin n → ℝ))
    (Q X : Box (Fin n)) : ℝ≥0∞ :=
  (exp (pathSum ν D F X Q))⁻¹ * ν (F ∩ X) ^ 2 / ν X

/-- A member of a family of grid subcubes of `P` that contains `P` is `P` itself. -/
theorem eq_of_subset_of_le_scale (D : CubeGrid n) {k l : ℤ} {P J : Box (Fin n)}
    (hP : P ∈ D.cubes k) (hJ : J ∈ D.cubes l) (hkl : k ≤ l)
    (hJP : (J : Set (Fin n → ℝ)) ⊆ P) : J = P := by
  have hne : ((P : Set (Fin n → ℝ)) ∩ J).Nonempty := ⟨J.upper, hJP J.upper_mem, J.upper_mem⟩
  exact Box.injective_coe (subset_antisymm hJP
    (Zygmund.Weighted.CubeGrid.subset_of_le D hP hJ hkl hne))

/-- **Stopping at disjoint cubes** (the quadratic signed overlap bound, by subdivision): for a grid cube
`P ⊆ Q` of scale `k` and a finite family of pairwise disjoint grid subcubes of `P` of scales
at least `k - N`, `∑_J z_J ≤ z_P`. Induction on `N` through the children of `P`. -/
theorem sum_stopped_le_of_depth {ν : Measure (Fin n → ℝ)} (hν : IsDensityMeasure ν)
    (D : CubeGrid n) (hn : 0 < n) {Q : Box (Fin n)} {F : Set (Fin n → ℝ)}
    (hF : MeasurableSet F) (N : ℕ) :
    ∀ (k : ℤ) (P : Box (Fin n)), P ∈ D.cubes k → (P : Set (Fin n → ℝ)) ⊆ Q →
    ∀ 𝒥 : Finset (Box (Fin n)),
      (∀ J ∈ 𝒥, ∃ l, J ∈ D.cubes l ∧ k - N ≤ l ∧ (J : Set (Fin n → ℝ)) ⊆ P) →
      (𝒥 : Set (Box (Fin n))).PairwiseDisjoint (fun J => (J : Set (Fin n → ℝ))) →
      ∑ J ∈ 𝒥, stopped ν D F Q J ≤ stopped ν D F Q P := by
  -- A family containing only `P`.
  have hsingle : ∀ (P : Box (Fin n)) (𝒥 : Finset (Box (Fin n))), (∀ J ∈ 𝒥, J = P) →
      ∑ J ∈ 𝒥, stopped ν D F Q J ≤ stopped ν D F Q P := by
    intro P 𝒥 h𝒥
    calc ∑ J ∈ 𝒥, stopped ν D F Q J ≤ ∑ J ∈ ({P} : Finset (Box (Fin n))), stopped ν D F Q J :=
          Finset.sum_le_sum_of_subset fun J hJ => Finset.mem_singleton.2 (h𝒥 J hJ)
      _ = stopped ν D F Q P := Finset.sum_singleton _ _
  induction N with
  | zero =>
    intro k P hP _ 𝒥 h𝒥 _
    refine hsingle P 𝒥 fun J hJ => ?_
    obtain ⟨l, hl, hkl, hJP⟩ := h𝒥 J hJ
    exact eq_of_subset_of_le_scale D hP hl (by simpa using hkl) hJP
  | succ N ih =>
    intro k P hP hPQ 𝒥 h𝒥 hdisj
    by_cases hPmem : P ∈ 𝒥
    · refine hsingle P 𝒥 fun J hJ => ?_
      by_contra hne
      obtain ⟨-, -, -, hJP⟩ := h𝒥 J hJ
      have hd := hdisj hJ hPmem hne
      exact Set.disjoint_left.1 hd J.upper_mem (hJP J.upper_mem)
    -- Every member lies in a child of `P`.
    set ch := (Prepartition.splitCenter P).boxes with hch
    have hchild : ∀ J ∈ 𝒥, ∃ C ∈ ch, (J : Set (Fin n → ℝ)) ⊆ C := by
      intro J hJ
      obtain ⟨l, hl, -, hJP⟩ := h𝒥 J hJ
      have hJne : J ≠ P := fun h => hPmem (h ▸ hJ)
      have hlt : l < k := scale_lt_of_ssubset D hl hP
        ⟨hJP, fun h => hJne (Box.injective_coe (subset_antisymm hJP h))⟩
      obtain ⟨C, hC, hxC⟩ := D.covers (k - 1) J.upper
      have hJC : (J : Set (Fin n → ℝ)) ⊆ C :=
        Zygmund.Weighted.CubeGrid.subset_of_le D hl hC (by omega) ⟨J.upper, J.upper_mem, hxC⟩
      have hCP : (C : Set (Fin n → ℝ)) ⊆ P :=
        Zygmund.Weighted.CubeGrid.subset_of_le D hC hP (by omega)
          ⟨J.upper, hxC, hJP J.upper_mem⟩
      have hCch : C ∈ ch := by
        have : C ∈ children D k P := ⟨hC, hCP⟩
        rw [children_eq_boxes D hP] at this
        exact this
      exact ⟨C, hCch, hJC⟩
    set g : Box (Fin n) → Box (Fin n) := fun J =>
      if h : ∃ C ∈ ch, (J : Set (Fin n → ℝ)) ⊆ C then Classical.choose h else P with hg
    have hg : ∀ J ∈ 𝒥, g J ∈ ch ∧ (J : Set (Fin n → ℝ)) ⊆ g J := by
      intro J hJ
      have h := hchild J hJ
      simp only [g, h, ↓reduceDIte]
      exact Classical.choose_spec h
    have hfib := Finset.sum_fiberwise_of_maps_to (s := 𝒥) (t := ch) (g := g)
      (fun J hJ => (hg J hJ).1) (fun J => stopped ν D F Q J)
    rw [← hfib]
    calc ∑ C ∈ ch, ∑ J ∈ 𝒥 with g J = C, stopped ν D F Q J
        ≤ ∑ C ∈ ch, stopped ν D F Q C := by
          refine Finset.sum_le_sum fun C hC => ?_
          have hCk : C ∈ D.cubes (k - 1) := by
            have : C ∈ children D k P := by rw [children_eq_boxes D hP]; exact hC
            exact this.1
          have hCP : (C : Set (Fin n → ℝ)) ⊆ P := by
            have : C ∈ children D k P := by rw [children_eq_boxes D hP]; exact hC
            exact this.2
          refine ih (k - 1) C hCk (hCP.trans hPQ) _ ?_ ?_
          · intro J hJ
            obtain ⟨hJ𝒥, hgJ⟩ := Finset.mem_filter.1 hJ
            obtain ⟨l, hl, hkl, -⟩ := h𝒥 J hJ𝒥
            refine ⟨l, hl, by push_cast at hkl ⊢; omega, ?_⟩
            rw [← hgJ]; exact (hg J hJ𝒥).2
          · exact hdisj.subset (by
              intro J hJ
              exact (Finset.mem_filter.1 (Finset.mem_coe.1 hJ)).1)
      _ ≤ stopped ν D F Q P := sum_children_stopped_le hν D hn hP hPQ hF

/-- `τ_F(Q, Q) = 0`: no grid cube lies strictly between `Q` and itself. -/
theorem pathSum_self (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (F : Set (Fin n → ℝ))
    (Q : Box (Fin n)) : pathSum ν D F Q Q = 0 := by
  have h : cubesAbove D Q Q = ∅ := by
    ext ⟨l, R⟩
    simp only [cubesAbove, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, hQR, hRQ⟩
    exact hQR.2 hRQ
  unfold pathSum
  rw [h, tsum_empty]

theorem exp_zero_ennreal : exp (0 : ℝ≥0∞) = 1 := by
  unfold Zygmund.RectangleGeometry.exp
  simp

/-- **The stopped quadratic estimate** (the quadratic signed overlap bound): for a grid cube `Q`,
measurable `F ⊆ Q` and finitely many pairwise disjoint grid subcubes `J` of `Q`,
`∑_J e^{-τ_F(J,Q)} ν(F ∩ J)² / ν(J) ≤ ν(F)² / ν(Q)`. -/
theorem sum_stopped_le_self {ν : Measure (Fin n → ℝ)} (hν : IsDensityMeasure ν)
    (D : CubeGrid n) (hn : 0 < n) {kQ : ℤ} {Q : Box (Fin n)} (hQ : Q ∈ D.cubes kQ)
    {F : Set (Fin n → ℝ)} (hF : MeasurableSet F) (hFQ : F ⊆ Q) (𝒥 : Finset (Box (Fin n)))
    (h𝒥 : ∀ J ∈ 𝒥, (∃ k, J ∈ D.cubes k) ∧ (J : Set (Fin n → ℝ)) ⊆ Q)
    (hdisj : (𝒥 : Set (Box (Fin n))).PairwiseDisjoint (fun J => (J : Set (Fin n → ℝ)))) :
    ∑ J ∈ 𝒥, (exp (pathSum ν D F J Q))⁻¹ * ν (F ∩ J) ^ 2 / ν J ≤ ν F ^ 2 / ν Q := by
  set scale : Box (Fin n) → ℤ := fun J =>
    if h : ∃ k, J ∈ D.cubes k then Classical.choose h else 0 with hscale
  have hsc : ∀ J ∈ 𝒥, J ∈ D.cubes (scale J) := by
    intro J hJ
    have h := (h𝒥 J hJ).1
    simp only [scale, h, ↓reduceDIte]
    exact Classical.choose_spec h
  set N := 𝒥.sup fun J => (kQ - scale J).toNat with hN
  have hdepth : ∀ J ∈ 𝒥, ∃ l, J ∈ D.cubes l ∧ kQ - N ≤ l ∧ (J : Set (Fin n → ℝ)) ⊆ Q := by
    intro J hJ
    refine ⟨scale J, hsc J hJ, ?_, (h𝒥 J hJ).2⟩
    have h1 : (kQ - scale J).toNat ≤ N := Finset.le_sup (f := fun J => (kQ - scale J).toNat) hJ
    have h2 : kQ - scale J ≤ ((kQ - scale J).toNat : ℤ) := Int.self_le_toNat _
    omega
  have h := sum_stopped_le_of_depth hν D hn hF N kQ Q hQ le_rfl 𝒥 hdepth hdisj
  have hself : stopped ν D F Q Q = ν F ^ 2 / ν Q := by
    rw [stopped, pathSum_self, exp_zero_ennreal, inv_one, one_mul, Set.inter_eq_left.2 hFQ]
  rw [hself] at h
  exact h

/-- **The covering estimate** (the covering rule in one signed coordinate). Discard the cubes with no mass of
`F`, keep the maximal ones (pairwise disjoint, as grid cubes are nested or disjoint), and
apply Cauchy–Schwarz with the quadratic signed overlap bound. -/
theorem measure_inter_iUnion_le {ν : Measure (Fin n → ℝ)} (hν : IsDensityMeasure ν)
    (D : CubeGrid n) (hn : 0 < n) {kQ : ℤ} {Q : Box (Fin n)} (hQ : Q ∈ D.cubes kQ)
    {F : Set (Fin n → ℝ)} (hF : MeasurableSet F) (hFQ : F ⊆ Q) (𝒥 : Finset (Box (Fin n)))
    (η : ℝ) (hη : 0 ≤ η)
    (h𝒥 : ∀ J ∈ 𝒥, (∃ k, J ∈ D.cubes k) ∧ (J : Set (Fin n → ℝ)) ⊆ Q)
    (hτ : ∀ J ∈ 𝒥, 0 < ν (F ∩ J) → pathSum ν D F J Q ≤ ENNReal.ofReal η) :
    ν (F ∩ ⋃ J ∈ 𝒥, (J : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (Real.exp (η / 2)) *
        (ν (⋃ J ∈ 𝒥, (J : Set (Fin n → ℝ))) / ν Q) ^ (1 / 2 : ℝ) * ν F := by
  set 𝒥p := 𝒥.filter fun J : Box (Fin n) => 0 < ν (F ∩ (J : Set (Fin n → ℝ))) with h𝒥p
  set 𝒥m := 𝒥p.filter fun J : Box (Fin n) => Maximal (· ∈ 𝒥p) J with h𝒥m
  have hm_sub : 𝒥m ⊆ 𝒥 := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hfinX : ∀ X : Box (Fin n), ν (F ∩ X) ≠ ⊤ := fun X =>
    measure_ne_top_of_subset Set.inter_subset_right (hν.box_ne_top X)
  have hposX : ∀ X : Box (Fin n), 0 < (ν X).toReal := fun X =>
    ENNReal.toReal_pos (hν.box_pos X).ne' (hν.box_ne_top X)
  -- The maximal cubes are pairwise disjoint.
  have hdisj : (𝒥m : Set (Box (Fin n))).PairwiseDisjoint (fun J => (J : Set (Fin n → ℝ))) := by
    intro J hJ J' hJ' hne
    have hJm := (Finset.mem_filter.1 (Finset.mem_coe.1 hJ)).2
    have hJm' := (Finset.mem_filter.1 (Finset.mem_coe.1 hJ')).2
    obtain ⟨⟨l, hl⟩, -⟩ := h𝒥 J (hm_sub (Finset.mem_coe.1 hJ))
    obtain ⟨⟨l', hl'⟩, -⟩ := h𝒥 J' (hm_sub (Finset.mem_coe.1 hJ'))
    rcases D.nested l l' J J' hl hl' with hd | hsub | hsub
    · exact hd
    · exact absurd (le_antisymm (Box.coe_subset_coe.1 hsub)
        (hJm.2 hJm'.1 (Box.coe_subset_coe.1 hsub))) hne
    · exact absurd (le_antisymm (hJm'.2 hJm.1 (Box.coe_subset_coe.1 hsub))
        (Box.coe_subset_coe.1 hsub)) hne
  -- Every point of `F` in a cube with positive mass lies in a maximal cube.
  have hcover : F ∩ ⋃ J ∈ 𝒥, (J : Set (Fin n → ℝ)) ⊆
      (⋃ J ∈ 𝒥m, F ∩ (J : Set (Fin n → ℝ))) ∪
        ⋃ J ∈ 𝒥.filter (fun J : Box (Fin n) => ν (F ∩ (J : Set (Fin n → ℝ))) = 0), F ∩ (J : Set (Fin n → ℝ)) := by
    rintro x ⟨hxF, hx⟩
    obtain ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.1 hx
    by_cases h0 : ν (F ∩ J) = 0
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨J, Finset.mem_filter.2 ⟨hJ, h0⟩, hxF, hxJ⟩)
    · have hJp : J ∈ 𝒥p := Finset.mem_filter.2 ⟨hJ, pos_iff_ne_zero.2 h0⟩
      obtain ⟨b, hJb, hb⟩ := 𝒥p.exists_le_maximal hJp
      exact Or.inl (Set.mem_iUnion₂.2 ⟨b, Finset.mem_filter.2 ⟨hb.1, hb⟩, hxF,
        Box.coe_subset_coe.2 hJb hxJ⟩)
  have hnull : ν (⋃ J ∈ 𝒥.filter (fun J : Box (Fin n) => ν (F ∩ (J : Set (Fin n → ℝ))) = 0), F ∩ (J : Set (Fin n → ℝ))) = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun J hJ =>
      (Finset.mem_filter.1 hJ).2
  have hstep1 : ν (F ∩ ⋃ J ∈ 𝒥, (J : Set (Fin n → ℝ))) ≤ ∑ J ∈ 𝒥m, ν (F ∩ J) := by
    calc ν (F ∩ ⋃ J ∈ 𝒥, (J : Set (Fin n → ℝ)))
        ≤ ν (⋃ J ∈ 𝒥m, F ∩ (J : Set (Fin n → ℝ))) + 0 := by
          refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
          rw [hnull]
      _ ≤ ∑ J ∈ 𝒥m, ν (F ∩ J) := by rw [add_zero]; exact measure_biUnion_finset_le _ _
  -- Real quantities.
  set a : Box (Fin n) → ℝ := fun J => (ν (F ∩ J)).toReal
  set pr : Box (Fin n) → ℝ := fun J => (ν J).toReal
  set t : Box (Fin n) → ℝ := fun J => (pathSum ν D F J Q).toReal
  have hτm : ∀ J ∈ 𝒥m, pathSum ν D F J Q ≤ ENNReal.ofReal η := fun J hJ =>
    hτ J (hm_sub hJ) (Finset.mem_filter.1 (Finset.mem_filter.1 hJ).1).2
  have hτfin : ∀ J ∈ 𝒥m, pathSum ν D F J Q ≠ ⊤ := fun J hJ =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hτm J hJ)
  have ht : ∀ J ∈ 𝒥m, t J ≤ η := fun J hJ =>
    ENNReal.toReal_le_of_le_ofReal hη (hτm J hJ)
  -- The stopped estimate in real form.
  have hquad := sum_stopped_le_self hν D hn hQ hF hFQ 𝒥m
    (fun J hJ => h𝒥 J (hm_sub hJ)) hdisj
  have hstop_real : ∀ J ∈ 𝒥m, (exp (pathSum ν D F J Q))⁻¹ * ν (F ∩ J) ^ 2 / ν J =
      ENNReal.ofReal (Real.exp (-t J) * a J ^ 2 / pr J) := by
    intro J hJ
    rw [← ENNReal.ofReal_toReal (hτfin J hJ), Zygmund.Weighted.exp_ofReal
      ENNReal.toReal_nonneg, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
      ENNReal.ofReal_div_of_pos (hposX J), ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfinX J),
      ENNReal.ofReal_toReal (hν.box_ne_top J), mul_div_assoc]
  have hFfin : ν F ≠ ⊤ := measure_ne_top_of_subset hFQ (hν.box_ne_top Q)
  have hquad_real : ∑ J ∈ 𝒥m, Real.exp (-t J) * a J ^ 2 / pr J ≤
      (ν F).toReal ^ 2 / (ν Q).toReal := by
    rw [Finset.sum_congr rfl hstop_real, ← ENNReal.ofReal_sum_of_nonneg
      (fun J _ => by positivity)] at hquad
    have hR : ν F ^ 2 / ν Q = ENNReal.ofReal ((ν F).toReal ^ 2 / (ν Q).toReal) := by
      rw [ENNReal.ofReal_div_of_pos (hposX Q), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hFfin, ENNReal.ofReal_toReal (hν.box_ne_top Q)]
    rw [hR] at hquad
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hquad
  -- The disjoint union.
  set U := ⋃ J ∈ 𝒥, (J : Set (Fin n → ℝ)) with hU
  have hUfin : ν U ≠ ⊤ := measure_ne_top_of_subset
    (Set.iUnion₂_subset fun J hJ => (h𝒥 J hJ).2) (hν.box_ne_top Q)
  have hsum_pr : ∑ J ∈ 𝒥m, pr J ≤ (ν U).toReal := by
    have hunion : ν (⋃ J ∈ 𝒥m, (J : Set (Fin n → ℝ))) = ∑ J ∈ 𝒥m, ν J :=
      measure_biUnion_finset hdisj fun J _ => measurableSet_box_coe J
    have hle : ν (⋃ J ∈ 𝒥m, (J : Set (Fin n → ℝ))) ≤ ν U :=
      measure_mono (Set.biUnion_subset_biUnion_left fun J hJ => hm_sub hJ)
    rw [hunion] at hle
    rw [← ENNReal.toReal_sum fun J _ => hν.box_ne_top J]
    exact ENNReal.toReal_mono hUfin hle
  -- Cauchy–Schwarz.
  have hcs : (∑ J ∈ 𝒥m, a J) ^ 2 ≤ (∑ J ∈ 𝒥m, Real.exp (-t J) * a J ^ 2 / pr J) *
      ∑ J ∈ 𝒥m, Real.exp (t J) * pr J := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul 𝒥m (fun J _ => by positivity)
      (fun J _ => by positivity) fun J _ => ?_
    have hp : pr J ≠ 0 := (hposX J).ne'
    rw [show Real.exp (-t J) * a J ^ 2 / pr J * (Real.exp (t J) * pr J) = a J ^ 2 by
      rw [Real.exp_neg]; field_simp]
  have hsumE : ∑ J ∈ 𝒥m, Real.exp (t J) * pr J ≤ Real.exp η * (ν U).toReal := by
    calc ∑ J ∈ 𝒥m, Real.exp (t J) * pr J ≤ ∑ J ∈ 𝒥m, Real.exp η * pr J :=
          Finset.sum_le_sum fun J hJ => mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.2 (ht J hJ)) (hposX J).le
      _ = Real.exp η * ∑ J ∈ 𝒥m, pr J := by rw [Finset.mul_sum]
      _ ≤ Real.exp η * (ν U).toReal := mul_le_mul_of_nonneg_left hsum_pr (Real.exp_pos _).le
  set fF := (ν F).toReal
  set pQ := (ν Q).toReal
  set V := (ν U).toReal
  have hpQ : 0 < pQ := hposX Q
  have hsq : (∑ J ∈ 𝒥m, a J) ^ 2 ≤ (Real.exp (η / 2) * (V / pQ) ^ (1 / 2 : ℝ) * fF) ^ 2 := by
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    have hrhs : (Real.exp (η / 2) * (V / pQ) ^ (1 / 2 : ℝ) * fF) ^ 2 =
        fF ^ 2 / pQ * (Real.exp η * V) := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast ((V / pQ) ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (by positivity)]
      norm_num
      field_simp
    rw [hrhs]
    calc (∑ J ∈ 𝒥m, a J) ^ 2 ≤ (∑ J ∈ 𝒥m, Real.exp (-t J) * a J ^ 2 / pr J) *
          ∑ J ∈ 𝒥m, Real.exp (t J) * pr J := hcs
      _ ≤ fF ^ 2 / pQ * (Real.exp η * V) :=
          mul_le_mul hquad_real hsumE (Finset.sum_nonneg fun J _ => by positivity) (by positivity)
  have hreal : ∑ J ∈ 𝒥m, a J ≤ Real.exp (η / 2) * (V / pQ) ^ (1 / 2 : ℝ) * fF :=
    (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun J _ => ENNReal.toReal_nonneg)
      (by positivity) two_ne_zero).1 hsq
  calc ν (F ∩ U) ≤ ∑ J ∈ 𝒥m, ν (F ∩ J) := hstep1
    _ = ENNReal.ofReal (∑ J ∈ 𝒥m, a J) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun J _ => ENNReal.toReal_nonneg]
        exact Finset.sum_congr rfl fun J _ => (ENNReal.ofReal_toReal (hfinX J)).symm
    _ ≤ ENNReal.ofReal (Real.exp (η / 2) * (V / pQ) ^ (1 / 2 : ℝ) * fF) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (Real.exp (η / 2)) * (ν U / ν Q) ^ (1 / 2 : ℝ) * ν F := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ENNReal.ofReal_div_of_pos hpQ, ENNReal.ofReal_toReal hUfin,
          ENNReal.ofReal_toReal (hν.box_ne_top Q), ENNReal.ofReal_toReal hFfin]

/-- **Stopped variance and covering estimate** (the signed cover in one coordinate). -/
theorem signedOne (n : ℕ) : SignedOne n := by
  intro hn ν hν D kQ Q hQ F hF hFQ
  exact ⟨fun 𝒥 h𝒥 hdisj => sum_stopped_le_self hν D hn hQ hF hFQ 𝒥 h𝒥 hdisj,
    fun 𝒥 η hη h𝒥 hτ => measure_inter_iUnion_le hν D hn hQ hF hFQ 𝒥 η hη h𝒥 hτ⟩

/-! ## The logarithmic square-function estimate -/

/-- The entropy term `E(X) = ν(F ∩ X) log(ν(F ∩ X)/ν(X))`, in real numbers; it is
`ν(X) φ(⟨1_F⟩^ν_X)` with `φ(a) = a log a`. -/
noncomputable def entropyTerm (ν : Measure (Fin n → ℝ)) (F : Set (Fin n → ℝ))
    (X : Box (Fin n)) : ℝ :=
  (ν (F ∩ X)).toReal * Real.log ((ν (F ∩ X)).toReal / (ν X).toReal)

theorem entropyTerm_nonpos {ν : Measure (Fin n → ℝ)} (hν : IsDensityMeasure ν)
    (F : Set (Fin n → ℝ)) (X : Box (Fin n)) : entropyTerm ν F X ≤ 0 := by
  unfold entropyTerm
  have hfin : ν (F ∩ X) ≠ ⊤ := measure_ne_top_of_subset Set.inter_subset_right (hν.box_ne_top X)
  have hle : (ν (F ∩ X)).toReal ≤ (ν X).toReal :=
    ENNReal.toReal_mono (hν.box_ne_top X) (measure_mono Set.inter_subset_right)
  have hpos : 0 < (ν X).toReal := ENNReal.toReal_pos (hν.box_pos X).ne' (hν.box_ne_top X)
  refine mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (Real.log_nonpos ?_ ?_)
  · positivity
  · rw [div_le_one hpos]; exact hle

/-- **One cube of the quadratic estimate for signed overlap**: if every child has `ν(J) ≥ c ν(P)`, then
`ν(F ∩ P) b^ν_P(F) ≤ (2/c) (∑_{J ∈ ch(P)} E(J) - E(P))`. With `t_J = ⟨1_F⟩_J / ⟨1_F⟩_P ≤ c⁻¹`
and `p_J = ν(J)/ν(P)`, the left side is `ν(P)⟨1_F⟩_P ∑ p_J (t_J - 1)²`, and the child
convexity bound and `∑ p_J t_J = 1` give `(2/c) ν(P)⟨1_F⟩_P ∑ p_J t_J log t_J`. -/
theorem measure_mul_relativeVariance_le {ν : Measure (Fin n → ℝ)} (hν : IsDensityMeasure ν)
    (D : CubeGrid n) {c : ℝ} (hc : 0 < c) {k : ℤ} {P : Box (Fin n)} (hP : P ∈ D.cubes k)
    (hchild : ∀ J ∈ children D k P, ENNReal.ofReal c * ν P ≤ ν J)
    {F : Set (Fin n → ℝ)} (hF : MeasurableSet F) :
    (ν (F ∩ P)).toReal * (relativeVariance ν D k P F).toReal ≤
      2 / c * (∑ J ∈ (Prepartition.splitCenter P).boxes, entropyTerm ν F J -
        entropyTerm ν F P) := by
  set ch := (Prepartition.splitCenter P).boxes with hch
  have hmemch : ∀ J ∈ ch, J ∈ children D k P := fun J hJ => by
    rw [children_eq_boxes D hP]; exact hJ
  have hfin : ∀ X : Box (Fin n), ν (F ∩ X) ≠ ⊤ := fun X =>
    measure_ne_top_of_subset Set.inter_subset_right (hν.box_ne_top X)
  have hposX : ∀ X : Box (Fin n), 0 < (ν X).toReal := fun X =>
    ENNReal.toReal_pos (hν.box_pos X).ne' (hν.box_ne_top X)
  set pP := (ν P).toReal with hpP
  set fP := (ν (F ∩ P)).toReal with hfP
  have hpP0 : 0 < pP := hposX P
  -- Child masses: `c ν(P) ≤ ν(J) ≤ ν(P)`, hence `c ≤ 1`.
  have hchild_real : ∀ J ∈ ch, c * pP ≤ (ν J).toReal := by
    intro J hJ
    have h := hchild J (hmemch J hJ)
    rw [← ENNReal.ofReal_toReal (hν.box_ne_top P), ← ENNReal.ofReal_mul hc.le] at h
    exact (ENNReal.ofReal_le_iff_le_toReal (hν.box_ne_top J)).1 h
  have hJP : ∀ J ∈ ch, (J : Set (Fin n → ℝ)) ⊆ P := fun J hJ => (hmemch J hJ).2
  obtain ⟨J₀, hJ₀⟩ : ch.Nonempty := by
    rw [hch]
    exact ⟨_, (Prepartition.mem_splitCenter.2 ⟨∅, rfl⟩)⟩
  have hc1 : c ≤ 1 := by
    have h1 := hchild_real J₀ hJ₀
    have h2 : (ν J₀).toReal ≤ pP := ENNReal.toReal_mono (hν.box_ne_top P) (measure_mono (hJP J₀ hJ₀))
    nlinarith
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0∞) ≤ ν (F ∩ P)) with h0 | hpos
  · -- `F` has no mass in `P`: both sides vanish.
    have hE : ∀ X : Box (Fin n), ν (F ∩ X) = 0 → entropyTerm ν F X = 0 := fun X hX => by
      unfold entropyTerm; rw [hX]; simp
    have hJ0 : ∀ J ∈ ch, ν (F ∩ J) = 0 := fun J hJ =>
      measure_mono_null (Set.inter_subset_inter_right F (hJP J hJ)) h0.symm
    have hf0 : fP = 0 := by rw [hfP, ← h0, ENNReal.toReal_zero]
    rw [hf0, zero_mul, hE P h0.symm, Finset.sum_eq_zero fun J hJ => hE J (hJ0 J hJ)]
    simp
  have hfP0 : 0 < fP := ENNReal.toReal_pos hpos.ne' (hfin P)
  set aP := fP / pP with haP
  have haP0 : 0 < aP := div_pos hfP0 hpP0
  -- The variance identity.
  have hid := sum_children_sq_eq hν D hP hF hpos
  set β := (relativeVariance ν D k P F).toReal with hβ
  have hβtop := relativeVariance_ne_top hν D hP F
  -- `fP β = (pP/fP) ∑ fJ²/pJ - fP`.
  have hfβ : fP * β = pP / fP * ∑ J ∈ ch, (ν (F ∩ J)).toReal ^ 2 / (ν J).toReal - fP := by
    rw [← hfP, ← hpP] at hid
    rw [hid]; field_simp; ring
  have hsum_p : ∑ J ∈ ch, (ν J).toReal = pP := by
    have h := measure_inter_eq_sum_splitCenter ν MeasurableSet.univ P
    simp only [Set.univ_inter] at h
    rw [hpP, h, ENNReal.toReal_sum fun J _ => hν.box_ne_top J]
  have hsum_f : ∑ J ∈ ch, (ν (F ∩ J)).toReal = fP := by
    have h := measure_inter_eq_sum_splitCenter ν hF P
    rw [hfP, h, ENNReal.toReal_sum fun J _ => hfin J]
  -- Termwise: `pJ aP (tJ - 1)² ≤ (2/c)(fJ log tJ - fJ + pJ aP)`, `tJ = (fJ/pJ)/aP`.
  have hterm : ∀ J ∈ ch,
      pP / fP * ((ν (F ∩ J)).toReal ^ 2 / (ν J).toReal) - 2 * (ν (F ∩ J)).toReal +
          (ν J).toReal * aP ≤
        2 / c * (entropyTerm ν F J - (ν (F ∩ J)).toReal * Real.log aP -
          (ν (F ∩ J)).toReal + (ν J).toReal * aP) := by
    intro J hJ
    have hpJ : 0 < (ν J).toReal := hposX J
    have hfJ : 0 ≤ (ν (F ∩ J)).toReal := ENNReal.toReal_nonneg
    set pJ := (ν J).toReal with hpJdef
    set fJ := (ν (F ∩ J)).toReal with hfJdef
    set t := fJ / pJ / aP with ht
    have ht0 : 0 ≤ t := by positivity
    have htc : t ≤ c⁻¹ := by
      have hcJ := hchild_real J hJ
      have hfJP : fJ ≤ fP := ENNReal.toReal_mono (hfin P)
        (measure_mono (Set.inter_subset_inter_right F (hJP J hJ)))
      have key : fJ * (c * pP) ≤ fP * pJ :=
        mul_le_mul hfJP hcJ (by positivity) (le_of_lt hfP0)
      rw [ht, div_div, div_le_iff₀ (by positivity), haP,
        show c⁻¹ * (pJ * (fP / pP)) = (fP * pJ) / (c * pP) by field_simp,
        le_div_iff₀ (by positivity)]
      linarith
    have hconv := sq_sub_one_le_entropy hc hc1 ht0 htc
    have hscale : 0 ≤ pJ * aP := by positivity
    have h := mul_le_mul_of_nonneg_left hconv hscale
    have hL : pJ * aP * (t - 1) ^ 2 = pP / fP * (fJ ^ 2 / pJ) - 2 * fJ + pJ * aP := by
      rw [ht, haP]; field_simp; ring
    have hR : pJ * aP * (2 / c * (t * Real.log t - t + 1)) =
        2 / c * (fJ * Real.log t - fJ + pJ * aP) := by
      rw [ht, haP]; field_simp
    have hlog : fJ * Real.log t = entropyTerm ν F J - fJ * Real.log aP := by
      unfold entropyTerm
      rw [← hfJdef, ← hpJdef]
      rcases hfJ.eq_or_lt with h0 | hfJpos
      · rw [← h0]; simp
      · rw [ht, Real.log_div (by positivity) haP0.ne']; ring
    rw [hL, hR, hlog] at h
    exact h
  have hEP : entropyTerm ν F P = fP * Real.log aP := rfl
  calc fP * β = ∑ J ∈ ch, (pP / fP * ((ν (F ∩ J)).toReal ^ 2 / (ν J).toReal) -
        2 * (ν (F ∩ J)).toReal + (ν J).toReal * aP) := by
        rw [hfβ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.sum_mul, hsum_f, hsum_p, haP]
        field_simp
        ring
    _ ≤ ∑ J ∈ ch, 2 / c * (entropyTerm ν F J - (ν (F ∩ J)).toReal * Real.log aP -
          (ν (F ∩ J)).toReal + (ν J).toReal * aP) := Finset.sum_le_sum hterm
    _ = 2 / c * (∑ J ∈ ch, entropyTerm ν F J - entropyTerm ν F P) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum_f, hsum_p, hEP, haP]
        field_simp
        ring

/-- The scaled grid subcubes `(k, P)` of `Q`. -/
def subcubes (D : CubeGrid n) (Q : Box (Fin n)) : Set (ℤ × Box (Fin n)) :=
  {p | p.2 ∈ D.cubes p.1 ∧ (p.2 : Set (Fin n → ℝ)) ⊆ Q}

theorem countable_subcubes (D : CubeGrid n) (Q : Box (Fin n)) : (subcubes D Q).Countable := by
  refine (Set.countable_iUnion fun k : ℤ =>
    ((Zygmund.Weighted.CubeGrid.countable_cubes D k).image fun R => (k, R))).mono ?_
  rintro ⟨k, R⟩ ⟨hR, -⟩
  exact Set.mem_iUnion.2 ⟨k, R, hR, rfl⟩

/-- **Tonelli** in the quadratic estimate for signed overlap:
`∫_F ∑_{y ∈ P ⊆ Q} b_P(F) dν(y) = ∑_{P ⊆ Q} ν(F ∩ P) b_P(F)`. -/
theorem lintegral_sum_cubesBetween (ν : Measure (Fin n → ℝ)) (D : CubeGrid n)
    (Q : Box (Fin n)) (F : Set (Fin n → ℝ)) :
    ∫⁻ y in F, (∑' p : cubesBetween D y Q, relativeVariance ν D p.1.1 p.1.2 F) ∂ν =
      ∑' p : subcubes D Q, relativeVariance ν D p.1.1 p.1.2 F * ν (F ∩ p.1.2) := by
  have : Countable (subcubes D Q) := (countable_subcubes D Q).to_subtype
  have hpt : ∀ y, (∑' p : cubesBetween D y Q, relativeVariance ν D p.1.1 p.1.2 F) =
      ∑' p : subcubes D Q, (p.1.2 : Set (Fin n → ℝ)).indicator
        (fun _ => relativeVariance ν D p.1.1 p.1.2 F) y := by
    intro y
    rw [tsum_subtype (cubesBetween D y Q) (fun p => relativeVariance ν D p.1 p.2 F),
      tsum_subtype (subcubes D Q) (fun p => (p.2 : Set (Fin n → ℝ)).indicator
        (fun _ => relativeVariance ν D p.1 p.2 F) y)]
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ subcubes D Q
    · by_cases hy : y ∈ (p.2 : Set (Fin n → ℝ))
      · have hb : p ∈ cubesBetween D y Q := ⟨hp.1, hy, hp.2⟩
        rw [Set.indicator_of_mem hb, Set.indicator_of_mem hp, Set.indicator_of_mem hy]
      · have hb : p ∉ cubesBetween D y Q := fun h => hy h.2.1
        rw [Set.indicator_of_notMem hb, Set.indicator_of_mem hp, Set.indicator_of_notMem hy]
    · have hb : p ∉ cubesBetween D y Q := fun h => hp ⟨h.1, h.2.2⟩
      rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hp]
  simp_rw [hpt]
  rw [lintegral_tsum (f := fun (p : subcubes D Q) y => (p.1.2 : Set (Fin n → ℝ)).indicator
      (fun _ => relativeVariance ν D p.1.1 p.1.2 F) y)
    fun p => (aemeasurable_const.indicator (measurableSet_box_coe p.1.2))]
  refine tsum_congr fun p => ?_
  rw [lintegral_indicator_const (measurableSet_box_coe p.1.2),
    Measure.restrict_apply (measurableSet_box_coe p.1.2), Set.inter_comm]

/-- Cubes of `level Q j` are the grid cubes of scale `kQ - j` inside `Q`. -/
theorem mem_level_iff_scale (D : CubeGrid n) {kQ : ℤ} {Q R : Box (Fin n)}
    (hQ : Q ∈ D.cubes kQ) (j : ℕ) :
    R ∈ Zygmund.Dyadic.Geometry.level Q j ↔
      R ∈ D.cubes (kQ - j) ∧ (R : Set (Fin n → ℝ)) ⊆ Q := by
  have hQg : Q ∈ D.cubesAtGeneration (-kQ) := by
    simpa [Zygmund.RectangleGeometry.CubeGrid.cubesAtGeneration] using hQ
  rw [D.mem_level_iff hQg, Box.coe_subset_coe]
  simp only [Zygmund.RectangleGeometry.CubeGrid.cubesAtGeneration, neg_add_rev, neg_neg]
  rw [show -(j : ℤ) + kQ = kQ - j by ring]

/-- **Telescoping over levels** in the quadratic estimate for signed overlap: for every `N`,
`∑_{j < N} ∑_{R ∈ level j} ν(F ∩ R) b_R(F) ≤ (2/c) (∑_{R ∈ level N} E(R) - E(Q))`. -/
theorem sum_levels_le {ν : Measure (Fin n → ℝ)} (hν : IsDensityMeasure ν)
    (D : CubeGrid n) {c : ℝ} (hc : 0 < c)
    (hchild : ∀ k P, P ∈ D.cubes k → ∀ J ∈ children D k P, ENNReal.ofReal c * ν P ≤ ν J)
    {kQ : ℤ} {Q : Box (Fin n)} (hQ : Q ∈ D.cubes kQ) {F : Set (Fin n → ℝ)}
    (hF : MeasurableSet F) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ R ∈ (Zygmund.Dyadic.Geometry.level Q j).boxes,
        (ν (F ∩ R)).toReal * (relativeVariance ν D (kQ - j) R F).toReal ≤
      2 / c * (∑ R ∈ (Zygmund.Dyadic.Geometry.level Q N).boxes, entropyTerm ν F R -
        entropyTerm ν F Q) := by
  set G : ℕ → ℝ := fun j =>
    ∑ R ∈ (Zygmund.Dyadic.Geometry.level Q j).boxes, entropyTerm ν F R with hG
  have hlevel : ∀ j, ∑ R ∈ (Zygmund.Dyadic.Geometry.level Q j).boxes,
      (ν (F ∩ R)).toReal * (relativeVariance ν D (kQ - j) R F).toReal ≤
        2 / c * (G (j + 1) - G j) := by
    intro j
    have hsucc : G (j + 1) = ∑ R ∈ (Zygmund.Dyadic.Geometry.level Q j).boxes,
        ∑ J ∈ (Prepartition.splitCenter R).boxes, entropyTerm ν F J := by
      simp only [hG, Zygmund.Dyadic.Geometry.level_succ, Prepartition.biUnion,
        Prepartition.sum_biUnion_boxes]
    rw [hsucc, hG, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun R hR => ?_
    have hRk := ((mem_level_iff_scale D hQ j).1 hR).1
    exact measure_mul_relativeVariance_le hν D hc hRk (hchild _ R hRk) hF
  have h0 : G 0 = entropyTerm ν F Q := by
    simp [hG, Zygmund.Dyadic.Geometry.level_zero, Prepartition.top_boxes]
  calc ∑ j ∈ Finset.range N, ∑ R ∈ (Zygmund.Dyadic.Geometry.level Q j).boxes,
        (ν (F ∩ R)).toReal * (relativeVariance ν D (kQ - j) R F).toReal
      ≤ ∑ j ∈ Finset.range N, 2 / c * (G (j + 1) - G j) := Finset.sum_le_sum fun j _ => hlevel j
    _ = 2 / c * (G N - G 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ = _ := by rw [h0]

/-- **A logarithmic square-function estimate** (the quadratic estimate for signed overlap). -/
theorem signedSquare (n : ℕ) : SignedSquare n := by
  intro hn ν hν D c hc hchild kQ Q hQ F hF hFQ hFpos
  rw [lintegral_sum_cubesBetween]
  have hFfin : ν F ≠ ⊤ := measure_ne_top_of_subset hFQ (hν.box_ne_top Q)
  have hfinX : ∀ X : Box (Fin n), ν (F ∩ X) ≠ ⊤ := fun X =>
    measure_ne_top_of_subset Set.inter_subset_right (hν.box_ne_top X)
  set fF := (ν F).toReal with hfF
  set pQ := (ν Q).toReal with hpQ
  have hfF0 : 0 < fF := ENNReal.toReal_pos hFpos.ne' hFfin
  have hpQ0 : 0 < pQ := ENNReal.toReal_pos (hν.box_pos Q).ne' (hν.box_ne_top Q)
  have hfFpQ : fF ≤ pQ := ENNReal.toReal_mono (hν.box_ne_top Q) (measure_mono hFQ)
  have hlog0 : 0 ≤ Real.log (pQ / fF) :=
    Real.log_nonneg ((one_le_div hfF0).2 hfFpQ)
  have hEQ : -entropyTerm ν F Q = fF * Real.log (pQ / fF) := by
    unfold entropyTerm
    rw [Set.inter_eq_left.2 hFQ, ← hfF, ← hpQ, show fF / pQ = (pQ / fF)⁻¹ by
      rw [inv_div], Real.log_inv]
    ring
  have hrhs : ENNReal.ofReal (2 / c) * ν F * ENNReal.ofReal (Real.log (pQ / fF)) =
      ENNReal.ofReal (2 / c * -entropyTerm ν F Q) := by
    rw [hEQ, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hFfin]
  rw [hrhs, tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  -- Place the finitely many cubes of `s` at their levels.
  set N := s.sup (fun p => (kQ - p.1.1).toNat) + 1 with hN
  have hscale : ∀ p ∈ s, p.1.1 ≤ kQ := by
    intro p _
    by_contra h
    have heq := eq_of_subset_of_le_scale D hQ p.2.1 (le_of_lt (not_le.1 h)) p.2.2
    have := Zygmund.Weighted.CubeGrid.scale_unique D hn p.2.1 (heq ▸ hQ)
    omega
  set L : ℕ → Finset (Box (Fin n)) := fun j => (Zygmund.Dyadic.Geometry.level Q j).boxes
  set T : Finset (ℤ × Box (Fin n)) :=
    (Finset.range N).biUnion fun j => (L j).image fun R => ((kQ - j : ℤ), R)
  set g : ℤ × Box (Fin n) → ℝ≥0∞ := fun x => relativeVariance ν D x.1 x.2 F * ν (F ∩ x.2)
  have hsub : s.map (Function.Embedding.subtype _) ⊆ T := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hx
    set j := (kQ - p.1.1).toNat
    have hj : (j : ℤ) = kQ - p.1.1 := Int.toNat_of_nonneg (by linarith [hscale p hp])
    have hjN : j < N := Nat.lt_succ_of_le (Finset.le_sup (f := fun p => (kQ - p.1.1).toNat) hp)
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hjN, Finset.mem_image.2 ⟨p.1.2, ?_, ?_⟩⟩
    · have hmem : p.1.2 ∈ Zygmund.Dyadic.Geometry.level Q j := by
        rw [mem_level_iff_scale D hQ j, show kQ - (j : ℤ) = p.1.1 by omega]
        exact p.2
      exact hmem
    · simp only [Function.Embedding.coe_subtype]
      rw [show kQ - (j : ℤ) = p.1.1 by omega]
  have hle : ∑ p ∈ s, relativeVariance ν D p.1.1 p.1.2 F * ν (F ∩ p.1.2) ≤
      ∑ j ∈ Finset.range N, ∑ R ∈ L j, g ((kQ - j : ℤ), R) := by
    calc ∑ p ∈ s, relativeVariance ν D p.1.1 p.1.2 F * ν (F ∩ p.1.2)
        = ∑ x ∈ s.map (Function.Embedding.subtype _), g x := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ x ∈ T, g x := Finset.sum_le_sum_of_subset hsub
      _ = ∑ j ∈ Finset.range N, ∑ x ∈ (L j).image (fun R => ((kQ - j : ℤ), R)), g x := by
          refine Finset.sum_biUnion fun j _ j' _ hjj' => ?_
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx hx'
          obtain ⟨R, -, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨R', -, h⟩ := Finset.mem_image.1 hx'
          have := (Prod.mk.inj h).1
          omega
      _ = ∑ j ∈ Finset.range N, ∑ R ∈ L j, g ((kQ - j : ℤ), R) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_image fun R _ R' _ h => (Prod.mk.inj h).2]
  refine hle.trans ?_
  -- Real form and the telescoping bound.
  have hreal : ∑ j ∈ Finset.range N, ∑ R ∈ L j, g ((kQ - j : ℤ), R) =
      ENNReal.ofReal (∑ j ∈ Finset.range N, ∑ R ∈ L j,
        (ν (F ∩ R)).toReal * (relativeVariance ν D (kQ - j) R F).toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun R _ => by positivity]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun R _ => by positivity]
    refine Finset.sum_congr rfl fun R hR => ?_
    have hRk := ((mem_level_iff_scale D hQ j).1 hR).1
    simp only [g]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfinX R),
      ENNReal.ofReal_toReal (relativeVariance_ne_top hν D hRk F), mul_comm]
  rw [hreal]
  refine ENNReal.ofReal_le_ofReal ((sum_levels_le hν D hc hchild hQ hF N).trans ?_)
  have hneg : ∑ R ∈ L N, entropyTerm ν F R ≤ 0 :=
    Finset.sum_nonpos fun R _ => entropyTerm_nonpos hν F R
  have h2c : 0 ≤ 2 / c := by positivity
  nlinarith

end OneGrid

/-! ## Coordinate blocks -/

section Blocks

open MeasureTheory Zygmund.RectangleGeometry

variable {m : ℕ} {d : Fin m → ℕ}

theorem block_apply (x : Point d) (i : Fin m) (j : Fin (d i)) :
    block x i j = x (finSigmaFinEquiv ⟨i, j⟩) := rfl

/-- The `i`-th block of `(x₁, …, y, …, x_m)` is `y`. -/
theorem updateBlock_apply_same (x : Point d) (i : Fin m) (y : Fin (d i) → ℝ) (j : Fin (d i)) :
    updateBlock x i y (finSigmaFinEquiv ⟨i, j⟩) = y j := by
  have h : finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, j⟩ : (i : Fin m) × Fin (d i))) =
      ⟨i, j⟩ := Equiv.symm_apply_apply _ _
  unfold updateBlock ofBlocks
  rw [h]
  simp

/-- A point lies in a rectangle exactly when every block lies in the corresponding factor. -/
theorem mem_rectangle_iff_block {x : Point d} {R : Rectangle d} :
    x ∈ rectangle R ↔ ∀ i, block x i ∈ (R i : Set (Fin (d i) → ℝ)) := by
  simp only [rectangle, Set.mem_ofPred_eq, BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def,
    Set.mem_Ioc, block]

theorem updateBlock_apply_of_ne (x : Point d) {i : Fin m} (y : Fin (d i) → ℝ)
    {k : Fin (∑ j, d j)} (hk : (finSigmaFinEquiv.symm k).1 ≠ i) : updateBlock x i y k = x k := by
  unfold updateBlock ofBlocks
  rw [Function.update_of_ne hk]
  simp [block]

/-- `(x, y) ↦ (x₁, …, y, …, x_m)` is continuous. -/
theorem continuous_updateBlock (i : Fin m) :
    Continuous fun p : Point d × (Fin (d i) → ℝ) => updateBlock p.1 i p.2 := by
  refine continuous_pi fun k => ?_
  by_cases hk : (finSigmaFinEquiv.symm k).1 = i
  · -- The coordinate `k` belongs to block `i`.
    obtain ⟨⟨i', j⟩, hij⟩ : ∃ s, finSigmaFinEquiv.symm k = s := ⟨_, rfl⟩
    have hk' : k = finSigmaFinEquiv ⟨i', j⟩ := by rw [← hij, Equiv.apply_symm_apply]
    have hi : i' = i := by rw [hij] at hk; exact hk
    subst hi
    rw [hk']
    simp only [updateBlock_apply_same]
    exact (continuous_apply j).comp continuous_snd
  · have h : (fun p : Point d × (Fin (d i) → ℝ) => updateBlock p.1 i p.2 k) =
        fun p => p.1 k := funext fun p => updateBlock_apply_of_ne p.1 p.2 hk
    rw [h]
    exact (continuous_apply k).comp continuous_fst

theorem measurable_updateBlock (i : Fin m) :
    Measurable fun p : Point d × (Fin (d i) → ℝ) => updateBlock p.1 i p.2 :=
  (continuous_updateBlock i).measurable

end Blocks

/-! ## One factor

With a single factor the fibre map `y ↦ (y)` replaces the whole point: it is a measure
preserving reindexing of coordinates and the fibre measure does not depend on `x`. -/

section OneFactor

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted

variable {d : Fin 1 → ℕ}

/-- The coordinate reindexing `Fin (d 0) ≃ Fin (∑ j, d j)` for one factor. -/
def oneFactorIndex (d : Fin 1 → ℕ) : Fin (d 0) ≃ Fin (∑ j, d j) :=
  (Equiv.uniqueSigma (fun j : Fin 1 => Fin (d j))).symm.trans finSigmaFinEquiv

theorem oneFactorIndex_apply (a : Fin (d 0)) :
    oneFactorIndex d a = finSigmaFinEquiv ⟨0, a⟩ := rfl

/-- With one factor, `updateBlock x 0 y` does not depend on `x` and is the coordinate
reindexing of `y`. -/
theorem updateBlock_one_factor (x : Point d) (y : Fin (d 0) → ℝ) :
    updateBlock x 0 y = Equiv.piCongrLeft (fun _ => ℝ) (oneFactorIndex d) y := by
  funext k
  obtain ⟨a, rfl⟩ := (oneFactorIndex d).surjective k
  rw [Equiv.piCongrLeft_apply_apply, oneFactorIndex_apply, updateBlock_apply_same]

theorem measurePreserving_updateBlock_one_factor (x : Point d) :
    MeasurePreserving (fun y : Fin (d 0) → ℝ => updateBlock x 0 y) volume volume := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin (∑ j, d j) => ℝ) (oneFactorIndex d)
  have heq : (fun y : Fin (d 0) → ℝ => updateBlock x 0 y) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (∑ j, d j) => ℝ) (oneFactorIndex d)) := by
    funext y
    rw [updateBlock_one_factor, MeasurableEquiv.coe_piCongrLeft]
  rw [heq]
  exact h

/-- The one-factor reindexing as a measurable equivalence. -/
def oneFactorEquiv (d : Fin 1 → ℕ) : (Fin (d 0) → ℝ) ≃ᵐ Point d :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (∑ j, d j) => ℝ) (oneFactorIndex d)

theorem oneFactorEquiv_apply (x : Point d) (y : Fin (d 0) → ℝ) :
    oneFactorEquiv d y = updateBlock x 0 y := by
  rw [updateBlock_one_factor]; rfl

theorem continuous_oneFactorEquiv : Continuous (oneFactorEquiv d) := by
  have h : ⇑(oneFactorEquiv d) = fun y k => y ((oneFactorIndex d).symm k) := by
    funext y k
    obtain ⟨a, rfl⟩ := (oneFactorIndex d).surjective k
    simp only [oneFactorEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
      Equiv.symm_apply_apply]
  rw [h]
  exact continuous_pi fun k => continuous_apply _

theorem measurePreserving_oneFactorEquiv :
    MeasurePreserving (oneFactorEquiv d) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin (∑ j, d j) => ℝ) (oneFactorIndex d)

/-- The block of `oneFactorEquiv y` is `y`. -/
theorem block_oneFactorEquiv (y : Fin (d 0) → ℝ) : block (oneFactorEquiv d y) 0 = y := by
  funext j
  rw [oneFactorEquiv_apply 0, block_apply, updateBlock_apply_same]

/-- `oneFactorEquiv⁻¹(R) = R₀` for a rectangle with one factor. -/
theorem preimage_rectangle_oneFactorEquiv (R : Rectangle d) :
    oneFactorEquiv d ⁻¹' rectangle R = (R 0 : Set (Fin (d 0) → ℝ)) := by
  ext y
  simp only [Set.mem_preimage, mem_rectangle_iff_block]
  constructor
  · intro h; simpa [block_oneFactorEquiv] using h 0
  · intro h i
    rw [Subsingleton.elim i 0, block_oneFactorEquiv]
    exact h

/-- **The product covering estimate with one factor** (the product estimate for signed labels, `k = 1`):
the signed cover in one coordinate and the upper comparison. -/
theorem signedProduct_one_factor (d : Fin 1 → ℕ) : SignedProduct d := by
  intro _ hd w hw D B₀ δ hB₀ hδ _ hUC Q hQ F hF hFQ 𝒥 h𝒥 η ρ hη hρ hvol
  set e := oneFactorEquiv d with he
  set ν := fibreMeasure w 0 (0 : Point d) with hνdef
  have hfib : ∀ x : Point d, fibreMeasure w 0 x = ν := fun x => by
    simp only [hνdef, fibreMeasure, updateBlock_one_factor]
  have hfibSet : ∀ x : Point d, fibreSet F 0 x = e ⁻¹' F := fun x => by
    ext y; simp only [fibreSet, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [he, oneFactorEquiv_apply x]
  have hνe : ν = volume.withDensity fun y => ENNReal.ofReal (w (e y)) := by
    simp only [hνdef, fibreMeasure]
    congr 1
    funext y
    rw [he, oneFactorEquiv_apply 0]
  have hemb : MeasurableEmbedding e := e.measurableEmbedding
  have hmp := measurePreserving_oneFactorEquiv (d := d)
  -- `ν` is a density measure.
  have hνdens : IsDensityMeasure ν := by
    refine ⟨fun y => w (e y), fun y => hw.1 _, ?_, hνe⟩
    refine (locallyIntegrable_iff).2 fun K hK => ?_
    have hK' : IsCompact (e '' K) := hK.image continuous_oneFactorEquiv
    have h := (hw.2.integrableOn_isCompact hK')
    rw [← hmp.integrableOn_comp_preimage hemb] at h
    rwa [Set.preimage_image_eq K e.injective] at h
  -- `μ(S) = ν(e⁻¹ S)` for measurable `S`.
  have hμν : ∀ S : Set (Point d), MeasurableSet S →
      weightedMeasure w S = ν (e ⁻¹' S) := by
    intro S hS
    rw [weightedMeasure, withDensity_apply _ hS, hνe, withDensity_apply _ (hS.preimage e.measurable)]
    exact (hmp.setLIntegral_comp_preimage_emb hemb (fun x => ENNReal.ofReal (w x)) S).symm
  -- The upper comparison for `ν`.
  have hUCν : UpperComparison ν (D 0) B₀ δ := by
    obtain ⟨x, hx⟩ := (hUC 0).exists
    rwa [hfib x] at hx
  -- The good rectangles.
  set G := 𝒥.filter fun J => pathSum ν (D 0) (e ⁻¹' F) (J 0) (Q 0) ≤ ENNReal.ofReal η with hG
  have hgood : goodFibrePoints w D Q F 𝒥 η = F ∩ ⋃ J ∈ G, rectangle J := by
    ext x
    simp only [goodFibrePoints, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion,
      exists_prop, hG, Finset.mem_filter]
    constructor
    · rintro ⟨hxF, J, hJ, hxJ, hτ⟩
      have h0 := hτ 0
      rw [hfib x, hfibSet x] at h0
      exact ⟨hxF, J, ⟨hJ, h0⟩, hxJ⟩
    · rintro ⟨hxF, J, ⟨hJ, h0⟩, hxJ⟩
      refine ⟨hxF, J, hJ, hxJ, fun i => ?_⟩
      rw [Subsingleton.elim i 0, hfib x, hfibSet x]
      exact h0
  have hUm : MeasurableSet (⋃ J ∈ G, rectangle J) :=
    Finset.measurableSet_biUnion _ fun J _ => measurableSet_rectangle J
  rw [hgood, hμν _ (hF.inter hUm), hμν F hF, Set.preimage_inter, Set.preimage_iUnion₂]
  simp only [he, preimage_rectangle_oneFactorEquiv]
  rw [← he]
  -- Apply the signed cover in one coordinate to the good cubes.
  have hQ0 : Q 0 ∈ (D 0).cubes (Classical.choose (hQ 0)) := Classical.choose_spec (hQ 0)
  have hFQ0 : e ⁻¹' F ⊆ (Q 0 : Set (Fin (d 0) → ℝ)) := by
    rw [← preimage_rectangle_oneFactorEquiv]; exact Set.preimage_mono hFQ
  have hone := (signedOne (d 0) (hd 0) ν hνdens (D 0) _ (Q 0) hQ0 (e ⁻¹' F)
    (hF.preimage e.measurable) hFQ0).2 (G.image fun J => J 0) η hη
    (fun J0 hJ0 => by
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hJ0
      have hJ𝒥 := (Finset.mem_filter.1 hJ).1
      refine ⟨(h𝒥 J hJ𝒥).1 0, ?_⟩
      have := (h𝒥 J hJ𝒥).2
      rw [← preimage_rectangle_oneFactorEquiv, ← preimage_rectangle_oneFactorEquiv]
      exact Set.preimage_mono this)
    (fun J0 hJ0 _ => by
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hJ0
      exact (Finset.mem_filter.1 hJ).2)
  rw [Finset.set_biUnion_finset_image] at hone
  refine hone.trans ?_
  -- The upper comparison bounds the ratio by `B₀ ρ^δ`.
  set U := ⋃ J ∈ G, (J 0 : Set (Fin (d 0) → ℝ)) with hU
  have hUQ : U ⊆ (Q 0 : Set (Fin (d 0) → ℝ)) := by
    refine Set.iUnion₂_subset fun J hJ => ?_
    have := (h𝒥 J (Finset.mem_filter.1 hJ).1).2
    rw [← preimage_rectangle_oneFactorEquiv, ← preimage_rectangle_oneFactorEquiv]
    exact Set.preimage_mono this
  have hUmeas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun J _ => measurableSet_box_coe (J 0)
  have hvolU : volume U ≤ ENNReal.ofReal ρ * volume (Q 0 : Set (Fin (d 0) → ℝ)) := by
    have h1 : U = e ⁻¹' ⋃ J ∈ G, rectangle J := by
      rw [hU, Set.preimage_iUnion₂]; simp only [he, preimage_rectangle_oneFactorEquiv]
    have h2 : (Q 0 : Set (Fin (d 0) → ℝ)) = e ⁻¹' rectangle Q :=
      (preimage_rectangle_oneFactorEquiv Q).symm
    rw [h1, h2, hmp.measure_preimage hUm.nullMeasurableSet,
      hmp.measure_preimage (measurableSet_rectangle Q).nullMeasurableSet]
    refine le_trans (measure_mono ?_) hvol
    exact Set.biUnion_subset_biUnion_left fun J hJ => (Finset.mem_filter.1 hJ).1
  have hratio : volume U / volume (Q 0 : Set (Fin (d 0) → ℝ)) ≤ ENNReal.ofReal ρ :=
    ENNReal.div_le_of_le_mul hvolU
  have hνU : ν U ≤ ENNReal.ofReal B₀ * ENNReal.ofReal (ρ ^ δ) * ν (Q 0) := by
    refine (hUCν _ (Q 0) hQ0 U hUmeas hUQ).trans ?_
    refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
    rw [← ENNReal.ofReal_rpow_of_nonneg hρ hδ.le]
    exact ENNReal.rpow_le_rpow hratio hδ.le
  have hdiv : ν U / ν (Q 0) ≤ ENNReal.ofReal (B₀ * ρ ^ δ) := by
    rw [ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.div_le_of_le_mul hνU
  have hsqrt : (ν U / ν (Q 0)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt B₀ * ρ ^ (δ / 2)) := by
    refine (ENNReal.rpow_le_rpow hdiv (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hρ, Real.sqrt_eq_rpow]
    congr 3
    ring
  calc ENNReal.ofReal (Real.exp (η / 2)) * (ν U / ν (Q 0)) ^ (1 / 2 : ℝ) * ν (e ⁻¹' F)
      ≤ ENNReal.ofReal (Real.exp (η / 2)) * ENNReal.ofReal (Real.sqrt B₀ * ρ ^ (δ / 2)) *
          ν (e ⁻¹' F) := mul_le_mul' (mul_le_mul' le_rfl hsqrt) le_rfl
    _ = ENNReal.ofReal (((1 : ℕ) : ℝ) * Real.sqrt B₀ * Real.exp (η / 2) *
          ρ ^ (δ / (2 * ((1 : ℕ) : ℝ)))) * ν (e ⁻¹' F) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 2
        push_cast
        ring_nf

end OneFactor

/-! ## Splitting off the last block -/

section LastBlock

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- Replacing a first-block coordinate commutes with appending the last block. -/
theorem updateBlock_appendLastPoint_castSucc (x' : Point fun i : Fin n => d i.castSucc)
    (t : Fin (d (Fin.last n)) → ℝ) (i : Fin n) (y : Fin (d i.castSucc) → ℝ) :
    updateBlock (appendLastPoint x' t) i.castSucc y = appendLastPoint (updateBlock x' i y) t := by
  funext k
  obtain ⟨⟨b, j⟩, rfl⟩ := (finSigmaFinEquiv (n := d)).surjective k
  induction b using Fin.lastCases with
  | last =>
    rw [updateBlock_apply_of_ne _ _ (by simpa using (Fin.castSucc_ne_last i).symm),
      appendLastPoint_apply_last, appendLastPoint_apply_last]
  | cast i' =>
    rw [appendLastPoint_apply_castSucc]
    by_cases hi : i' = i
    · subst hi
      rw [updateBlock_apply_same, updateBlock_apply_same]
    · rw [updateBlock_apply_of_ne _ _ (by simpa using hi), appendLastPoint_apply_castSucc,
        updateBlock_apply_of_ne _ _ (by simpa using hi)]

/-- Replacing the last block of `(x', t)` by `s` gives `(x', s)`. -/
theorem updateBlock_appendLastPoint_last (x' : Point fun i : Fin n => d i.castSucc)
    (t s : Fin (d (Fin.last n)) → ℝ) :
    updateBlock (appendLastPoint x' t) (Fin.last n) s = appendLastPoint x' s := by
  funext k
  obtain ⟨⟨b, j⟩, rfl⟩ := (finSigmaFinEquiv (n := d)).surjective k
  induction b using Fin.lastCases with
  | last => rw [updateBlock_apply_same, appendLastPoint_apply_last]
  | cast i' =>
    rw [updateBlock_apply_of_ne _ _ (by simp),
      appendLastPoint_apply_castSucc, appendLastPoint_apply_castSucc]

end LastBlock

/-! ## Measurability of fibre quantities

For a measurable density `w` and measurable `F`, the fibre masses `ν^x_i(F_i(x) ∩ B)` are
measurable functions of `x` (Tonelli), hence so are the relative variances, the path sums
and the sets `F_η(𝒥)`. -/

section FibreMeasurability

open MeasureTheory Zygmund.RectangleGeometry

variable {m : ℕ} {d : Fin m → ℕ}

theorem measurableSet_fibreSet {F : Set (Point d)} (hF : MeasurableSet F) (i : Fin m)
    (x : Point d) : MeasurableSet (fibreSet F i x) :=
  hF.preimage ((continuous_updateBlock i).comp (Continuous.prodMk_right x)).measurable

/-- `x ↦ ν^x_i(F_i(x) ∩ B)` is measurable. -/
theorem measurable_fibreMeasure_inter {w : Point d → ℝ} (hw : Measurable w)
    {F : Set (Point d)} (hF : MeasurableSet F) (i : Fin m) {B : Set (Fin (d i) → ℝ)}
    (hB : MeasurableSet B) :
    Measurable fun x => fibreMeasure w i x (fibreSet F i x ∩ B) := by
  have hrepr : (fun x => fibreMeasure w i x (fibreSet F i x ∩ B)) = fun x =>
      ∫⁻ y, (F.indicator (fun _ => (1 : ℝ≥0∞)) (updateBlock x i y) *
        B.indicator (fun _ => (1 : ℝ≥0∞)) y * ENNReal.ofReal (w (updateBlock x i y))) := by
    funext x
    rw [fibreMeasure, withDensity_apply _ ((measurableSet_fibreSet hF i x).inter hB),
      ← lintegral_indicator ((measurableSet_fibreSet hF i x).inter hB)]
    refine lintegral_congr fun y => ?_
    by_cases hyF : updateBlock x i y ∈ F <;> by_cases hyB : y ∈ B <;>
      simp [Set.indicator, fibreSet, hyF, hyB]
  rw [hrepr]
  have hu := measurable_updateBlock (d := d) i
  have hprod : Measurable fun p : Point d × (Fin (d i) → ℝ) =>
      F.indicator (fun _ => (1 : ℝ≥0∞)) (updateBlock p.1 i p.2) *
        B.indicator (fun _ => (1 : ℝ≥0∞)) p.2 * ENNReal.ofReal (w (updateBlock p.1 i p.2)) :=
    (((measurable_const.indicator hF).comp hu).mul
      ((measurable_const.indicator hB).comp measurable_snd)).mul (hw.comp hu).ennreal_ofReal
  exact hprod.lintegral_prod_right' (ν := (volume : Measure (Fin (d i) → ℝ)))

theorem fibreSet_univ (i : Fin m) (x : Point d) : fibreSet (Set.univ : Set (Point d)) i x =
    Set.univ := rfl

/-- `x ↦ ν^x_i(B)` is measurable. -/
theorem measurable_fibreMeasure {w : Point d → ℝ} (hw : Measurable w) (i : Fin m)
    {B : Set (Fin (d i) → ℝ)} (hB : MeasurableSet B) :
    Measurable fun x => fibreMeasure w i x B := by
  have h := measurable_fibreMeasure_inter hw MeasurableSet.univ i hB
  simp only [fibreSet_univ, Set.univ_inter] at h
  exact h

/-- `x ↦ ⟨1_{F_i(x)}⟩^{ν^x_i}_P` is measurable. -/
theorem measurable_cubeAverage_fibre {w : Point d → ℝ} (hw : Measurable w)
    {F : Set (Point d)} (hF : MeasurableSet F) (i : Fin m) (P : BoxIntegral.Box (Fin (d i))) :
    Measurable fun x => cubeAverage (fibreMeasure w i x) (fibreSet F i x) P :=
  (measurable_fibreMeasure_inter hw hF i (measurableSet_box_coe P)).div
    (measurable_fibreMeasure hw i (measurableSet_box_coe P))

theorem countable_children {n : ℕ} (D : CubeGrid n) (k : ℤ) (P : BoxIntegral.Box (Fin n)) :
    (children D k P).Countable :=
  (Zygmund.Weighted.CubeGrid.countable_cubes D (k - 1)).mono fun _ h => h.1

theorem countable_cubesAbove {n : ℕ} (D : CubeGrid n) (J Q : BoxIntegral.Box (Fin n)) :
    (cubesAbove D J Q).Countable := by
  refine (Set.countable_iUnion fun k : ℤ =>
    ((Zygmund.Weighted.CubeGrid.countable_cubes D k).image fun R => (k, R))).mono ?_
  rintro ⟨k, R⟩ ⟨hR, -⟩
  exact Set.mem_iUnion.2 ⟨k, R, hR, rfl⟩

/-- `x ↦ b^{ν^x_i}_P(F_i(x))` is measurable. -/
theorem measurable_relativeVariance_fibre {w : Point d → ℝ} (hw : Measurable w)
    {F : Set (Point d)} (hF : MeasurableSet F) (i : Fin m) (D : CubeGrid (d i)) (k : ℤ)
    (P : BoxIntegral.Box (Fin (d i))) :
    Measurable fun x => relativeVariance (fibreMeasure w i x) D k P (fibreSet F i x) := by
  have : Countable (children D k P) := (countable_children D k P).to_subtype
  have hmP := measurable_fibreMeasure_inter hw hF i (measurableSet_box_coe P)
  have havg := fun X => measurable_cubeAverage_fibre hw hF i X
  unfold relativeVariance
  refine Measurable.ite (hmP (measurableSet_singleton 0)) measurable_const ?_
  refine Measurable.div ?_ ?_
  · refine Measurable.tsum fun J => ?_
    exact (measurable_fibreMeasure hw i (measurableSet_box_coe J.1)).mul
      ((((havg J.1).ennreal_toReal.sub (havg P).ennreal_toReal).pow_const 2).ennreal_ofReal)
  · exact (measurable_fibreMeasure hw i (measurableSet_box_coe P)).mul
      (((havg P).ennreal_toReal.pow_const 2).ennreal_ofReal)

/-- `x ↦ τ^{ν^x_i}_{F_i(x)}(J, Q)` is measurable. -/
theorem measurable_pathSum_fibre {w : Point d → ℝ} (hw : Measurable w)
    {F : Set (Point d)} (hF : MeasurableSet F) (i : Fin m) (D : CubeGrid (d i))
    (J Q : BoxIntegral.Box (Fin (d i))) :
    Measurable fun x => pathSum (fibreMeasure w i x) D (fibreSet F i x) J Q := by
  have : Countable (cubesAbove D J Q) := (countable_cubesAbove D J Q).to_subtype
  unfold pathSum
  exact Measurable.tsum fun p => measurable_relativeVariance_fibre hw hF i D _ _

/-- `F_η(𝒥)` is measurable for a measurable density. -/
theorem measurableSet_goodFibrePoints {w : Point d → ℝ} (hw : Measurable w)
    (D : ∀ i, CubeGrid (d i)) (Q : Rectangle d) {F : Set (Point d)} (hF : MeasurableSet F)
    (𝒥 : Finset (Rectangle d)) (η : ℝ) : MeasurableSet (goodFibrePoints w D Q F 𝒥 η) := by
  have h : goodFibrePoints w D Q F 𝒥 η = F ∩ ⋃ J ∈ 𝒥, (rectangle J ∩
      ⋂ i, {x | pathSum (fibreMeasure w i x) (D i) (fibreSet F i x) (J i) (Q i) ≤
        ENNReal.ofReal η}) := by
    ext x
    simp only [goodFibrePoints, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_iInter, exists_prop]
  rw [h]
  refine hF.inter (Finset.measurableSet_biUnion _ fun J _ =>
    (Zygmund.Weighted.measurableSet_rectangle J).inter (MeasurableSet.iInter fun i => ?_))
  exact measurableSet_le (measurable_pathSum_fibre hw hF i (D i) (J i) (Q i)) measurable_const

end FibreMeasurability

/-! ## The product induction: slices and last fibres

Write `x = (x', t)` with `t` in the last block (`appendLastPoint`). The last fibre measure at
`x` is `ν^{x'}(s) = w(x', s) ds`; the fibres in the first blocks are those of the slice
weight `w(·, t)`. -/

section ProductSlices

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.Endpoint

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- The last fibre measure `ν^{x'} = w(x', ·) ds`. -/
noncomputable def lastFibre (w : Point d → ℝ) (x' : Point fun i : Fin n => d i.castSucc) :
    Measure (Fin (d (Fin.last n)) → ℝ) :=
  volume.withDensity fun s => ENNReal.ofReal (w (appendLastPoint x' s))

theorem fibreMeasure_last_appendLastPoint (w : Point d → ℝ)
    (x' : Point fun i : Fin n => d i.castSucc) (t : Fin (d (Fin.last n)) → ℝ) :
    fibreMeasure w (Fin.last n) (appendLastPoint x' t) = lastFibre w x' := by
  simp only [fibreMeasure, lastFibre, updateBlock_appendLastPoint_last]

theorem fibreSet_last_appendLastPoint (F : Set (Point d))
    (x' : Point fun i : Fin n => d i.castSucc) (t : Fin (d (Fin.last n)) → ℝ) :
    fibreSet F (Fin.last n) (appendLastPoint x' t) = {s | appendLastPoint x' s ∈ F} := by
  ext s; simp only [fibreSet, Set.mem_ofPred_eq, updateBlock_appendLastPoint_last]

theorem fibreMeasure_castSucc_appendLastPoint (w : Point d → ℝ)
    (x' : Point fun i : Fin n => d i.castSucc) (t : Fin (d (Fin.last n)) → ℝ) (i : Fin n) :
    fibreMeasure w i.castSucc (appendLastPoint x' t) =
      fibreMeasure (fun z => w (appendLastPoint z t)) i x' := by
  simp only [fibreMeasure, updateBlock_appendLastPoint_castSucc]

theorem fibreSet_castSucc_appendLastPoint (F : Set (Point d))
    (x' : Point fun i : Fin n => d i.castSucc) (t : Fin (d (Fin.last n)) → ℝ) (i : Fin n) :
    fibreSet F i.castSucc (appendLastPoint x' t) = fibreSet {z | appendLastPoint z t ∈ F} i x' := by
  ext y; simp only [fibreSet, Set.mem_ofPred_eq, updateBlock_appendLastPoint_castSucc]

theorem measurable_appendLastPoint_right (x' : Point fun i : Fin n => d i.castSucc) :
    Measurable fun s : Fin (d (Fin.last n)) → ℝ => appendLastPoint x' s :=
  Endpoint.measurable_appendLastPoint.comp (measurable_const.prodMk measurable_id)

/-- `μ(S) = ∫ ν^{x'}({s : (x', s) ∈ S}) dx'` for a measurable density and measurable `S`. -/
theorem weightedMeasure_eq_lintegral_lastFibre {w : Point d → ℝ} (hw : Measurable w)
    {S : Set (Point d)} (hS : MeasurableSet S) :
    weightedMeasure w S = ∫⁻ x', lastFibre w x' {s | appendLastPoint x' s ∈ S} := by
  have hg : Measurable (S.indicator fun x => ENNReal.ofReal (w x)) :=
    hw.ennreal_ofReal.indicator hS
  rw [weightedMeasure, withDensity_apply _ hS, ← lintegral_indicator hS,
    ← measurePreserving_appendLastPoint.lintegral_comp_emb measurableEmbedding_appendLastPoint,
    lintegral_prod (fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
      S.indicator (fun a => ENNReal.ofReal (w a)) (appendLastPoint p.1 p.2))
      (hg.comp Endpoint.measurable_appendLastPoint).aemeasurable]
  refine lintegral_congr fun x' => ?_
  have hmeas : MeasurableSet {s | appendLastPoint x' s ∈ S} :=
    hS.preimage (measurable_appendLastPoint_right x')
  rw [lastFibre, withDensity_apply _ hmeas, ← lintegral_indicator hmeas]
  refine lintegral_congr fun s => ?_
  by_cases h : appendLastPoint x' s ∈ S
  · simp [Set.indicator, h]
  · simp [Set.indicator, h]

/-- An almost-everywhere property of the last fibre measures holds for almost every `x'`. -/
theorem ae_lastFibre_of_ae {w : Point d → ℝ} {P : Measure (Fin (d (Fin.last n)) → ℝ) → Prop}
    (h : ∀ᵐ x ∂(volume : Measure (Point d)), P (fibreMeasure w (Fin.last n) x)) :
    ∀ᵐ x' ∂(volume : Measure (Point fun i : Fin n => d i.castSucc)), P (lastFibre w x') := by
  have h1 : ∀ᵐ p ∂((volume : Measure (Point fun i : Fin n => d i.castSucc)).prod
      (volume : Measure (Fin (d (Fin.last n)) → ℝ))), P (lastFibre w p.1) := by
    have := measurePreserving_appendLastPoint.quasiMeasurePreserving.ae h
    filter_upwards [this] with p hp
    rwa [fibreMeasure_last_appendLastPoint] at hp
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with x' hx'
  exact hx'.exists.choose_spec

/-- An almost-everywhere property of points holds on almost every slice. -/
theorem ae_slice_of_ae {P : Point d → Prop} (h : ∀ᵐ x ∂(volume : Measure (Point d)), P x) :
    ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
      ∀ᵐ x' ∂(volume : Measure (Point fun i : Fin n => d i.castSucc)), P (appendLastPoint x' t) := by
  have h1 := measurePreserving_appendLastPoint.quasiMeasurePreserving.ae h
  have h2 : ∀ᵐ q ∂((volume : Measure (Fin (d (Fin.last n)) → ℝ)).prod
      (volume : Measure (Point fun i : Fin n => d i.castSucc))), P (appendLastPoint q.2 q.1) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      (p := fun p => P (appendLastPoint p.1 p.2)) h1
  exact Measure.ae_ae_of_ae_prod h2

/-- The last fibres of a locally integrable function are locally integrable for almost
every `x'` (Fubini on compact boxes). -/
theorem ae_locallyIntegrable_lastFibre {w : Point d → ℝ} (hw : LocallyIntegrable w volume) :
    ∀ᵐ x' ∂(volume : Measure (Point fun i : Fin n => d i.castSucc)),
      LocallyIntegrable (fun s : Fin (d (Fin.last n)) → ℝ => w (appendLastPoint x' s)) volume := by
  have hN : ∀ N : ℕ, ∀ᵐ x' ∂(volume : Measure (Point fun i : Fin n => d i.castSucc)),
      x' ∈ Metric.closedBall (0 : Point fun i : Fin n => d i.castSucc) N →
        IntegrableOn (fun s : Fin (d (Fin.last n)) → ℝ => w (appendLastPoint x' s))
          (Metric.closedBall 0 N) volume := by
    intro N
    have hK : IsCompact ((Metric.closedBall (0 : Point fun i : Fin n => d i.castSucc) N) ×ˢ
        (Metric.closedBall (0 : Fin (d (Fin.last n)) → ℝ) N)) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have h1 : IntegrableOn
        (fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
          w (appendLastPoint p.1 p.2))
        ((Metric.closedBall 0 N) ×ˢ (Metric.closedBall 0 N))
        ((volume : Measure (Point fun i : Fin n => d i.castSucc)).prod
          (volume : Measure (Fin (d (Fin.last n)) → ℝ))) :=
      (measurePreserving_appendLastPoint.integrableOn_image
        measurableEmbedding_appendLastPoint).1
        (hw.integrableOn_isCompact (hK.image continuous_appendLastPoint))
    have h2 : Integrable
        (fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
          w (appendLastPoint p.1 p.2))
        (((volume : Measure (Point fun i : Fin n => d i.castSucc)).restrict
            (Metric.closedBall 0 N)).prod
          ((volume : Measure (Fin (d (Fin.last n)) → ℝ)).restrict
            (Metric.closedBall 0 N))) := by
      rw [Measure.prod_restrict]
      exact h1
    exact (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).1 h2.prod_right_ae
  rw [← ae_all_iff] at hN
  filter_upwards [hN] with x' hx'
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨R, hR⟩ := hk.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge (max R ‖x'‖)
  exact (hx' N (mem_closedBall_zero_iff.2 ((le_max_right _ _).trans hN))).mono_set
    (hR.trans (Metric.closedBall_subset_closedBall ((le_max_left _ _).trans hN)))

/-- `|Q| = |Q'| |Q^{last}|` for a rectangle `Q = Q' × Q^{last}`. -/
theorem volume_rectangle_eq_mul (Q : Rectangle d) :
    volume (rectangle Q) = volume (rectangle (initialProjection Q)) *
      volume (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) := by
  have hpre : (fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
      appendLastPoint p.1 p.2) ⁻¹' rectangle Q =
      rectangle (initialProjection Q) ×ˢ (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, appendLastPoint_mem_rectangle_iff]
  rw [← measurePreserving_appendLastPoint.measure_preimage
    (measurableSet_rectangle Q).nullMeasurableSet, hpre, Measure.prod_prod]

/-- `|A| = ∫ |A(·, t)| dt` for measurable `A`. -/
theorem volume_eq_lintegral_slices {A : Set (Point d)} (hA : MeasurableSet A) :
    volume A = ∫⁻ t, volume {x' : Point fun i : Fin n => d i.castSucc | appendLastPoint x' t ∈ A} := by
  have hE : MeasurableSet ((fun p : (Point fun i : Fin n => d i.castSucc) ×
      (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' A) :=
    hA.preimage Endpoint.measurable_appendLastPoint
  rw [← measurePreserving_appendLastPoint.measure_preimage hA.nullMeasurableSet,
    Measure.prod_apply_symm hE]
  rfl

/-- The last-block points where the slice of `A` is large: `D = {t ∈ Q^{last} : |A(·,t)| > λ|Q'|}`.
It is measurable because `t ↦ |A(·,t)|` is measurable (Tonelli); for `A` a finite union of
grid rectangles it is also a finite union of grid cubes, but only measurability is used. -/
def largeSlices (A : Set (Point d)) (Q : Rectangle d) (lam : ℝ) :
    Set (Fin (d (Fin.last n)) → ℝ) :=
  {t | t ∈ (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ∧
    ENNReal.ofReal lam * volume (rectangle (initialProjection Q)) <
      volume {x' : Point fun i : Fin n => d i.castSucc | appendLastPoint x' t ∈ A}}

theorem measurableSet_largeSlices {A : Set (Point d)} (hA : MeasurableSet A) (Q : Rectangle d)
    (lam : ℝ) : MeasurableSet (largeSlices A Q lam) := by
  have hE : MeasurableSet ((fun p : (Point fun i : Fin n => d i.castSucc) ×
      (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' A) :=
    hA.preimage Endpoint.measurable_appendLastPoint
  have hf : Measurable fun t : Fin (d (Fin.last n)) → ℝ =>
      volume {x' : Point fun i : Fin n => d i.castSucc | appendLastPoint x' t ∈ A} :=
    measurable_measure_prodMk_right hE
  exact (measurableSet_box_coe _).inter (measurableSet_lt measurable_const hf)

/-- **Chebyshev in the last block**: if `|A| ≤ ρ |Q|` then `|D| ≤ (ρ/λ) |Q^{last}|`. -/
theorem volume_largeSlices_le {A : Set (Point d)} (hA : MeasurableSet A) (Q : Rectangle d)
    {lam ρ : ℝ} (hlam : 0 < lam)
    (hvol : volume A ≤ ENNReal.ofReal ρ * volume (rectangle Q)) :
    volume (largeSlices A Q lam) ≤
      ENNReal.ofReal (ρ / lam) * volume (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) := by
  set V' := volume (rectangle (initialProjection Q)) with hV'
  have hV'0 : V' ≠ 0 := volume_rectangle_ne_zero _
  have hV't : V' ≠ ⊤ := volume_rectangle_ne_top _
  have hDm := measurableSet_largeSlices hA Q lam
  have hcheb : ENNReal.ofReal lam * V' * volume (largeSlices A Q lam) ≤ volume A := by
    rw [volume_eq_lintegral_slices hA]
    calc ENNReal.ofReal lam * V' * volume (largeSlices A Q lam)
        = ∫⁻ t in largeSlices A Q lam, ENNReal.ofReal lam * V' := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ t in largeSlices A Q lam, volume
            {x' : Point fun i : Fin n => d i.castSucc | appendLastPoint x' t ∈ A} :=
          setLIntegral_mono' hDm fun t ht => le_of_lt ht.2
      _ ≤ ∫⁻ t, volume
            {x' : Point fun i : Fin n => d i.castSucc | appendLastPoint x' t ∈ A} :=
          setLIntegral_le_lintegral _ _
  have h1 : ENNReal.ofReal lam * V' * volume (largeSlices A Q lam) ≤
      ENNReal.ofReal lam * V' * (ENNReal.ofReal (ρ / lam) *
        volume (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))) := by
    refine hcheb.trans (hvol.trans (le_of_eq ?_))
    rw [volume_rectangle_eq_mul, ← hV']
    have : ENNReal.ofReal ρ = ENNReal.ofReal lam * ENNReal.ofReal (ρ / lam) := by
      rw [← ENNReal.ofReal_mul hlam.le]; congr 1; field_simp
    rw [this]; ring
  have hc0 : ENNReal.ofReal lam * V' ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.2 hlam).ne' hV'0
  have hct : ENNReal.ofReal lam * V' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV't
  calc volume (largeSlices A Q lam)
      = ((ENNReal.ofReal lam * V')⁻¹ * (ENNReal.ofReal lam * V')) *
          volume (largeSlices A Q lam) := by rw [ENNReal.inv_mul_cancel hc0 hct, one_mul]
    _ = (ENNReal.ofReal lam * V')⁻¹ *
          (ENNReal.ofReal lam * V' * volume (largeSlices A Q lam)) := mul_assoc _ _ _
    _ ≤ (ENNReal.ofReal lam * V')⁻¹ * (ENNReal.ofReal lam * V' * (ENNReal.ofReal (ρ / lam) *
          volume (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)))) := mul_le_mul' le_rfl h1
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]

end ProductSlices

/-! ## Null sets have null fibres

If `|N| = 0` then for almost every `x` the fibre `{y : (x₁, …, y, …, x_m) ∈ N}` along any
block is null. This is Tonelli's theorem, proved by peeling off the last block: the last
fibres are the sections of `N` over `ℝ^{d'}`, and the fibres along a first block are fibres
of the slices `N(·, t)`, which are null for almost every `t`. -/

section NullFibres

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.Endpoint

/-- Null sets have null fibres along every block, for almost every base point. -/
def NullFibres {m : ℕ} (d : Fin m → ℕ) : Prop :=
  ∀ N : Set (Point d), MeasurableSet N → volume N = 0 → ∀ i : Fin m,
    volume {x : Point d | volume {y : Fin (d i) → ℝ | updateBlock x i y ∈ N} ≠ 0} = 0

theorem measurable_volume_fibre {m : ℕ} {d : Fin m → ℕ} {N : Set (Point d)}
    (hN : MeasurableSet N) (i : Fin m) :
    Measurable fun x : Point d => volume {y : Fin (d i) → ℝ | updateBlock x i y ∈ N} :=
  measurable_measure_prodMk_left (ν := (volume : Measure (Fin (d i) → ℝ)))
    (hN.preimage (measurable_updateBlock i))

theorem nullFibres_zero (d : Fin 0 → ℕ) : NullFibres d := fun _ _ _ i => i.elim0

theorem nullFibres_succ {n : ℕ} {d : Fin (n + 1) → ℕ}
    (ih : NullFibres fun i : Fin n => d i.castSucc) : NullFibres d := by
  intro N hN hN0 i
  have hSm : MeasurableSet
      {x : Point d | volume {y : Fin (d i) → ℝ | updateBlock x i y ∈ N} ≠ 0} :=
    (measurable_volume_fibre hN i) (measurableSet_singleton 0).compl
  rw [← measurePreserving_appendLastPoint.measure_preimage hSm.nullMeasurableSet]
  have hE : MeasurableSet ((fun p : (Point fun i : Fin n => d i.castSucc) ×
      (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' N) :=
    hN.preimage Endpoint.measurable_appendLastPoint
  induction i using Fin.lastCases with
  | last =>
    -- The last fibres are the sections over `ℝ^{d'}`.
    set B := {x' : Point fun i : Fin n => d i.castSucc |
      volume {s : Fin (d (Fin.last n)) → ℝ | appendLastPoint x' s ∈ N} ≠ 0} with hB
    have hpre : (fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
        appendLastPoint p.1 p.2) ⁻¹' {x : Point d |
          volume {y | updateBlock x (Fin.last n) y ∈ N} ≠ 0} = B ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, hB,
        updateBlock_appendLastPoint_last]
    have hB0 : volume B = 0 := by
      have h1 : ∫⁻ x', volume (Prod.mk x' ⁻¹' ((fun p : (Point fun i : Fin n => d i.castSucc) ×
          (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' N)) = 0 := by
        rw [← Measure.prod_apply hE, measurePreserving_appendLastPoint.measure_preimage
          hN.nullMeasurableSet, hN0]
      rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left hE)] at h1
      exact ae_iff.1 h1
    rw [hpre, Measure.prod_prod, hB0, zero_mul]
  | cast j =>
    -- The fibres along a first block are fibres of the slices `N(·, t)`.
    have hpre : (fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
        appendLastPoint p.1 p.2) ⁻¹' {x : Point d |
          volume {y | updateBlock x j.castSucc y ∈ N} ≠ 0} =
        {p | volume {y | updateBlock p.1 j y ∈ {z | appendLastPoint z p.2 ∈ N}} ≠ 0} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, updateBlock_appendLastPoint_castSucc]
    have hmeas : MeasurableSet {p : (Point fun i : Fin n => d i.castSucc) ×
        (Fin (d (Fin.last n)) → ℝ) |
          volume {y | updateBlock p.1 j y ∈ {z | appendLastPoint z p.2 ∈ N}} ≠ 0} := by
      rw [← hpre]; exact hSm.preimage Endpoint.measurable_appendLastPoint
    rw [hpre, Measure.prod_apply_symm hmeas]
    have hslice : ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
        volume {z : Point fun i : Fin n => d i.castSucc | appendLastPoint z t ∈ N} = 0 := by
      have h1 := volume_eq_lintegral_slices hN
      rw [hN0, eq_comm] at h1
      have hm : Measurable fun t : Fin (d (Fin.last n)) → ℝ =>
          volume {x' : Point fun i : Fin n => d i.castSucc | appendLastPoint x' t ∈ N} :=
        measurable_measure_prodMk_right hE
      exact (lintegral_eq_zero_iff hm).1 h1
    have h0 : (fun t : Fin (d (Fin.last n)) → ℝ => volume ((fun x => (x, t)) ⁻¹'
        {p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) |
          volume {y | updateBlock p.1 j y ∈ {z | appendLastPoint z p.2 ∈ N}} ≠ 0})) =ᵐ[volume]
        0 := by
      filter_upwards [hslice] with t ht
      exact ih _ (hN.preimage (Endpoint.measurable_appendLastPoint_left t)) ht j
    rw [lintegral_congr_ae h0]
    simp

theorem nullFibres : ∀ {m : ℕ} (d : Fin m → ℕ), NullFibres d
  | 0, d => nullFibres_zero d
  | _ + 1, _ => nullFibres_succ (nullFibres _)

/-- Almost everywhere equal densities have equal fibre measures along every block, for
almost every base point. -/
theorem ae_fibreMeasure_eq {m : ℕ} {d : Fin m → ℕ} {w w' : Point d → ℝ}
    (h : w =ᵐ[volume] w') (i : Fin m) :
    ∀ᵐ x ∂(volume : Measure (Point d)), fibreMeasure w i x = fibreMeasure w' i x := by
  set N := toMeasurable volume {x | w x ≠ w' x} with hNdef
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : volume N = 0 := by rw [hNdef, measure_toMeasurable]; exact ae_iff.1 h
  have hbad := nullFibres d N hN hN0 i
  have hgood : ∀ᵐ x ∂(volume : Measure (Point d)),
      volume {y : Fin (d i) → ℝ | updateBlock x i y ∈ N} = 0 := by
    refine ae_iff.2 ?_
    simpa only [ne_eq] using hbad
  filter_upwards [hgood] with x hx
  refine withDensity_congr_ae ?_
  have hy : ∀ᵐ y ∂(volume : Measure (Fin (d i) → ℝ)), updateBlock x i y ∉ N := by
    refine ae_iff.2 ?_
    simpa only [not_not] using hx
  filter_upwards [hy] with y hy
  have : w (updateBlock x i y) = w' (updateBlock x i y) := by
    by_contra hne
    exact hy (subset_toMeasurable _ _ hne)
  rw [this]

theorem goodFibrePoints_congr {m : ℕ} {d : Fin m → ℕ} {w w' : Point d → ℝ}
    (D : ∀ i, CubeGrid (d i)) (Q : Rectangle d) (F : Set (Point d))
    (𝒥 : Finset (Rectangle d)) (η : ℝ) {x : Point d}
    (hx : ∀ i, fibreMeasure w i x = fibreMeasure w' i x) :
    x ∈ goodFibrePoints w D Q F 𝒥 η ↔ x ∈ goodFibrePoints w' D Q F 𝒥 η := by
  simp only [goodFibrePoints, Set.mem_ofPred_eq, hx]

/-- The product estimate for signed labels for measurable densities. -/
def MeasurableSignedProduct {m : ℕ} (d : Fin m → ℕ) : Prop :=
  1 ≤ m → (∀ i, 0 < d i) → ∀ (w : Point d → ℝ), Measurable w → IsWeight w →
    ∀ (D : ∀ i, CubeGrid (d i)) (B₀ δ : ℝ), 1 ≤ B₀ → 0 < δ → δ ≤ 1 →
    (∀ i, ∀ᵐ x ∂(volume : Measure (Point d)), UpperComparison (fibreMeasure w i x) (D i) B₀ δ) →
    ∀ Q ∈ gridRectangles D, ∀ F : Set (Point d), MeasurableSet F → F ⊆ rectangle Q →
    ∀ 𝒥 : Finset (Rectangle d), (∀ J ∈ 𝒥, J ∈ gridRectangles D ∧ rectangle J ⊆ rectangle Q) →
    ∀ η ρ : ℝ, 0 ≤ η → 0 ≤ ρ →
      volume (⋃ J ∈ 𝒥, rectangle J) ≤ ENNReal.ofReal ρ * volume (rectangle Q) →
      weightedMeasure w (goodFibrePoints w D Q F 𝒥 η) ≤
        ENNReal.ofReal ((m : ℝ) * Real.sqrt B₀ * Real.exp (η / 2) * ρ ^ (δ / (2 * m))) *
          weightedMeasure w F

/-- **Reduction to a measurable density.** Replacing `w` by a measurable positive
representative changes neither `μ` nor, for almost every `x`, any fibre measure; hence
`F_η(𝒥)` changes by a null set. -/
theorem signedProduct_of_measurable {m : ℕ} {d : Fin m → ℕ} (h : MeasurableSignedProduct d) :
    SignedProduct d := by
  intro hm hd w hw D B₀ δ hB₀ hδ hδ1 hUC Q hQ F hF hFQ 𝒥 h𝒥 η ρ hη hρ hvol
  -- A measurable positive representative `w'` of `w`.
  have hae := hw.2.aestronglyMeasurable.aemeasurable
  set w' : Point d → ℝ := fun x => if 0 < hae.mk w x then hae.mk w x else 1 with hw'def
  have hw'm : Measurable w' :=
    Measurable.ite (measurableSet_lt measurable_const hae.measurable_mk) hae.measurable_mk
      measurable_const
  have hw'0 : ∀ x, 0 < w' x := fun x => by
    simp only [hw'def]; split_ifs with h
    · exact h
    · exact one_pos
  have hw'e : w' =ᵐ[volume] w := by
    filter_upwards [hae.ae_eq_mk] with x hx
    simp only [hw'def, ← hx, hw.1 x, ite_true]
  have hw' : IsWeight w' := ⟨hw'0, (locallyIntegrable_iff).2 fun K hK =>
    Integrable.congr (hw.2.integrableOn_isCompact hK) (ae_restrict_of_ae hw'e.symm)⟩
  have hfib : ∀ i, ∀ᵐ x ∂(volume : Measure (Point d)), fibreMeasure w i x = fibreMeasure w' i x :=
    fun i => ae_fibreMeasure_eq hw'e.symm i
  have hall : ∀ᵐ x ∂(volume : Measure (Point d)), ∀ i, fibreMeasure w i x = fibreMeasure w' i x :=
    ae_all_iff.2 hfib
  have hUC' : ∀ i, ∀ᵐ x ∂(volume : Measure (Point d)),
      UpperComparison (fibreMeasure w' i x) (D i) B₀ δ := fun i => by
    filter_upwards [hUC i, hfib i] with x h1 h2
    rwa [← h2]
  have hμ : weightedMeasure w = weightedMeasure w' := weightedMeasure_congr_ae hw'e.symm
  have hmain := h hm hd w' hw'm hw' D B₀ δ hB₀ hδ hδ1 hUC' Q hQ F hF hFQ 𝒥 h𝒥 η ρ hη hρ hvol
  set Z := {x : Point d | ¬ ∀ i, fibreMeasure w i x = fibreMeasure w' i x} with hZ
  have hsub : goodFibrePoints w D Q F 𝒥 η ⊆ goodFibrePoints w' D Q F 𝒥 η ∪ Z := by
    intro x hx
    by_cases hxZ : x ∈ Z
    · exact Or.inr hxZ
    · left
      have hx' : ∀ i, fibreMeasure w i x = fibreMeasure w' i x := by
        simpa only [hZ, Set.mem_ofPred_eq, not_not] using hxZ
      exact (goodFibrePoints_congr D Q F 𝒥 η hx').1 hx
  have hZ0 : weightedMeasure w' Z = 0 :=
    withDensity_absolutelyContinuous _ _ (ae_iff.1 hall)
  rw [hμ]
  calc weightedMeasure w' (goodFibrePoints w D Q F 𝒥 η)
      ≤ weightedMeasure w' (goodFibrePoints w' D Q F 𝒥 η ∪ Z) := measure_mono hsub
    _ ≤ weightedMeasure w' (goodFibrePoints w' D Q F 𝒥 η) + weightedMeasure w' Z :=
        measure_union_le _ _
    _ = weightedMeasure w' (goodFibrePoints w' D Q F 𝒥 η) := by rw [hZ0, add_zero]
    _ ≤ _ := hmain

end NullFibres

/-! ## The product induction

Write `Q = Q' × Q^{last}` and `x = (x', t)`. The rectangles `J ∈ 𝒥` whose last factor lies
in a small set `S` are handled on the last fibres by the signed cover in one coordinate and the upper comparison;
the others by the induction hypothesis on the slices `w(·, t)`. -/

section ProductInduction

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.Endpoint

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- **Rectangles with small last factor.** If every `J ∈ 𝒥` has `J^{last} ⊆ S` with
`|S| ≤ r |Q^{last}|`, then `ν(F_η(𝒥)) ≤ √B₀ e^{η/2} r^{δ/2} ν(F)`: on the last fibre through
`x'` the good cubes `J^{last}` cover `S`, the signed cover in one coordinate bounds the fibre mass by
`e^{η/2} (ν^{x'}(S)/ν^{x'}(Q^{last}))^{1/2} ν^{x'}(F)` and the upper comparison bounds the
ratio by `B₀ r^δ`. -/
theorem weightedMeasure_goodFibrePoints_le_of_last_subset {w : Point d → ℝ} (hwm : Measurable w)
    (hw : IsWeight w) (hdl : 0 < d (Fin.last n)) (D : ∀ i, CubeGrid (d i)) {B₀ δ : ℝ}
    (hB₀ : 1 ≤ B₀) (hδ : 0 < δ)
    (hUC : ∀ᵐ x ∂(volume : Measure (Point d)),
      UpperComparison (fibreMeasure w (Fin.last n) x) (D (Fin.last n)) B₀ δ)
    {Q : Rectangle d} (hQ : Q ∈ gridRectangles D) {F : Set (Point d)} (hF : MeasurableSet F)
    (hFQ : F ⊆ rectangle Q) (𝒥 : Finset (Rectangle d))
    (h𝒥 : ∀ J ∈ 𝒥, J ∈ gridRectangles D ∧ rectangle J ⊆ rectangle Q)
    {S : Set (Fin (d (Fin.last n)) → ℝ)} (hS : MeasurableSet S)
    (hSQ : S ⊆ (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)))
    (hJS : ∀ J ∈ 𝒥, (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ S)
    {η r : ℝ} (hη : 0 ≤ η) (hr : 0 ≤ r)
    (hSvol : volume S ≤ ENNReal.ofReal r * volume (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))) :
    weightedMeasure w (goodFibrePoints w D Q F 𝒥 η) ≤
      ENNReal.ofReal (Real.sqrt B₀ * Real.exp (η / 2) * r ^ (δ / 2)) * weightedMeasure w F := by
  have hGm := measurableSet_goodFibrePoints hwm D Q hF 𝒥 η
  rw [weightedMeasure_eq_lintegral_lastFibre hwm hGm, weightedMeasure_eq_lintegral_lastFibre hwm hF,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  have hdens := ae_locallyIntegrable_lastFibre hw.2
  have hUCl := ae_lastFibre_of_ae (P := fun ν => UpperComparison ν (D (Fin.last n)) B₀ δ) hUC
  filter_upwards [hdens, hUCl] with x' hLI hUCx
  set ν := lastFibre w x' with hνdef
  set Fx := {s | appendLastPoint x' s ∈ F} with hFxdef
  have hνdens : IsDensityMeasure ν :=
    ⟨fun s => w (appendLastPoint x' s), fun s => hw.1 _, hLI, rfl⟩
  obtain ⟨kQ, hQk⟩ := hQ (Fin.last n)
  have hFxm : MeasurableSet Fx := hF.preimage (measurable_appendLastPoint_right x')
  have hFxQ : Fx ⊆ (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) := fun s hs =>
    ((appendLastPoint_mem_rectangle_iff Q x' s).1 (hFQ hs)).2
  set G := 𝒥.filter (fun J => x' ∈ rectangle (initialProjection J) ∧
    pathSum ν (D (Fin.last n)) Fx (J (Fin.last n)) (Q (Fin.last n)) ≤ ENNReal.ofReal η) with hG
  have hone := (signedOne _ hdl ν hνdens (D (Fin.last n)) kQ (Q (Fin.last n)) hQk Fx hFxm
    hFxQ).2 (G.image fun J => J (Fin.last n)) η hη
    (fun J0 hJ0 => by
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hJ0
      have hJ𝒥 := (Finset.mem_filter.1 hJ).1
      exact ⟨(h𝒥 J hJ𝒥).1 (Fin.last n),
        Zygmund.Weighted.rectangle_subset_rectangle_iff.1 (h𝒥 J hJ𝒥).2 (Fin.last n)⟩)
    (fun J0 hJ0 _ => by
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hJ0
      exact (Finset.mem_filter.1 hJ).2.2)
  rw [Finset.set_biUnion_finset_image] at hone
  set U := ⋃ J ∈ G, (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) with hU
  -- The good points of the fibre lie in `F_{x'} ∩ U`.
  have hsub : {s | appendLastPoint x' s ∈ goodFibrePoints w D Q F 𝒥 η} ⊆ Fx ∩ U := by
    intro s hs
    obtain ⟨hsF, J, hJ, hsJ, hτ⟩ := hs
    have hl := hτ (Fin.last n)
    rw [fibreMeasure_last_appendLastPoint, fibreSet_last_appendLastPoint] at hl
    rw [appendLastPoint_mem_rectangle_iff] at hsJ
    refine ⟨hsF, Set.mem_iUnion₂.2 ⟨J, Finset.mem_filter.2 ⟨hJ, hsJ.1, hl⟩, hsJ.2⟩⟩
  -- The upper comparison on `S ⊇ U`.
  have hUS : U ⊆ S := Set.iUnion₂_subset fun J hJ => hJS J (Finset.mem_filter.1 hJ).1
  have hratio : volume S / volume (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ≤
      ENNReal.ofReal r := ENNReal.div_le_of_le_mul hSvol
  have hνU : ν U ≤ ENNReal.ofReal B₀ * ENNReal.ofReal (r ^ δ) * ν (Q (Fin.last n)) := by
    refine (measure_mono hUS).trans ((hUCx kQ (Q (Fin.last n)) hQk S hS hSQ).trans ?_)
    refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
    rw [← ENNReal.ofReal_rpow_of_nonneg hr hδ.le]
    exact ENNReal.rpow_le_rpow hratio hδ.le
  have hdiv : ν U / ν (Q (Fin.last n)) ≤ ENNReal.ofReal (B₀ * r ^ δ) := by
    rw [ENNReal.ofReal_mul (by linarith)]
    exact ENNReal.div_le_of_le_mul hνU
  have hsqrt : (ν U / ν (Q (Fin.last n))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt B₀ * r ^ (δ / 2)) := by
    refine (ENNReal.rpow_le_rpow hdiv (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul hr, Real.sqrt_eq_rpow]
    congr 3
    ring
  calc ν {s | appendLastPoint x' s ∈ goodFibrePoints w D Q F 𝒥 η}
      ≤ ν (Fx ∩ U) := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (η / 2)) * (ν U / ν (Q (Fin.last n))) ^ (1 / 2 : ℝ) * ν Fx :=
        hone
    _ ≤ ENNReal.ofReal (Real.exp (η / 2)) * ENNReal.ofReal (Real.sqrt B₀ * r ^ (δ / 2)) * ν Fx :=
        mul_le_mul' (mul_le_mul' le_rfl hsqrt) le_rfl
    _ = ENNReal.ofReal (Real.sqrt B₀ * Real.exp (η / 2) * r ^ (δ / 2)) * ν Fx := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 2
        ring

/-- **Rectangles seen from the slices.** If for every `t` the first factors of the
rectangles `J ∈ 𝒥` with `t ∈ J^{last}` cover at most `λ |Q'|`, the induction hypothesis
applied to the slice weights `w(·, t)` gives
`ν(F_η(𝒥)) ≤ n √B₀ e^{η/2} λ^{δ/(2n)} ν(F)`: the fibres of `x = (x', t)` along the first
blocks are those of `w(·, t)` at `x'`, and `ν = ∫ ν_t dt`. -/
theorem weightedMeasure_goodFibrePoints_le_of_slices
    (ih : MeasurableSignedProduct fun i : Fin n => d i.castSucc) (hn : 1 ≤ n)
    (hd : ∀ i, 0 < d i) {w : Point d → ℝ} (hwm : Measurable w) (hw : IsWeight w)
    (D : ∀ i, CubeGrid (d i)) {B₀ δ : ℝ} (hB₀ : 1 ≤ B₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hUC : ∀ i, ∀ᵐ x ∂(volume : Measure (Point d)),
      UpperComparison (fibreMeasure w i x) (D i) B₀ δ)
    {Q : Rectangle d} (hQ : Q ∈ gridRectangles D) {F : Set (Point d)} (hF : MeasurableSet F)
    (hFQ : F ⊆ rectangle Q) (𝒥 : Finset (Rectangle d))
    (h𝒥 : ∀ J ∈ 𝒥, J ∈ gridRectangles D ∧ rectangle J ⊆ rectangle Q)
    {η lam : ℝ} (hη : 0 ≤ η) (hlam : 0 ≤ lam)
    (hslice : ∀ t : Fin (d (Fin.last n)) → ℝ,
      volume (⋃ J ∈ 𝒥.filter (fun J => t ∈ (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))),
        rectangle (initialProjection J)) ≤
        ENNReal.ofReal lam * volume (rectangle (initialProjection Q))) :
    weightedMeasure w (goodFibrePoints w D Q F 𝒥 η) ≤
      ENNReal.ofReal ((n : ℝ) * Real.sqrt B₀ * Real.exp (η / 2) * lam ^ (δ / (2 * n))) *
        weightedMeasure w F := by
  have hGm := measurableSet_goodFibrePoints hwm D Q hF 𝒥 η
  rw [weightedMeasure, measure_withDensity_slice hwm.aestronglyMeasurable hGm,
    measure_withDensity_slice hwm.aestronglyMeasurable hF,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  have hLI := ae_locallyIntegrable_slice hw.2
  have hUCs : ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)), ∀ j : Fin n,
      ∀ᵐ x' ∂(volume : Measure (Point fun i : Fin n => d i.castSucc)),
        UpperComparison (fibreMeasure (fun z => w (appendLastPoint z t)) j x')
          (D j.castSucc) B₀ δ := by
    rw [ae_all_iff]
    intro j
    filter_upwards [ae_slice_of_ae (hUC j.castSucc)] with t ht
    filter_upwards [ht] with x' hx'
    rwa [fibreMeasure_castSucc_appendLastPoint] at hx'
  filter_upwards [hLI, hUCs] with t hLIt hUCt
  set wt : Point (fun i : Fin n => d i.castSucc) → ℝ := fun z => w (appendLastPoint z t)
    with hwt
  set Ft := {z : Point fun i : Fin n => d i.castSucc | appendLastPoint z t ∈ F} with hFt
  set 𝒥t := (𝒥.filter fun J => t ∈ (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))).image
    initialProjection with h𝒥t
  have hFtQ : Ft ⊆ rectangle (initialProjection Q) := fun z hz =>
    ((appendLastPoint_mem_rectangle_iff Q z t).1 (hFQ hz)).1
  have h𝒥t' : ∀ J' ∈ 𝒥t, J' ∈ gridRectangles (fun j : Fin n => D j.castSucc) ∧
      rectangle J' ⊆ rectangle (initialProjection Q) := by
    intro J' hJ'
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hJ'
    have hJ𝒥 := (Finset.mem_filter.1 hJ).1
    exact ⟨fun j => (h𝒥 J hJ𝒥).1 j.castSucc,
      Zygmund.Weighted.rectangle_subset_rectangle_iff.2 fun j =>
        Zygmund.Weighted.rectangle_subset_rectangle_iff.1 (h𝒥 J hJ𝒥).2 j.castSucc⟩
  have hvolt : volume (⋃ J' ∈ 𝒥t, rectangle J') ≤
      ENNReal.ofReal lam * volume (rectangle (initialProjection Q)) := by
    rw [h𝒥t, Finset.set_biUnion_finset_image]
    exact hslice t
  have hmain := ih hn (fun j => hd j.castSucc) wt
    (hwm.comp (Endpoint.measurable_appendLastPoint_left t)) ⟨fun z => hw.1 _, hLIt⟩
    (fun j => D j.castSucc) B₀ δ hB₀ hδ hδ1 hUCt (initialProjection Q) (fun j => hQ j.castSucc)
    Ft (hF.preimage (Endpoint.measurable_appendLastPoint_left t)) hFtQ 𝒥t h𝒥t' η lam hη hlam
    hvolt
  have hsub : {x' | appendLastPoint x' t ∈ goodFibrePoints w D Q F 𝒥 η} ⊆
      goodFibrePoints wt (fun j : Fin n => D j.castSucc) (initialProjection Q) Ft 𝒥t η := by
    intro x' hx
    obtain ⟨hxF, J, hJ, hxJ, hτ⟩ := hx
    rw [appendLastPoint_mem_rectangle_iff] at hxJ
    refine ⟨hxF, initialProjection J, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hJ, hxJ.2⟩),
      hxJ.1, fun j => ?_⟩
    have h := hτ j.castSucc
    rw [fibreMeasure_castSucc_appendLastPoint, fibreSet_castSucc_appendLastPoint] at h
    exact h
  change weightedMeasure wt _ ≤ ENNReal.ofReal _ * weightedMeasure wt _
  exact (measure_mono hsub).trans hmain

/-- **The nested last cubes** (the family `𝒥₂`). Let every `J ∈ 𝒥` lie in `A` and have
`J^{last} ⊄ D = {t ∈ Q^{last} : |A(·, t)| > λ |Q'|}`. Among the last factors containing `t`
the one of smallest scale contains a point `u ∉ D`, and lies in all the others; so the first
factors of these rectangles lie in `A(·, u)`, of measure at most `λ |Q'|`. -/
theorem volume_biUnion_filter_le_of_not_subset_largeSlices {D : ∀ i, CubeGrid (d i)}
    {Q : Rectangle d} (𝒥 : Finset (Rectangle d))
    (h𝒥 : ∀ J ∈ 𝒥, J ∈ gridRectangles D ∧ rectangle J ⊆ rectangle Q) {A : Set (Point d)}
    (hA : ∀ J ∈ 𝒥, rectangle J ⊆ A) {lam : ℝ}
    (hJD : ∀ J ∈ 𝒥, ¬ (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ largeSlices A Q lam)
    (t : Fin (d (Fin.last n)) → ℝ) :
    volume (⋃ J ∈ 𝒥.filter (fun J => t ∈ (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))),
      rectangle (initialProjection J)) ≤
      ENNReal.ofReal lam * volume (rectangle (initialProjection Q)) := by
  set 𝒦 := 𝒥.filter (fun J => t ∈ (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))) with h𝒦
  rcases 𝒦.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  -- The last factor of smallest scale among those containing `t`.
  obtain ⟨⟨J₀, hJ₀⟩, -, hmin⟩ := 𝒦.attach.exists_min_image
    (fun J => Classical.choose ((h𝒥 J.1 (Finset.mem_filter.1 J.2).1).1 (Fin.last n)))
    ⟨⟨_, hne.choose_spec⟩, Finset.mem_attach _ _⟩
  obtain ⟨hJ₀𝒥, htJ₀⟩ := Finset.mem_filter.1 hJ₀
  obtain ⟨u, huJ₀, huD⟩ := Set.not_subset.1 (hJD J₀ hJ₀𝒥)
  have hnest : ∀ J ∈ 𝒦, u ∈ (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) := by
    intro J hJ
    obtain ⟨hJ𝒥, htJ⟩ := Finset.mem_filter.1 hJ
    exact Zygmund.Weighted.CubeGrid.subset_of_le (D (Fin.last n))
      (Classical.choose_spec ((h𝒥 J₀ hJ₀𝒥).1 (Fin.last n)))
      (Classical.choose_spec ((h𝒥 J hJ𝒥).1 (Fin.last n)))
      (hmin ⟨J, hJ⟩ (Finset.mem_attach _ _)) ⟨t, htJ₀, htJ⟩ huJ₀
  have hcover : (⋃ J ∈ 𝒦, rectangle (initialProjection J)) ⊆
      {x' : Point fun i : Fin n => d i.castSucc | appendLastPoint x' u ∈ A} := by
    intro x' hx'
    obtain ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.1 hx'
    exact hA J (Finset.mem_filter.1 hJ).1
      ((appendLastPoint_mem_rectangle_iff J x' u).2 ⟨hxJ, hnest J hJ⟩)
  have huQ : u ∈ (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) :=
    Zygmund.Weighted.rectangle_subset_rectangle_iff.1 (h𝒥 J₀ hJ₀𝒥).2 (Fin.last n) huJ₀
  exact (measure_mono hcover).trans (not_lt.1 fun h => huD ⟨huQ, h⟩)

/-- **The induction step of the product estimate for signed labels.** With `λ = ρ^{n/(n+1)}` and
`D = {t ∈ Q^{last} : |A(·, t)| > λ |Q'|}`, `A = ⋃ 𝒥`, Chebyshev gives
`|D| ≤ ρ^{1/(n+1)} |Q^{last}|`. The rectangles with `J^{last} ⊆ D` contribute at most
`√B₀ e^{η/2} ρ^{δ/(2(n+1))} ν(F)`, the others at most `n √B₀ e^{η/2} λ^{δ/(2n)} ν(F)` with
`λ^{δ/(2n)} = ρ^{δ/(2(n+1))}`. If `ρ = 0` the family is empty. -/
theorem measurableSignedProduct_succ (ih : MeasurableSignedProduct fun i : Fin n => d i.castSucc)
    (hn : 1 ≤ n) : MeasurableSignedProduct d := by
  intro _ hd w hwm hw D B₀ δ hB₀ hδ hδ1 hUC Q hQ F hF hFQ 𝒥 h𝒥 η ρ hη hρ hvol
  rcases hρ.eq_or_lt with h0 | hpos
  · -- `ρ = 0`: every rectangle has positive measure, so `𝒥` is empty.
    have hempty : goodFibrePoints w D Q F 𝒥 η = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, J, hJ, -, -⟩
      have h1 : volume (rectangle J) ≤ 0 :=
        calc volume (rectangle J) ≤ volume (⋃ J ∈ 𝒥, rectangle J) :=
              measure_mono (Set.subset_iUnion₂ (s := fun J (_ : J ∈ 𝒥) => rectangle J) J hJ)
          _ ≤ ENNReal.ofReal ρ * volume (rectangle Q) := hvol
          _ = 0 := by rw [← h0, ENNReal.ofReal_zero, zero_mul]
      exact volume_rectangle_ne_zero J (le_antisymm h1 (by simp))
    rw [hempty, measure_empty]
    simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set lam := ρ ^ ((n : ℝ) / ((n : ℝ) + 1)) with hlamdef
  have hlam : 0 < lam := Real.rpow_pos_of_pos hpos _
  set A := ⋃ J ∈ 𝒥, rectangle J with hAdef
  have hAm : MeasurableSet A := Finset.measurableSet_biUnion _ fun J _ => measurableSet_rectangle J
  set S := largeSlices A Q lam with hSdef
  have hSm : MeasurableSet S := measurableSet_largeSlices hAm Q lam
  have hSQ : S ⊆ (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) := fun t ht => ht.1
  have hSvol := volume_largeSlices_le hAm Q hlam hvol
  set 𝒥₁ := 𝒥.filter (fun J => (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ S) with h𝒥₁
  set 𝒥₂ := 𝒥.filter (fun J => ¬ (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ S)
    with h𝒥₂
  have hsplit : goodFibrePoints w D Q F 𝒥 η ⊆
      goodFibrePoints w D Q F 𝒥₁ η ∪ goodFibrePoints w D Q F 𝒥₂ η := by
    rintro x ⟨hxF, J, hJ, hxJ, hτ⟩
    by_cases hJS : (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ S
    · exact Or.inl ⟨hxF, J, Finset.mem_filter.2 ⟨hJ, hJS⟩, hxJ, hτ⟩
    · exact Or.inr ⟨hxF, J, Finset.mem_filter.2 ⟨hJ, hJS⟩, hxJ, hτ⟩
  have h1 := weightedMeasure_goodFibrePoints_le_of_last_subset hwm hw (hd _) D hB₀ hδ (hUC _) hQ
    hF hFQ 𝒥₁ (fun J hJ => h𝒥 J (Finset.mem_filter.1 hJ).1) hSm hSQ
    (fun J hJ => (Finset.mem_filter.1 hJ).2) hη (div_nonneg hpos.le hlam.le) hSvol
  have h2 := weightedMeasure_goodFibrePoints_le_of_slices ih hn hd hwm hw D hB₀ hδ hδ1 hUC hQ hF
    hFQ 𝒥₂ (fun J hJ => h𝒥 J (Finset.mem_filter.1 hJ).1) hη hlam.le
    (volume_biUnion_filter_le_of_not_subset_largeSlices 𝒥₂
      (fun J hJ => h𝒥 J (Finset.mem_filter.1 hJ).1)
      (fun J hJ => Set.subset_iUnion₂ (s := fun J (_ : J ∈ 𝒥) => rectangle J) J
        (Finset.mem_filter.1 hJ).1)
      (fun J hJ => (Finset.mem_filter.1 hJ).2))
  -- Both exponents equal `δ/(2(n+1))`.
  have hE1 : (ρ / lam) ^ (δ / 2) = ρ ^ (δ / (2 * ((n + 1 : ℕ) : ℝ))) := by
    have hdiv : ρ / lam = ρ ^ (1 - (n : ℝ) / ((n : ℝ) + 1)) := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
    rw [hdiv, ← Real.rpow_mul hpos.le]
    congr 1
    push_cast
    field_simp
    ring
  have hE2 : lam ^ (δ / (2 * n)) = ρ ^ (δ / (2 * ((n + 1 : ℕ) : ℝ))) := by
    rw [hlamdef, ← Real.rpow_mul hpos.le]
    congr 1
    push_cast
    field_simp
  rw [hE1] at h1
  rw [hE2] at h2
  calc weightedMeasure w (goodFibrePoints w D Q F 𝒥 η)
      ≤ weightedMeasure w (goodFibrePoints w D Q F 𝒥₁ η ∪ goodFibrePoints w D Q F 𝒥₂ η) :=
        measure_mono hsplit
    _ ≤ weightedMeasure w (goodFibrePoints w D Q F 𝒥₁ η) +
          weightedMeasure w (goodFibrePoints w D Q F 𝒥₂ η) := measure_union_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        push_cast
        ring

end ProductInduction

/-- The product estimate for signed labels implies its measurable-density form. -/
theorem measurableSignedProduct_of_signedProduct {m : ℕ} {d : Fin m → ℕ}
    (h : SignedProduct d) : MeasurableSignedProduct d :=
  fun hm hd w _ hw => h hm hd w hw

/-- The product estimate for signed labels for measurable densities, by induction on the number of factors. -/
theorem measurableSignedProduct : ∀ {n : ℕ} (d : Fin (n + 1) → ℕ), MeasurableSignedProduct d
  | 0, d => measurableSignedProduct_of_signedProduct (signedProduct_one_factor d)
  | n + 1, d => measurableSignedProduct_succ (measurableSignedProduct _) (by omega)

/-- **The product covering estimate** (the product estimate for signed labels). -/
theorem signedProduct : ∀ {m : ℕ} (d : Fin m → ℕ), SignedProduct d
  | 0, _ => fun h => absurd h (by norm_num)
  | _ + 1, d => signedProduct_of_measurable (measurableSignedProduct d)

/-! ## Fibres inherit the dyadic characteristic

If `[W]_{A_s, 𝒟} ≤ A` over the grid rectangles, then for every block `i` and almost every `x`
the fibre `y ↦ W(x₁, …, y, …, x_m)` satisfies `[·]_{A_s, Dᵢ} ≤ A` over the cubes of `Dᵢ`.
This is Lebesgue's differentiation theorem in the other blocks: for the last block it is
`ae_cubeCharacteristic_slice_le`; a first block is a block of the slices `W(·, t)`, which
inherit the grid characteristic for almost every `t` (`ae_gridCharacteristic_slice_le`). -/

section FibreCharacteristic

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.Endpoint

/-- The fibre characteristic `x ↦ [W(x₁, …, ·, …, x_m)]_{A_s, Dᵢ}` is measurable. -/
theorem measurable_cubeCharacteristic_fibre {m : ℕ} {d : Fin m → ℕ} {W : Point d → ℝ≥0∞}
    (hW : Measurable W) (i : Fin m) (Di : CubeGrid (d i)) (s : ℝ) :
    Measurable fun x => cubeCharacteristic Di s (fun y => W (updateBlock x i y)) := by
  have hG : Measurable fun p : Point d × (Fin (d i) → ℝ) => W (updateBlock p.1 i p.2) :=
    hW.comp (measurable_updateBlock i)
  have havg : ∀ (Q : BoxIntegral.Box (Fin (d i))) {G : Point d × (Fin (d i) → ℝ) → ℝ≥0∞},
      Measurable G → Measurable fun x =>
        Zygmund.Weighted.cubeAverage volume Q (fun y => G (x, y)) := fun Q G hG' =>
    (hG'.lintegral_prod_right' (ν := (volume : Measure (Fin (d i) → ℝ)).restrict
      (Q : Set (Fin (d i) → ℝ)))).div_const _
  unfold cubeCharacteristic
  refine Measurable.iSup fun k => Measurable.biSup _ (CubeGrid.countable_cubes Di k) fun Q _ => ?_
  exact (havg Q hG).mul ((havg Q (G := fun p => W (updateBlock p.1 i p.2) ^ (-(s - 1)⁻¹))
    (hG.pow_const _)).pow_const _)

/-- Fibres inherit the dyadic characteristic, for almost every base point. -/
def FibreCharacteristic {m : ℕ} (d : Fin m → ℕ) : Prop :=
  ∀ (D : ∀ i, CubeGrid (d i)) (W : Point d → ℝ≥0∞), Measurable W → (∀ z, W z ≠ 0) →
    (∀ z, W z ≠ ⊤) → ∀ s : ℝ, 1 < s → ∀ A : ℝ≥0∞, gridCharacteristic D s W ≤ A →
    ∀ i, ∀ᵐ x ∂(volume : Measure (Point d)),
      cubeCharacteristic (D i) s (fun y => W (updateBlock x i y)) ≤ A

theorem fibreCharacteristic_zero (d : Fin 0 → ℕ) : FibreCharacteristic d :=
  fun _ _ _ _ _ _ _ _ _ i => i.elim0

theorem fibreCharacteristic_succ {n : ℕ} {d : Fin (n + 1) → ℕ}
    (ih : FibreCharacteristic fun i : Fin n => d i.castSucc) : FibreCharacteristic d := by
  intro D W hW hW0 hWt s hs A hA i
  set B := {x : Point d | ¬ cubeCharacteristic (D i) s (fun y => W (updateBlock x i y)) ≤ A}
    with hBdef
  have hBm : MeasurableSet B :=
    (measurableSet_le (measurable_cubeCharacteristic_fibre hW i (D i) s) measurable_const).compl
  refine ae_iff.2 ?_
  change volume B = 0
  have hpre : MeasurableSet ((fun p : (Point fun i : Fin n => d i.castSucc) ×
      (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' B) :=
    hBm.preimage Endpoint.measurable_appendLastPoint
  rw [← measurePreserving_appendLastPoint.measure_preimage hBm.nullMeasurableSet]
  induction i using Fin.lastCases with
  | last =>
    -- The last fibres: `ae_cubeCharacteristic_slice_le`.
    have h := ae_cubeCharacteristic_slice_le D hW hW0 hWt hs hA
    rw [Measure.prod_apply hpre]
    have h0 : (fun x' : Point fun i : Fin n => d i.castSucc =>
        volume (Prod.mk x' ⁻¹' ((fun p : (Point fun i : Fin n => d i.castSucc) ×
          (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' B))) =ᵐ[volume] 0 := by
      filter_upwards [h] with x' hx'
      have hempty : Prod.mk x' ⁻¹' ((fun p : (Point fun i : Fin n => d i.castSucc) ×
          (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' B) = ∅ := by
        ext t
        simp only [Set.mem_preimage, hBdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_not, updateBlock_appendLastPoint_last]
        exact hx'
      simp [hempty]
    rw [lintegral_congr_ae h0]
    simp
  | cast j =>
    -- A first block of `x = (x', t)` is a block of the slice `W(·, t)`.
    have h := ae_gridCharacteristic_slice_le D hW hW0 hWt hs hA
    rw [Measure.prod_apply_symm hpre]
    have h0 : (fun t : Fin (d (Fin.last n)) → ℝ => volume ((fun x => (x, t)) ⁻¹'
        ((fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
          appendLastPoint p.1 p.2) ⁻¹' B))) =ᵐ[volume] 0 := by
      filter_upwards [h] with t ht
      have hih := ih (fun i : Fin n => D i.castSucc) (fun x => W (appendLastPoint x t))
        (hW.comp (Endpoint.measurable_appendLastPoint_left t)) (fun z => hW0 _) (fun z => hWt _)
        s hs A ht j
      have hset : (fun x => (x, t)) ⁻¹' ((fun p : (Point fun i : Fin n => d i.castSucc) ×
          (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' B) =
          {x' | ¬ cubeCharacteristic (D j.castSucc) s
            (fun y => W (appendLastPoint (updateBlock x' j y) t)) ≤ A} := by
        ext x'
        simp only [Set.mem_preimage, hBdef, Set.mem_ofPred_eq, updateBlock_appendLastPoint_castSucc]
      rw [hset]
      exact ae_iff.1 hih
    rw [lintegral_congr_ae h0]
    simp

theorem fibreCharacteristic : ∀ {m : ℕ} (d : Fin m → ℕ), FibreCharacteristic d
  | 0, d => fibreCharacteristic_zero d
  | _ + 1, _ => fibreCharacteristic_succ (fibreCharacteristic _)

end FibreCharacteristic

/-! ## Dyadic density bounds from the dyadic characteristic

Let `ν = v dy` on `ℝᴺ` with `v > 0` measurable and `⟨v⟩_Q ⟨v^{-1/(s-1)}⟩_Q^{s-1} ≤ A` for every
cube `Q` of the grid `D`. Hölder's inequality gives `(|E|/|Q|)^s ≤ A ν(E)/ν(Q)` for `E ⊆ Q`,
hence `ν(J) ≥ A⁻¹ 2^{-Ns} ν(P)` for the children `J` of `P`; the reverse Hölder inequality
`⟨v^{1+ε}⟩_P ≤ 2 ⟨v⟩_P^{1+ε}` and Hölder's inequality give the upper comparison
`ν(H) ≤ 2 (|H|/|P|)^{ε/(1+ε)} ν(P)`. -/

section CubeDensity

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted

variable {N : ℕ} (D : CubeGrid N) {v : (Fin N → ℝ) → ℝ}

theorem withDensity_box_ne_zero (hv : Measurable v) (hv0 : ∀ y, 0 < v y)
    (Q : BoxIntegral.Box (Fin N)) :
    (volume.withDensity fun y => ENNReal.ofReal (v y)) (Q : Set (Fin N → ℝ)) ≠ 0 := by
  rw [withDensity_apply _ (measurableSet_box_coe Q)]
  refine ((setLIntegral_pos_iff hv.ennreal_ofReal).2 ?_).ne'
  rw [Set.inter_eq_right.2 (fun z _ => (ENNReal.ofReal_pos.2 (hv0 z)).ne')]
  exact pos_iff_ne_zero.2 (volume_box_ne_zero Q)

theorem cubeAverage_ne_zero_of_pos {F : (Fin N → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (hF0 : ∀ y, F y ≠ 0) (Q : BoxIntegral.Box (Fin N)) :
    Zygmund.Weighted.cubeAverage volume Q F ≠ 0 := by
  refine (ENNReal.div_pos_iff.2 ⟨((setLIntegral_pos_iff hF).2 ?_).ne', volume_box_ne_top Q⟩).ne'
  rw [Set.inter_eq_right.2 (fun z _ => hF0 z)]
  exact pos_iff_ne_zero.2 (volume_box_ne_zero Q)

/-- Under the dyadic `A_s` bound, grid cubes have finite `ν`-measure. -/
theorem withDensity_box_ne_top (hv : Measurable v) (hv0 : ∀ y, 0 < v y) {s A : ℝ}
    (hs : 1 < s)
    (hA : ∀ k Q, Q ∈ D.cubes k →
      Zygmund.Weighted.cubeAverage volume Q (fun y => ENNReal.ofReal (v y)) *
        Zygmund.Weighted.cubeAverage volume Q
          (fun y => ENNReal.ofReal (v y ^ (-(s - 1)⁻¹))) ^ (s - 1) ≤ ENNReal.ofReal A)
    {k : ℤ} {Q : BoxIntegral.Box (Fin N)} (hQ : Q ∈ D.cubes k) :
    (volume.withDensity fun y => ENNReal.ofReal (v y)) (Q : Set (Fin N → ℝ)) ≠ ⊤ := by
  have hσ0 := cubeAverage_ne_zero_of_pos (F := fun y => ENNReal.ofReal (v y ^ (-(s - 1)⁻¹)))
    ((hv.pow_const _).ennreal_ofReal)
    (fun y => (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hv0 y) _)).ne') Q
  have hσ0' : Zygmund.Weighted.cubeAverage volume Q
      (fun y => ENNReal.ofReal (v y ^ (-(s - 1)⁻¹))) ^ (s - 1) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hσ0) (by
      intro htop
      have h := hA k Q hQ
      rw [htop, ENNReal.top_rpow_of_pos (by linarith),
        ENNReal.mul_top (cubeAverage_ne_zero_of_pos hv.ennreal_ofReal
          (fun y => (ENNReal.ofReal_pos.2 (hv0 y)).ne') Q)] at h
      exact ENNReal.ofReal_ne_top (top_le_iff.1 h))).ne'
  have hV : Zygmund.Weighted.cubeAverage volume Q (fun y => ENNReal.ofReal (v y)) ≠ ⊤ := by
    intro htop
    have h := hA k Q hQ
    rw [htop, ENNReal.top_mul hσ0'] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
  rw [withDensity_apply _ (measurableSet_box_coe Q)]
  intro htop
  apply hV
  unfold Zygmund.Weighted.cubeAverage
  rw [htop, ENNReal.top_div_of_ne_top (volume_box_ne_top Q)]

/-- **The child lower bound** `ν(J) ≥ A⁻¹ 2^{-Ns} ν(P)`. -/
theorem lowerChildComparison_of_cubeAp (hv : Measurable v) (hv0 : ∀ y, 0 < v y) {s A : ℝ}
    (hs : 1 < s) (hA0 : 0 < A)
    (hA : ∀ k Q, Q ∈ D.cubes k →
      Zygmund.Weighted.cubeAverage volume Q (fun y => ENNReal.ofReal (v y)) *
        Zygmund.Weighted.cubeAverage volume Q
          (fun y => ENNReal.ofReal (v y ^ (-(s - 1)⁻¹))) ^ (s - 1) ≤ ENNReal.ofReal A) :
    LowerChildComparison (volume.withDensity fun y => ENNReal.ofReal (v y)) D
      (A⁻¹ * (2 : ℝ) ^ (-((N : ℝ) * s))) := by
  intro k P hP J hJ
  set ν := volume.withDensity fun y => ENNReal.ofReal (v y) with hνdef
  have hs0 : 0 < s := by linarith
  obtain ⟨hJk, hJP⟩ := hJ
  have hJm := measurableSet_box_coe J
  have hP0 := withDensity_box_ne_zero hv hv0 P
  have hPt := withDensity_box_ne_top D hv hv0 hs hA hP
  -- Hölder: `|J|^s ≤ ν(J) (∫_P σ)^{s-1}`.
  have hHolder : volume (J : Set (Fin N → ℝ)) ≤
      (∫⁻ y in (J : Set (Fin N → ℝ)), ENNReal.ofReal (v y)) ^ (1 / s) *
        (∫⁻ y in (P : Set (Fin N → ℝ)), ENNReal.ofReal (v y ^ (-(s - 1)⁻¹))) ^ (1 - 1 / s) :=
    calc volume (J : Set (Fin N → ℝ)) = ∫⁻ _ in (J : Set (Fin N → ℝ)), (1 : ℝ≥0∞) := by
          rw [setLIntegral_one]
      _ = ∫⁻ y in (J : Set (Fin N → ℝ)), ENNReal.ofReal (v y) ^ (1 / s) *
            ENNReal.ofReal (v y ^ (-(s - 1)⁻¹)) ^ (1 - 1 / s) :=
          lintegral_congr fun y => (ofReal_rpow_mul_ofReal_rpow_eq_one hs (hv0 y)).symm
      _ ≤ (∫⁻ y in (J : Set (Fin N → ℝ)), ENNReal.ofReal (v y)) ^ (1 / s) *
            (∫⁻ y in (J : Set (Fin N → ℝ)), ENNReal.ofReal (v y ^ (-(s - 1)⁻¹))) ^ (1 - 1 / s) :=
          ENNReal.lintegral_mul_norm_pow_le hv.ennreal_ofReal.aemeasurable.restrict
            (hv.pow_const _).ennreal_ofReal.aemeasurable.restrict (one_div_pos.2 hs0).le
            (sub_nonneg.2 ((div_le_one hs0).2 hs.le)) (by ring)
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (lintegral_mono_set hJP)
          (sub_nonneg.2 ((div_le_one hs0).2 hs.le)))
  have hpow : volume (J : Set (Fin N → ℝ)) ^ s ≤ ν J *
      (∫⁻ y in (P : Set (Fin N → ℝ)), ENNReal.ofReal (v y ^ (-(s - 1)⁻¹))) ^ (s - 1) := by
    rw [hνdef, withDensity_apply _ hJm]
    calc volume (J : Set (Fin N → ℝ)) ^ s
        ≤ ((∫⁻ y in (J : Set (Fin N → ℝ)), ENNReal.ofReal (v y)) ^ (1 / s) *
          (∫⁻ y in (P : Set (Fin N → ℝ)), ENNReal.ofReal (v y ^ (-(s - 1)⁻¹))) ^ (1 - 1 / s)) ^ s :=
          ENNReal.rpow_le_rpow hHolder hs0.le
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hs0.ne', ENNReal.rpow_one,
            show (1 - 1 / s) * s = s - 1 by field_simp]
  have hmain := div_rpow_le_of_rpow_le_mul hs (volume_box_ne_zero P) (volume_box_ne_top P)
    hP0 hPt hpow
  have hchar : ν P / volume (P : Set (Fin N → ℝ)) *
      ((∫⁻ y in (P : Set (Fin N → ℝ)), ENNReal.ofReal (v y ^ (-(s - 1)⁻¹))) /
        volume (P : Set (Fin N → ℝ))) ^ (s - 1) ≤ ENNReal.ofReal A := by
    have h := hA k P hP
    unfold Zygmund.Weighted.cubeAverage at h
    rw [hνdef, withDensity_apply _ (measurableSet_box_coe P)]
    exact h
  -- `|J| / |P| = 2^{-N}`.
  have hratio : volume (J : Set (Fin N → ℝ)) / volume (P : Set (Fin N → ℝ)) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℝ))) := by
    rw [volume_cube_eq D hJk, volume_cube_eq D hP, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
      ← div_pow]
    congr 1
    have h2 : (2 : ℝ) ^ (k - 1) / 2 ^ k = 2⁻¹ := by
      rw [zpow_sub_one₀ two_ne_zero]
      field_simp
    rw [h2, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have hlow : ENNReal.ofReal ((2 : ℝ) ^ (-((N : ℝ) * s))) ≤ ENNReal.ofReal A * (ν J / ν P) := by
    have h := hmain.trans (mul_le_mul' hchar le_rfl)
    rw [hratio, ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le,
      ← Real.rpow_mul (by norm_num)] at h
    convert h using 3
    ring
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ (-((N : ℝ) * s))) * ν P ≤ ENNReal.ofReal A * ν J := by
    have h := mul_le_mul' hlow (le_refl (ν P))
    rwa [mul_assoc, ENNReal.div_mul_cancel hP0 hPt] at h
  calc ENNReal.ofReal (A⁻¹ * (2 : ℝ) ^ (-((N : ℝ) * s))) * ν P
      = ENNReal.ofReal A⁻¹ * (ENNReal.ofReal ((2 : ℝ) ^ (-((N : ℝ) * s))) * ν P) := by
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hA0.le), mul_assoc]
    _ ≤ ENNReal.ofReal A⁻¹ * (ENNReal.ofReal A * ν J) := mul_le_mul' le_rfl h2
    _ = ν J := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hA0.le), inv_mul_cancel₀ hA0.ne',
          ENNReal.ofReal_one, one_mul]

/-- **The upper comparison** `ν(H) ≤ 2 (|H|/|P|)^{ε/(1+ε)} ν(P)` from the reverse Hölder
inequality. -/
theorem upperComparison_of_cubeAp (hv : Measurable v) (hv0 : ∀ y, 0 < v y) {s A : ℝ}
    (hs : 1 < s)
    (hA : ∀ k Q, Q ∈ D.cubes k →
      Zygmund.Weighted.cubeAverage volume Q (fun y => ENNReal.ofReal (v y)) *
        Zygmund.Weighted.cubeAverage volume Q
          (fun y => ENNReal.ofReal (v y ^ (-(s - 1)⁻¹))) ^ (s - 1) ≤ ENNReal.ofReal A)
    {ε : ℝ} (hε0 : 0 < ε) (hεN : ε ≤ reverseHolderExponent N s A) :
    UpperComparison (volume.withDensity fun y => ENNReal.ofReal (v y)) D 2 (ε / (1 + ε)) := by
  intro k P hP H hH hHP
  set ν := volume.withDensity fun y => ENNReal.ofReal (v y) with hνdef
  have ha0 : 0 < 1 + ε := by linarith
  have hu0 : 0 ≤ 1 / (1 + ε) := (one_div_pos.2 ha0).le
  have hu1 : 1 / (1 + ε) ≤ 1 := (div_le_one ha0).2 (by linarith)
  have ht : 1 - 1 / (1 + ε) = ε / (1 + ε) := by field_simp; ring
  have hut : 1 / (1 + ε) + ε / (1 + ε) = 1 := by field_simp
  have hP0 := withDensity_box_ne_zero hv hv0 P
  have hPt := withDensity_box_ne_top D hv hv0 hs hA hP
  have hV0 := volume_box_ne_zero P
  have hVt := volume_box_ne_top P
  have hRH := cubeAverage_rpow_le_of_gridAp D hP hv hv0 hs (fun k Q hQ _ => hA k Q hQ) hε0 hεN
  have hpow : ∀ y, ENNReal.ofReal (v y) ^ (1 + ε) = ENNReal.ofReal (v y ^ (1 + ε)) := fun y =>
    ENNReal.ofReal_rpow_of_nonneg (hv0 y).le ha0.le
  have hint : ∫⁻ y in (P : Set (Fin N → ℝ)), ENNReal.ofReal (v y ^ (1 + ε)) =
      volume (P : Set (Fin N → ℝ)) *
        Zygmund.Weighted.cubeAverage volume P (fun y => ENNReal.ofReal (v y ^ (1 + ε))) := by
    rw [Zygmund.Weighted.cubeAverage, ENNReal.mul_div_cancel hV0 hVt]
  have havg : Zygmund.Weighted.cubeAverage volume P (fun y => ENNReal.ofReal (v y)) =
      ν P / volume (P : Set (Fin N → ℝ)) := by
    rw [Zygmund.Weighted.cubeAverage, hνdef, withDensity_apply _ (measurableSet_box_coe P)]
  have hRH' : Zygmund.Weighted.cubeAverage volume P
      (fun y => ENNReal.ofReal (v y ^ (1 + ε))) ^ (1 / (1 + ε)) ≤
      2 ^ (1 / (1 + ε)) * Zygmund.Weighted.cubeAverage volume P
        (fun y => ENNReal.ofReal (v y)) := by
    calc _ ≤ (2 * Zygmund.Weighted.cubeAverage volume P
          (fun y => ENNReal.ofReal (v y)) ^ (1 + ε)) ^ (1 / (1 + ε)) :=
          ENNReal.rpow_le_rpow hRH hu0
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hu0, ← ENNReal.rpow_mul,
            mul_one_div_cancel ha0.ne', ENNReal.rpow_one]
  have hM : ν H ≤ volume (P : Set (Fin N → ℝ)) ^ (1 / (1 + ε)) *
      (2 ^ (1 / (1 + ε)) * (ν P / volume (P : Set (Fin N → ℝ)))) * volume H ^ (ε / (1 + ε)) := by
    rw [hνdef, withDensity_apply _ hH]
    calc ∫⁻ y in H, ENNReal.ofReal (v y)
        ≤ (∫⁻ y in H, ENNReal.ofReal (v y) ^ (1 + ε)) ^ (1 / (1 + ε)) *
            volume H ^ (1 - 1 / (1 + ε)) :=
          setLIntegral_le_rpow_mul_measure hv.ennreal_ofReal.aemeasurable (by linarith)
      _ ≤ (∫⁻ y in (P : Set (Fin N → ℝ)), ENNReal.ofReal (v y ^ (1 + ε))) ^ (1 / (1 + ε)) *
            volume H ^ (ε / (1 + ε)) := by
          simp only [hpow, ht]
          gcongr
      _ = volume (P : Set (Fin N → ℝ)) ^ (1 / (1 + ε)) *
            Zygmund.Weighted.cubeAverage volume P
              (fun y => ENNReal.ofReal (v y ^ (1 + ε))) ^ (1 / (1 + ε)) *
            volume H ^ (ε / (1 + ε)) := by
          rw [hint, ENNReal.mul_rpow_of_nonneg _ _ hu0]
      _ ≤ _ := by
          rw [← havg]
          gcongr
  have hdiv := div_le_of_le_rpow_mul hut (div_nonneg hε0.le ha0.le) hV0 hVt hP0 hPt hM
  have h2 : (2 : ℝ≥0∞) ^ (1 / (1 + ε)) ≤ ENNReal.ofReal 2 := by
    rw [ENNReal.ofReal_ofNat]
    calc (2 : ℝ≥0∞) ^ (1 / (1 + ε)) ≤ 2 ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hu1
      _ = 2 := ENNReal.rpow_one 2
  calc ν H = ν H / ν P * ν P := (ENNReal.div_mul_cancel hP0 hPt).symm
    _ ≤ 2 ^ (1 / (1 + ε)) * (volume H / volume (P : Set (Fin N → ℝ))) ^ (ε / (1 + ε)) * ν P :=
        mul_le_mul' hdiv le_rfl
    _ ≤ _ := by gcongr

end CubeDensity

open MeasureTheory in
/-- **Conditional density** (the signed conditional density). Almost every fibre of `w`
satisfies the dyadic `A_s` bound with constant `A`; the child bound follows from Hölder's
inequality and the upper comparison, with `B₀ = 2` and `δ = ε/(1+ε)`,
`ε = reverseHolderExponent (d₁ + ⋯ + d_m) s A`, from the reverse Hölder inequality. -/
theorem conditionalDensity {m : ℕ} (d : Fin m → ℕ) : ConditionalDensity d := by
  intro _ s hs A hA
  set ε := Zygmund.Weighted.reverseHolderExponent (∑ i, d i) s A with hεdef
  have hε0 : 0 < ε := Zygmund.Weighted.reverseHolderExponent_pos _ _
  refine ⟨2, ε / (1 + ε), by norm_num, by positivity, (div_le_one (by linarith)).2 (by linarith),
    ?_⟩
  intro w hw hchar D i
  obtain ⟨w', hw'm, hw'0, hw'e⟩ := Zygmund.Weighted.IsWeight.exists_measurable_pos_ae_eq hw
  have hchar' : Zygmund.Weighted.rectangularCharacteristic s w' ≤ ENNReal.ofReal A := by
    rwa [Zygmund.Weighted.rectangularCharacteristic_congr_ae s hw'e]
  have hgrid := (Zygmund.Weighted.gridCharacteristic_le_rectangularCharacteristic hw'0 D
    s).trans hchar'
  have hfib := fibreCharacteristic d D (fun x => ENNReal.ofReal (w' x)) hw'm.ennreal_ofReal
    (fun z => (ENNReal.ofReal_pos.2 (hw'0 z)).ne') (fun _ => ENNReal.ofReal_ne_top) s hs _ hgrid i
  filter_upwards [hfib, ae_fibreMeasure_eq hw'e.symm i] with x hx heq
  rw [heq]
  set v : (Fin (d i) → ℝ) → ℝ := fun y => w' (updateBlock x i y) with hvdef
  have hvm : Measurable v :=
    hw'm.comp ((continuous_updateBlock i).comp (Continuous.prodMk_right x)).measurable
  have hv0 : ∀ y, 0 < v y := fun y => hw'0 _
  have hA' : ∀ k Q, Q ∈ (D i).cubes k →
      Zygmund.Weighted.cubeAverage volume Q (fun y => ENNReal.ofReal (v y)) *
        Zygmund.Weighted.cubeAverage volume Q
          (fun y => ENNReal.ofReal (v y ^ (-(s - 1)⁻¹))) ^ (s - 1) ≤ ENNReal.ofReal A := by
    intro k Q hQ
    have h1 : Zygmund.Weighted.cubeAverage volume Q (fun y => ENNReal.ofReal (v y)) *
        Zygmund.Weighted.cubeAverage volume Q
          (Zygmund.Weighted.dualWeight s fun y => ENNReal.ofReal (v y)) ^ (s - 1) ≤
          ENNReal.ofReal A := by
      refine le_trans ?_ hx
      unfold Zygmund.Weighted.cubeCharacteristic
      exact le_iSup_of_le k (le_iSup₂_of_le Q hQ le_rfl)
    have hdual : (Zygmund.Weighted.dualWeight s fun y => ENNReal.ofReal (v y)) =
        fun y => ENNReal.ofReal (v y ^ (-(s - 1)⁻¹)) :=
      funext fun y => ENNReal.ofReal_rpow_of_pos (hv0 y)
    rwa [hdual] at h1
  have hεi : ε ≤ Zygmund.Weighted.reverseHolderExponent (d i) s A :=
    Zygmund.Weighted.reverseHolderExponent_anti
      (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)) s A
  exact ⟨lowerChildComparison_of_cubeAp (D i) hvm hv0 hs hA hA',
    upperComparison_of_cubeAp (D i) hvm hv0 hs hA' hε0 hεi⟩

end Zygmund.DyadicFamilies.LabelCounting
