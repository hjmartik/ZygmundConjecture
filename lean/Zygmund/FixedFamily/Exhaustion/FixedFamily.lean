module

public import Zygmund.FixedFamily.HalfOpen.RectangleFamilies
public import Zygmund.FixedFamily.HalfOpen.EndpointStrong
public import Zygmund.FixedFamily.HalfOpen.Moments
public import Zygmund.FixedFamily.HalfOpen.SparseMoments
public import Zygmund.FixedFamily.HalfOpen.StrongConverse
public import Zygmund.FixedFamily.HalfOpen.EndpointConverse
public import Zygmund.FixedFamily.OptimalExponents
public import Zygmund.Counting.FiniteFamilies.FixedFamily
public import Zygmund.FixedFamily.Exhaustion.StrongRange
public import Zygmund.FixedFamily.Exhaustion.Measurability
public import Zygmund.FixedFamily.Exhaustion.SparseLimits

/-!
# Fixed-family estimates for countable and open families

The estimates hold for a locally finite Borel measure `μ` on `Point d` and a countable family
of measurable rectangles or an arbitrary family of open rectangles:

* **Exact `p ≥ 2` and `1 < p < ∞` strong range (the strong estimate with power growth in p′):** Testing `1_{S R}` on any
  positive finite-measure member forces `‖M_{E,μ}‖_{2→2} ≥ 1` (otherwise `M_{E,μ} = 0`), so
  `StrongRange.strongBound_rpow_of_two_le` upgrades an `L²(μ)` bound `A` to `L^p(μ)` (`p ≥ 2`)
  with the exact constant `A`, and upgrades `1 < p ≤ 2` `StrongEstimate` to full-range
  `FullStrongEstimate` (`1 < p < ∞`) with exact linear constant dependence. For countable
  coordinate-box families (`rectangle R`, lower-open and upper-closed), `maximalBound_of_two_exact`
  reuses `LabelCounting.maximalBound_of_two`.
* **Endpoint to full-range strong `L^p` (the passage from the endpoint to strong L^p):** Combines the
  `1 < p ≤ 2` estimate with `StrongRange.strongBound_all_p_of_rpow_const` to retain the exact
  constant `C_α A^{1/p} (p')^{α+1}` across all `1 < p < ∞`.
* **Strong `L^p` to sparse overlap (the passage from strong L^p to sparse overlap):** Proves the moment estimate
  `‖η h_G‖_{L^q(μ)} ≤ B q^β μ(sh(G))^{1/q}` for all `1 ≤ q < ∞` (duality for `q > 1` using
  `FullStrongEstimate`, and `q ↓ 1` for `q = 1`) together with the sharp exponential estimate
  `c = ½ (e B)^{-1/β}`, factor `e + 1`, passing from finite subfamilies to arbitrary countable
  measurable or open `η`-sparse families `G ⊆ E` (including infinite shadows) via `SparseLimits`,
  plus a separate countable coordinate-box (`rectangle`) export.
* **Halo bound and converses (the fixed-family halo bound, the passage from sparse overlap to strong L^p,
  the passage from sparse overlap to the endpoint):** Full-range (`1 < p < ∞`) strong bounds from finite
  `1/2`-sparse moments with exact linear dependence on `B`, and endpoint bounds from finite
  `1/2`-sparse exponential overlap, for countable measurable, arbitrary open, `DyadicOrOpenFamily`,
  and `CountableOrOpenRectangles` families.
* **Equivalence of finite and general sparse estimates and optimal exponents:** Proves that
  `HalfSparseExponential` (finite `1/2`-sparse) is equivalent to `GeneralHalfSparseExponential`
  (all `1/2`-sparse subfamilies) and `strongPowers = fullStrongPowers`, yielding
  `α ≤ β = γ ≤ α + 1` on `endpointPowers`, `fullStrongPowers`, and `generalExponentialPowers`
  for any countable measurable or arbitrary open family with finite-measure members.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.DyadicFamilies.HalfOpen.Exhaustion.FixedFamily

open Zygmund.RectangleGeometry
open Zygmund.Endpoint.Specification
open Zygmund.Weighted
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Measurability
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.SparseLimits

noncomputable section

/-! ## General sparse and full-range exponent definitions -/

/-- The sparse exponential overlap bound with power `1/γ` tested on every
`1/2`-sparse subfamily `G ⊆ E` (finite, countable, or open, including infinite shadows). -/
@[expose] public def GeneralHalfSparseExponential {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (γ c C : ℝ) : Prop :=
  ∀ G ⊆ E, SetSparse μ S (1 / 2) G →
    ∫⁻ x in setShadow S G, exp (ENNReal.ofReal c * setOverlap S G x ^ (1 / γ)) ∂μ ≤
      ENNReal.ofReal C * μ (setShadow S G)

/-- The powers `β ≥ 0` for which the full-range (`1 < p < ∞`) strong bound with growth `(p')^β`
holds with some constant. -/
@[expose] public def fullStrongPowers {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) : Set ℝ :=
  {β | 0 ≤ β ∧ ∃ C : ℝ, FullStrongEstimate μ S E β C}

/-- The numbers `γ > 0` for which the sparse exponential overlap bound holds with power `1/γ` and some
constants `c > 0` and `C` on every `1/2`-sparse subfamily `G ⊆ E`. -/
@[expose] public def generalExponentialPowers {m : ℕ} {d : Fin m → ℕ}
    (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) : Set ℝ :=
  {γ | 0 < γ ∧ ∃ c C : ℝ, 0 < c ∧ GeneralHalfSparseExponential μ S E γ c C}

/-! ## Exact `p ≥ 2` and `1 < p < ∞` strong bounds (the strong estimate with power growth in p′) -/

/-- If every member of `E` is `μ`-null, then `M_{E,μ} f = 0` everywhere. -/
public theorem setAverageMaximal_eq_zero_of_forall_measure_eq_zero {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hnull : ∀ R ∈ E, μ (S R) = 0) (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal μ S E f x = 0 := by
  unfold setAverageMaximal
  simp only [ENNReal.iSup_eq_zero]
  intro R hR _
  rw [Measure.restrict_eq_zero.2 (hnull R hR), lintegral_zero_measure, ENNReal.zero_div]

/-- Testing `1_{S R}` on a measurable member `R ∈ E` of positive finite `μ`-measure forces
any `L²(μ)` bound `A` of `M_{E,μ}` to satisfy `1 ≤ A`; otherwise every member is `μ`-null. -/
public theorem one_le_of_strongBound_two {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤)
    {A : ℝ} (h2 : StrongBound μ S E 2 A) :
    (∀ R ∈ E, μ (S R) = 0) ∨ 1 ≤ A := by
  by_cases hnull : ∀ R ∈ E, μ (S R) = 0
  · exact Or.inl hnull
  · right
    push Not at hnull
    obtain ⟨R, hRE, hR0⟩ := hnull
    have hSm : MeasurableSet (S R) := (hE R hRE).1
    have hSfin : μ (S R) ≠ ⊤ := (hE R hRE).2
    let f : Point d → ℝ := (S R).indicator (fun _ => (1 : ℝ))
    have hf : AEMeasurable f μ := (measurable_const.indicator hSm).aemeasurable
    have havg : (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R) = 1 := by
      have hint : ∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ = μ (S R) := by
        calc ∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ
            = ∫⁻ _ in S R, (1 : ℝ≥0∞) ∂μ :=
              setLIntegral_congr_fun hSm fun y hy => by simp [f, indicator_of_mem hy]
          _ = μ (S R) := by rw [lintegral_one, Measure.restrict_apply_univ]
      rw [hint, ENNReal.div_self hR0 hSfin]
    have hpt : ∀ x, ‖f x‖ₑ ≤ setAverageMaximal μ S E f x := by
      intro x
      rw [Real.eNorm_eq_ofReal_abs]
      by_cases hx : x ∈ S R
      · simp only [f, indicator_of_mem hx, abs_one, ENNReal.ofReal_one]
        rw [← havg]
        exact le_iSup₂_of_le R hRE (le_iSup_of_le hx le_rfl)
      · simp only [f, indicator_of_notMem hx, abs_zero, ENNReal.ofReal_zero]
        exact bot_le
    have hfnorm : eLpNorm f (ENNReal.ofReal 2) μ = μ (S R) ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
        hf.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      have hsq : (fun x => ‖f x‖ₑ ^ (2 : ℝ)) = (S R).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext x
        rw [Real.eNorm_eq_ofReal_abs]
        by_cases hx : x ∈ S R
        · simp [f, indicator_of_mem hx]
        · simp [f, indicator_of_notMem hx]
      rw [hsq, lintegral_indicator_const hSm, one_mul]
    have h2f := h2 f hf
    rw [hfnorm] at h2f
    have hpos : (0 : ℝ≥0∞) < μ (S R) ^ (1 / (2 : ℝ)) :=
      ENNReal.rpow_pos (pos_iff_ne_zero.2 hR0) hSfin
    have hntop : μ (S R) ^ (1 / (2 : ℝ)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hSfin
    have hM_aesm : AEStronglyMeasurable (setAverageMaximal μ S E f) μ :=
      aestronglyMeasurable_of_eLpNorm_ne_top
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hntop) h2f)
    have hle : eLpNorm f (ENNReal.ofReal 2) μ ≤
        eLpNorm (setAverageMaximal μ S E f) (ENNReal.ofReal 2) μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
        hf.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top hM_aesm,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
      refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
      rw [eNorm_eq_self]
      exact ENNReal.rpow_le_rpow (hpt x) (by norm_num)
    rw [hfnorm] at hle
    have hmul : (1 : ℝ≥0∞) * μ (S R) ^ (1 / (2 : ℝ)) ≤
        ENNReal.ofReal A * μ (S R) ^ (1 / (2 : ℝ)) := by
      rw [one_mul]
      exact hle.trans h2f
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal A :=
      (ENNReal.mul_le_mul_iff_left hpos.ne' hntop).1 hmul
    by_contra hlt
    push Not at hlt
    rcases le_or_gt 0 A with hA0 | hA0
    · rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hA0] at h1
      linarith
    · rw [ENNReal.ofReal_of_nonpos hA0.le] at h1
      exact not_le_of_gt zero_lt_one h1

/-- For a family of measurable sets of finite `μ`-measure, an `L²(μ)` bound `A` yields the
exact bound `A` on `L^p(μ)` for every `p ≥ 2` (the strong estimate with power growth in p′). -/
public theorem strongBound_of_two_le {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤)
    {p A : ℝ} (hp : 2 ≤ p) (h2 : StrongBound μ S E 2 A) :
    StrongBound μ S E p A := by
  rcases one_le_of_strongBound_two hE h2 with hnull | hA1
  · intro f _
    have hz : setAverageMaximal μ S E f = 0 :=
      funext fun x => setAverageMaximal_eq_zero_of_forall_measure_eq_zero hnull f x
    rw [hz, eLpNorm_zero]
    exact bot_le
  · have hA0 : 0 ≤ A := by linarith
    refine strongBound_const_mono ?_ (strongBound_rpow_of_two_le hp hA0 h2)
    calc A ^ (2 / p) ≤ A ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA1 (by rw [div_le_one (by linarith)]; exact hp)
      _ = A := Real.rpow_one A

/-- Locally finite Borel-measure form of the strong estimate with power growth in p′ for an arbitrary family of open
rectangles `interior (rectangle R)`. -/
public theorem strongBound_of_two_le_open {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ] (E : Set (Rectangle d))
    {p A : ℝ} (hp : 2 ≤ p)
    (h2 : StrongBound μ (fun R => interior (rectangle R)) E 2 A) :
    StrongBound μ (fun R => interior (rectangle R)) E p A := by
  exact strongBound_of_two_le
    (fun R _ => ⟨isOpen_interior.measurableSet,
      ((measure_mono (interior_subset.trans (rectangle_subset_Icc R))).trans_lt
        isCompact_Icc.measure_lt_top).ne⟩) hp h2

/-- Locally finite Borel-measure form of the strong estimate with power growth in p′ for any family satisfying
`CountableOrOpenRectangles`. -/
public theorem strongBound_of_two_le_countableOrOpen {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (h : CountableOrOpenRectangles S E) {p A : ℝ} (hp : 2 ≤ p)
    (h2 : StrongBound μ S E 2 A) :
    StrongBound μ S E p A := by
  exact strongBound_of_two_le (h.measureData μ).1 hp h2

/-- Extending a `1 < p ≤ 2` strong estimate with power `β ≥ 0` and constant `B ≥ 0` to all
`1 < p < ∞`, retaining exact linear constant `2^β B`. -/
public theorem fullStrongEstimate_of_strongEstimate {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤)
    {β B : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B) (h : StrongEstimate μ S E β B) :
    FullStrongEstimate μ S E β (2 ^ β * B) := by
  intro p hp
  have h2β : (1 : ℝ) ≤ 2 ^ β := Real.one_le_rpow (by norm_num) hβ
  have hpp : 1 ≤ (p / (p - 1)) ^ β :=
    Real.one_le_rpow ((one_le_div (by linarith)).2 (by linarith)) hβ
  rcases le_or_gt p 2 with hp2 | hp2
  · refine strongBound_const_mono ?_ (h p hp hp2)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB h2β) (le_trans zero_le_one hpp)
  · have h2 := h 2 (by norm_num) le_rfl
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num] at h2
    refine strongBound_const_mono ?_ (strongBound_of_two_le hE hp2.le h2)
    rw [mul_comm (2 ^ β) B]
    exact le_mul_of_one_le_right (mul_nonneg hB (by positivity)) hpp

/-- A full-range (`1 < p < ∞`) strong estimate restricts to `1 < p ≤ 2`. -/
public theorem strongEstimate_of_fullStrongEstimate {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    {β B : ℝ} (h : FullStrongEstimate μ S E β B) :
    StrongEstimate μ S E β B := by
  exact fun p hp _ => h p hp

/-- Increasing the constant preserves a full-range strong estimate. -/
public theorem fullStrongEstimate_const_mono {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    {β B B' : ℝ} (hB : B ≤ B') (h : FullStrongEstimate μ S E β B) :
    FullStrongEstimate μ S E β B' := by
  intro p hp
  have hpow : 0 ≤ (p / (p - 1)) ^ β := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) β
  exact strongBound_const_mono (mul_le_mul_of_nonneg_right hB hpow) (h p hp)

/-- Coordinate-box (`rectangle R`, lower-open and upper-closed) `L²(μ)`-to-`L^p(μ)` transfer
(`p > 2`) reusing `LabelCounting.maximalBound_of_two` and preserving the exact constant `L`. -/
public theorem maximalBound_of_two_exact {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} (hμR : ∀ R : Rectangle d, μ (rectangle R) ≠ ⊤)
    {E : Set (Rectangle d)} (hE : E.Countable) {L : ℝ} (h2 : MaximalBound μ E 2 L)
    {p : ℝ} (hp : 2 < p) :
    MaximalBound μ E p L := by
  have h2' : StrongBound μ rectangle E 2 L := strongBound_rectangle_iff_maximalBound.2 h2
  rcases one_le_of_strongBound_two (fun R _ => ⟨measurableSet_rectangle R, hμR R⟩) h2' with
      hnull | hL1
  · intro f _
    have hz : measureMaximal μ E f = 0 :=
      funext fun x => setAverageMaximal_eq_zero_of_forall_measure_eq_zero hnull f x
    rw [hz, eLpNorm_zero]
    exact bot_le
  · have h := LabelCounting.maximalBound_of_two hμR hE h2 hp
    rwa [max_eq_left hL1] at h

/-- Extending a `1 < p ≤ 2` coordinate-box (`rectangle`) maximal estimate to all `1 < p < ∞`
with exact linear constant `2^β B`, reusing `LabelCounting.maximalBound_of_two`. -/
public theorem maximalBound_all_p_of_le_two {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} (hμR : ∀ R : Rectangle d, μ (rectangle R) ≠ ⊤)
    {E : Set (Rectangle d)} (hE : E.Countable)
    {β B : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (h : ∀ p : ℝ, 1 < p → p ≤ 2 → MaximalBound μ E p (B * (p / (p - 1)) ^ β)) :
    ∀ p : ℝ, 1 < p → MaximalBound μ E p ((2 ^ β * B) * (p / (p - 1)) ^ β) := by
  intro p hp
  have h2β : (1 : ℝ) ≤ 2 ^ β := Real.one_le_rpow (by norm_num) hβ
  have hpp : 1 ≤ (p / (p - 1)) ^ β :=
    Real.one_le_rpow ((one_le_div (by linarith)).2 (by linarith)) hβ
  rcases le_or_gt p 2 with hp2 | hp2
  · refine LabelCounting.maximalBound_const_mono ?_ (h p hp hp2)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB h2β) (le_trans zero_le_one hpp)
  · have h2 := h 2 (by norm_num) le_rfl
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num] at h2
    refine LabelCounting.maximalBound_const_mono ?_ (maximalBound_of_two_exact hμR hE h2 hp2)
    rw [mul_comm (2 ^ β) B]
    exact le_mul_of_one_le_right (mul_nonneg hB (by positivity)) hpp

/-! ## The passage from the endpoint to strong L^p over `1 < p < ∞` -/

/-- **Endpoint to full-range strong `L^p`** (the passage from the endpoint to strong L^p): an endpoint
estimate with power `α ≥ 0` and constant `A ≥ 0` yields `‖M_{E,μ} f‖_p ≤ C_α A^{1/p} (p')^{α+1} ‖f‖_p`
for every `1 < p < ∞`, with `C_α` depending only on `α`. -/
public theorem fixedEndpointStrong_all_p {α : ℝ} (hα : 0 ≤ α) :
    ∃ Cα : ℝ, ∀ A : ℝ, 0 ≤ A →
      ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
        (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
        (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
        FiniteExhaustion μ S E →
        EndpointEstimate μ S E α A →
        ∀ p : ℝ, 1 < p →
          StrongBound μ S E p (Cα * A ^ (1 / p) * (p / (p - 1)) ^ (α + 1)) := by
  obtain ⟨C₀, hC₀⟩ := fixedEndpointStrongPower α hα
  refine ⟨max C₀ 1 * 2 ^ (α + 1), fun A hA m d μ inst S E hE hex hend => ?_⟩
  have hle2 : ∀ p : ℝ, 1 < p → p ≤ 2 →
      StrongBound μ S E p (max C₀ 1 * A ^ (1 / p) * (p / (p - 1)) ^ (α + 1)) := fun p hp hp2 =>
    strongBound_const_mono
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (Real.rpow_nonneg hA _))
        (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _))
      (hC₀ A hA m d μ S E inst hE hex hend p hp hp2)
  exact strongBound_all_p_of_rpow_const (by linarith) (le_max_right C₀ 1) hA hle2

/-- The passage from the endpoint to strong L^p over `1 < p < ∞` for any countable family of
measurable finite-measure sets or arbitrary family of open finite-measure sets under a locally
finite Borel measure. -/
public theorem fixedEndpointStrong_all_p_countable_or_isOpen {α : ℝ} (hα : 0 ≤ α) :
    ∃ Cα : ℝ, ∀ A : ℝ, 0 ≤ A →
      ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
        (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
        ((E.Countable ∧ ∀ R ∈ E, MeasurableSet (S R)) ∨ (∀ R ∈ E, IsOpen (S R))) →
        (∀ R ∈ E, μ (S R) ≠ ⊤) →
        EndpointEstimate μ S E α A →
        ∀ p : ℝ, 1 < p →
          StrongBound μ S E p (Cα * A ^ (1 / p) * (p / (p - 1)) ^ (α + 1)) := by
  obtain ⟨Cα, hCα⟩ := fixedEndpointStrong_all_p hα
  refine ⟨Cα, fun A hA m d μ inst S E hE hfin => ?_⟩
  have hmeas : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤ := fun R hR =>
    ⟨hE.elim (fun h => h.2 R hR) (fun h => (h R hR).measurableSet), hfin R hR⟩
  exact hCα A hA m d μ S E hmeas (finiteExhaustion_of_countable_or_isOpen μ (hE.imp And.left id))

/-- The passage from the endpoint to strong L^p over `1 < p < ∞` for dyadic or open rectangle
families (`DyadicOrOpenFamily`) and locally finite Borel measures. -/
public theorem fixedEndpointStrong_all_p_dyadicOrOpenFamily {α : ℝ} (hα : 0 ≤ α) :
    ∃ Cα : ℝ, ∀ A : ℝ, 0 ≤ A →
      ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
        (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
        DyadicOrOpenFamily S E →
        EndpointEstimate μ S E α A →
        ∀ p : ℝ, 1 < p →
          StrongBound μ S E p (Cα * A ^ (1 / p) * (p / (p - 1)) ^ (α + 1)) := by
  obtain ⟨Cα, hCα⟩ := fixedEndpointStrong_all_p hα
  refine ⟨Cα, fun A hA m d μ inst S E hsrc => ?_⟩
  obtain ⟨hE, hex⟩ := dyadicOrOpenFamilyData m d μ S E inst hsrc
  exact hCα A hA m d μ S E hE hex

/-- The passage from the endpoint to strong L^p over `1 < p < ∞` for `CountableOrOpenRectangles`
families and locally finite Borel measures. -/
public theorem fixedEndpointStrong_all_p_countableOrOpen {α : ℝ} (hα : 0 ≤ α) :
    ∃ Cα : ℝ, ∀ A : ℝ, 0 ≤ A →
      ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
        (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
        CountableOrOpenRectangles S E →
        EndpointEstimate μ S E α A →
        ∀ p : ℝ, 1 < p →
          StrongBound μ S E p (Cα * A ^ (1 / p) * (p / (p - 1)) ^ (α + 1)) := by
  obtain ⟨Cα, hCα⟩ := fixedEndpointStrong_all_p hα
  refine ⟨Cα, fun A hA m d μ inst S E h => ?_⟩
  obtain ⟨hE, hex⟩ := h.measureData μ
  exact hCα A hA m d μ S E hE hex

/-! ## The passage from strong L^p to sparse overlap for `1 ≤ q < ∞` and countable/open families -/

/-- Any subfamily of an `η`-sparse family is `η`-sparse with the same disjoint pieces. -/
public theorem setSparse_mono {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {eta : ℝ} {F G : Set (Rectangle d)} (hsp : SetSparse μ S eta G) (hFG : F ⊆ G) :
    SetSparse μ S eta F := by
  rcases hsp with ⟨E, hE, hdisj⟩
  exact ⟨E, fun R hR => hE R (hFG hR), hdisj.mono hFG⟩

/-- Duality step of the passage from strong L^p to sparse overlap for finite `η`-sparse `G ⊆ E` and all `1 < q < ∞`
from the full-range strong estimate `FullStrongEstimate μ S E β B`. -/
public theorem sparse_moment_finite_of_fullStrongEstimate_gt_one {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E G : Set (Rectangle d)}
    {β B eta q : ℝ} (hB : 0 ≤ B) (hstrong : FullStrongEstimate μ S E β B)
    (hGE : G ⊆ E) (hG : G.Finite) (hS : ∀ R ∈ G, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤)
    (hsp : SetSparse μ S eta G) (hq : 1 < q) :
    eLpNorm (fun x => ENNReal.ofReal eta * setOverlap S G x) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q) := by
  have _ := hB
  have hq0 : 0 < q := by linarith
  set p : ℝ := q / (q - 1) with hpdef
  have hpq : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq
  have hp0 : 0 < p := div_pos hq0 (by linarith)
  have hp1 : 1 < p := by
    rw [hpdef, lt_div_iff₀ (by linarith)]
    linarith
  have hpp : p / (p - 1) = q := by
    rw [hpdef]
    field_simp
    ring
  have hexp1 : 1 / p + 1 / q = 1 := by
    rw [hpdef]
    field_simp
    ring
  have := hG.to_subtype
  have hsh : MeasurableSet (setShadow S G) :=
    MeasurableSet.iUnion fun R : G => (hS R.1 R.2).1
  have hshfin : μ (setShadow S G) ≠ ⊤ :=
    (measure_setShadow_lt_top hG fun R hR => (hS R hR).2).ne
  set H : Point d → ℝ≥0∞ := fun x => ENNReal.ofReal eta * setOverlap S G x with hHdef
  have hH : Measurable H := (measurable_setOverlap hG fun R hR => (hS R hR).1).const_mul _
  have hHfin : ∀ x, H x ≠ ⊤ := fun x => ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top (Nat.card G)))
    (mul_le_mul' le_rfl (setOverlap_le_card hG x))
  have hHq_le : ∀ x, H x ^ q ≤ (setShadow S G).indicator
      (fun _ => (ENNReal.ofReal eta * Nat.card G) ^ q) x := by
    intro x
    by_cases hx : x ∈ setShadow S G
    · rw [indicator_of_mem hx]
      exact ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (setOverlap_le_card hG x)) hq0.le
    · rw [indicator_of_notMem hx, hHdef]
      simp only [setOverlap_eq_zero_of_notMem hx, mul_zero, ENNReal.zero_rpow_of_pos hq0,
        le_refl]
  have hIfin : ∫⁻ x, H x ^ q ∂μ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hHq_le)
    rw [lintegral_indicator_const hsh]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _))) hshfin
  set g : Point d → ℝ := fun x => (H x ^ (q - 1)).toReal with hgdef
  have hg : Measurable g := (hH.pow_const _).ennreal_toReal
  have hgabs : ∀ x, ENNReal.ofReal |g x| = H x ^ (q - 1) := fun x => by
    rw [hgdef, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by linarith) (hHfin x))]
  have hI : ∫⁻ x, H x ^ q ∂μ = ∫⁻ x, H x * ENNReal.ofReal |g x| ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [hgabs]
    rcases eq_or_ne (H x) 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_pos hq0, zero_mul]
    · conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [ENNReal.rpow_add _ _ h0 (hHfin x), ENNReal.rpow_one]
  have hgnorm : eLpNorm g (ENNReal.ofReal p) μ = (∫⁻ x, H x ^ q ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, hgabs, ← ENNReal.rpow_mul]
    congr 1
    rw [hpdef]
    field_simp
  have hSB := hstrong p hp1 g hg.aemeasurable
  rw [hpp, hgnorm] at hSB
  have hMg : AEStronglyMeasurable (setAverageMaximal μ S E g) μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hIfin)) hSB)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hMg,
    ENNReal.toReal_ofReal hp0.le] at hSB
  simp only [eNorm_eq_self] at hSB
  have hHold : ∫⁻ x in setShadow S G, setAverageMaximal μ S E g x ∂μ ≤
      μ (setShadow S G) ^ (1 / q) * (∫⁻ x, setAverageMaximal μ S E g x ^ p ∂μ) ^ (1 / p) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (setShadow S G)) hpq
      (f := fun _ => 1) (g := setAverageMaximal μ S E g) aemeasurable_const
      hMg.aemeasurable.restrict
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
      Measure.restrict_apply_univ] at h
    exact h.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
      (lintegral_mono' Measure.restrict_le_self le_rfl) (by positivity)))
  have key : ∫⁻ x, H x ^ q ∂μ ≤ μ (setShadow S G) ^ (1 / q) *
      (ENNReal.ofReal (B * q ^ β) * (∫⁻ x, H x ^ q ∂μ) ^ (1 / p)) :=
    calc ∫⁻ x, H x ^ q ∂μ = ∫⁻ x, H x * ENNReal.ofReal |g x| ∂μ := hI
      _ ≤ ∫⁻ x in setShadow S G, setAverageMaximal μ S E g x ∂μ :=
          lintegral_mul_setOverlap_le hGE hG hS hsp hg
      _ ≤ μ (setShadow S G) ^ (1 / q) * (∫⁻ x, setAverageMaximal μ S E g x ^ p ∂μ) ^ (1 / p) :=
          hHold
      _ ≤ _ := mul_le_mul' le_rfl hSB
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
    hH.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  simp only [eNorm_eq_self]
  rcases eq_or_ne (∫⁻ x, H x ^ q ∂μ) 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact bot_le
  have hIp0 : (∫⁻ x, H x ^ q ∂μ) ^ (1 / p) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hIfin).ne'
  have hIpt : (∫⁻ x, H x ^ q ∂μ) ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hIfin
  refine (ENNReal.mul_le_mul_iff_right hIp0 hIpt).1 ?_
  calc (∫⁻ x, H x ^ q ∂μ) ^ (1 / p) * (∫⁻ x, H x ^ q ∂μ) ^ (1 / q)
      = ∫⁻ x, H x ^ q ∂μ := by
        rw [← ENNReal.rpow_add _ _ h0 hIfin, hexp1, ENNReal.rpow_one]
    _ ≤ _ := key
    _ = (∫⁻ x, H x ^ q ∂μ) ^ (1 / p) *
          (ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)) := by ring

/-- Finite-family moment estimate of the passage from strong L^p to sparse overlap for all `1 ≤ q < ∞`, obtained
for `q > 1` by duality and for `q = 1` by letting `q ↓ 1`. -/
public theorem sparse_moment_finite_of_fullStrongEstimate {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E G : Set (Rectangle d)}
    {β B eta q : ℝ} (hβ : 0 < β) (hB : 0 < B) (hstrong : FullStrongEstimate μ S E β B)
    (hGE : G ⊆ E) (hG : G.Finite) (hS : ∀ R ∈ G, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤)
    (hsp : SetSparse μ S eta G) (hq : 1 ≤ q) :
    eLpNorm (fun x => ENNReal.ofReal eta * setOverlap S G x) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q) := by
  rcases hq.eq_or_lt with rfl | hq1
  · have := hG.to_subtype
    set H : Point d → ℝ≥0∞ := fun x => ENNReal.ofReal eta * setOverlap S G x with hHdef
    have hH : Measurable H := (measurable_setOverlap hG fun R hR => (hS R hR).1).const_mul _
    have hsh : MeasurableSet (setShadow S G) :=
      MeasurableSet.iUnion fun R : G => (hS R.1 R.2).1
    have hshfin : μ (setShadow S G) ≠ ⊤ :=
      (measure_setShadow_lt_top hG fun R hR => (hS R hR).2).ne
    have h1ne0 : ENNReal.ofReal (1 : ℝ) ≠ 0 := by rw [ENNReal.ofReal_one]; exact one_ne_zero
    rw [Real.one_rpow, mul_one, div_one, ENNReal.rpow_one,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal h1ne0 ENNReal.ofReal_ne_top
        hH.aestronglyMeasurable, ENNReal.toReal_ofReal zero_le_one]
    simp only [eNorm_eq_self, ENNReal.rpow_one, div_one]
    rcases eq_or_ne (μ (setShadow S G)) 0 with hsh0 | hsh0
    · have hH0 : H =ᵐ[μ] 0 := by
        filter_upwards [setOverlap_ae_zero_of_measure_shadow_eq_zero hsh0] with x hx
        simp only [hHdef, Pi.zero_apply, hx, mul_zero]
      rw [lintegral_congr_ae hH0]
      simp only [Pi.zero_apply, lintegral_zero]
      exact bot_le
    have hbound : ∀ q : ℝ, 1 < q →
        ∫⁻ x, H x ∂μ ≤ ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) := by
      intro q hq1
      have hq0 : 0 < q := by linarith
      set p : ℝ := q / (q - 1) with hpdef
      have hpq : q.HolderConjugate p := Real.HolderConjugate.conjExponent hq1
      have hexp : 1 / q + 1 / p = 1 := by
        rw [hpdef]; field_simp; ring
      have hsupp : ∫⁻ x, H x ∂μ = ∫⁻ x in setShadow S G, H x ∂μ := by
        rw [← lintegral_indicator hsh]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ setShadow S G
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          simp only [hHdef, setOverlap_eq_zero_of_notMem hx, mul_zero]
      have hHold : ∫⁻ x in setShadow S G, H x ∂μ ≤
          (∫⁻ x, H x ^ q ∂μ) ^ (1 / q) * μ (setShadow S G) ^ (1 / p) := by
        have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (setShadow S G)) hpq
          (f := H) (g := fun _ => 1) hH.aemeasurable.restrict aemeasurable_const
        simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
          Measure.restrict_apply_univ] at h
        exact h.trans (mul_le_mul'
          (ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by positivity))
          le_rfl)
      have hmom := sparse_moment_finite_of_fullStrongEstimate_gt_one hB.le hstrong hGE hG hS hsp
        hq1
      change eLpNorm H (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q) at hmom
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
        hH.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at hmom
      simp only [eNorm_eq_self] at hmom
      calc ∫⁻ x, H x ∂μ = ∫⁻ x in setShadow S G, H x ∂μ := hsupp
        _ ≤ (∫⁻ x, H x ^ q ∂μ) ^ (1 / q) * μ (setShadow S G) ^ (1 / p) := hHold
        _ ≤ (ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)) *
              μ (setShadow S G) ^ (1 / p) := mul_le_mul' hmom le_rfl
        _ = ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) := by
            rw [mul_assoc, ← ENNReal.rpow_add _ _ hsh0 hshfin, hexp, ENNReal.rpow_one]
    have hIfin : ∫⁻ x, H x ∂μ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hshfin)
        (hbound 2 (by norm_num))
    set I : ℝ := (∫⁻ x, H x ∂μ).toReal
    set M : ℝ := (μ (setShadow S G)).toReal
    have hIeq : ∫⁻ x, H x ∂μ = ENNReal.ofReal I := (ENNReal.ofReal_toReal hIfin).symm
    have hMeq : μ (setShadow S G) = ENNReal.ofReal M := (ENNReal.ofReal_toReal hshfin).symm
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    have hMpos : 0 < M := lt_of_le_of_ne hM0 fun h =>
      hsh0 (by rw [hMeq, ← h, ENNReal.ofReal_zero])
    rw [hIeq, hMeq, ← ENNReal.ofReal_mul hB.le]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε => ?_)
    set δ : ℝ := ε / (B * M) with hδdef
    have hδ : 0 < δ := by positivity
    set q : ℝ := (1 + δ) ^ (1 / β) with hqdef
    have hq1 : 1 < q := by
      rw [hqdef, Real.rpow_def_of_pos (by linarith), Real.one_lt_exp_iff]
      exact mul_pos (Real.log_pos (by linarith)) (one_div_pos.2 hβ)
    have hqβ : q ^ β = 1 + δ := by
      rw [hqdef, one_div, Real.rpow_inv_rpow (by linarith) hβ.ne']
    have hle := hbound q hq1
    rw [hqβ, hIeq, hMeq, ← ENNReal.ofReal_mul (by positivity)] at hle
    have hle' : I ≤ B * (1 + δ) * M :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
    have hcalc : B * (1 + δ) * M = B * M + ε := by
      calc B * (1 + δ) * M = B * M + δ * (B * M) := by ring
        _ = B * M + ε := by rw [hδdef, div_mul_cancel₀ _ (mul_pos hB hMpos).ne']
    linarith
  · exact sparse_moment_finite_of_fullStrongEstimate_gt_one hB.le hstrong hGE hG hS hsp hq1

/-- Finite-family exponential estimate of the passage from strong L^p to sparse overlap with explicit constants
`c = ½ (e B)^{-1/β}` and `e + 1`, via the moments and exponential integrability (1). -/
public theorem sparse_exponential_finite_of_fullStrongEstimate {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E G : Set (Rectangle d)}
    {β B eta : ℝ} (hβ : 0 < β) (hB : 0 < B) (hstrong : FullStrongEstimate μ S E β B)
    (hGE : G ⊆ E) (hG : G.Finite) (hS : ∀ R ∈ G, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤)
    (hsp : SetSparse μ S eta G) :
    ∫⁻ x in setShadow S G,
        exp (ENNReal.ofReal (1 / 2 * (Real.exp 1 * B) ^ (-1 / β)) *
          (ENNReal.ofReal eta * setOverlap S G x) ^ (1 / β)) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 + 1) * μ (setShadow S G) := by
  have hH : Measurable fun x => ENNReal.ofReal eta * setOverlap S G x :=
    (measurable_setOverlap hG fun R hR => (hS R hR).1).const_mul _
  have huniv : (μ.restrict (setShadow S G)) univ = μ (setShadow S G) :=
    Measure.restrict_apply_univ _
  have : IsFiniteMeasure (μ.restrict (setShadow S G)) :=
    ⟨by rw [huniv]; exact measure_setShadow_lt_top hG fun R hR => (hS R hR).2⟩
  have h := lintegral_exp_le_of_eLpNorm_le_sharp (ν := μ.restrict (setShadow S G)) hH hβ hB
    fun q hq => by
      rw [huniv]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (sparse_moment_finite_of_fullStrongEstimate hβ hB hstrong hGE hG hS hsp (by linarith))
  rw [huniv] at h
  exact h

/-- **Strong `L^p` to sparse overlap** (the passage from strong L^p to sparse overlap) in full generality:
for a locally finite Borel measure `μ`, a full-range strong estimate with `β > 0`, `B > 0`,
and any countable measurable or arbitrary open `η`-sparse `G ⊆ E` (`0 < η ≤ 1`, finite-measure
members, arbitrary possibly infinite shadow), both the `1 ≤ q < ∞` moment bounds and the
exponential overlap bound with `c = ½ (e B)^{-1/β}` and `e + 1` hold. -/
public theorem fixedStrongOverlap_all_q_and_exp {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {E G : Set (Rectangle d)}
    {β B eta : ℝ} (hβ : 0 < β) (hB : 0 < B) (hstrong : FullStrongEstimate μ S E β B)
    (hGE : G ⊆ E)
    (hG : (G.Countable ∧ ∀ R ∈ G, MeasurableSet (S R)) ∨ (∀ R ∈ G, IsOpen (S R)))
    (hfin : ∀ R ∈ G, μ (S R) ≠ ⊤)
    (heta : 0 < eta) (hsp : SetSparse μ S eta G) :
    (∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun x => ENNReal.ofReal eta * setOverlap S G x) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)) ∧
    ∫⁻ x in setShadow S G,
        exp (ENNReal.ofReal (1 / 2 * (Real.exp 1 * B) ^ (-1 / β)) *
          (ENNReal.ofReal eta * setOverlap S G x) ^ (1 / β)) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 + 1) * μ (setShadow S G) := by
  have hS_meas : ∀ R ∈ G, MeasurableSet (S R) := fun R hR =>
    hG.elim (fun h => h.2 R hR) (fun h => (h R hR).measurableSet)
  refine ⟨fun q hq => ?_, ?_⟩
  · exact eLpNorm_setOverlap_le_of_finite hG heta hsp (by linarith) fun F hFG hF =>
      sparse_moment_finite_of_fullStrongEstimate hβ hB hstrong (hFG.trans hGE) hF
        (fun R hR => ⟨hS_meas R (hFG hR), hfin R (hFG hR)⟩) (setSparse_mono hsp hFG) hq
  · exact lintegral_exp_setOverlap_le_of_finite hG heta hsp hβ (by positivity) heta.le
      fun F hFG hF =>
        sparse_exponential_finite_of_fullStrongEstimate hβ hB hstrong (hFG.trans hGE) hF
          (fun R hR => ⟨hS_meas R (hFG hR), hfin R (hFG hR)⟩) (setSparse_mono hsp hFG)

/-- The passage from strong L^p to sparse overlap for any `η`-sparse subfamily `G ⊆ E` of a
dyadic or open rectangle family (`DyadicOrOpenFamily`) and a locally finite Borel measure `μ`. -/
public theorem fixedStrongOverlap_dyadicOrOpenFamily {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {E G : Set (Rectangle d)}
    (h : DyadicOrOpenFamily S E) {β B eta : ℝ} (hβ : 0 < β) (hB : 0 < B)
    (hstrong : FullStrongEstimate μ S E β B) (hGE : G ⊆ E)
    (heta : 0 < eta) (hsp : SetSparse μ S eta G) :
    (∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun x => ENNReal.ofReal eta * setOverlap S G x) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)) ∧
    ∫⁻ x in setShadow S G,
        exp (ENNReal.ofReal (1 / 2 * (Real.exp 1 * B) ^ (-1 / β)) *
          (ENNReal.ofReal eta * setOverlap S G x) ^ (1 / β)) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 + 1) * μ (setShadow S G) := by
  have hGsrc : DyadicOrOpenFamily S G := dyadicOrOpenFamily_mono h hGE
  obtain ⟨hGfin, -⟩ := dyadicOrOpenFamilyData m d μ S G inferInstance hGsrc
  exact fixedStrongOverlap_all_q_and_exp hβ hB hstrong hGE
    (countable_or_isOpen_of_dyadicOrOpenFamily hGsrc) (fun R hR => (hGfin R hR).2) heta hsp

/-- The passage from strong L^p to sparse overlap for countable `η`-sparse families of coordinate
boxes (`rectangle R`, lower-open and upper-closed), including infinite shadows. -/
public theorem fixedStrongOverlap_coordinateBoxes {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {E G : Set (Rectangle d)}
    {β B eta : ℝ} (hβ : 0 < β) (hB : 0 < B)
    (hstrong : ∀ p : ℝ, 1 < p → MaximalBound μ E p (B * (p / (p - 1)) ^ β))
    (hGE : G ⊆ E) (hGc : G.Countable) (hμG : ∀ R ∈ G, μ (rectangle R) ≠ ⊤)
    (hsp : Zygmund.Weighted.MeasureSparse μ eta G) :
    (∀ q : ℝ, 1 ≤ q →
      eLpNorm (fun x => ENNReal.ofReal eta * overlap G x) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (B * q ^ β) * μ (shadow G) ^ (1 / q)) ∧
    ∫⁻ x in shadow G,
        exp (ENNReal.ofReal (1 / 2 * (Real.exp 1 * B) ^ (-1 / β)) *
          (ENNReal.ofReal eta * overlap G x) ^ (1 / β)) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 + 1) * μ (shadow G) := by
  have hstrong' : FullStrongEstimate μ rectangle E β B := fun p hp =>
    strongBound_rectangle_iff_maximalBound.2 (hstrong p hp)
  have hsp' : SetSparse μ rectangle eta G := hsp
  refine ⟨fun q hq => ?_, ?_⟩
  · exact eLpNorm_setOverlap_le_of_finite_countable (S := rectangle) hGc
      (fun R _ => measurableSet_rectangle R) (by linarith) fun F hFG hF =>
        sparse_moment_finite_of_fullStrongEstimate hβ hB hstrong' (hFG.trans hGE) hF
          (fun R hR => ⟨measurableSet_rectangle R, hμG R (hFG hR)⟩) (setSparse_mono hsp' hFG) hq
  · rcases le_or_gt 0 eta with heta0 | heta0
    · exact lintegral_exp_setOverlap_le_of_finite_countable (S := rectangle) hGc
        (fun R _ => measurableSet_rectangle R) hβ (by positivity) heta0 fun F hFG hF =>
          sparse_exponential_finite_of_fullStrongEstimate hβ hB hstrong' (hFG.trans hGE) hF
            (fun R hR => ⟨measurableSet_rectangle R, hμG R (hFG hR)⟩) (setSparse_mono hsp' hFG)
    · have heta_zero : ENNReal.ofReal eta = 0 := ENNReal.ofReal_of_nonpos heta0.le
      have hexp0 : exp (0 : ℝ≥0∞) = 1 := by
        rw [← ENNReal.ofReal_zero, exp_ofReal' le_rfl, Real.exp_zero, ENNReal.ofReal_one]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1 + 1) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos 1])
      simp only [heta_zero, zero_mul, ENNReal.zero_rpow_of_pos (one_div_pos.2 hβ), mul_zero,
        hexp0, lintegral_one, Measure.restrict_apply_univ]
      calc μ (shadow G) = 1 * μ (shadow G) := (one_mul _).symm
        _ ≤ ENNReal.ofReal (Real.exp 1 + 1) * μ (shadow G) := mul_le_mul' h1 le_rfl

/-! ## Halo bound and converses (the fixed-family halo bound, the passage from sparse overlap to strong L^p, the passage from sparse overlap to the endpoint) -/

/-- Sufficient `L²(μ)` condition for the fixed-family halo bound (`K = 4 A²`) for countable measurable
or arbitrary open families with finite-measure members. -/
public theorem haloOfStrongBound_countable_or_isOpen {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : (E.Countable ∧ ∀ R ∈ E, MeasurableSet (S R)) ∨ (∀ R ∈ E, IsOpen (S R)))
    (hfin : ∀ R ∈ E, μ (S R) ≠ ⊤) {A : ℝ} (h2 : StrongBound μ S E 2 A) :
    HaloEstimate μ S E (4 * A ^ 2) := by
  have hmeas : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤ := fun R hR =>
    ⟨hE.elim (fun h => h.2 R hR) (fun h => (h R hR).measurableSet), hfin R hR⟩
  exact haloOfStrongBound m d μ S E A hmeas
    (finiteExhaustion_of_countable_or_isOpen μ (hE.imp And.left id)) h2

/-- **Sparse overlap to full-range strong `L^p`** (the passage from sparse overlap to strong L^p): under
the fixed-family halo bound with constant `K`, uniform finite `1/2`-sparse `L^q` overlap bounds (`q ≥ 2`,
constant `B q^β`) yield `FullStrongEstimate μ S E β (C * B)` across all `1 < p < ∞`, with
`C` depending only on `β` and `K`. -/
public theorem overlapStrong_all_p {β : ℝ} (hβ : 0 < β) (K : ℝ) :
    ∃ C : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
      (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)) (B : ℝ), 0 < B →
      (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
      FiniteExhaustion μ S E →
      HaloEstimate μ S E K →
      (∀ G ⊆ E, G.Finite → SetSparse μ S (1 / 2) G → ∀ q : ℝ, 2 ≤ q →
        eLpNorm (setOverlap S G) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)) →
      FullStrongEstimate μ S E β (C * B) := by
  have _ := hβ
  refine ⟨max 1 K * 2 ^ (β + 2), fun m d μ inst S E B hB hE hex hhalo hmomE p hp1 f hf => ?_⟩
  have hp0 : 0 < p := by linarith
  set q : ℝ := p / (p - 1) with hq_def
  have hq1 : 1 < q := by
    rw [hq_def, lt_div_iff₀ (by linarith)]
    linarith
  have hq0 : 0 < q := by linarith
  set Φ : ℝ≥0∞ := ENNReal.ofReal (2 ^ (β + 2) * B * q ^ β) with hΦ_def
  have hΦ : Φ ≠ 0 := by
    rw [hΦ_def]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  -- The local coefficient estimate from sparse overlap for all `1 < q < ∞`: since `2 * q > 2`, the `r ≥ 2` overlap
  -- hypothesis supplies the `2q`-moments for `G_{>s}` in `coefficient_lintegral_le`.
  have hcoef : ∀ Gf : Finset (Rectangle d), (↑Gf : Set (Rectangle d)) ⊆ E →
      SetSparse μ S (1 / 2) ↑Gf → ∀ c : Rectangle d → ℝ, (∀ R, 0 ≤ c R) →
        eLpNorm (fun x => ∑ R ∈ Gf, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x)
            (ENNReal.ofReal q) μ ≤
          Φ * (∑ R ∈ Gf, ENNReal.ofReal (c R ^ q) * μ (S R)) ^ (1 / q) := by
    classical
    intro Gf hGfE hsp c hc
    set Tp := Gf.filter (fun R => μ (S R) ≠ 0) with hTp
    have hTpT : Tp ⊆ Gf := Finset.filter_subset _ _
    have hSm : ∀ R ∈ Gf, MeasurableSet (S R) := fun R hR => (hE R (hGfE hR)).1
    have hSfin : ∀ R ∈ Gf, μ (S R) ≠ ⊤ := fun R hR => (hE R (hGfE hR)).2
    have hsumRHS : ∑ R ∈ Gf, ENNReal.ofReal (c R ^ q) * μ (S R) =
        ∑ R ∈ Tp, ENNReal.ofReal (c R ^ q) * μ (S R) :=
      (Finset.sum_filter_of_ne fun R _ h => right_ne_zero_of_mul h).symm
    have hN : μ (⋃ R ∈ Gf.filter (fun R => μ (S R) = 0), S R) = 0 :=
      (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun R hR => (Finset.mem_filter.1 hR).2
    have hae : (fun x => ∑ R ∈ Gf, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x) =ᵐ[μ]
        fun x => ∑ R ∈ Tp, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hx
      refine (Finset.sum_filter_of_ne fun R hR h => ?_).symm
      intro h0
      have hxR : x ∈ S R := by
        by_contra hxR
        simp [indicator_of_notMem hxR] at h
      exact hx (mem_biUnion (Finset.mem_filter.2 ⟨hR, h0⟩) hxR)
    rw [eLpNorm_congr_ae hae, hsumRHS]
    set U := ⋃ R ∈ Tp, S R with hU
    have hUfin : μ U ≠ ⊤ :=
      ((measure_biUnion_finset_le Tp S).trans_lt
        (ENNReal.sum_lt_top.2 fun R hR => (hSfin R (hTpT hR)).lt_top)).ne
    have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.2 hUfin
    have hSU : ∀ R ∈ Tp, S R ⊆ U := fun R hR => subset_biUnion_of_mem (u := S) hR
    have hrestrict : ∀ R ∈ Tp, μ.restrict U (S R) = μ (S R) := fun R hR => by
      rw [Measure.restrict_apply (hSm R (hTpT hR)), inter_eq_left.2 (hSU R hR)]
    set H := fun x => ∑ R ∈ Tp, ENNReal.ofReal (c R) * (S R).indicator (fun _ => (1 : ℝ≥0∞)) x
      with hH_def
    have hHm : Measurable H :=
      Finset.measurable_sum Tp fun R hR => measurable_const.mul
        (measurable_const.indicator (hSm R (hTpT hR)))
    have hsupp : Function.support H ⊆ U := by
      intro x hx
      obtain ⟨R, hR, hxR⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      have : x ∈ S R := by
        by_contra hxR'
        simp [indicator_of_notMem hxR'] at hxR
      exact mem_biUnion hR this
    rw [← eLpNorm_restrict_eq_of_support_subset hHm.aestronglyMeasurable hsupp]
    have hmom' : ∀ T' ⊆ Tp, ∀ r : ℝ, 2 ≤ r →
        eLpNorm (setOverlap S ↑T') (ENNReal.ofReal r) (μ.restrict U) ≤
          ENNReal.ofReal (B * r ^ β) * (μ.restrict U) (setShadow S ↑T') ^ (1 / r) := by
      intro T' hT' r hr
      have hshU : setShadow S ↑T' ⊆ U := by
        rw [setShadow_eq_biUnion]
        exact biUnion_subset_biUnion_left fun R hR => hT' hR
      have hshm : MeasurableSet (setShadow S ↑T') := by
        rw [setShadow_eq_biUnion]
        exact Finset.measurableSet_biUnion T' fun R hR => hSm R (hTpT (hT' hR))
      rw [Measure.restrict_apply hshm, inter_eq_left.2 hshU]
      refine le_trans (eLpNorm_mono_measure _ Measure.restrict_le_self) ?_
      have hT'Gf : (↑T' : Set (Rectangle d)) ⊆ (↑Gf : Set (Rectangle d)) := by
        exact_mod_cast hT'.trans hTpT
      exact hmomE ↑T' (hT'Gf.trans hGfE) T'.finite_toSet (setSparse_mono hsp hT'Gf) r hr
    have hpos' : ∀ R ∈ Tp, μ.restrict U (S R) ≠ 0 := fun R hR => by
      rw [hrestrict R hR]
      exact (Finset.mem_filter.1 hR).2
    have hint := coefficient_lintegral_le (μ := μ.restrict U) hB (fun R hR => hSm R (hTpT hR))
      hpos' hmom' c hc hq1.le
    have hX : ∑ R ∈ Tp, ENNReal.ofReal (c R ^ q) * (μ.restrict U) (S R) =
        ∑ R ∈ Tp, ENNReal.ofReal (c R ^ q) * μ (S R) :=
      Finset.sum_congr rfl fun R hR => by rw [hrestrict R hR]
    rw [hX] at hint
    set X := ∑ R ∈ Tp, ENNReal.ofReal (c R ^ q) * μ (S R)
    set D := 2 * B * (2 * q) ^ β with hD_def
    have hD : 0 ≤ D := by rw [hD_def]; positivity
    have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
      hHm.aestronglyMeasurable, hqr]
    simp only [eNorm_eq_self]
    have h1q : 0 ≤ 1 / q := by positivity
    calc (∫⁻ x, H x ^ q ∂μ.restrict U) ^ (1 / q)
        ≤ (ENNReal.ofReal (D ^ q) * 2 * X) ^ (1 / q) := ENNReal.rpow_le_rpow hint h1q
      _ = ENNReal.ofReal D * 2 ^ (1 / q) * X ^ (1 / q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h1q, ENNReal.mul_rpow_of_nonneg _ _ h1q,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hD _) h1q, one_div,
            Real.rpow_rpow_inv hD hq0.ne']
      _ ≤ ENNReal.ofReal D * 2 * X ^ (1 / q) := by
          gcongr
          calc (2 : ℝ≥0∞) ^ (1 / q) ≤ 2 ^ (1 : ℝ) :=
                ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by
                  rw [div_le_one hq0]; exact hq1.le)
            _ = 2 := ENNReal.rpow_one 2
      _ = Φ * X ^ (1 / q) := by
          congr 1
          rw [hΦ_def, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hD]
          congr 1
          rw [hD_def, Real.mul_rpow (by norm_num) hq0.le, Real.rpow_add two_pos, Real.rpow_two]
          ring
  -- Selection, layer-cake, and discrete duality on finite subfamilies, then monotone convergence.
  have hfin : ∀ F : Set (Rectangle d), F ⊆ E → F.Finite →
      ∫⁻ x, setAverageMaximal μ S F f x ^ p ∂μ ≤
        ENNReal.ofReal K * (Φ ^ p * eLpNorm f (ENNReal.ofReal p) μ ^ p) :=
    fun F hFE hF => lintegral_setAverageMaximal_finite_rpow_le_of_halo hE hhalo hFE hF hp1 hΦ
      hcoef hf
  obtain ⟨F, hFmono, hF, hae⟩ := hex f
  have hFm : ∀ N, Measurable (setAverageMaximal μ S (F N) f) := fun N =>
    measurable_setAverageMaximal (hF N).2.countable (fun R hR => (hE R ((hF N).1 hR)).1) f
  have hlint : ∫⁻ x, setAverageMaximal μ S E f x ^ p ∂μ ≤
      ENNReal.ofReal K * (Φ ^ p * eLpNorm f (ENNReal.ofReal p) μ ^ p) := by
    calc ∫⁻ x, setAverageMaximal μ S E f x ^ p ∂μ
        = ∫⁻ x, ⨆ N, setAverageMaximal μ S (F N) f x ^ p ∂μ := by
          refine lintegral_congr_ae (hae.mono fun x hx => ?_)
          show setAverageMaximal μ S E f x ^ p = ⨆ N, setAverageMaximal μ S (F N) f x ^ p
          rw [hx]
          exact (ENNReal.orderIsoRpow p hp0).map_iSup _
      _ = ⨆ N, ∫⁻ x, setAverageMaximal μ S (F N) f x ^ p ∂μ :=
          lintegral_iSup (fun N => (hFm N).pow_const p) fun N M hNM x =>
            ENNReal.rpow_le_rpow (setAverageMaximal_mono (hFmono hNM) f x) hp0.le
      _ ≤ _ := iSup_le fun N => hfin (F N) (hF N).1 (hF N).2
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
    (aemeasurable_setAverageMaximal (fun R hR => (hE R hR).1) hex
      f).aestronglyMeasurable, hpr]
  simp only [eNorm_eq_self]
  have h1p : 0 ≤ 1 / p := by positivity
  set N := eLpNorm f (ENNReal.ofReal p) μ
  have hKle : ENNReal.ofReal K ^ (1 / p) ≤ ENNReal.ofReal (max 1 K) := by
    calc ENNReal.ofReal K ^ (1 / p) ≤ ENNReal.ofReal (max 1 K) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_max_right _ _)) h1p
      _ ≤ ENNReal.ofReal (max 1 K) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _))
            (by rw [div_le_one hp0]; linarith)
      _ = ENNReal.ofReal (max 1 K) := ENNReal.rpow_one _
  calc (∫⁻ x, setAverageMaximal μ S E f x ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal K * (Φ ^ p * N ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint h1p
    _ = ENNReal.ofReal K ^ (1 / p) * (Φ * N) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1p, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (max 1 K) * (Φ * N) := by gcongr
    _ = ENNReal.ofReal (max 1 K * 2 ^ (β + 2) * B * (p / (p - 1)) ^ β) * N := by
        rw [hΦ_def, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-- The passage from sparse overlap to strong L^p over `1 < p < ∞` for countable measurable
or arbitrary open families with finite-measure members. -/
public theorem overlapStrong_all_p_countable_or_isOpen {β : ℝ} (hβ : 0 < β) (K : ℝ) :
    ∃ C : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
      (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)) (B : ℝ), 0 < B →
      ((E.Countable ∧ ∀ R ∈ E, MeasurableSet (S R)) ∨ (∀ R ∈ E, IsOpen (S R))) →
      (∀ R ∈ E, μ (S R) ≠ ⊤) →
      HaloEstimate μ S E K →
      (∀ G ⊆ E, G.Finite → SetSparse μ S (1 / 2) G → ∀ q : ℝ, 2 ≤ q →
        eLpNorm (setOverlap S G) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)) →
      FullStrongEstimate μ S E β (C * B) := by
  obtain ⟨C, hC⟩ := overlapStrong_all_p hβ K
  refine ⟨C, fun m d μ inst S E B hB hE hfin => ?_⟩
  have hmeas : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤ := fun R hR =>
    ⟨hE.elim (fun h => h.2 R hR) (fun h => (h R hR).measurableSet), hfin R hR⟩
  exact hC m d μ S E B hB hmeas (finiteExhaustion_of_countable_or_isOpen μ (hE.imp And.left id))

/-- The passage from sparse overlap to strong L^p over `1 < p < ∞` for dyadic or open rectangle
families (`DyadicOrOpenFamily`) and locally finite Borel measures. -/
public theorem overlapStrong_all_p_dyadicOrOpenFamily {β : ℝ} (hβ : 0 < β) (K : ℝ) :
    ∃ C : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
      (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)) (B : ℝ), 0 < B →
      DyadicOrOpenFamily S E →
      HaloEstimate μ S E K →
      (∀ G ⊆ E, G.Finite → SetSparse μ S (1 / 2) G → ∀ q : ℝ, 2 ≤ q →
        eLpNorm (setOverlap S G) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)) →
      FullStrongEstimate μ S E β (C * B) := by
  obtain ⟨C, hC⟩ := overlapStrong_all_p hβ K
  refine ⟨C, fun m d μ inst S E B hB hsrc => ?_⟩
  obtain ⟨hE, hex⟩ := dyadicOrOpenFamilyData m d μ S E inst hsrc
  exact hC m d μ S E B hB hE hex

/-- The passage from sparse overlap to strong L^p over `1 < p < ∞` for
`CountableOrOpenRectangles` families and locally finite Borel measures. -/
public theorem overlapStrong_all_p_countableOrOpen {β : ℝ} (hβ : 0 < β) (K : ℝ) :
    ∃ C : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
      (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)) (B : ℝ), 0 < B →
      CountableOrOpenRectangles S E →
      HaloEstimate μ S E K →
      (∀ G ⊆ E, G.Finite → SetSparse μ S (1 / 2) G → ∀ q : ℝ, 2 ≤ q →
        eLpNorm (setOverlap S G) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)) →
      FullStrongEstimate μ S E β (C * B) := by
  obtain ⟨C, hC⟩ := overlapStrong_all_p hβ K
  refine ⟨C, fun m d μ inst S E B hB h => ?_⟩
  obtain ⟨hE, hex⟩ := h.measureData μ
  exact hC m d μ S E B hB hE hex

/-- The endpoint estimate from sparse overlap (the passage from sparse overlap to the endpoint) for countable measurable or arbitrary
open families with finite-measure members under a locally finite Borel measure. -/
public theorem overlapEndpoint_countable_or_isOpen {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (C K : ℝ) :
    ∃ C' : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
      (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
      ((E.Countable ∧ ∀ R ∈ E, MeasurableSet (S R)) ∨ (∀ R ∈ E, IsOpen (S R))) →
      (∀ R ∈ E, μ (S R) ≠ ⊤) →
      HaloEstimate μ S E K →
      HalfSparseExponential μ S E γ c C →
      EndpointEstimate μ S E γ C' := by
  obtain ⟨C', hC'⟩ := haloOverlapEndpoint γ c C K hγ hc
  refine ⟨C', fun m d μ inst S E hE hfin => ?_⟩
  have hmeas : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤ := fun R hR =>
    ⟨hE.elim (fun h => h.2 R hR) (fun h => (h R hR).measurableSet), hfin R hR⟩
  exact hC' m d μ S E inst hmeas (finiteExhaustion_of_countable_or_isOpen μ (hE.imp And.left id))

/-- The endpoint estimate from sparse overlap for dyadic or open rectangle families
(`DyadicOrOpenFamily`) and locally finite Borel measures. -/
public theorem overlapEndpoint_dyadicOrOpenFamily {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (C K : ℝ) :
    ∃ C' : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
      (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
      DyadicOrOpenFamily S E →
      HaloEstimate μ S E K →
      HalfSparseExponential μ S E γ c C →
      EndpointEstimate μ S E γ C' := by
  obtain ⟨C', hC'⟩ := haloOverlapEndpoint γ c C K hγ hc
  refine ⟨C', fun m d μ inst S E hsrc => ?_⟩
  obtain ⟨hE, hex⟩ := dyadicOrOpenFamilyData m d μ S E inst hsrc
  exact hC' m d μ S E inst hE hex

/-! ## Equivalence of finite vs general sparse estimates and optimal exponents -/

/-- For a locally finite Borel measure and a countable measurable or arbitrary open family,
the sparse exponential overlap bound holds for all `1/2`-sparse subfamilies if and only if it holds for all
finite `1/2`-sparse subfamilies. -/
public theorem generalHalfSparseExponential_iff_halfSparseExponential {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : (E.Countable ∧ ∀ R ∈ E, MeasurableSet (S R)) ∨ (∀ R ∈ E, IsOpen (S R)))
    {γ c C : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c) :
    GeneralHalfSparseExponential μ S E γ c C ↔ HalfSparseExponential μ S E γ c C := by
  constructor
  · intro h G hGE _ hsp
    exact h G hGE hsp
  · intro h G hGE hsp
    have hG : (G.Countable ∧ ∀ R ∈ G, MeasurableSet (S R)) ∨ (∀ R ∈ G, IsOpen (S R)) :=
      hE.imp (fun h => ⟨h.1.mono hGE, fun R hR => h.2 R (hGE hR)⟩)
        (fun h R hR => h R (hGE hR))
    have hlim := lintegral_exp_setOverlap_le_of_finite hG (by norm_num : (0 : ℝ) < 1 / 2) hsp
      hγ hc zero_le_one (C := ENNReal.ofReal C) fun F hFG hF => by
        simpa only [ENNReal.ofReal_one, one_mul] using
          h F (hFG.trans hGE) hF (setSparse_mono hsp hFG)
    simpa only [ENNReal.ofReal_one, one_mul] using hlim

/-- For a family of measurable finite-measure sets, the admissible strong powers over
`1 < p < ∞` coincide with those over `1 < p ≤ 2`. -/
public theorem fullStrongPowers_eq_strongPowers {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) :
    fullStrongPowers μ S E = strongPowers μ S E := by
  ext β
  constructor
  · rintro ⟨hβ0, C, hC⟩
    exact ⟨hβ0, C, strongEstimate_of_fullStrongEstimate hC⟩
  · rintro ⟨hβ0, C, hC⟩
    have hC' : StrongEstimate μ S E β (max C 0) := fun p hp1 hp2 =>
      strongBound_const_mono
        (mul_le_mul_of_nonneg_right (le_max_left C 0)
          (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _))
        (hC p hp1 hp2)
    exact ⟨hβ0, 2 ^ β * max C 0,
      fullStrongEstimate_of_strongEstimate hE hβ0 (le_max_right C 0) hC'⟩

/-- For a locally finite Borel measure and a countable measurable or arbitrary open family,
the admissible sparse exponential powers over all `1/2`-sparse subfamilies coincide with those
over finite `1/2`-sparse subfamilies. -/
public theorem generalExponentialPowers_eq_exponentialPowers {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : (E.Countable ∧ ∀ R ∈ E, MeasurableSet (S R)) ∨ (∀ R ∈ E, IsOpen (S R))) :
    generalExponentialPowers μ S E = exponentialPowers μ S E := by
  ext γ
  constructor
  · rintro ⟨hγ0, c, C, hc, h⟩
    exact ⟨hγ0, c, C, hc, (generalHalfSparseExponential_iff_halfSparseExponential hE hγ0 hc.le).1 h⟩
  · rintro ⟨hγ0, c, C, hc, h⟩
    exact ⟨hγ0, c, C, hc, (generalHalfSparseExponential_iff_halfSparseExponential hE hγ0 hc.le).2 h⟩

/-- **Relations between the optimal exponents (`α ≤ β = γ ≤ α + 1`)** over `1 < p < ∞` and
all `1/2`-sparse subfamilies, for any countable measurable or arbitrary open family with
finite-measure members and `L²(μ)`-bounded maximal operator. -/
public theorem optimalExponents_full_countable_or_isOpen {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (hE : (E.Countable ∧ ∀ R ∈ E, MeasurableSet (S R)) ∨ (∀ R ∈ E, IsOpen (S R)))
    (hfin : ∀ R ∈ E, μ (S R) ≠ ⊤)
    {A : ℝ} (hA : StrongBound μ S E 2 A)
    (hPe : (endpointPowers μ S E).Nonempty)
    (hPs : (fullStrongPowers μ S E).Nonempty)
    (hPx : (generalExponentialPowers μ S E).Nonempty) :
    sInf (endpointPowers μ S E) ≤ sInf (fullStrongPowers μ S E) ∧
      sInf (fullStrongPowers μ S E) = sInf (generalExponentialPowers μ S E) ∧
      sInf (generalExponentialPowers μ S E) ≤ sInf (endpointPowers μ S E) + 1 := by
  have hmeas : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤ := fun R hR =>
    ⟨hE.elim (fun h => h.2 R hR) (fun h => (h R hR).measurableSet), hfin R hR⟩
  have hhalo : HaloEstimate μ S E (4 * A ^ 2) :=
    haloOfStrongBound_countable_or_isOpen hE hfin hA
  have hbe : BddBelow (endpointPowers μ S E) := ⟨0, fun α hα => hα.1⟩
  have hbs : BddBelow (fullStrongPowers μ S E) := ⟨0, fun β hβ => hβ.1⟩
  have hbx : BddBelow (generalExponentialPowers μ S E) := ⟨0, fun γ hγ => hγ.1.le⟩
  -- Endpoint power `α` gives full-range strong power `α + 1` via the passage from the endpoint to strong L^p.
  have h_ep_to_fs : ∀ α ∈ endpointPowers μ S E, α + 1 ∈ fullStrongPowers μ S E := by
    rintro α ⟨hα0, C, hC⟩
    obtain ⟨Cα, hCα⟩ := fixedEndpointStrong_all_p_countable_or_isOpen hα0
    set A' : ℝ := max C 0
    have hA'0 : 0 ≤ A' := le_max_right C 0
    have hC' : EndpointEstimate μ S E α A' := fun f hf lam hlam =>
      (hC f hf lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C 0)) le_rfl)
    refine ⟨by linarith, max Cα 0 * max A' 1, fun p hp => ?_⟩
    have hbound := hCα A' hA'0 m d μ S E hE hfin hC' p hp
    refine strongBound_const_mono ?_ hbound
    have hp0 : 0 < p := by linarith
    have h1p_le : 1 / p ≤ 1 := by rw [div_le_one hp0]; linarith
    have hA'p : A' ^ (1 / p) ≤ max A' 1 := calc
      A' ^ (1 / p) ≤ (max A' 1) ^ (1 / p) :=
        Real.rpow_le_rpow hA'0 (le_max_left A' 1) (by positivity)
      _ ≤ (max A' 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_right A' 1) h1p_le
      _ = max A' 1 := Real.rpow_one _
    have hpp0 : 0 ≤ (p / (p - 1)) ^ (α + 1) :=
      Real.rpow_nonneg (div_nonneg hp0.le (by linarith)) _
    have hCα_le : Cα * A' ^ (1 / p) ≤ max Cα 0 * max A' 1 :=
      (mul_le_mul_of_nonneg_right (le_max_left Cα 0) (Real.rpow_nonneg hA'0 _)).trans
        (mul_le_mul_of_nonneg_left hA'p (le_max_right Cα 0))
    exact mul_le_mul_of_nonneg_right hCα_le hpp0
  -- Full-range strong power `β` gives sparse exponential power `1/(β + ε)` via
  -- `fixedStrongOverlap_all_q_and_exp` (the passage from strong L^p to sparse overlap + the moments and exponential integrability (1)).
  have h_fs_add_to_ge : ∀ β ∈ fullStrongPowers μ S E, ∀ ε : ℝ, 0 < ε →
      β + ε ∈ generalExponentialPowers μ S E := by
    rintro β ⟨hβ0, B, hB⟩ ε hε
    have hβε : 0 < β + ε := by linarith
    set B' : ℝ := max B 1
    have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right B 1)
    have hB' : FullStrongEstimate μ S E (β + ε) B' := fun p hp => by
      have hp' : 1 ≤ p / (p - 1) := (one_le_div (by linarith)).2 (by linarith)
      have hpow_le : (p / (p - 1)) ^ β ≤ (p / (p - 1)) ^ (β + ε) :=
        Real.rpow_le_rpow_of_exponent_le hp' (by linarith)
      have hpow0 : 0 ≤ (p / (p - 1)) ^ β := Real.rpow_nonneg (by linarith) _
      refine strongBound_const_mono ?_ (hB p hp)
      exact (mul_le_mul_of_nonneg_right (le_max_left B 1) hpow0).trans
        (mul_le_mul_of_nonneg_left hpow_le hB'pos.le)
    set c₀ : ℝ := 1 / 2 * (Real.exp 1 * B') ^ (-1 / (β + ε))
    have hc₀ : 0 < c₀ := by positivity
    refine ⟨hβε, c₀ * (1 / 2) ^ (1 / (β + ε)), Real.exp 1 + 1,
      mul_pos hc₀ (Real.rpow_pos_of_pos (by norm_num) _), fun G hGE hsp => ?_⟩
    have hG : (G.Countable ∧ ∀ R ∈ G, MeasurableSet (S R)) ∨ (∀ R ∈ G, IsOpen (S R)) :=
      hE.imp (fun h => ⟨h.1.mono hGE, fun R hR => h.2 R (hGE hR)⟩)
        (fun h R hR => h R (hGE hR))
    have hexp := (fixedStrongOverlap_all_q_and_exp hβε hB'pos hB' hGE hG
      (fun R hR => hfin R (hGE hR)) (by norm_num : (0 : ℝ) < 1 / 2) hsp).2
    change ∫⁻ x in setShadow S G,
        exp (ENNReal.ofReal c₀ * (ENNReal.ofReal (1 / 2) * setOverlap S G x) ^ (1 / (β + ε))) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 + 1) * μ (setShadow S G) at hexp
    simpa only [ofReal_mul_ofReal_mul_rpow hc₀.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (one_div_nonneg.2 hβε.le)] using hexp
  -- Sparse exponential power `1/γ` gives full-range strong power `γ` via
  -- The moments and exponential integrability (2) and the passage from sparse overlap to strong L^p (`overlapStrong_all_p`).
  have h_ge_to_fs : ∀ γ ∈ generalExponentialPowers μ S E, γ ∈ fullStrongPowers μ S E := by
    rintro γ ⟨hγ0, c, C, hc, hexp⟩
    set B : ℝ := max 1 C * (γ / (Real.exp 1 * c)) ^ γ
    have hBpos : 0 < B := mul_pos (lt_of_lt_of_le one_pos (le_max_left 1 C))
      (Real.rpow_pos_of_pos (div_pos hγ0 (mul_pos (Real.exp_pos 1) hc)) _)
    obtain ⟨C₀, hC₀⟩ := overlapStrong_all_p_countable_or_isOpen hγ0 (4 * A ^ 2)
    refine ⟨hγ0.le, C₀ * B, hC₀ m d μ S E B hBpos hE hfin hhalo ?_⟩
    intro G hGE hG hsp q hq
    have hGm : Measurable (setOverlap S G) :=
      measurable_setOverlap hG fun R hR => (hmeas R (hGE hR)).1
    have hsupp : Function.support (setOverlap S G) ⊆ setShadow S G := by
      intro x hx
      by_contra hx'
      exact hx (setOverlap_eq_zero_of_notMem hx')
    rw [← eLpNorm_restrict_eq_of_support_subset hGm.aestronglyMeasurable hsupp]
    have hsharp := eLpNorm_le_of_lintegral_exp_le_sharp (ν := μ.restrict (setShadow S G))
      hGm.aemeasurable.restrict hγ0 hc
      (by
        rw [Measure.restrict_apply_univ]
        exact hexp G hGE hsp)
      (by linarith : (1 : ℝ) ≤ q)
    rwa [Measure.restrict_apply_univ] at hsharp
  -- Sparse exponential power `1/γ` gives endpoint power `γ` via the passage from sparse overlap to the endpoint.
  have h_ge_to_ep : ∀ γ ∈ generalExponentialPowers μ S E, γ ∈ endpointPowers μ S E := by
    rintro γ ⟨hγ0, c, C, hc, hexp⟩
    obtain ⟨C', hC'⟩ := overlapEndpoint_countable_or_isOpen hγ0 hc C (4 * A ^ 2)
    exact ⟨hγ0.le, C', hC' m d μ S E hE hfin hhalo (fun G hGE _ hsp => hexp G hGE hsp)⟩
  have hβγ : sInf (fullStrongPowers μ S E) = sInf (generalExponentialPowers μ S E) := by
    refine le_antisymm (csInf_le_csInf hbs hPx h_ge_to_fs) ?_
    exact le_csInf hPs fun β hβ => le_of_forall_pos_le_add fun ε hε =>
      csInf_le hbx (h_fs_add_to_ge β hβ ε hε)
  refine ⟨?_, hβγ, ?_⟩
  · exact le_csInf hPs fun β hβ => le_of_forall_pos_le_add fun ε hε =>
      csInf_le hbe (h_ge_to_ep (β + ε) (h_fs_add_to_ge β hβ ε hε))
  · rw [← hβγ]
    have hβα : sInf (fullStrongPowers μ S E) - 1 ≤ sInf (endpointPowers μ S E) :=
      le_csInf hPe fun α hα => by
        have := csInf_le hbs (h_ep_to_fs α hα)
        linarith
    linarith

end

end Zygmund.DyadicFamilies.HalfOpen.Exhaustion.FixedFamily
