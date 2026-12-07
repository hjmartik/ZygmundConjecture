module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Zygmund.Counting.FiniteFamilies.FixedFamily
public import Zygmund.Counting.SignedCounts.Intersection
public import Zygmund.Counting.SignedCounts.Anchor
public import Zygmund.Counting.SignedCounts.Polynomial

/-!
# Maximal and sparse overlap estimates from dyadic label counts

The local label counts give an endpoint bound and a strong bound for
`1 < p ≤ 2`. Extending the latter to all `1 < p < ∞` gives moment and
exponential bounds on countable sparse subfamilies. A coordinate
projection count gives strong growth at most `(p')^k` under exclusions
on every set of `k+1` coordinates. Under weak incomparability the
distinct-label growth has power `m-1`, which gives a counting proof of
Rey's conjecture.

The width count gives the mixed-sign endpoint. The four-parameter
Soria family has a logarithmic endpoint bound with power `3/2` and a
strong bound with power `2`. The optimal endpoint power for this
family is open.
-/

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies
  Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
  Zygmund.DyadicFamilies.HalfOpen.Counts.Anchor
  Zygmund.DyadicFamilies.HalfOpen.Counts.Polynomial
open scoped ENNReal BigOperators

namespace Zygmund.DyadicFamilies.HalfOpen.Counts.Applications

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## Full-range dyadic label-count estimates (the counting principle for geometric maximal operators) -/

/-- Extension of a strong maximal estimate from `1 < p ≤ 2` to the full range `1 < p < ∞`
via the strong estimate with power growth in p′ (`LabelCounting.maximalBound_of_two`): if
`‖M_{E,μ}‖_{p→p} ≤ C (p')^β` for `1 < p ≤ 2` (with `β ≥ 0`), then
`‖M_{E,μ}‖_{p→p} ≤ max (C * 2^β) 1 * (p')^β` for every `1 < p < ∞`. -/
public theorem maximalBound_fullRange_of_le_two {μ : Measure (Point d)}
    (hμR : ∀ R : Rectangle d, μ (rectangle R) ≠ ⊤) {E : Set (Rectangle d)} (hE : E.Countable)
    {C β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ p : ℝ, 1 < p → p ≤ 2 → MaximalBound μ E p (C * (p / (p - 1)) ^ β)) :
    ∀ p : ℝ, 1 < p → MaximalBound μ E p (max (C * (2 : ℝ) ^ β) 1 * (p / (p - 1)) ^ β) := by
  intro p hp
  have hpp : 1 ≤ (p / (p - 1)) ^ β :=
    Real.one_le_rpow ((one_le_div (by linarith)).2 (by linarith)) hβ
  have hB'0 : 0 < max (C * (2 : ℝ) ^ β) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rcases le_or_gt p 2 with hp2 | hp2
  · refine LabelCounting.maximalBound_const_mono ?_ (h p hp hp2)
    have hpow : 0 ≤ (p / (p - 1)) ^ β := le_trans zero_le_one hpp
    have hC2 : C ≤ max (C * (2 : ℝ) ^ β) 1 := by
      rcases le_or_gt C 0 with hC0 | hC0
      · linarith [le_max_right (C * (2 : ℝ) ^ β) 1]
      · have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ β := Real.one_le_rpow (by norm_num) hβ
        exact (le_mul_of_one_le_right hC0.le h2).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hC2 hpow
  · have h2 := h 2 (by norm_num) le_rfl
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num] at h2
    refine LabelCounting.maximalBound_const_mono ?_
      (LabelCounting.maximalBound_of_two hμR hE h2 hp2)
    calc max (C * (2 : ℝ) ^ β) 1 = max (C * (2 : ℝ) ^ β) 1 * 1 := (mul_one _).symm
      _ ≤ max (C * (2 : ℝ) ^ β) 1 * (p / (p - 1)) ^ β :=
          mul_le_mul_of_nonneg_left hpp hB'0.le

/-- **Dyadic label counts, endpoint part** (the counting principle for geometric maximal operators (1)): if
`W_E(T) ≤ B (T + 1)^α` for every integer `T ≥ 0` (with `α ≥ 0`), then for `dμ = w dx` with
`[w]_{A_s} ≤ A`, every `f ∈ L¹_loc(μ)` and every `λ > 0`,
`μ({M_{E,μ} f > λ}) ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^α dμ`. -/
public theorem labelCountEndpoint_of_pairwise (d : Fin m → ℕ) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A B α : ℝ) (hα : 0 ≤ α) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      (∀ T : ℕ, (pairwiseWidthCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ α) →
      ∀ f : Point d → ℝ, LocallyIntegrable f (weightedMeasure w) → ∀ lam : ℝ, 0 < lam →
        weightedMeasure w {x | ENNReal.ofReal lam < measureMaximal (weightedMeasure w) E f x} ≤
          ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
            Real.log (Real.exp 1 + |f x| / lam) ^ α) ∂(weightedMeasure w) := by
  obtain ⟨C, hC⟩ := LabelCounting.labelCountEndpoint d hm hd s hs A B α hα
  refine ⟨C, fun w hw hchar D E hE hW f hf lam hlam => ?_⟩
  refine hC w hw hchar D E hE (fun T => ?_) f hf lam hlam
  rw [← pairwiseWidthCount_eq_widthCount hE T]
  exact hW T

/-- **Dyadic label counts, strong part for the full range `1 < p < ∞`**
(the counting principle for geometric maximal operators (2)): if `N_E(T) ≤ B (T + 1)^β` for every integer `T ≥ 0` (with `β ≥ 0`),
then for `dμ = w dx` with `[w]_{A_s} ≤ A` and every `1 < p < ∞`,
`‖M_{E,μ} f‖_{L^p(μ)} ≤ C (p')^β ‖f‖_{L^p(μ)}`, with `0 < C` depending only on
`m, d, s, A, B, β`. -/
public theorem labelCountStrong_fullRange_of_pairwise (d : Fin m → ℕ) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A B β : ℝ) (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      (∀ T : ℕ, (pairwiseDistinctCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ β) →
      ∀ p : ℝ, 1 < p →
        MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ β) := by
  obtain ⟨C₀, hC₀⟩ := LabelCounting.labelCountStrong d hm hd s hs A B β hβ
  refine ⟨max (C₀ * (2 : ℝ) ^ β) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro w hw hchar D E hE hN p hp
  have hEc : E.Countable := (gridRectangles_countable D).mono hE
  have hle2 : ∀ q : ℝ, 1 < q → q ≤ 2 →
      MaximalBound (weightedMeasure w) E q (C₀ * (q / (q - 1)) ^ β) := fun q hq1 hq2 =>
    hC₀ w hw hchar D E hE (fun T => by
      rw [← pairwiseDistinctCount_eq_distinctCount hE T]
      exact hN T) q hq1 hq2
  exact maximalBound_fullRange_of_le_two (weightedMeasure_rectangle_ne_top hw.2) hEc hβ hle2 p hp

/-- **Dyadic label counts, sparse overlap moments and exponential integrability**
(the counting principle for geometric maximal operators (2), `β > 0`): if `N_E(T) ≤ B (T + 1)^β` for every integer `T ≥ 0`, then
for `dμ = w dx` with `[w]_{A_s} ≤ A`, every `η > 0` and every `G ⊆ E` (not restricted to
finite subfamilies) that is `η`-sparse for `μ`,
`‖h_G‖_{L^q(μ)} ≤ C η⁻¹ q^β μ(sh G)^{1/q}` (`1 ≤ q < ∞`) and
`∫_{sh G} exp(c (η h_G)^{1/β}) dμ ≤ C μ(sh G)`. -/
public theorem labelCountSparseOverlap_of_pairwise (d : Fin m → ℕ) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A B β : ℝ) (hβ : 0 < β) :
    ∃ c C : ℝ, 0 < c ∧ ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      (∀ T : ℕ, (pairwiseDistinctCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ β) →
      ∀ (eta : ℝ) (G : Set (Rectangle d)), G ⊆ E → 0 < eta →
        MeasureSparse (weightedMeasure w) eta G →
        (∀ q : ℝ, 1 ≤ q →
          eLpNorm (overlap G) (ENNReal.ofReal q) (weightedMeasure w) ≤
            ENNReal.ofReal (C * eta⁻¹ * q ^ β) *
              weightedMeasure w (shadow G) ^ (1 / q)) ∧
        ∫⁻ x in shadow G,
            exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ (1 / β))
            ∂(weightedMeasure w) ≤
          ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  obtain ⟨B', hB'0, hB'⟩ := labelCountStrong_fullRange_of_pairwise d hm hd s hs A B β hβ.le
  refine ⟨overlapExpConst B' β, max (overlapMomentConst B') expBound,
    overlapExpConst_pos B' β, ?_⟩
  intro w hw hchar D E hE hN eta G hGE heta hsp
  have hGc : G.Countable := (gridRectangles_countable D).mono (hGE.trans hE)
  have hmaxG : ∀ p : ℝ, 1 < p →
      MaximalBound (weightedMeasure w) G p (B' * (p / (p - 1)) ^ β) := by
    intro p hp f hf
    have hp0 : 0 < p := by linarith
    have hEc : E.Countable := (gridRectangles_countable D).mono hE
    have hle : eLpNorm (measureMaximal (weightedMeasure w) G f) (ENNReal.ofReal p)
          (weightedMeasure w) ≤
        eLpNorm (measureMaximal (weightedMeasure w) E f) (ENNReal.ofReal p)
          (weightedMeasure w) := by
      rw [eLpNorm_ofReal_eq_lintegral (measurable_measureMaximal _ hGc f).aemeasurable hp0,
        eLpNorm_ofReal_eq_lintegral (measurable_measureMaximal _ hEc f).aemeasurable hp0]
      exact ENNReal.rpow_le_rpow
        (lintegral_mono fun x => ENNReal.rpow_le_rpow (measureMaximal_mono hGE f x) hp0.le)
        (by positivity)
    exact hle.trans (hB' w hw hchar D E hE hN p hp f hf)
  obtain ⟨hmom, hexp⟩ := overlap_bounds_of_maximalBound hGc hB'0 hβ heta hsp hmaxG
  refine ⟨fun q hq => (hmom q hq).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl),
    hexp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl)⟩
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hfac : 0 ≤ eta⁻¹ * q ^ β := mul_nonneg (inv_nonneg.2 heta.le) (Real.rpow_nonneg hq0.le β)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hfac

/-! ## Consequences of coordinate-projection exclusions  -/

/-- **Projection maximal estimate**: for `m ≥ 2` and `1 ≤ k ≤ m`, if `E ⊆ 𝒟`
shatters no `k + 1` coordinates (when `k < m`), then for `dμ = w dx` with `[w]_{A_s} ≤ A`
and the full range `1 < p < ∞`, `‖M_{E,μ} f‖_{L^p(μ)} ≤ C (p')^k ‖f‖_{L^p(μ)}`.
-/
public theorem projection_maximal_fullRange (d : Fin m → ℕ) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      (k < m → _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k) →
      ∀ p : ℝ, 1 < p →
        MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ (k : ℝ)) := by
  obtain ⟨C, -, hC⟩ := labelCountStrong_fullRange_of_pairwise d hm hd s hs A
    (∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) (k : ℝ) (Nat.cast_nonneg k)
  refine ⟨C, fun w hw hchar D E hE hex p hp => ?_⟩
  exact hC w hw hchar D E hE
    (fun T => pairwiseDistinctCount_real_le_projectionCount hE hk1 hkm hex T) p hp

/-- **Sparse exponential overlap from projection exclusions** (the label count under exclusions on every set of k + 1 coordinates and
the counting principle for geometric maximal operators (2)): for `m ≥ 2` and `1 ≤ k ≤ m`, if `E ⊆ 𝒟` shatters no `k + 1`
coordinates (when `k < m`), then for `dμ = w dx` with `[w]_{A_s} ≤ A` and every `0 < η ≤ 1`,
every `η`-sparse subfamily `G ⊆ E` satisfies
`∫_{sh G} exp(c (η h_G)^{1/k}) dμ ≤ C μ(sh G)`. -/
public theorem projection_sparse_exponential (d : Fin m → ℕ) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∃ c C : ℝ, 0 < c ∧ ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      (k < m → _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k) →
      ∀ (eta : ℝ) (G : Set (Rectangle d)), G ⊆ E → 0 < eta → eta ≤ 1 →
        MeasureSparse (weightedMeasure w) eta G →
        ∫⁻ x in shadow G,
            exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ (1 / (k : ℝ)))
            ∂(weightedMeasure w) ≤
          ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
  obtain ⟨c, C, hc, hC⟩ := labelCountSparseOverlap_of_pairwise d hm hd s hs A
    (∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) (k : ℝ) hkpos
  refine ⟨c, C, hc, fun w hw hchar D E hE hex eta G hGE heta _ hsp => ?_⟩
  exact (hC w hw hchar D E hE
    (fun T => pairwiseDistinctCount_real_le_projectionCount hE hk1 hkm hex T)
    eta G hGE heta hsp).2

/-- Rectangular `A_∞` form of the projection maximal estimate: for every rectangular `A_∞` density `w`, `‖M_{E,μ} f‖_{L^p(μ)} ≤ C (p')^k ‖f‖_{L^p(μ)}`
uniformly in the grid `D`, the family `E ⊆ 𝒟`, and the full range `1 < p < ∞`.
-/
public theorem projection_maximal_rectangularAInfty (d : Fin m → ℕ) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) {w : Point d → ℝ} (hw : RectangularAInfty w)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      (k < m → _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k) →
      ∀ p : ℝ, 1 < p →
        MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ (k : ℝ)) := by
  obtain ⟨s, hs, hw', hfin⟩ := hw
  obtain ⟨C, hC⟩ := projection_maximal_fullRange d hm hd s hs
    (rectangularCharacteristic s w).toReal k hk1 hkm
  have hchar : rectangularCharacteristic s w ≤
      ENNReal.ofReal (rectangularCharacteristic s w).toReal := by
    rw [ENNReal.ofReal_toReal hfin.ne]
  exact ⟨C, fun D E hE hex p hp => hC w hw' hchar D E hE hex p hp⟩

/-- The strong bound from projection exclusions, for every `p > 1`
`LabelCounting.LabelProjectionsStrong`. -/
public theorem labelProjectionsStrong_of_counts (d : Fin m → ℕ) :
    LabelCounting.LabelProjectionsStrong d := by
  intro hm hd s hs A k hk1 hkm
  obtain ⟨C, hC⟩ := projection_maximal_fullRange d hm hd s hs A k hk1 hkm
  exact ⟨C, fun w hw hchar D E hE hex p hp1 _ =>
    hC w hw hchar D E hE (fun _ => hex) p hp1⟩

/-! ## Second proof of Rey’s conjecture via the anchor (the maximal estimate for all signs) -/

/-- **Rey’s conjecture by counting, maximal estimate** (the maximal estimate for all signs): for `m ≥ 2`, a weakly incomparable dyadic family
`E ⊆ 𝒟` and `dμ = w dx` with `[w]_{A_s} ≤ A`, `‖M_{E,μ} f‖_{L^p(μ)} ≤ C (p')^{m - 1} ‖f‖_{L^p(μ)}`
for the full range `1 < p < ∞`, proved from `Anchor.pairwiseDistinctCount_real_le_of_weaklyIncomparable`
and the counting principle for geometric maximal operators (`β = m - 1`).
-/
public theorem counting_weak_maximal (d : Fin m → ℕ) :
    WeightedWeaklyIncomparableMaximal d := by
  intro hm hd s hs A
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hβ : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    rw [← hcast]
    exact Nat.cast_nonneg _
  obtain ⟨C, -, hC⟩ := labelCountStrong_fullRange_of_pairwise d hm hd s hs A
    ((2 : ℝ) ^ (m - 1)) ((m : ℝ) - 1) hβ
  refine ⟨C, fun w hw hchar D G hGD hweak p hp => ?_⟩
  refine hC w hw hchar D G hGD (fun T => ?_) p hp
  rw [← hcast]
  exact pairwiseDistinctCount_real_le_of_weaklyIncomparable hGD hweak T

/-- **Rey’s conjecture by counting, sparse exponential overlap** (the maximal estimate for all signs): for `m ≥ 2`, a weakly incomparable dyadic family `E ⊆ 𝒟`,
`dμ = w dx` with `[w]_{A_s} ≤ A`, `0 < η ≤ 1`, and every `η`-sparse subfamily `G ⊆ E` (not
restricted to finite subfamilies),
`∫_{sh G} exp(c (η h_G)^{1/(m - 1)}) dμ ≤ C μ(sh G)`.
-/
public theorem counting_weak_sparse_exponential (d : Fin m → ℕ) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      WeaklyIncomparable E →
      ∀ (eta : ℝ) (G : Set (Rectangle d)), G ⊆ E → 0 < eta → eta ≤ 1 →
        MeasureSparse (weightedMeasure w) eta G →
        ∫⁻ x in shadow G,
            exp (ENNReal.ofReal c *
              (ENNReal.ofReal eta * overlap G x) ^ (1 / ((m : ℝ) - 1)))
            ∂(weightedMeasure w) ≤
          ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hβ : (0 : ℝ) < (m : ℝ) - 1 := by
    rw [← hcast]
    exact_mod_cast (show 0 < m - 1 by omega)
  obtain ⟨c, C, hc, hC⟩ := labelCountSparseOverlap_of_pairwise d hm hd s hs A
    ((2 : ℝ) ^ (m - 1)) ((m : ℝ) - 1) hβ
  refine ⟨c, C, hc, fun w hw hchar D E hE hweak eta G hGE heta _ hsp => ?_⟩
  refine (hC w hw hchar D E hE (fun T => ?_) eta G hGE heta hsp).2
  rw [← hcast]
  exact pairwiseDistinctCount_real_le_of_weaklyIncomparable hE hweak T

/-- **Sparse overlap for weakly incomparable families by counting**: unconditional proof of
`Weighted.WeightedSparseOverlap d` via the weak incomparability with signs and the counting principle for geometric maximal operators
(`β = m - 1`). -/
public theorem counting_weak_sparseOverlap (d : Fin m → ℕ) :
    WeightedSparseOverlap d := by
  intro hm hd s hs A
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hβ : (0 : ℝ) < (m : ℝ) - 1 := by
    rw [← hcast]
    exact_mod_cast (show 0 < m - 1 by omega)
  obtain ⟨c, C, hc, hC⟩ := labelCountSparseOverlap_of_pairwise d hm hd s hs A
    ((2 : ℝ) ^ (m - 1)) ((m : ℝ) - 1) hβ
  refine ⟨C, c, hc, fun w hw hchar D G hGD hweak eta heta _ hsp => ?_⟩
  refine hC w hw hchar D G hGD (fun T => ?_) eta G subset_rfl heta hsp
  rw [← hcast]
  exact pairwiseDistinctCount_real_le_of_weaklyIncomparable hGD hweak T

/-- **Maximal estimate for all signs and rectangular `A_∞` densities.**
For `m ≥ 2` and `w ∈ A_∞` (rectangular), there exist
`c > 0` and `C` such that every weakly incomparable `E ⊆ 𝒟` satisfies the `L^p(μ)` bound
with `(p')^{m - 1}` for all `1 < p < ∞`, and every `η`-sparse subfamily `G ⊆ E`
(`0 < η ≤ 1`) satisfies `∫_{sh G} exp(c (η h_G)^{1/(m - 1)}) dμ ≤ C μ(sh G)`. -/
public theorem cor_counting_weak_maximal (d : Fin m → ℕ) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) {w : Point d → ℝ} (hw : RectangularAInfty w) :
    ∃ c C : ℝ, 0 < c ∧ ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)),
      E ⊆ gridRectangles D → WeaklyIncomparable E →
      (∀ p : ℝ, 1 < p →
        MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ ((m : ℝ) - 1))) ∧
      ∀ (eta : ℝ) (G : Set (Rectangle d)), G ⊆ E → 0 < eta → eta ≤ 1 →
        MeasureSparse (weightedMeasure w) eta G →
        ∫⁻ x in shadow G,
            exp (ENNReal.ofReal c *
              (ENNReal.ofReal eta * overlap G x) ^ (1 / ((m : ℝ) - 1)))
            ∂(weightedMeasure w) ≤
          ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  obtain ⟨s, hs, hw', hfin⟩ := hw
  set A := (rectangularCharacteristic s w).toReal
  have hchar : rectangularCharacteristic s w ≤ ENNReal.ofReal A :=
    (ENNReal.ofReal_toReal hfin.ne).ge
  obtain ⟨C₁, hC₁⟩ := counting_weak_maximal d hm hd s hs A
  obtain ⟨c, C₂, hc, hC₂⟩ := counting_weak_sparse_exponential d hm hd s hs A
  refine ⟨c, max C₁ C₂, hc, fun D E hE hweak =>
    ⟨fun p hp => ?_, fun eta G hGE heta heta1 hsp => ?_⟩⟩
  · refine LabelCounting.maximalBound_const_mono ?_ (hC₁ w hw' hchar D E hE hweak p hp)
    have hpow : 0 ≤ (p / (p - 1)) ^ ((m : ℝ) - 1) :=
      Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _
    exact mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hpow
  · exact (hC₂ w hw' hchar D E hE hweak eta G hGE heta heta1 hsp).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right C₁ C₂)) le_rfl)

/-! ## Mixed-sign endpoint and four-parameter Soria maximal/overlap consequences -/

/-- **Mixed-sign endpoint from the two-anchor count** (the dyadic endpoint under weak incomparability with mixed signs from
the weak incomparability with mixed signs and the counting principle for geometric maximal operators (1)): for `m ≥ 3` and a mixed-sign weakly
incomparable dyadic family `E ⊆ 𝒟`, `M_{E,μ}` satisfies the `L(log L)^{m - 2}` endpoint
estimate for every rectangular `A_s` weight. -/
public theorem signed_endpoint_of_anchor (d : Fin m → ℕ) :
    Signed.SignedDyadic d := by
  intro hm hd s hs A
  have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]
    norm_num
  have hα : (0 : ℝ) ≤ (m : ℝ) - 2 := by
    rw [← hcast]
    exact Nat.cast_nonneg _
  obtain ⟨C, hC⟩ := labelCountEndpoint_of_pairwise d (by omega) hd s hs A
    ((2 : ℝ) ^ (m - 2)) ((m : ℝ) - 2) hα
  refine ⟨C, fun w hw hchar D E P hE hP f hf lam hlam => ?_⟩
  refine hC w hw hchar D E hE (fun T => ?_) f hf lam hlam
  rw [← hcast]
  exact pairwiseWidthCount_real_le_of_signedWeaklyIncomparable hE hP T

/-- For a coupled weakly incomparable dyadic
family in four parameters and `dμ = w dx` with `[w]_{A_s} ≤ A`, the maximal
operator has a weak `L(log L)^{3/2}` endpoint and strong growth at most
`(p')²` for all `1 < p < ∞`. Every `η`-sparse subfamily `G` with
`0 < η ≤ 1` satisfies
`∫_{sh G} exp(c (η h_G)^{1/2}) dμ ≤ C μ(sh G)`. -/
public theorem soria_maximal_and_overlap_fullRange (d : Fin 4 → ℕ)
    (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      CoupledWeaklyIncomparable E →
        (∀ f : Point d → ℝ, LocallyIntegrable f (weightedMeasure w) → ∀ lam : ℝ, 0 < lam →
          weightedMeasure w {x | ENNReal.ofReal lam < measureMaximal (weightedMeasure w) E f x} ≤
            ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
              Real.log (Real.exp 1 + |f x| / lam) ^ (3 / 2 : ℝ)) ∂(weightedMeasure w)) ∧
        (∀ p : ℝ, 1 < p →
          MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ (2 : ℝ))) ∧
        ∀ (eta : ℝ) (G : Set (Rectangle d)), G ⊆ E → 0 < eta → eta ≤ 1 →
          MeasureSparse (weightedMeasure w) eta G →
          ∫⁻ x in shadow G,
              exp (ENNReal.ofReal c *
                (ENNReal.ofReal eta * overlap G x) ^ (1 / 2 : ℝ))
              ∂(weightedMeasure w) ≤
            ENNReal.ofReal C * weightedMeasure w (shadow G) := by
  obtain ⟨Ce, hCe⟩ := labelCountEndpoint_of_pairwise d (by norm_num) hd s hs A 4 (3 / 2)
    (by norm_num)
  obtain ⟨Cs, -, hCs⟩ := labelCountStrong_fullRange_of_pairwise d (by norm_num) hd s hs A 6 2
    (by norm_num)
  obtain ⟨c, Cx, hc, hCx⟩ := labelCountSparseOverlap_of_pairwise d (by norm_num) hd s hs A 6 2
    (by norm_num)
  refine ⟨c, max Ce (max Cs Cx), hc, fun w hw hchar D E hE hC => ⟨?_, ?_, ?_⟩⟩
  · intro f hf lam hlam
    refine (hCe w hw hchar D E hE (fun T => (soria_upper_counts_real_growth hE hC T).1)
        f hf lam hlam).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  · intro p hp
    refine LabelCounting.maximalBound_const_mono ?_
      (hCs w hw hchar D E hE (fun T => (soria_upper_counts_real_growth hE hC T).2) p hp)
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _)
  · intro eta G hGE heta _ hsp
    refine ((hCx w hw hchar D E hE (fun T => (soria_upper_counts_real_growth hE hC T).2)
        eta G hGE heta hsp).2).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))) le_rfl)

/-- The four-parameter Soria bounds for the full
strong range `1 < p < ∞` and for countable sparse subfamilies. -/
public theorem dyadicSoria_of_counts : Soria.DyadicSoria := by
  intro d hd s hs A
  obtain ⟨Ce, hCe⟩ := labelCountEndpoint_of_pairwise d (by norm_num) hd s hs A 4 (3 / 2)
    (by norm_num)
  obtain ⟨Cs, -, hCs⟩ := labelCountStrong_fullRange_of_pairwise d (by norm_num) hd s hs A 6 2
    (by norm_num)
  obtain ⟨c, Cx, hc, hCx⟩ := labelCountSparseOverlap_of_pairwise d (by norm_num) hd s hs A 6 2
    (by norm_num)
  refine ⟨c, max Ce (max Cs Cx), hc, fun w hw hchar D E hE hC => ⟨?_, ?_, ?_⟩⟩
  · intro f hf lam hlam
    refine (hCe w hw hchar D E hE (fun T => (soria_upper_counts_real_growth hE hC T).1)
        f hf lam hlam).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  · intro p hp _
    refine LabelCounting.maximalBound_const_mono ?_
      (hCs w hw hchar D E hE (fun T => (soria_upper_counts_real_growth hE hC T).2) p hp)
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _)
  · intro eta G hGE heta hsp
    refine ((hCx w hw hchar D E hE (fun T => (soria_upper_counts_real_growth hE hC T).2)
        eta (G : Set (Rectangle d)) hGE heta hsp).2).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))) le_rfl)

end Zygmund.DyadicFamilies.HalfOpen.Counts.Applications
