module

public import Zygmund.Weights.Definitions
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# One-parameter dyadic maximal functions

Let `D` be a dyadic cube grid in `ℝⁿ` and `ν` a measure on `ℝⁿ`. Write
`⟨F⟩^ν_Q = ν(Q)⁻¹ ∫_Q F dν` for the `ν`-average of `F ≥ 0` over a cube `Q`, and
`M^ν_D F = sup_{Q ∈ D} 1_Q ⟨F⟩^ν_Q` for the `ν`-average maximal function over all cubes of
`D`, at all scales. For Lebesgue measure this is the dyadic maximal function `M_D`.

This module proves the two standard one-parameter estimates used to bound the strong
maximal function on weighted spaces.

* **Dyadic Doob inequality.** For every measure `ν`,
  `t ν{M^ν_D F > t} ≤ ∫ F dν`, and for `1 < p < ∞`, if `ν` is s-finite,
  `∫ (M^ν_D F)^p dν ≤ 2^p p/(p-1) ∫ F^p dν`. The weak bound uses the disjoint maximal
  cubes of a level set (after restricting to cubes of side at most `2^N`); the strong bound
  follows by splitting `F` at height `t/2` and the layer-cake formula.
* **Weighted bound for `M_D`.** If `v > 0` and
  `[v]_{A_p,D} = sup_{Q ∈ D} ⟨v⟩_Q ⟨v^{-1/(p-1)}⟩_Q^{p-1} ≤ A`, then
  `∫ (M_D f)^p v ≤ A^{p'} C_{p'} C_p ∫ f^p v`, where `C_q = 2^q q/(q-1)` is the Doob
  constant and `p' = p/(p-1)`. This is Lerner's argument (A. K. Lerner, *An elementary
  approach to several results on the Hardy–Littlewood maximal operator*, Proc. Amer. Math.
  Soc. 136 (2008)): with `σ = v^{-1/(p-1)}`, the `A_p` condition gives the pointwise bound
  `(M_D f)^{p-1} ≤ A M^v_D((M^σ_D(f σ⁻¹))^{p-1} v⁻¹)`, and Doob's inequality is applied
  for `v dx` and for `σ dx`.

Averages and maximal functions take values in `[0, ∞]`. Division is division in `[0, ∞]`,
so an average over a cube of `ν`-measure `0` or `∞` vanishes.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

noncomputable section

variable {n : ℕ}

/-! ## Cube averages and the dyadic maximal function -/

/-- The `ν`-average `⟨F⟩^ν_Q = ν(Q)⁻¹ ∫_Q F dν` of a function `F ≥ 0` over a box `Q`. -/
def cubeAverage (ν : Measure (Fin n → ℝ)) (Q : BoxIntegral.Box (Fin n))
    (F : (Fin n → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ y in (Q : Set (Fin n → ℝ)), F y ∂ν) / ν (Q : Set (Fin n → ℝ))

/-- The dyadic maximal function `M^ν_D F(x) = sup_{Q ∈ D, x ∈ Q} ⟨F⟩^ν_Q`, the supremum
over the cubes of `D` of all scales containing `x`. -/
def cubeMaximal (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (F : (Fin n → ℝ) → ℝ≥0∞)
    (x : Fin n → ℝ) : ℝ≥0∞ :=
  ⨆ k : ℤ, ⨆ Q ∈ D.cubes k, ⨆ (_ : x ∈ (Q : Set (Fin n → ℝ))), cubeAverage ν Q F

/-- The dyadic maximal function restricted to the cubes of side at most `2 ^ N`. -/
def cubeMaximalLE (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (N : ℤ)
    (F : (Fin n → ℝ) → ℝ≥0∞) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ⨆ k ∈ Set.Iic N, ⨆ Q ∈ D.cubes k, ⨆ (_ : x ∈ (Q : Set (Fin n → ℝ))), cubeAverage ν Q F

/-- The restricted supremum `⨆ (_ : x ∈ Q), c` is the indicator of `Q` with value `c`. -/
private theorem iSup_mem_box_eq_indicator (Q : BoxIntegral.Box (Fin n)) (c : ℝ≥0∞) :
    (fun x => ⨆ (_ : x ∈ (Q : Set (Fin n → ℝ))), c) =
      (Q : Set (Fin n → ℝ)).indicator fun _ => c := by
  funext x
  by_cases hx : x ∈ (Q : Set (Fin n → ℝ)) <;> simp [hx]

/-- Each average over a cube `Q ∋ x` of `D` is at most `M^ν_D F(x)`. -/
theorem cubeAverage_le_cubeMaximal {ν : Measure (Fin n → ℝ)} {D : CubeGrid n} {k : ℤ}
    {Q : BoxIntegral.Box (Fin n)} (hQ : Q ∈ D.cubes k) {x : Fin n → ℝ}
    (hx : x ∈ (Q : Set (Fin n → ℝ))) (F : (Fin n → ℝ) → ℝ≥0∞) :
    cubeAverage ν Q F ≤ cubeMaximal ν D F x :=
  le_iSup_of_le k (le_iSup₂_of_le Q hQ (le_iSup_of_le hx le_rfl))

/-- `M^ν_D F` is a countable supremum of constant multiples of cube indicators. -/
theorem measurable_cubeMaximal (ν : Measure (Fin n → ℝ)) (D : CubeGrid n)
    (F : (Fin n → ℝ) → ℝ≥0∞) : Measurable (cubeMaximal ν D F) := by
  unfold cubeMaximal
  refine Measurable.iSup fun k => Measurable.biSup _ (CubeGrid.countable_cubes D k) fun Q _ => ?_
  rw [iSup_mem_box_eq_indicator]
  exact measurable_const.indicator (measurableSet_box Q)

theorem measurable_cubeMaximalLE (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (N : ℤ)
    (F : (Fin n → ℝ) → ℝ≥0∞) : Measurable (cubeMaximalLE ν D N F) := by
  unfold cubeMaximalLE
  refine Measurable.biSup _ (Set.to_countable _) fun k _ =>
    Measurable.biSup _ (CubeGrid.countable_cubes D k) fun Q _ => ?_
  rw [iSup_mem_box_eq_indicator]
  exact measurable_const.indicator (measurableSet_box Q)

/-- `M^ν_D F` is the increasing limit of the restricted maximal functions. -/
theorem cubeMaximal_eq_iSup_cubeMaximalLE (ν : Measure (Fin n → ℝ)) (D : CubeGrid n)
    (F : (Fin n → ℝ) → ℝ≥0∞) (x : Fin n → ℝ) :
    cubeMaximal ν D F x = ⨆ N : ℕ, cubeMaximalLE ν D N F x := by
  refine le_antisymm (iSup_le fun k => ?_)
    (iSup_le fun N => iSup₂_le fun k _ => le_iSup_of_le k le_rfl)
  refine le_iSup_of_le k.toNat ?_
  unfold cubeMaximalLE
  exact le_iSup₂_of_le (f := fun j (_ : j ∈ Set.Iic ((k.toNat : ℕ) : ℤ)) =>
    ⨆ Q ∈ D.cubes j, ⨆ (_ : x ∈ (Q : Set (Fin n → ℝ))), cubeAverage ν Q F) k
    (Set.mem_Iic.2 (Int.self_le_toNat k)) le_rfl

theorem cubeMaximalLE_mono (ν : Measure (Fin n → ℝ)) (D : CubeGrid n)
    (F : (Fin n → ℝ) → ℝ≥0∞) (x : Fin n → ℝ) {N N' : ℤ} (h : N ≤ N') :
    cubeMaximalLE ν D N F x ≤ cubeMaximalLE ν D N' F x :=
  iSup₂_le fun k hk => le_iSup₂_of_le (f := fun k (_ : k ∈ Set.Iic N') =>
    ⨆ Q ∈ D.cubes k, ⨆ (_ : x ∈ (Q : Set (Fin n → ℝ))), cubeAverage ν Q F) k
    (Set.mem_Iic.2 (le_trans (Set.mem_Iic.1 hk) h)) le_rfl

/-! ## The weak `(1,1)` inequality -/

/-- If `t ≤ ⟨F⟩^ν_Q`, then `t ν(Q) ≤ ∫_Q F dν`. -/
theorem mul_measure_le_setLIntegral_of_le_cubeAverage {ν : Measure (Fin n → ℝ)}
    {Q : BoxIntegral.Box (Fin n)} {F : (Fin n → ℝ) → ℝ≥0∞} {t : ℝ≥0∞}
    (h : t ≤ cubeAverage ν Q F) :
    t * ν (Q : Set (Fin n → ℝ)) ≤ ∫⁻ y in (Q : Set (Fin n → ℝ)), F y ∂ν :=
  ENNReal.mul_le_of_le_div h

/-- **Weak `(1,1)` inequality for cubes of bounded size.** The level set
`{M^ν_{D,N} F > t}` is the disjoint union of the maximal cubes `Q` of side at most `2^N`
with `⟨F⟩^ν_Q > t`; on each of them `t ν(Q) ≤ ∫_Q F dν`. -/
theorem mul_measure_lt_cubeMaximalLE_le (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (N : ℤ)
    (F : (Fin n → ℝ) → ℝ≥0∞) (t : ℝ≥0∞) :
    t * ν {x | t < cubeMaximalLE ν D N F x} ≤ ∫⁻ x, F x ∂ν := by
  classical
  -- The maximal cubes of side at most `2 ^ N` whose average exceeds `t`.
  set T : Set (BoxIntegral.Box (Fin n)) := {Q | ∃ k ≤ N, Q ∈ D.cubes k ∧
    t < cubeAverage ν Q F ∧ ∀ l, k < l → l ≤ N → ∀ Q' ∈ D.cubes l,
      (Q : Set (Fin n → ℝ)) ⊆ Q' → cubeAverage ν Q' F ≤ t} with hT
  have hset : {x | t < cubeMaximalLE ν D N F x} = ⋃ Q ∈ T, (Q : Set (Fin n → ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      simp only [cubeMaximalLE, lt_iSup_iff, Set.mem_Iic, exists_prop] at hx
      -- the largest admissible scale of a cube containing `x` with large average
      obtain ⟨k₀, hk₀, Q₀, hQ₀, hxQ₀, ht₀⟩ := hx
      obtain ⟨k, ⟨hkN, Q, hQ, hxQ, htQ⟩, hmax⟩ := Int.exists_greatest_of_bdd
        (P := fun k => k ≤ N ∧ ∃ Q ∈ D.cubes k, x ∈ (Q : Set (Fin n → ℝ)) ∧
          t < cubeAverage ν Q F)
        ⟨N, fun z hz => hz.1⟩ ⟨k₀, hk₀, Q₀, hQ₀, hxQ₀, ht₀⟩
      refine ⟨Q, ⟨k, hkN, hQ, htQ, fun l hkl hlN Q' hQ' hsub => ?_⟩, hxQ⟩
      by_contra hlt
      exact absurd (hmax l ⟨hlN, Q', hQ', hsub hxQ, lt_of_not_ge hlt⟩) (not_le.2 hkl)
    · rintro ⟨Q, ⟨k, hkN, hQ, htQ, -⟩, hxQ⟩
      refine lt_of_lt_of_le htQ ?_
      exact le_iSup₂_of_le (f := fun k (_ : k ∈ Set.Iic N) =>
        ⨆ Q ∈ D.cubes k, ⨆ (_ : x ∈ (Q : Set (Fin n → ℝ))), cubeAverage ν Q F) k
        (Set.mem_Iic.2 hkN) (le_iSup₂_of_le Q hQ (le_iSup_of_le hxQ le_rfl))
  have hcount : T.Countable := (CubeGrid.countable_iUnion_cubes D).mono fun Q hQ => by
    obtain ⟨k, -, hk, -⟩ := hQ
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  have hdisj : T.PairwiseDisjoint (fun Q => (Q : Set (Fin n → ℝ))) := by
    intro Q₁ h₁ Q₂ h₂ hne
    obtain ⟨k₁, hk₁N, hQ₁, ht₁, hmax₁⟩ := h₁
    obtain ⟨k₂, hk₂N, hQ₂, ht₂, hmax₂⟩ := h₂
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    by_contra hne'
    have hint := Set.nonempty_iff_ne_empty.2 hne'
    rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
    · have hsub := CubeGrid.subset_of_le D hQ₁ hQ₂ hlt.le hint
      exact absurd (hmax₁ k₂ hlt hk₂N Q₂ hQ₂ hsub) (not_le.2 ht₂)
    · subst heq
      exact hne (CubeGrid.eq_of_mem_of_nonempty D hQ₁ hQ₂ hint)
    · have hsub := CubeGrid.subset_of_le D hQ₂ hQ₁ hgt.le (by rwa [Set.inter_comm])
      exact absurd (hmax₂ k₁ hgt hk₁N Q₁ hQ₁ hsub) (not_le.2 ht₁)
  have hmeas : ∀ Q ∈ T, MeasurableSet (Q : Set (Fin n → ℝ)) := fun Q _ => measurableSet_box Q
  rw [hset, measure_biUnion hcount hdisj hmeas, ← ENNReal.tsum_mul_left]
  calc ∑' Q : T, t * ν (Q : Set (Fin n → ℝ))
      ≤ ∑' Q : T, ∫⁻ y in (Q : Set (Fin n → ℝ)), F y ∂ν := by
        refine tsum_le_tsum fun Q => ?_
        obtain ⟨k, -, -, ht, -⟩ := Q.2
        exact mul_measure_le_setLIntegral_of_le_cubeAverage ht.le
    _ = ∫⁻ y in ⋃ Q ∈ T, (Q : Set (Fin n → ℝ)), F y ∂ν :=
        (lintegral_biUnion hcount hmeas hdisj F).symm
    _ ≤ ∫⁻ x, F x ∂ν := setLIntegral_le_lintegral _ _

/-- **Weak `(1,1)` inequality (dyadic Doob).** For every measure `ν`,
`t ν{M^ν_D F > t} ≤ ∫ F dν`. -/
theorem mul_measure_lt_cubeMaximal_le (ν : Measure (Fin n → ℝ)) (D : CubeGrid n)
    (F : (Fin n → ℝ) → ℝ≥0∞) (t : ℝ≥0∞) :
    t * ν {x | t < cubeMaximal ν D F x} ≤ ∫⁻ x, F x ∂ν := by
  have hset : {x | t < cubeMaximal ν D F x} =
      ⋃ N : ℕ, {x | t < cubeMaximalLE ν D N F x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, cubeMaximal_eq_iSup_cubeMaximalLE, lt_iSup_iff]
  have hmono : Monotone fun N : ℕ => {x | t < cubeMaximalLE ν D N F x} := by
    intro N N' h x hx
    exact lt_of_lt_of_le hx (cubeMaximalLE_mono ν D F x (by exact_mod_cast h))
  rw [hset, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun N => mul_measure_lt_cubeMaximalLE_le ν D N F t

/-! ## The strong `L^p` inequality -/

/-- Splitting `F` at height `c`: `M^ν_D F ≤ M^ν_D(F 1_{F > c}) + c`. -/
theorem cubeMaximal_le_add_indicator (ν : Measure (Fin n → ℝ)) (D : CubeGrid n)
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) (c : ℝ≥0∞) (x : Fin n → ℝ) :
    cubeMaximal ν D F x ≤ cubeMaximal ν D ({y | c < F y}.indicator F) x + c := by
  have hS : MeasurableSet {y | c < F y} := measurableSet_lt measurable_const hF
  refine iSup_le fun k => iSup₂_le fun Q hQ => iSup_le fun hx => ?_
  refine le_trans ?_ (add_le_add (cubeAverage_le_cubeMaximal hQ hx _) le_rfl)
  unfold cubeAverage
  have hsplit : ∫⁻ y in (Q : Set (Fin n → ℝ)), F y ∂ν =
      ∫⁻ y in (Q : Set (Fin n → ℝ)), {y | c < F y}.indicator F y ∂ν +
        ∫⁻ y in (Q : Set (Fin n → ℝ)), {y | c < F y}ᶜ.indicator F y ∂ν := by
    rw [← lintegral_add_left (hF.indicator hS)]
    refine lintegral_congr fun y => ?_
    rw [Set.indicator_self_add_compl_apply]
  have hsmall : ∫⁻ y in (Q : Set (Fin n → ℝ)), {y | c < F y}ᶜ.indicator F y ∂ν ≤
      c * ν (Q : Set (Fin n → ℝ)) := by
    calc ∫⁻ y in (Q : Set (Fin n → ℝ)), {y | c < F y}ᶜ.indicator F y ∂ν
        ≤ ∫⁻ _ in (Q : Set (Fin n → ℝ)), c ∂ν := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ {y | c < F y}ᶜ
          · rw [Set.indicator_of_mem hy]
            simpa using hy
          · rw [Set.indicator_of_notMem hy]
            exact bot_le
      _ = c * ν (Q : Set (Fin n → ℝ)) := setLIntegral_const _ _
  rw [hsplit, ENNReal.add_div]
  exact add_le_add le_rfl (ENNReal.div_le_of_le_mul hsmall)

/-- For `t > 0`: `(t/2) ν{M^ν_D F > t} ≤ ∫_{F > t/2} F dν`, by the weak `(1,1)` inequality
for `F 1_{F > t/2}`. -/
theorem half_mul_measure_lt_cubeMaximal_le (ν : Measure (Fin n → ℝ)) (D : CubeGrid n)
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t / 2) * ν {x | ENNReal.ofReal t < cubeMaximal ν D F x} ≤
      ∫⁻ x, {y | ENNReal.ofReal (t / 2) < F y}.indicator F x ∂ν := by
  refine le_trans (mul_le_mul' le_rfl (measure_mono fun x hx => ?_))
    (mul_measure_lt_cubeMaximal_le ν D _ _)
  have hx : ENNReal.ofReal t < cubeMaximal ν D F x := hx
  show ENNReal.ofReal (t / 2) <
    cubeMaximal ν D ({y | ENNReal.ofReal (t / 2) < F y}.indicator F) x
  by_contra hle
  have hle := le_of_not_gt hle
  have h1 := cubeMaximal_le_add_indicator ν D hF (ENNReal.ofReal (t / 2)) x
  have h2 : ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) = ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  exact lt_irrefl _ (lt_of_lt_of_le hx (h1.trans ((add_le_add hle le_rfl).trans h2.le)))

/-- `∫_{t > 0, t/c < b} t^q dt = (c b)^{q+1}/(q+1)` for `b ≥ 0`, `c > 0` and `q > -1`. -/
theorem lintegral_indicator_div_lt_rpow {c b q : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hq : -1 < q) :
    ∫⁻ t in Set.Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal (t / c) < ENNReal.ofReal b}.indicator
        (fun t => ENNReal.ofReal (t ^ q)) t =
      ENNReal.ofReal ((c * b) ^ (q + 1) / (q + 1)) := by
  have hS : MeasurableSet {t : ℝ | ENNReal.ofReal (t / c) < ENNReal.ofReal b} :=
    measurableSet_lt (measurable_id.div_const c).ennreal_ofReal measurable_const
  have hset : {t : ℝ | ENNReal.ofReal (t / c) < ENNReal.ofReal b} ∩ Set.Ioi 0 =
      Set.Ioo 0 (c * b) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨h, ht⟩
      refine ⟨ht, ?_⟩
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg ht.le hc.le), div_lt_iff₀ hc] at h
      linarith
    · rintro ⟨ht, h⟩
      refine ⟨?_, ht⟩
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg ht.le hc.le), div_lt_iff₀ hc]
      linarith
  have hcb : 0 ≤ c * b := mul_nonneg hc.le hb
  have hint : IntegrableOn (fun t : ℝ => t ^ q) (Set.Ioo 0 (c * b)) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c * b) hq).1).mono_set
      Set.Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 (c * b))] fun t : ℝ => t ^ q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using Real.rpow_nonneg ht.1.le q
  rw [lintegral_indicator hS, Measure.restrict_restrict hS, hset,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcb,
    integral_rpow (Or.inl hq), Real.zero_rpow (by linarith : q + 1 ≠ 0), sub_zero]

/-- The layer-cake bound `a^p ≤ p ∫_0^∞ t^{p-1} 1_{t < a} dt` for `a ∈ [0, ∞]` and
`p ≥ 1` (with equality). -/
theorem rpow_le_lintegral_indicator_lt {p : ℝ} (hp : 1 ≤ p) (a : ℝ≥0∞) :
    a ^ p ≤ ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
      {t : ℝ | ENNReal.ofReal t < a}.indicator (fun t => ENNReal.ofReal (t ^ (p - 1))) t := by
  have hp0 : 0 < p := by linarith
  have hfin : ∀ b : ℝ, 0 ≤ b → ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
      {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal b}.indicator
        (fun t => ENNReal.ofReal (t ^ (p - 1))) t = ENNReal.ofReal (b ^ p) := by
    intro b hb
    have h := lintegral_indicator_div_lt_rpow one_pos hb (by linarith : -1 < p - 1)
    simp only [div_one, one_mul, sub_add_cancel] at h
    rw [h, ← ENNReal.ofReal_mul hp0.le, mul_div_cancel₀ _ hp0.ne']
  rcases eq_or_ne a ⊤ with rfl | ha
  · -- the integral is infinite
    rw [ENNReal.top_rpow_of_pos hp0]
    refine le_of_eq (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_).symm
    have hb : (0 : ℝ) ≤ max (r : ℝ) 1 := le_trans zero_le_one (le_max_right _ _)
    calc (r : ℝ≥0∞) = ENNReal.ofReal r := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (max (r : ℝ) 1 ^ p) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (r : ℝ) ≤ max (r : ℝ) 1 := le_max_left _ _
            _ = max (r : ℝ) 1 ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ max (r : ℝ) 1 ^ p := Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hp
      _ = _ := (hfin _ hb).symm
      _ ≤ _ := by
          refine mul_le_mul' le_rfl (lintegral_mono fun t => ?_)
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, ENNReal.ofReal_lt_top, ite_true]
          split_ifs <;> simp
  · obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 ≤ b ∧ a = ENNReal.ofReal b :=
      ⟨a.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal ha).symm⟩
    rw [hfin b hb, ENNReal.ofReal_rpow_of_nonneg hb hp0.le]

/-- `(∫_0^∞ t^{p-2} 1_{t/2 < a} dt) a ≤ 2^{p-1}/(p-1) a^p` for `a ∈ [0, ∞]`, `p > 1`. -/
theorem lintegral_indicator_half_lt_mul_le {p : ℝ} (hp : 1 < p) (a : ℝ≥0∞) :
    (∫⁻ t in Set.Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal (t / 2) < a}.indicator
        (fun t => ENNReal.ofReal (t ^ (p - 2))) t) * a ≤
      ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * a ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [ENNReal.top_rpow_of_pos hp0, ENNReal.mul_top (ENNReal.ofReal_pos.2
      (div_pos (Real.rpow_pos_of_pos two_pos _) hp1)).ne']
    exact le_top
  · obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 ≤ b ∧ a = ENNReal.ofReal b :=
      ⟨a.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal ha).symm⟩
    rw [lintegral_indicator_div_lt_rpow two_pos hb (by linarith : -1 < p - 2),
      show p - 2 + 1 = p - 1 by ring, ENNReal.ofReal_rpow_of_nonneg hb hp0.le,
      ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg (by positivity) _) hp1.le),
      ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg zero_le_two _) hp1.le)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    have key : b ^ (p - 1) * b = b ^ p := by
      conv_rhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add' hb (by linarith), Real.rpow_one]
    rw [Real.mul_rpow zero_le_two hb, ← key]
    ring

/-- **Strong inequality (dyadic Doob).** For an s-finite measure `ν`, a measurable `F ≥ 0`
and `1 < p < ∞`, `∫ (M^ν_D F)^p dν ≤ 2^p p/(p-1) ∫ F^p dν`. Layer cake:
`∫ (M^ν_D F)^p dν = p ∫_0^∞ t^{p-1} ν{M^ν_D F > t} dt
  ≤ 2p ∫_0^∞ t^{p-2} ∫_{F > t/2} F dν dt = 2p ∫ F ∫_0^{2F} t^{p-2} dt dν`. -/
theorem lintegral_cubeMaximal_rpow_le (ν : Measure (Fin n → ℝ)) [SFinite ν] (D : CubeGrid n)
    {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, cubeMaximal ν D F x ^ p ∂ν ≤
      ENNReal.ofReal (2 ^ p * p / (p - 1)) * ∫⁻ x, F x ^ p ∂ν := by
  set G := cubeMaximal ν D F with hG_def
  have hG : Measurable G := measurable_cubeMaximal ν D F
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hind : ∀ x, Measurable fun t : ℝ => {t : ℝ | ENNReal.ofReal (t / 2) < F x}.indicator
      (fun t => ENNReal.ofReal (t ^ (p - 2))) t := fun x =>
    ((measurable_id.pow_const _).ennreal_ofReal).indicator
      (measurableSet_lt (measurable_id.div_const 2).ennreal_ofReal measurable_const)
  calc ∫⁻ x, G x ^ p ∂ν
      ≤ ∫⁻ x, ENNReal.ofReal p * (∫⁻ t in Set.Ioi (0 : ℝ),
          {t : ℝ | ENNReal.ofReal t < G x}.indicator
            (fun t => ENNReal.ofReal (t ^ (p - 1))) t) ∂ν :=
        lintegral_mono fun x => rpow_le_lintegral_indicator_lt hp.le (G x)
    _ = ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (p - 1)) * ν {x | ENNReal.ofReal t < G x} := by
        rw [lintegral_const_mul' (ENNReal.ofReal p) _ ENNReal.ofReal_ne_top]
        congr 1
        have hmeas : Measurable (Function.uncurry fun (x : Fin n → ℝ) (t : ℝ) =>
            {t : ℝ | ENNReal.ofReal t < G x}.indicator
              (fun t => ENNReal.ofReal (t ^ (p - 1))) t) := by
          have : (Function.uncurry fun (x : Fin n → ℝ) (t : ℝ) =>
              {t : ℝ | ENNReal.ofReal t < G x}.indicator
                (fun t => ENNReal.ofReal (t ^ (p - 1))) t) =
              {z : (Fin n → ℝ) × ℝ | ENNReal.ofReal z.2 < G z.1}.indicator
                (fun z => ENNReal.ofReal (z.2 ^ (p - 1))) := by
            funext z
            simp only [Function.uncurry, Set.indicator_apply, Set.mem_ofPred_eq]
          rw [this]
          exact ((measurable_snd.pow_const _).ennreal_ofReal).indicator
            (measurableSet_lt measurable_snd.ennreal_ofReal (hG.comp measurable_fst))
        rw [lintegral_lintegral_swap hmeas.aemeasurable]
        refine lintegral_congr fun t => ?_
        rw [← lintegral_indicator_const (measurableSet_lt measurable_const hG)]
        refine lintegral_congr fun x => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    _ ≤ ENNReal.ofReal p * (ENNReal.ofReal 2 * ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (p - 2)) *
            ∫⁻ x, {y | ENNReal.ofReal (t / 2) < F y}.indicator F x ∂ν) := by
        rw [← lintegral_const_mul' (ENNReal.ofReal 2) _ ENNReal.ofReal_ne_top]
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
        have ht : 0 < t := ht
        have hsplit : ENNReal.ofReal (t ^ (p - 1)) =
            ENNReal.ofReal 2 * ENNReal.ofReal (t ^ (p - 2)) * ENNReal.ofReal (t / 2) := by
          rw [← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_mul (mul_nonneg zero_le_two (Real.rpow_nonneg ht.le _))]
          congr 1
          rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one ht.ne']
          ring
        rw [hsplit, mul_assoc, mul_assoc]
        exact mul_le_mul' le_rfl
          (mul_le_mul' le_rfl (half_mul_measure_lt_cubeMaximal_le ν D hF ht))
    _ = ENNReal.ofReal p * (ENNReal.ofReal 2 * ∫⁻ x, (∫⁻ t in Set.Ioi (0 : ℝ),
          {t : ℝ | ENNReal.ofReal (t / 2) < F x}.indicator
            (fun t => ENNReal.ofReal (t ^ (p - 2))) t * F x) ∂ν) := by
        congr 2
        have hmeas : Measurable (Function.uncurry fun (x : Fin n → ℝ) (t : ℝ) =>
            {t : ℝ | ENNReal.ofReal (t / 2) < F x}.indicator
              (fun t => ENNReal.ofReal (t ^ (p - 2))) t * F x) := by
          have : (Function.uncurry fun (x : Fin n → ℝ) (t : ℝ) =>
              {t : ℝ | ENNReal.ofReal (t / 2) < F x}.indicator
                (fun t => ENNReal.ofReal (t ^ (p - 2))) t * F x) =
              fun z : (Fin n → ℝ) × ℝ =>
                {z : (Fin n → ℝ) × ℝ | ENNReal.ofReal (z.2 / 2) < F z.1}.indicator
                  (fun z => ENNReal.ofReal (z.2 ^ (p - 2))) z * F z.1 := by
            funext z
            simp only [Function.uncurry, Set.indicator_apply, Set.mem_ofPred_eq]
          rw [this]
          exact (((measurable_snd.pow_const _).ennreal_ofReal).indicator
            (measurableSet_lt (measurable_snd.div_const 2).ennreal_ofReal
              (hF.comp measurable_fst))).mul (hF.comp measurable_fst)
        rw [lintegral_lintegral_swap hmeas.aemeasurable]
        refine lintegral_congr fun t => ?_
        rw [← lintegral_const_mul _ (hF.indicator (measurableSet_lt measurable_const hF))]
        refine lintegral_congr fun x => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> simp
    _ ≤ ENNReal.ofReal p * (ENNReal.ofReal 2 *
          ∫⁻ x, ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * F x ^ p ∂ν) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono fun x => ?_))
        rw [lintegral_mul_const _ (hind x)]
        exact lintegral_indicator_half_lt_mul_le hp (F x)
    _ = ENNReal.ofReal (2 ^ p * p / (p - 1)) * ∫⁻ x, F x ^ p ∂ν := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul hp0.le,
          ← ENNReal.ofReal_mul (mul_nonneg hp0.le zero_le_two)]
        congr 2
        rw [Real.rpow_sub_one two_ne_zero]
        field_simp

/-! ## Weighted bound for the Lebesgue-average dyadic maximal function -/

/-- The dual weight `σ = V^{-1/(p-1)}` of a weight `V` and an exponent `p > 1`. -/
def dualWeight (p : ℝ) (V : (Fin n → ℝ) → ℝ≥0∞) : (Fin n → ℝ) → ℝ≥0∞ :=
  fun x => V x ^ (-(p - 1)⁻¹)

/-- The dyadic characteristic `[V]_{A_p,D} = sup_{Q ∈ D} ⟨V⟩_Q ⟨V^{-1/(p-1)}⟩_Q^{p-1}`, the
supremum over the cubes of `D`, with Lebesgue averages. -/
def cubeCharacteristic (D : CubeGrid n) (p : ℝ) (V : (Fin n → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ k : ℤ, ⨆ Q ∈ D.cubes k,
    cubeAverage volume Q V * cubeAverage volume Q (dualWeight p V) ^ (p - 1)

theorem volume_box_ne_zero (Q : BoxIntegral.Box (Fin n)) :
    volume (Q : Set (Fin n → ℝ)) ≠ 0 := by
  rw [BoxIntegral.Box.coe_eq_pi, Real.volume_pi_Ioc]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  rw [Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
  exact Q.lower_lt_upper j

theorem volume_box_ne_top (Q : BoxIntegral.Box (Fin n)) :
    volume (Q : Set (Fin n → ℝ)) ≠ ⊤ := by
  rw [BoxIntegral.Box.coe_eq_pi, Real.volume_pi_Ioc]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

theorem dualWeight_ne_zero {V : (Fin n → ℝ) → ℝ≥0∞} {x : Fin n → ℝ} (h0 : V x ≠ 0)
    (ht : V x ≠ ⊤) (p : ℝ) : dualWeight p V x ≠ 0 := by
  simp [dualWeight, ENNReal.rpow_eq_zero_iff, h0, ht]

theorem dualWeight_ne_top {V : (Fin n → ℝ) → ℝ≥0∞} {x : Fin n → ℝ} (h0 : V x ≠ 0)
    (ht : V x ≠ ⊤) (p : ℝ) : dualWeight p V x ≠ ⊤ := by
  simp [dualWeight, ENNReal.rpow_eq_top_iff, h0, ht]

/-- `v (m^{p-1} v⁻¹)^{p'} = v^{-1/(p-1)} m^p` for `0 < v < ∞`, `p' = p/(p-1)`. -/
theorem mul_rpow_conj_eq {v m : ℝ≥0∞} (hv0 : v ≠ 0) (hvt : v ≠ ⊤) {p : ℝ} (hp : 1 < p) :
    v * (m ^ (p - 1) * v⁻¹) ^ (p / (p - 1)) = v ^ (-(p - 1)⁻¹) * m ^ p := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hq : 0 ≤ p / (p - 1) := div_nonneg (by linarith) (by linarith)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul,
    show (p - 1) * (p / (p - 1)) = p by field_simp, ENNReal.inv_rpow, ← ENNReal.rpow_neg]
  calc v * (m ^ p * v ^ (-(p / (p - 1))))
      = (v ^ (1 : ℝ) * v ^ (-(p / (p - 1)))) * m ^ p := by rw [ENNReal.rpow_one]; ring
    _ = v ^ ((1 : ℝ) + -(p / (p - 1))) * m ^ p := by rw [← ENNReal.rpow_add _ _ hv0 hvt]
    _ = v ^ (-(p - 1)⁻¹) * m ^ p := by
        congr 2
        field_simp
        ring

/-- `σ (f σ⁻¹)^p = v f^p` for `σ = v^{-1/(p-1)}` and `0 < v < ∞`. -/
theorem dual_mul_rpow_eq {v f : ℝ≥0∞} (hv0 : v ≠ 0) (hvt : v ≠ ⊤) {p : ℝ} (hp : 1 < p) :
    v ^ (-(p - 1)⁻¹) * (f * (v ^ (-(p - 1)⁻¹))⁻¹) ^ p = v * f ^ p := by
  have hp1 : p - 1 ≠ 0 := by linarith
  have hs0 : v ^ (-(p - 1)⁻¹) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hv0, hvt]
  have hst : v ^ (-(p - 1)⁻¹) ≠ ⊤ := by simp [ENNReal.rpow_eq_top_iff, hv0, hvt]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ENNReal.inv_rpow, ← ENNReal.rpow_neg]
  calc v ^ (-(p - 1)⁻¹) * (f ^ p * (v ^ (-(p - 1)⁻¹)) ^ (-p))
      = ((v ^ (-(p - 1)⁻¹)) ^ (1 : ℝ) * (v ^ (-(p - 1)⁻¹)) ^ (-p)) * f ^ p := by
        rw [ENNReal.rpow_one]; ring
    _ = (v ^ (-(p - 1)⁻¹)) ^ ((1 : ℝ) + -p) * f ^ p := by
        rw [← ENNReal.rpow_add _ _ hs0 hst]
    _ = v * f ^ p := by
        rw [← ENNReal.rpow_mul, show (1 : ℝ) + -p = -(p - 1) by ring, neg_mul_neg,
          inv_mul_cancel₀ hp1, ENNReal.rpow_one]

/-- **Lerner's estimate on one cube.** If `0 < V < ∞` and `[V]_{A_p,D} ≤ A < ∞`, then for
every cube `Q ∈ D`, with `σ = V^{-1/(p-1)}` and `g = f σ⁻¹`,
`⟨f⟩_Q^{p-1} ≤ A ⟨(M^σ_D g)^{p-1} V⁻¹⟩^V_Q`. Indeed
`⟨f⟩_Q = (σ(Q)/|Q|) ⟨g⟩^σ_Q`, the `A_p` condition gives
`(σ(Q)/|Q|)^{p-1} ≤ A |Q|/V(Q)`, and `|Q| (⟨g⟩^σ_Q)^{p-1} ≤ ∫_Q (M^σ_D g)^{p-1} dx`. -/
theorem cubeAverage_rpow_le_cubeAverage (D : CubeGrid n)
    {V : (Fin n → ℝ) → ℝ≥0∞} (hV : Measurable V) (hV0 : ∀ x, V x ≠ 0) (hVt : ∀ x, V x ≠ ⊤)
    {p : ℝ} (hp : 1 < p) {A : ℝ≥0∞} (hA : cubeCharacteristic D p V ≤ A) (hAt : A ≠ ⊤)
    {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) {k : ℤ} {Q : BoxIntegral.Box (Fin n)}
    (hQ : Q ∈ D.cubes k) :
    cubeAverage volume Q f ^ (p - 1) ≤
      A * cubeAverage (volume.withDensity V) Q (fun y =>
        cubeMaximal (volume.withDensity (dualWeight p V)) D
          (fun z => f z * (dualWeight p V z)⁻¹) y ^ (p - 1) * (V y)⁻¹) := by
  have hp1 : 0 < p - 1 := by linarith
  have hσ : Measurable (dualWeight p V) := hV.pow_const _
  have hσ0 : ∀ z, dualWeight p V z ≠ 0 := fun z => dualWeight_ne_zero (hV0 z) (hVt z) p
  have hσt : ∀ z, dualWeight p V z ≠ ⊤ := fun z => dualWeight_ne_top (hV0 z) (hVt z) p
  have hg : Measurable fun z => f z * (dualWeight p V z)⁻¹ := hf.mul hσ.inv
  have hQm : MeasurableSet (Q : Set (Fin n → ℝ)) := measurableSet_box Q
  have ha0 := volume_box_ne_zero Q
  have hat := volume_box_ne_top Q
  have hpos : ∀ {W : (Fin n → ℝ) → ℝ≥0∞}, Measurable W → (∀ z, W z ≠ 0) →
      (∫⁻ y in (Q : Set (Fin n → ℝ)), W y) ≠ 0 := by
    intro W hW hW0
    refine ((setLIntegral_pos_iff hW).2 ?_).ne'
    rw [Set.inter_eq_right.2 (fun z _ => hW0 z)]
    exact pos_iff_ne_zero.2 ha0
  set vQ := ∫⁻ y in (Q : Set (Fin n → ℝ)), V y with hvQ_def
  set sQ := ∫⁻ y in (Q : Set (Fin n → ℝ)), dualWeight p V y with hsQ_def
  set G := ∫⁻ y in (Q : Set (Fin n → ℝ)), f y with hG_def
  have h1 : cubeAverage volume Q V * cubeAverage volume Q (dualWeight p V) ^ (p - 1) ≤
      cubeCharacteristic D p V := le_iSup_of_le k (le_iSup₂_of_le Q hQ le_rfl)
  have hchar : vQ / volume (Q : Set (Fin n → ℝ)) *
      (sQ / volume (Q : Set (Fin n → ℝ))) ^ (p - 1) ≤ A := h1.trans hA
  have hv0 : vQ ≠ 0 := hpos hV hV0
  have hs0 : sQ ≠ 0 := hpos hσ hσ0
  have hvat : vQ / volume (Q : Set (Fin n → ℝ)) ≠ 0 := (ENNReal.div_pos_iff.2 ⟨hv0, hat⟩).ne'
  have hst : sQ ≠ ⊤ := by
    intro htop
    have : vQ / volume (Q : Set (Fin n → ℝ)) *
        (sQ / volume (Q : Set (Fin n → ℝ))) ^ (p - 1) = ⊤ := by
      rw [htop, ENNReal.top_div_of_ne_top hat, ENNReal.top_rpow_of_pos hp1, ENNReal.mul_top hvat]
    exact hAt (top_le_iff.1 (by rw [← this]; exact hchar))
  have hsat : sQ / volume (Q : Set (Fin n → ℝ)) ≠ 0 := (ENNReal.div_pos_iff.2 ⟨hs0, hat⟩).ne'
  have hvt : vQ ≠ ⊤ := by
    intro htop
    have : vQ / volume (Q : Set (Fin n → ℝ)) *
        (sQ / volume (Q : Set (Fin n → ℝ))) ^ (p - 1) = ⊤ := by
      rw [htop, ENNReal.top_div_of_ne_top hat, ENNReal.top_mul
        (ENNReal.rpow_pos (pos_iff_ne_zero.2 hsat) (ENNReal.div_ne_top hst ha0)).ne']
    exact hAt (top_le_iff.1 (by rw [← this]; exact hchar))
  have hvat' : vQ / volume (Q : Set (Fin n → ℝ)) ≠ ⊤ := ENNReal.div_ne_top hvt ha0
  -- `∫_Q f dx = ∫_Q g dσ`, `σ(Q) = sQ` and `V(Q) = vQ`
  have hGσ : ∫⁻ y in (Q : Set (Fin n → ℝ)), f y * (dualWeight p V y)⁻¹
      ∂(volume.withDensity (dualWeight p V)) = G := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hσ hg hQm]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply]
    rw [mul_comm (f z), ← mul_assoc, ENNReal.mul_inv_cancel (hσ0 z) (hσt z), one_mul]
  have hsQ : (volume.withDensity (dualWeight p V)) (Q : Set (Fin n → ℝ)) = sQ :=
    withDensity_apply _ hQm
  have hvQ : (volume.withDensity V) (Q : Set (Fin n → ℝ)) = vQ := withDensity_apply _ hQm
  have hhm : Measurable fun y => cubeMaximal (volume.withDensity (dualWeight p V)) D
      (fun z => f z * (dualWeight p V z)⁻¹) y ^ (p - 1) * (V y)⁻¹ :=
    ((measurable_cubeMaximal _ D _).pow_const _).mul hV.inv
  have hH : ∫⁻ y in (Q : Set (Fin n → ℝ)), cubeMaximal (volume.withDensity (dualWeight p V)) D
        (fun z => f z * (dualWeight p V z)⁻¹) y ^ (p - 1) * (V y)⁻¹ ∂(volume.withDensity V) =
      ∫⁻ y in (Q : Set (Fin n → ℝ)), cubeMaximal (volume.withDensity (dualWeight p V)) D
        (fun z => f z * (dualWeight p V z)⁻¹) y ^ (p - 1) := by
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hV hhm hQm]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply]
    rw [mul_comm (V z), mul_assoc, ENNReal.inv_mul_cancel (hV0 z) (hVt z), mul_one]
  -- `|Q| (⟨g⟩^σ_Q)^{p-1} ≤ ∫_Q (M^σ_D g)^{p-1} dx`
  have hstep : volume (Q : Set (Fin n → ℝ)) * (G / sQ) ^ (p - 1) ≤
      ∫⁻ y in (Q : Set (Fin n → ℝ)), cubeMaximal (volume.withDensity (dualWeight p V)) D
        (fun z => f z * (dualWeight p V z)⁻¹) y ^ (p - 1) * (V y)⁻¹ ∂(volume.withDensity V) := by
    rw [hH, mul_comm, ← setLIntegral_const]
    refine setLIntegral_mono' hQm fun y hy => ?_
    refine ENNReal.rpow_le_rpow ?_ hp1.le
    have := cubeAverage_le_cubeMaximal (ν := volume.withDensity (dualWeight p V)) hQ hy
      (fun z => f z * (dualWeight p V z)⁻¹)
    unfold cubeAverage at this
    rwa [hGσ, hsQ] at this
  -- `(σ(Q)/|Q|)^{p-1} ≤ (V(Q)/|Q|)⁻¹ A`
  have hsA : (sQ / volume (Q : Set (Fin n → ℝ))) ^ (p - 1) ≤
      (vQ / volume (Q : Set (Fin n → ℝ)))⁻¹ * A := by
    calc (sQ / volume (Q : Set (Fin n → ℝ))) ^ (p - 1)
        = (vQ / volume (Q : Set (Fin n → ℝ)))⁻¹ * (vQ / volume (Q : Set (Fin n → ℝ)) *
            (sQ / volume (Q : Set (Fin n → ℝ))) ^ (p - 1)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hvat hvat', one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hchar
  have hsplit : G / volume (Q : Set (Fin n → ℝ)) =
      sQ / volume (Q : Set (Fin n → ℝ)) * (G / sQ) := by
    simp only [div_eq_mul_inv]
    calc G * (volume (Q : Set (Fin n → ℝ)))⁻¹
        = G * (volume (Q : Set (Fin n → ℝ)))⁻¹ * (sQ * sQ⁻¹) := by
          rw [ENNReal.mul_inv_cancel hs0 hst, mul_one]
      _ = _ := by ring
  unfold cubeAverage
  rw [hvQ]
  calc (G / volume (Q : Set (Fin n → ℝ))) ^ (p - 1)
      = (sQ / volume (Q : Set (Fin n → ℝ))) ^ (p - 1) * (G / sQ) ^ (p - 1) := by
        rw [hsplit, ENNReal.mul_rpow_of_nonneg _ _ hp1.le]
    _ ≤ (vQ / volume (Q : Set (Fin n → ℝ)))⁻¹ * A * (G / sQ) ^ (p - 1) :=
        mul_le_mul' hsA le_rfl
    _ = A * (volume (Q : Set (Fin n → ℝ)) * (G / sQ) ^ (p - 1) / vQ) := by
        simp only [div_eq_mul_inv]
        rw [ENNReal.mul_inv (Or.inl hv0) (Or.inl hvt), inv_inv]
        ring
    _ ≤ _ := by gcongr

/-- **Lerner's pointwise bound.** If `0 < V < ∞` and `[V]_{A_p,D} ≤ A < ∞`, then with
`σ = V^{-1/(p-1)}`, `(M_D f)^{p-1} ≤ A M^V_D((M^σ_D(f σ⁻¹))^{p-1} V⁻¹)`. -/
theorem cubeMaximal_rpow_le_cubeMaximal (D : CubeGrid n)
    {V : (Fin n → ℝ) → ℝ≥0∞} (hV : Measurable V) (hV0 : ∀ x, V x ≠ 0) (hVt : ∀ x, V x ≠ ⊤)
    {p : ℝ} (hp : 1 < p) {A : ℝ≥0∞} (hA : cubeCharacteristic D p V ≤ A) (hAt : A ≠ ⊤)
    {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) (x : Fin n → ℝ) :
    cubeMaximal volume D f x ^ (p - 1) ≤
      A * cubeMaximal (volume.withDensity V) D (fun y =>
        cubeMaximal (volume.withDensity (dualWeight p V)) D
          (fun z => f z * (dualWeight p V z)⁻¹) y ^ (p - 1) * (V y)⁻¹) x := by
  have hp1 : 0 < p - 1 := by linarith
  have hle : cubeMaximal volume D f x ≤ (A * cubeMaximal (volume.withDensity V) D (fun y =>
      cubeMaximal (volume.withDensity (dualWeight p V)) D
        (fun z => f z * (dualWeight p V z)⁻¹) y ^ (p - 1) * (V y)⁻¹) x) ^ (p - 1)⁻¹ := by
    refine iSup_le fun k => iSup₂_le fun Q hQ => iSup_le fun hx => ?_
    rw [ENNReal.le_rpow_inv_iff hp1]
    exact (cubeAverage_rpow_le_cubeAverage D hV hV0 hVt hp hA hAt hf hQ).trans
      (mul_le_mul' le_rfl (cubeAverage_le_cubeMaximal hQ hx _))
  exact (ENNReal.le_rpow_inv_iff hp1).1 hle

/-- **Weighted bound for the dyadic maximal function.** If `0 < V < ∞` is measurable and
`[V]_{A_p,D} ≤ A < ∞`, then for measurable `f ≥ 0`,
`∫ (M_D f)^p V dx ≤ A^{p'} C_{p'} C_p ∫ f^p V dx`, where `p' = p/(p-1)` and
`C_q = 2^q q/(q-1)` is the constant of `lintegral_cubeMaximal_rpow_le`. -/
theorem lintegral_cubeMaximal_rpow_le_of_cubeCharacteristic (D : CubeGrid n)
    {V : (Fin n → ℝ) → ℝ≥0∞} (hV : Measurable V) (hV0 : ∀ x, V x ≠ 0) (hVt : ∀ x, V x ≠ ⊤)
    {p : ℝ} (hp : 1 < p) {A : ℝ≥0∞} (hA : cubeCharacteristic D p V ≤ A) (hAt : A ≠ ⊤)
    {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, cubeMaximal volume D f x ^ p ∂(volume.withDensity V) ≤
      A ^ (p / (p - 1)) *
        ENNReal.ofReal (2 ^ (p / (p - 1)) * (p / (p - 1)) / (p / (p - 1) - 1)) *
        ENNReal.ofReal (2 ^ p * p / (p - 1)) * ∫⁻ x, f x ^ p ∂(volume.withDensity V) := by
  have hp1 : 0 < p - 1 := by linarith
  have hp1' : p - 1 ≠ 0 := hp1.ne'
  have hq : 1 < p / (p - 1) := by rw [lt_div_iff₀ hp1]; linarith
  have hq0 : 0 ≤ p / (p - 1) := (lt_trans zero_lt_one hq).le
  have hσ : Measurable (dualWeight p V) := hV.pow_const _
  have hg : Measurable fun z => f z * (dualWeight p V z)⁻¹ := hf.mul hσ.inv
  have hhm : Measurable fun y => cubeMaximal (volume.withDensity (dualWeight p V)) D
      (fun z => f z * (dualWeight p V z)⁻¹) y ^ (p - 1) * (V y)⁻¹ :=
    ((measurable_cubeMaximal _ D _).pow_const _).mul hV.inv
  calc ∫⁻ x, cubeMaximal volume D f x ^ p ∂(volume.withDensity V)
      = ∫⁻ x, (cubeMaximal volume D f x ^ (p - 1)) ^ (p / (p - 1)) ∂(volume.withDensity V) := by
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp
    _ ≤ ∫⁻ x, (A * cubeMaximal (volume.withDensity V) D (fun y =>
          cubeMaximal (volume.withDensity (dualWeight p V)) D
            (fun z => f z * (dualWeight p V z)⁻¹) y ^ (p - 1) * (V y)⁻¹) x) ^ (p / (p - 1))
          ∂(volume.withDensity V) :=
        lintegral_mono fun x => ENNReal.rpow_le_rpow
          (cubeMaximal_rpow_le_cubeMaximal D hV hV0 hVt hp hA hAt hf x) hq0
    _ = A ^ (p / (p - 1)) * ∫⁻ x, cubeMaximal (volume.withDensity V) D (fun y =>
          cubeMaximal (volume.withDensity (dualWeight p V)) D
            (fun z => f z * (dualWeight p V z)⁻¹) y ^ (p - 1) * (V y)⁻¹) x ^ (p / (p - 1))
          ∂(volume.withDensity V) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
        exact lintegral_const_mul _ ((measurable_cubeMaximal _ D _).pow_const _)
    _ ≤ A ^ (p / (p - 1)) *
          (ENNReal.ofReal (2 ^ (p / (p - 1)) * (p / (p - 1)) / (p / (p - 1) - 1)) *
            ∫⁻ x, (cubeMaximal (volume.withDensity (dualWeight p V)) D
              (fun z => f z * (dualWeight p V z)⁻¹) x ^ (p - 1) * (V x)⁻¹) ^ (p / (p - 1))
              ∂(volume.withDensity V)) :=
        mul_le_mul' le_rfl (lintegral_cubeMaximal_rpow_le _ D hhm hq)
    _ = A ^ (p / (p - 1)) *
          (ENNReal.ofReal (2 ^ (p / (p - 1)) * (p / (p - 1)) / (p / (p - 1) - 1)) *
            ∫⁻ x, cubeMaximal (volume.withDensity (dualWeight p V)) D
              (fun z => f z * (dualWeight p V z)⁻¹) x ^ p ∂(volume.withDensity (dualWeight p V))) := by
        congr 2
        rw [lintegral_withDensity_eq_lintegral_mul _ hV (hhm.pow_const _),
          lintegral_withDensity_eq_lintegral_mul _ hσ ((measurable_cubeMaximal _ D _).pow_const _)]
        refine lintegral_congr fun x => ?_
        simp only [Pi.mul_apply]
        exact mul_rpow_conj_eq (hV0 x) (hVt x) hp
    _ ≤ A ^ (p / (p - 1)) *
          (ENNReal.ofReal (2 ^ (p / (p - 1)) * (p / (p - 1)) / (p / (p - 1) - 1)) *
            (ENNReal.ofReal (2 ^ p * p / (p - 1)) *
              ∫⁻ x, (f x * (dualWeight p V x)⁻¹) ^ p ∂(volume.withDensity (dualWeight p V)))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_cubeMaximal_rpow_le _ D hg hp))
    _ = A ^ (p / (p - 1)) *
          (ENNReal.ofReal (2 ^ (p / (p - 1)) * (p / (p - 1)) / (p / (p - 1) - 1)) *
            (ENNReal.ofReal (2 ^ p * p / (p - 1)) *
              ∫⁻ x, f x ^ p ∂(volume.withDensity V))) := by
        congr 3
        rw [lintegral_withDensity_eq_lintegral_mul _ hσ (hg.pow_const _),
          lintegral_withDensity_eq_lintegral_mul _ hV (hf.pow_const _)]
        refine lintegral_congr fun x => ?_
        simp only [Pi.mul_apply, dualWeight]
        exact dual_mul_rpow_eq (hV0 x) (hVt x) hp
    _ = _ := by ring

end

end Zygmund.Weighted
