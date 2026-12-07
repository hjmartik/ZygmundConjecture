module

public import Zygmund.Continuous.FreeScaleLower
public import Zygmund.Weights.StrongMaximal
import Zygmund.Slicing.Endpoint

open BoxIntegral MeasureTheory
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open scoped BigOperators ENNReal

public section

namespace Zygmund.DyadicFamilies.HalfOpen

private theorem cubeIndicatorMoment_finiteShells :
    ∀ {n : ℕ}, 0 < n → ∀ (D : CubeGrid n) {p : ℝ}, 1 < p → p ≤ 2 →
      let P := Continuous.ancestor D (Continuous.cornerCube n 0) 0
      ENNReal.ofReal (((2 : ℝ) ^ (n + 3))⁻¹ * (p / (p - 1))) ≤
        ∫⁻ y, Zygmund.Weighted.cubeMaximal volume D
          ((P : Set (Fin n → ℝ)).indicator (fun _ => (1 : ENNReal))) y ^ p := by
  intro n hn D p hp hp₂
  let A : ℕ → Box (Fin n) := fun l => Continuous.ancestor D (Continuous.cornerCube n 0) l
  change _ ≤ ∫⁻ y, Zygmund.Weighted.cubeMaximal volume D
    (((A 0) : Set (Fin n → ℝ)).indicator (fun _ => (1 : ENNReal))) y ^ p
  have hAmono : Monotone A := Continuous.ancestor_monotone D (Continuous.cornerCube n 0)
  have hAside : ∀ l j, (A l).upper j - (A l).lower j = (2 : ℝ) ^ l :=
    fun l j => Continuous.ancestor_side D (Continuous.cornerCube n 0) l j
  have hA0vol : volume (A 0 : Set (Fin n → ℝ)) = 1 := by
    rw [(Continuous.volume_of_side (hAside 0)).1]
    simp
  have hA0meas := Zygmund.Weighted.measurableSet_box (A 0)
  obtain ⟨N, hN⟩ := Continuous.exists_lintegral_rpow_ge hn hp hp₂
  refine hN A hAmono hAside _ fun l _ y hy => ?_
  have hAlmem : A (l + 1) ∈ D.cubes ((l + 1 : ℕ) : ℤ) :=
    Continuous.ancestor_mem D (Continuous.cornerCube n 0) ((l + 1 : ℕ) : ℤ)
  have hyAl : y ∈ (A (l + 1) : Set (Fin n → ℝ)) := Box.Ioo_subset_coe _ hy
  have hsub : (A 0 : Set (Fin n → ℝ)) ⊆ (A (l + 1) : Set (Fin n → ℝ)) :=
    Box.coe_subset_coe.2 (hAmono (Nat.zero_le _))
  have havg : ENNReal.ofReal (((2 : ℝ) ^ ((l + 1) * n))⁻¹) ≤
      Zygmund.Weighted.cubeAverage volume (A (l + 1))
        (((A 0) : Set (Fin n → ℝ)).indicator (fun _ => (1 : ENNReal))) := by
    rw [Zygmund.Weighted.cubeAverage, lintegral_indicator_const hA0meas, one_mul,
      Measure.restrict_apply hA0meas, Set.inter_eq_left.2 hsub, hA0vol,
      ENNReal.le_div_iff_mul_le (Or.inl (Continuous.volume_box_ne_zero _))
        (Or.inl (Continuous.volume_box_ne_top _)),
      (Continuous.volume_of_side (hAside (l + 1))).1,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  refine havg.trans (le_iSup_of_le ((l + 1 : ℕ) : ℤ) ?_)
  exact le_iSup_of_le (A (l + 1))
    (le_iSup_of_le hAlmem (le_iSup_of_le hyAl le_rfl))

/-- Tensor testing and the finite completion argument applied to a lower bound
for the one-cube indicator moment on the first factors. -/
theorem freeScaleLowerAllExponents_of_cubeIndicatorMoment
    (hMoment : ∀ {n : ℕ}, 0 < n → ∀ (D : CubeGrid n) {p : ℝ}, 1 < p → p ≤ 2 →
      let P := Continuous.ancestor D (Continuous.cornerCube n 0) 0
      ENNReal.ofReal (((2 : ℝ) ^ (n + 3))⁻¹ * (p / (p - 1))) ≤
        ∫⁻ y, Zygmund.Weighted.cubeMaximal volume D
          ((P : Set (Fin n → ℝ)).indicator (fun _ => (1 : ENNReal))) y ^ p) :
    ∀ totalDim : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ k : ℕ, 1 ≤ k → k < m →
      ∀ S : Set (Fin m → ℝ), (∀ s ∈ S, ∀ i, 0 < s i) →
      ( (∀ a : Fin m → ℤ, ∃ s ∈ S, ∀ i : Fin m, (i : ℕ) < k → s i = (2 : ℝ) ^ a i) →
        ∀ p : ℝ, 1 < p →
          Continuous.NormLowerBound volume Continuous.openRectangle
            (Continuous.scaleRectangles (d := d) S) p (c * (p / (p - 1)) ^ k)) ∧
      ( (∀ a : Fin m → ℤ, ∃ b : Fin m → ℤ,
          (∀ i : Fin m, (i : ℕ) < k → b i = a i) ∧ (fun i => (2 : ℝ) ^ b i) ∈ S) →
        ∀ (D : ∀ i, CubeGrid (d i)) (p : ℝ), 1 < p →
          Continuous.NormLowerBound volume rectangle
            (Continuous.dyadicScaleRectangles D S) p (c * (p / (p - 1)) ^ k)) := by
  -- Monotonicity of `NormLowerBound` in the lower bound constant.
  have hmono : ∀ {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)}
      {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)} {p a b : ℝ},
      Continuous.NormLowerBound μ S G p a → b ≤ a →
      Continuous.NormLowerBound μ S G p b :=
    fun h hab B hB => hab.trans (h B hB)
  -- Membership in a product rectangle in terms of coordinate blocks.
  have hmem_rect : ∀ {k : ℕ} {d' : Fin k → ℕ} (R : Rectangle d') (y : Point d'),
      y ∈ rectangle R ↔
        ∀ i, (fun j => y (finSigmaFinEquiv ⟨i, j⟩)) ∈ (R i : Set (Fin (d' i) → ℝ)) := by
    intro k d' R y
    simp only [rectangle, Set.mem_ofPred_eq, Box.mem_coe, Box.mem_def, Set.mem_Ioc]
  -- One-factor dyadic maximal operator `M_{D}` on `ℝⁿ`.
  let cubeAt {n : ℕ} (D : CubeGrid n) (l : ℤ) (y : Fin n → ℝ) : Box (Fin n) :=
    Classical.choose (D.covers l y)
  let M1 {n : ℕ} (D : CubeGrid n) (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ENNReal :=
    ⨆ (l : ℤ) (Q ∈ D.cubes l) (_ : y ∈ (Q : Set (Fin n → ℝ))),
      (∫⁻ z in (Q : Set (Fin n → ℝ)), ENNReal.ofReal |g z|) / volume (Q : Set (Fin n → ℝ))
  let prodFun {k : ℕ} {d' : Fin k → ℕ} (g : ∀ i, (Fin (d' i) → ℝ) → ℝ) (x : Point d') : ℝ :=
    ∏ i, g i (fun j => x (finSigmaFinEquiv ⟨i, j⟩))
  have hle_M1 : ∀ {n : ℕ} {D : CubeGrid n} {g : (Fin n → ℝ) → ℝ} {y : Fin n → ℝ}
      {l : ℤ} {Q : Box (Fin n)}, Q ∈ D.cubes l → y ∈ (Q : Set (Fin n → ℝ)) →
      (∫⁻ z in (Q : Set (Fin n → ℝ)), ENNReal.ofReal |g z|) / volume (Q : Set (Fin n → ℝ)) ≤
        M1 D g y := by
    intro n D g y l Q hQ hy
    refine le_iSup_of_le l ?_
    refine le_iSup_of_le Q ?_
    refine le_iSup_of_le hQ ?_
    exact le_iSup_of_le hy le_rfl
  -- At each scale `l`, a unique grid cube contains `y`, namely `cubeAt D l y`.
  have hM1_eq : ∀ {n : ℕ} (D : CubeGrid n) (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ),
      M1 D g y = ⨆ l : ℤ,
        (∫⁻ z in (cubeAt D l y : Set (Fin n → ℝ)), ENNReal.ofReal |g z|) /
          volume (cubeAt D l y : Set (Fin n → ℝ)) := by
    intro n D g y
    refine le_antisymm ?_ ?_
    · refine iSup_le fun l => iSup₂_le fun Q hQ => iSup_le fun hyQ => ?_
      have hEq : Q = cubeAt D l y :=
        Zygmund.Weighted.CubeGrid.eq_of_mem_of_nonempty D hQ
          (Classical.choose_spec (D.covers l y)).1
          ⟨y, hyQ, (Box.mem_coe _).2 (Classical.choose_spec (D.covers l y)).2⟩
      rw [hEq]
      exact le_iSup (fun l : ℤ =>
        (∫⁻ z in (cubeAt D l y : Set (Fin n → ℝ)), ENNReal.ofReal |g z|) /
          volume (cubeAt D l y : Set (Fin n → ℝ))) l
    · refine iSup_le fun l => ?_
      exact hle_M1 (Classical.choose_spec (D.covers l y)).1
        ((Box.mem_coe _).2 (Classical.choose_spec (D.covers l y)).2)
  -- Measurability of the one-factor dyadic maximal function.
  have hM1_meas : ∀ {n : ℕ} (D : CubeGrid n) (g : (Fin n → ℝ) → ℝ), Measurable (M1 D g) := by
    intro n D g
    have h : M1 D g = fun y => ⨆ (l : ℤ) (Q ∈ D.cubes l),
        (Q : Set (Fin n → ℝ)).indicator
          (fun _ => (∫⁻ z in (Q : Set (Fin n → ℝ)), ENNReal.ofReal |g z|) /
            volume (Q : Set (Fin n → ℝ))) y := by
      funext y
      refine iSup_congr fun l => iSup_congr fun Q => iSup_congr fun _ => ?_
      by_cases hy : y ∈ (Q : Set (Fin n → ℝ))
      · rw [Set.indicator_of_mem hy, iSup_pos hy]
      · rw [Set.indicator_of_notMem hy, iSup_neg hy, bot_eq_zero]
    rw [h]
    exact Measurable.iSup fun l => Measurable.biSup _ (Continuous.countable_cubes D l) fun Q _ =>
      measurable_const.indicator (Zygmund.Weighted.measurableSet_box Q)
  -- Standalone one-factor lower bound `‖M_{D}‖_{p→p} ≳_n p'` for all `1 < p < ∞`:
  -- shell-sum argument for `1 < p ≤ 2`, and single-cube test for `p > 2` (since `p' ≤ 2`).
  have honeFactor_lower : ∀ {n : ℕ}, 0 < n → ∀ (D : CubeGrid n) {p : ℝ}, 1 < p →
      let A0 : Box (Fin n) := Continuous.ancestor D (Continuous.cornerCube n 0) 0
      let g : (Fin n → ℝ) → ℝ := (A0 : Set (Fin n → ℝ)).indicator fun _ => 1
      eLpNorm g (ENNReal.ofReal p) volume = 1 ∧
        ENNReal.ofReal ((((2 : ℝ) ^ (n + 3))⁻¹ / 2) * (p / (p - 1))) ≤
          eLpNorm (M1 D g) (ENNReal.ofReal p) volume := by
    intro n hn D p hp
    dsimp only
    set A : ℕ → Box (Fin n) := fun l => Continuous.ancestor D (Continuous.cornerCube n 0) l
    set g : (Fin n → ℝ) → ℝ := (A 0 : Set (Fin n → ℝ)).indicator fun _ => 1 with hg
    change eLpNorm g (ENNReal.ofReal p) volume = 1 ∧
      ENNReal.ofReal ((((2 : ℝ) ^ (n + 3))⁻¹ / 2) * (p / (p - 1))) ≤
        eLpNorm (M1 D g) (ENNReal.ofReal p) volume
    have hp0 : 0 < p := by linarith
    have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    have hAside : ∀ l j, (A l).upper j - (A l).lower j = (2 : ℝ) ^ l :=
      fun l j => Continuous.ancestor_side D (Continuous.cornerCube n 0) l j
    have hA0vol : volume (A 0 : Set (Fin n → ℝ)) = 1 := by
      rw [(Continuous.volume_of_side (hAside 0)).1]
      simp
    have hA0meas : MeasurableSet (A 0 : Set (Fin n → ℝ)) :=
      Zygmund.Weighted.measurableSet_box (A 0)
    have hgnorm : eLpNorm g (ENNReal.ofReal p) volume = 1 := by
      rw [hg, eLpNorm_indicator_const hA0meas.nullMeasurableSet hpne ENNReal.ofReal_ne_top,
        hA0vol, ENNReal.one_rpow]
      simp
    refine ⟨hgnorm, ?_⟩
    have hg_ofReal : ∀ z, ENNReal.ofReal |g z| =
        (A 0 : Set (Fin n → ℝ)).indicator (fun _ => (1 : ENNReal)) z := by
      intro z
      by_cases hz : z ∈ (A 0 : Set (Fin n → ℝ)) <;> simp [hg, hz]
    rcases le_or_gt p 2 with hp2 | hp2
    · have hshell : ENNReal.ofReal (((2 : ℝ) ^ (n + 3))⁻¹ * (p / (p - 1))) ≤
          ∫⁻ y, M1 D g y ^ p := by
        simpa only [M1, Zygmund.Weighted.cubeMaximal,
          Zygmund.Weighted.cubeAverage, hg_ofReal, A, Nat.cast_zero] using hMoment hn D hp hp2
      have hMnorm : eLpNorm (M1 D g) (ENNReal.ofReal p) volume =
          (∫⁻ y, M1 D g y ^ p) ^ (1 / p) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
          (hM1_meas D g).aestronglyMeasurable, hpr]
        simp only [eNorm_eq_self]
      rw [hMnorm]
      have hc0pos : (0 : ℝ) < ((2 : ℝ) ^ (n + 3))⁻¹ := by positivity
      have hc0le1 : ((2 : ℝ) ^ (n + 3))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have hroot := Continuous.le_rpow_one_div 1 hc0pos hc0le1 hp
      simp only [pow_one] at hroot
      calc ENNReal.ofReal ((((2 : ℝ) ^ (n + 3))⁻¹ / 2) * (p / (p - 1)))
          ≤ ENNReal.ofReal ((((2 : ℝ) ^ (n + 3))⁻¹ * (p / (p - 1))) ^ (1 / p)) :=
            ENNReal.ofReal_le_ofReal hroot
        _ = ENNReal.ofReal (((2 : ℝ) ^ (n + 3))⁻¹ * (p / (p - 1))) ^ (1 / p) :=
            (ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc0pos.le
              (div_pos hp0 (by linarith)).le) (by positivity)).symm
        _ ≤ (∫⁻ y, M1 D g y ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hshell (by positivity)
    · -- `p > 2`: single-cube test on `A_0`, since `p' ≤ 2`.
      have hpt : ∀ y, ‖g y‖ₑ ≤ ‖M1 D g y‖ₑ := by
        intro y
        rw [eNorm_eq_self (M1 D g y)]
        by_cases hy : y ∈ (A 0 : Set (Fin n → ℝ))
        · have h1 : ‖g y‖ₑ = 1 := by simp [hg, hy]
          rw [h1]
          have havg : (∫⁻ z in (A 0 : Set (Fin n → ℝ)), ENNReal.ofReal |g z|) /
              volume (A 0 : Set (Fin n → ℝ)) = 1 := by
            simp_rw [hg_ofReal]
            rw [lintegral_indicator_const hA0meas, one_mul, Measure.restrict_apply hA0meas,
              Set.inter_self, hA0vol]
            simp
          rw [← havg]
          exact hle_M1 (Continuous.ancestor_mem D (Continuous.cornerCube n 0) 0) hy
        · have h0 : ‖g y‖ₑ = 0 := by simp [hg, hy]
          rw [h0]
          exact zero_le
      have h1le : (1 : ENNReal) ≤ eLpNorm (M1 D g) (ENNReal.ofReal p) volume := by
        rw [← hgnorm]
        exact eLpNorm_mono_eNorm (measurable_const.indicator hA0meas).aestronglyMeasurable hpt
      have hp' : p / (p - 1) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hcle : (((2 : ℝ) ^ (n + 3))⁻¹ / 2) * (p / (p - 1)) ≤ 1 := by
        have h1 : ((2 : ℝ) ^ (n + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
        have hp'0 : 0 ≤ p / (p - 1) := (div_pos hp0 (by linarith)).le
        nlinarith
      exact (ENNReal.ofReal_le_one.2 hcle).trans h1le
  -- Product of quotients in `ENNReal` when denominators are finite and nonzero.
  have hprod_div : ∀ {k : ℕ} (a b : Fin k → ENNReal),
      (∀ i, b i ≠ 0) → (∀ i, b i ≠ ⊤) →
      (∏ i, a i) / (∏ i, b i) = ∏ i, (a i / b i) := by
    intro k a b hb0 hbt
    have hB0 : (∏ i, b i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hb0 i
    have hBt : (∏ i, b i) ≠ ⊤ := ENNReal.prod_ne_top fun i _ => hbt i
    have h1 : (∏ i, b i) * (∏ i, (b i)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => ENNReal.mul_inv_cancel (hb0 i) (hbt i)
    have hinv : (∏ i, b i)⁻¹ = ∏ i, (b i)⁻¹ := by
      calc (∏ i, b i)⁻¹ = (∏ i, b i)⁻¹ * 1 := (mul_one _).symm
        _ = (∏ i, b i)⁻¹ * ((∏ i, b i) * ∏ i, (b i)⁻¹) := by rw [h1]
        _ = ((∏ i, b i)⁻¹ * ∏ i, b i) * ∏ i, (b i)⁻¹ := by rw [mul_assoc]
        _ = 1 * ∏ i, (b i)⁻¹ := by rw [mul_comm (∏ i, b i)⁻¹, ENNReal.mul_inv_cancel hB0 hBt]
        _ = ∏ i, (b i)⁻¹ := one_mul _
    simp_rw [div_eq_mul_inv]
    rw [hinv, ← Finset.prod_mul_distrib]
  -- Average of a nonnegative tensor product over a product rectangle factors across coordinates.
  have havg_prod : ∀ {k : ℕ} {d' : Fin k → ℕ} (g : ∀ i, (Fin (d' i) → ℝ) → ℝ),
      (∀ i z, 0 ≤ g i z) → (∀ i, Measurable (g i)) → ∀ (R : Rectangle d'),
      (∫⁻ y in rectangle R, ENNReal.ofReal |prodFun g y|) / volume (rectangle R) =
        ∏ i, ((∫⁻ z in (R i : Set (Fin (d' i) → ℝ)), ENNReal.ofReal |g i z|) /
          volume (R i : Set (Fin (d' i) → ℝ))) := by
    intro k d' g hg0 hg R
    have hRmeas : MeasurableSet (rectangle R) := Continuous.measurableSet_rectangle R
    have hBmeas : ∀ i, MeasurableSet (R i : Set (Fin (d' i) → ℝ)) :=
      fun i => Zygmund.Weighted.measurableSet_box (R i)
    have hint : (∫⁻ y in rectangle R, ENNReal.ofReal |prodFun g y|) =
        ∏ i, ∫⁻ z in (R i : Set (Fin (d' i) → ℝ)), ENNReal.ofReal |g i z| := by
      rw [← lintegral_indicator hRmeas]
      have hfun : (rectangle R).indicator (fun y => ENNReal.ofReal |prodFun g y|) =
          fun y => ∏ i, (R i : Set (Fin (d' i) → ℝ)).indicator
            (fun z => ENNReal.ofReal |g i z|) (fun j => y (finSigmaFinEquiv ⟨i, j⟩)) := by
        funext y
        by_cases hy : y ∈ rectangle R
        · rw [Set.indicator_of_mem hy]
          have hmem := (hmem_rect R y).1 hy
          simp only [prodFun]
          rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => hg0 i _),
            ENNReal.ofReal_prod_of_nonneg fun i _ => hg0 i _]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Set.indicator_of_mem (hmem i), abs_of_nonneg (hg0 i _)]
        · rw [Set.indicator_of_notMem hy]
          rw [hmem_rect, not_forall] at hy
          obtain ⟨i, hi⟩ := hy
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
      rw [hfun]
      dsimp only
      rw [Continuous.lintegral_prod_blocks
        (F := fun i => (R i : Set (Fin (d' i) → ℝ)).indicator (fun z => ENNReal.ofReal |g i z|))
        fun i => ((continuous_abs.measurable.comp (hg i)).ennreal_ofReal).indicator (hBmeas i)]
      exact Finset.prod_congr rfl fun i _ => lintegral_indicator (hBmeas i) _
    rw [hint, Continuous.rectangle_eq_blockProd R, Continuous.volume_blockProd hBmeas]
    exact hprod_div _ _ (fun i => Continuous.volume_box_ne_zero (R i))
      (fun i => Continuous.volume_box_ne_top (R i))
  -- Distributivity of finite products over suprema in `ENNReal`.
  have hprod_iSup_le : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
      (a : ι → ℤ → ENNReal) (c U : ENNReal),
      (∀ L : ι → ℤ, c * ∏ i ∈ s, a i (L i) ≤ U) →
      c * ∏ i ∈ s, (⨆ l : ℤ, a i l) ≤ U := by
    intro ι _ s
    induction s using Finset.induction_on with
    | empty =>
      intro a c U hU
      simpa using hU (fun _ => 0)
    | insert j s hj ih =>
      intro a c U hU
      rw [Finset.prod_insert hj, ← mul_assoc, ENNReal.mul_iSup, ENNReal.iSup_mul]
      refine iSup_le fun l0 => ih a (c * a j l0) U fun L => ?_
      have h := hU (fun i => if i = j then l0 else L i)
      simp only [Finset.prod_insert hj, ↓reduceIte, ← mul_assoc] at h
      refine le_trans (le_of_eq ?_) h
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := fun h' => hj (h' ▸ hi)
      simp only [hij, ↓reduceIte]
  -- Displayed tensor-product factorization:
  -- `M_{D^1 × ⋯ × D^k}(⨂ g_i) = ⨂ M_{D^i} g_i` for nonnegative measurable `g_i`.
  have htensor_fact : ∀ {k : ℕ} {d' : Fin k → ℕ} (D' : ∀ i, CubeGrid (d' i))
      (g : ∀ i, (Fin (d' i) → ℝ) → ℝ),
      (∀ i z, 0 ≤ g i z) → (∀ i, Measurable (g i)) → ∀ x : Point d',
      setAverageMaximal volume rectangle (gridRectangles D') (prodFun g) x =
        ∏ i, M1 (D' i) (g i) (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) := by
    intro k d' D' g hg0 hg x
    refine le_antisymm ?_ ?_
    · unfold setAverageMaximal
      refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
      rw [havg_prod g hg0 hg R]
      have hmem := (hmem_rect R x).1 hxR
      refine Finset.prod_le_prod fun i _ => ?_
      obtain ⟨l, hl⟩ := hR i
      exact hle_M1 hl (hmem i)
    · simp_rw [hM1_eq]
      simpa only [one_mul] using hprod_iSup_le Finset.univ
        (fun i l =>
          (∫⁻ z in (cubeAt (D' i) l (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) :
              Set (Fin (d' i) → ℝ)), ENNReal.ofReal |g i z|) /
            volume (cubeAt (D' i) l (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) :
              Set (Fin (d' i) → ℝ)))
        1 (setAverageMaximal volume rectangle (gridRectangles D') (prodFun g) x) fun L => by
          rw [one_mul]
          let R : Rectangle d' :=
            fun i => cubeAt (D' i) (L i) (fun j => x (finSigmaFinEquiv ⟨i, j⟩))
          have hR : R ∈ gridRectangles D' :=
            fun i => ⟨L i, (Classical.choose_spec ((D' i).covers (L i) _)).1⟩
          have hxR : x ∈ rectangle R :=
            (hmem_rect R x).2 fun i =>
              (Box.mem_coe _).2 (Classical.choose_spec ((D' i).covers (L i) _)).2
          rw [← havg_prod g hg0 hg R]
          exact Continuous.le_setAverageMaximal hR hxR
  -- `L^p` norm of a tensor product of nonnegative measurable functions on coordinate blocks.
  have heLpNorm_prod_blocks : ∀ {k : ℕ} {d' : Fin k → ℕ}
      {F : ∀ i, (Fin (d' i) → ℝ) → ENNReal}, (∀ i, Measurable (F i)) →
      ∀ {p : ℝ}, 0 < p →
        eLpNorm (fun x : Point d' => ∏ i, F i (fun j => x (finSigmaFinEquiv ⟨i, j⟩)))
            (ENNReal.ofReal p) volume =
          ∏ i, eLpNorm (F i) (ENNReal.ofReal p) volume := by
    intro k d' F hF p hp
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
    have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
    have hprod_meas : Measurable (fun x : Point d' =>
        ∏ i, F i (fun j => x (finSigmaFinEquiv ⟨i, j⟩))) :=
      Finset.measurable_prod _ fun i _ =>
        (hF i).comp (measurable_pi_iff.2 fun j => measurable_pi_apply _)
    have hrhs : ∏ i, eLpNorm (F i) (ENNReal.ofReal p) volume =
        ∏ i, (∫⁻ y, F i y ^ p) ^ (1 / p) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
        (hF i).aestronglyMeasurable, hpr]
      simp only [eNorm_eq_self]
    rw [hrhs, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
        hprod_meas.aestronglyMeasurable, hpr]
    simp only [eNorm_eq_self]
    have hpow : (fun x : Point d' =>
        (∏ i, F i (fun j => x (finSigmaFinEquiv ⟨i, j⟩))) ^ p) =
        fun x : Point d' => ∏ i, F i (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) ^ p := by
      funext x
      exact (ENNReal.prod_rpow_of_nonneg hp.le).symm
    rw [hpow, Continuous.lintegral_prod_blocks fun i => (hF i).pow_const p,
      ← ENNReal.prod_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / p)]
  -- `k`-parameter strong maximal lower bound `‖M_{D^1 × ⋯ × D^k}‖_{p→p} ≳ (p')^k` for all
  -- `1 < p < ∞`, deduced by testing on nonnegative tensor products using `htensor_fact` and
  -- `honeFactor_lower`.
  have hstrong_all : ∀ {k : ℕ} (d' : Fin k → ℕ), (∀ i, 0 < d' i) →
      ∀ (D' : ∀ i, CubeGrid (d' i)) {p : ℝ}, 1 < p →
        Continuous.NormLowerBound volume rectangle (gridRectangles D') p
          ((∏ i, ((2 : ℝ) ^ (d' i + 3))⁻¹ / 2) * (p / (p - 1)) ^ k) := by
    intro k d' hd' D' p hp B hB
    have hp0 : 0 < p := by linarith
    have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    let A0 : Rectangle d' :=
      fun i => Continuous.ancestor (D' i) (Continuous.cornerCube (d' i) 0) 0
    let g : ∀ i, (Fin (d' i) → ℝ) → ℝ :=
      fun i => (A0 i : Set (Fin (d' i) → ℝ)).indicator fun _ => 1
    have hA0meas : ∀ i, MeasurableSet (A0 i : Set (Fin (d' i) → ℝ)) :=
      fun i => Zygmund.Weighted.measurableSet_box (A0 i)
    have hg0 : ∀ i z, 0 ≤ g i z := fun i z => by
      by_cases hz : z ∈ (A0 i : Set (Fin (d' i) → ℝ)) <;> simp [g, hz]
    have hgmeas : ∀ i, Measurable (g i) := fun i => measurable_const.indicator (hA0meas i)
    have hprod_eq : prodFun g = (rectangle A0).indicator fun _ => (1 : ℝ) := by
      funext x
      by_cases hx : x ∈ rectangle A0
      · rw [Set.indicator_of_mem hx]
        have hmem := (hmem_rect A0 x).1 hx
        exact Finset.prod_eq_one fun i _ => Set.indicator_of_mem (hmem i) _
      · rw [Set.indicator_of_notMem hx]
        rw [hmem_rect, not_forall] at hx
        obtain ⟨i, hi⟩ := hx
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    have hvol1 : volume (rectangle A0) = 1 := by
      rw [Continuous.rectangle_eq_blockProd A0, Continuous.volume_blockProd hA0meas]
      refine Finset.prod_eq_one fun i _ => ?_
      have hside : ∀ j, (A0 i).upper j - (A0 i).lower j = (2 : ℝ) ^ (0 : ℕ) :=
        fun j => Continuous.ancestor_side (D' i) (Continuous.cornerCube (d' i) 0) 0 j
      rw [(Continuous.volume_of_side hside).1]
      simp
    have hGmem : MemLp (prodFun g) (ENNReal.ofReal p) volume := by
      rw [hprod_eq]
      exact memLp_indicator_const _ (Continuous.measurableSet_rectangle A0).nullMeasurableSet 1
        (Or.inr (by rw [hvol1]; exact ENNReal.one_ne_top))
    have hGnorm : eLpNorm (prodFun g) (ENNReal.ofReal p) volume = 1 := by
      rw [hprod_eq, eLpNorm_indicator_const
        (Continuous.measurableSet_rectangle A0).nullMeasurableSet hpne ENNReal.ofReal_ne_top,
        hvol1, ENNReal.one_rpow]
      simp
    have hMfact : setAverageMaximal volume rectangle (gridRectangles D') (prodFun g) =
        fun x => ∏ i, M1 (D' i) (g i) (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) :=
      funext (htensor_fact D' g hg0 hgmeas)
    have hbound : ENNReal.ofReal ((∏ i, ((2 : ℝ) ^ (d' i + 3))⁻¹ / 2) * (p / (p - 1)) ^ k) ≤
        ENNReal.ofReal B := by
      calc ENNReal.ofReal ((∏ i, ((2 : ℝ) ^ (d' i + 3))⁻¹ / 2) * (p / (p - 1)) ^ k)
          = ∏ i : Fin k, ENNReal.ofReal ((((2 : ℝ) ^ (d' i + 3))⁻¹ / 2) * (p / (p - 1))) := by
            rw [← ENNReal.ofReal_prod_of_nonneg fun i _ =>
              mul_nonneg (by positivity) (div_pos hp0 (by linarith)).le]
            congr 1
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin k, eLpNorm (M1 (D' i) (g i)) (ENNReal.ofReal p) volume :=
            Finset.prod_le_prod fun i _ => (honeFactor_lower (hd' i) (D' i) hp).2
        _ = eLpNorm (fun x : Point d' =>
              ∏ i, M1 (D' i) (g i) (fun j => x (finSigmaFinEquiv ⟨i, j⟩)))
              (ENNReal.ofReal p) volume :=
            (heLpNorm_prod_blocks (fun i => hM1_meas (D' i) (g i)) hp0).symm
        _ = eLpNorm (setAverageMaximal volume rectangle (gridRectangles D') (prodFun g))
              (ENNReal.ofReal p) volume := by rw [hMfact]
        _ ≤ ENNReal.ofReal B * eLpNorm (prodFun g) (ENNReal.ofReal p) volume := hB _ hGmem
        _ = ENNReal.ofReal B := by rw [hGnorm, mul_one]
    rcases ENNReal.ofReal_le_ofReal_iff'.1 hbound with h | h
    · exact h
    · exact absurd h (not_le.2 (mul_pos (Finset.prod_pos fun i _ => by positivity)
        (pow_pos (div_pos hp0 (by linarith)) k)))
  -- Fixed `(m, d, k)` lower bound uniformly for all `1 < p < ∞`: feed `hstrong_all`
  -- through `normLowerBound_of_tensor_dominations` for both open and dyadic completions.
  have hfixed : ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
      ∃ c : ℝ, 0 < c ∧
        ∀ S : Set (Fin m → ℝ), (∀ s ∈ S, ∀ i, 0 < s i) →
        ( (∀ a : Fin m → ℤ, ∃ s ∈ S, ∀ i : Fin m, (i : ℕ) < k → s i = (2 : ℝ) ^ a i) →
          ∀ p : ℝ, 1 < p →
            Continuous.NormLowerBound volume Continuous.openRectangle
              (Continuous.scaleRectangles (d := d) S) p (c * (p / (p - 1)) ^ k)) ∧
        ( (∀ a : Fin m → ℤ, ∃ b : Fin m → ℤ,
            (∀ i : Fin m, (i : ℕ) < k → b i = a i) ∧ (fun i => (2 : ℝ) ^ b i) ∈ S) →
          ∀ (D : ∀ i, CubeGrid (d i)) (p : ℝ), 1 < p →
            Continuous.NormLowerBound volume rectangle
              (Continuous.dyadicScaleRectangles D S) p (c * (p / (p - 1)) ^ k)) := by
    intro m d hd k _hk1 hkm
    obtain ⟨n, rfl⟩ : ∃ n, m = k + n := ⟨m - k, by omega⟩
    let cStrong : ℝ := ∏ i : Fin k, ((2 : ℝ) ^ (Continuous.firstDims d i + 3))⁻¹ / 2
    have hcStrong : 0 < cStrong := Finset.prod_pos fun i _ => by positivity
    refine ⟨((2 : ℝ) ^ ∑ j, Continuous.lastDims d j)⁻¹ * cStrong, by positivity,
      fun S hSpos => ⟨?_, ?_⟩⟩
    · -- Open completions: finite subfamily `F`, centred cubes `P_J(y) ⊆ Q`, exhaustion.
      intro hS p hp
      have h := Continuous.normLowerBound_of_tensor_dominations (d := d)
        (S := Continuous.openRectangle) (G := Continuous.scaleRectangles S)
        (fun i => Zygmund.Endpoint.shiftedGrid fun _ => 0) hp
        (mul_nonneg hcStrong.le (pow_nonneg (div_pos (by linarith) (by linarith)).le k))
        (hstrong_all (Continuous.firstDims d) (fun i => hd _)
          (fun i => Zygmund.Endpoint.shiftedGrid fun _ => 0) hp) ?_
      · rw [mul_assoc]
        exact h
      intro F hFsub hFfin
      have hcomp0 : ∀ R' ∈ F, ∃ s ∈ S,
          ∀ i l, (R' i).upper l - (R' i).lower l = s (Fin.castAdd n i) := by
        intro R' hR'
        choose a ha using hFsub hR'
        obtain ⟨s, hsS, hs⟩ := hS (Fin.addCases a fun _ => 0)
        refine ⟨s, hsS, fun i l => ?_⟩
        rw [(Zygmund.Endpoint.shiftedGrid fun _ => 0).side_length _ _ (ha i) l,
          hs (Fin.castAdd n i) (by simp), Fin.addCases_left]
      choose! s hsS hs using hcomp0
      obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ R' ∈ F, ∀ j, 2 * s R' (Fin.natAdd k j) ≤ (2 : ℝ) ^ K := by
        obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt
          (2 * ∑ R' ∈ hFfin.toFinset, ∑ j, |s R' (Fin.natAdd k j)|) (by norm_num : (1 : ℝ) < 2)
        refine ⟨K, fun R' hR' j => le_trans ?_ hK.le⟩
        have h1 := le_abs_self (s R' (Fin.natAdd k j))
        have h2 := Finset.single_le_sum (fun j _ => abs_nonneg (s R' (Fin.natAdd k j)))
          (Finset.mem_univ j)
        have h3 := Finset.single_le_sum (f := fun R' => ∑ j, |s R' (Fin.natAdd k j)|)
          (fun R' _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (hFfin.mem_toFinset.2 hR')
        beta_reduce at h3
        linarith
      exact ⟨fun j => Continuous.cornerCube (Continuous.lastDims d j) K, fun g hg =>
        Continuous.tensor_domination_open hSpos hFfin (fun j l => Continuous.cornerCube_side _ _ _)
          (fun R' hR' => ⟨s R', hsS R' hR', hs R' hR', hK R' hR'⟩) hg⟩
    · -- Dyadic completions: finite subfamily `F`, dyadic cubes in `Q` by nesting, exhaustion.
      intro hS D p hp
      have h := Continuous.normLowerBound_of_tensor_dominations (d := d)
        (S := rectangle) (G := Continuous.dyadicScaleRectangles D S)
        (fun i => D (Fin.castAdd n i)) hp
        (mul_nonneg hcStrong.le (pow_nonneg (div_pos (by linarith) (by linarith)).le k))
        (hstrong_all (Continuous.firstDims d) (fun i => hd _)
          (fun i => D (Fin.castAdd n i)) hp) ?_
      · rw [mul_assoc]
        exact h
      intro F hFsub hFfin
      have hcomp0 : ∀ R' ∈ F, ∃ b : Fin (k + n) → ℤ, (fun i => (2 : ℝ) ^ b i) ∈ S ∧
          ∀ i, R' i ∈ (D (Fin.castAdd n i)).cubes (b (Fin.castAdd n i)) := by
        intro R' hR'
        choose a ha using hFsub hR'
        obtain ⟨b, hb, hbS⟩ := hS (Fin.addCases a fun _ => 0)
        refine ⟨b, hbS, fun i => ?_⟩
        rw [hb (Fin.castAdd n i) (by simp), Fin.addCases_left]
        exact ha i
      choose! b hbS hb using hcomp0
      obtain ⟨K, hK⟩ : ∃ K : ℤ, ∀ R' ∈ F, ∀ j, b R' (Fin.natAdd k j) ≤ K :=
        ⟨∑ R' ∈ hFfin.toFinset, ∑ j, |b R' (Fin.natAdd k j)|, fun R' hR' j =>
          (le_abs_self _).trans ((Finset.single_le_sum
            (fun j _ => abs_nonneg (b R' (Fin.natAdd k j))) (Finset.mem_univ j)).trans
              (Finset.single_le_sum (f := fun R' => ∑ j, |b R' (Fin.natAdd k j)|)
                (fun R' _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
                (hFfin.mem_toFinset.2 hR')))⟩
      choose Q hQ _ using fun j => (D (Fin.natAdd k j)).covers K 0
      exact ⟨Q, fun g hg => Filter.Eventually.of_forall fun x =>
        Continuous.tensor_domination_grid D hQ
          (fun R' hR' => ⟨b R', hbS R' hR', hb R' hR', hK R' hR'⟩) hg x⟩
  -- Uniform positive lower bound over all finitely many `(m, d, k)` of a fixed `totalDim`.
  intro totalDim
  classical
  have hm_le : ∀ {m : ℕ} {d : Fin m → ℕ}, (∀ i, 0 < d i) → ∑ i, d i = totalDim → m ≤ totalDim := by
    intro m d hd hsum
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, d i := Finset.sum_le_sum fun i _ => hd i
      _ = totalDim := hsum
  have hprod_le : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ),
      (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ 1) → ∀ a ∈ s, ∏ x ∈ s, f x ≤ f a := by
    intro ι _ s f hf0 hf1 a ha
    rw [← Finset.mul_prod_erase s f ha]
    exact mul_le_of_le_one_right (hf0 a ha)
      (Finset.prod_le_one₀ (fun x hx => hf0 x (Finset.mem_of_mem_erase hx))
        (fun x hx => hf1 x (Finset.mem_of_mem_erase hx)))
  let cOf : ∀ (m : ℕ), (Fin m → ℕ) → ℕ → ℝ := fun m d k =>
    if h : (∀ i, 0 < d i) ∧ 1 ≤ k ∧ k < m then
      Classical.choose (hfixed m d h.1 k h.2.1 h.2.2)
    else 1
  have hcOf_pos : ∀ m d k, 0 < cOf m d k := by
    intro m d k
    simp only [cOf]
    split_ifs with h
    · exact (Classical.choose_spec (hfixed m d h.1 k h.2.1 h.2.2)).1
    · exact zero_lt_one
  have hinner0 : ∀ m d, 0 ≤ ∏ k ∈ Finset.range (totalDim + 1), min (cOf m d k) 1 := fun m d =>
    (Finset.prod_pos fun k _ => lt_min (hcOf_pos m d k) zero_lt_one).le
  have hinner1 : ∀ m d, ∏ k ∈ Finset.range (totalDim + 1), min (cOf m d k) 1 ≤ 1 := fun m d =>
    Finset.prod_le_one₀ (fun k _ => (lt_min (hcOf_pos m d k) zero_lt_one).le)
      (fun k _ => min_le_right _ _)
  have hmid0 : ∀ m, 0 ≤ ∏ d ∈ Slicing.boundedDims m totalDim,
      ∏ k ∈ Finset.range (totalDim + 1), min (cOf m d k) 1 := fun m =>
    (Finset.prod_pos fun d _ =>
      Finset.prod_pos fun k _ => lt_min (hcOf_pos m d k) zero_lt_one).le
  have hmid1 : ∀ m, ∏ d ∈ Slicing.boundedDims m totalDim,
      ∏ k ∈ Finset.range (totalDim + 1), min (cOf m d k) 1 ≤ 1 := fun m =>
    Finset.prod_le_one₀ (fun d _ => hinner0 m d) (fun d _ => hinner1 m d)
  let c : ℝ := ∏ m ∈ Finset.range (totalDim + 1),
    ∏ d ∈ Slicing.boundedDims m totalDim,
      ∏ k ∈ Finset.range (totalDim + 1), min (cOf m d k) 1
  have hc_pos : 0 < c :=
    Finset.prod_pos fun m _ =>
      Finset.prod_pos fun d _ =>
        Finset.prod_pos fun k _ => lt_min (hcOf_pos m d k) zero_lt_one
  refine ⟨c, hc_pos, fun m d hd hsum k hk1 hkm S hSpos => ?_⟩
  have hm_mem : m ∈ Finset.range (totalDim + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (hm_le hd hsum))
  have hd_mem : d ∈ Slicing.boundedDims m totalDim := Slicing.mem_boundedDims_of_sum hsum
  have hk_mem : k ∈ Finset.range (totalDim + 1) :=
    Finset.mem_range.2 (by have := hm_le hd hsum; omega)
  have hc_le : c ≤ cOf m d k :=
    calc c
        ≤ ∏ d' ∈ Slicing.boundedDims m totalDim,
            ∏ k' ∈ Finset.range (totalDim + 1), min (cOf m d' k') 1 :=
          hprod_le (Finset.range (totalDim + 1))
            (fun m' => ∏ d' ∈ Slicing.boundedDims m' totalDim,
              ∏ k' ∈ Finset.range (totalDim + 1), min (cOf m' d' k') 1)
            (fun m' _ => hmid0 m') (fun m' _ => hmid1 m') m hm_mem
      _ ≤ ∏ k' ∈ Finset.range (totalDim + 1), min (cOf m d k') 1 :=
          hprod_le (Slicing.boundedDims m totalDim)
            (fun d' => ∏ k' ∈ Finset.range (totalDim + 1), min (cOf m d' k') 1)
            (fun d' _ => hinner0 m d') (fun d' _ => hinner1 m d') d hd_mem
      _ ≤ min (cOf m d k) 1 :=
          hprod_le (Finset.range (totalDim + 1))
            (fun k' => min (cOf m d k') 1)
            (fun k' _ => (lt_min (hcOf_pos m d k') zero_lt_one).le)
            (fun k' _ => min_le_right _ _) k hk_mem
      _ ≤ cOf m d k := min_le_left _ _
  have hvalid : (∀ i, 0 < d i) ∧ 1 ≤ k ∧ k < m := ⟨hd, hk1, hkm⟩
  have hcOf_eq : cOf m d k = Classical.choose (hfixed m d hd k hk1 hkm) := by
    simp [cOf, hvalid]
  have hc_le' : c ≤ Classical.choose (hfixed m d hd k hk1 hkm) := hcOf_eq ▸ hc_le
  have hspec := (Classical.choose_spec (hfixed m d hd k hk1 hkm)).2 S hSpos
  refine ⟨fun hS p hp => ?_, fun hS D p hp => ?_⟩
  · exact hmono (hspec.1 hS p hp)
      (mul_le_mul_of_nonneg_right hc_le'
        (pow_nonneg (div_pos (by linarith) (by linarith)).le _))
  · exact hmono (hspec.2 hS D p hp)
      (mul_le_mul_of_nonneg_right hc_le'
        (pow_nonneg (div_pos (by linarith) (by linarith)).le _))

/-- The lower bound from the free sides. The maximal norm is bounded below by a multiple of `(p')^k`
when the first `k` dyadic side lengths can be completed in `S`. For the
dyadic family the completion must also be dyadic. -/
theorem freeScaleLowerAllExponents :
    ∀ totalDim : ℕ, ∃ c : ℝ, 0 < c ∧
      ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ k : ℕ, 1 ≤ k → k < m →
      ∀ S : Set (Fin m → ℝ), (∀ s ∈ S, ∀ i, 0 < s i) →
      ( (∀ a : Fin m → ℤ, ∃ s ∈ S, ∀ i : Fin m, (i : ℕ) < k → s i = (2 : ℝ) ^ a i) →
        ∀ p : ℝ, 1 < p →
          Continuous.NormLowerBound volume Continuous.openRectangle
            (Continuous.scaleRectangles (d := d) S) p (c * (p / (p - 1)) ^ k)) ∧
      ( (∀ a : Fin m → ℤ, ∃ b : Fin m → ℤ,
          (∀ i : Fin m, (i : ℕ) < k → b i = a i) ∧ (fun i => (2 : ℝ) ^ b i) ∈ S) →
        ∀ (D : ∀ i, CubeGrid (d i)) (p : ℝ), 1 < p →
          Continuous.NormLowerBound volume rectangle
            (Continuous.dyadicScaleRectangles D S) p (c * (p / (p - 1)) ^ k)) :=
  freeScaleLowerAllExponents_of_cubeIndicatorMoment cubeIndicatorMoment_finiteShells

end Zygmund.DyadicFamilies.HalfOpen
