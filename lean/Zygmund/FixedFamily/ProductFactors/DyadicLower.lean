module

public import Zygmund.FixedFamily.ProductFactors.TensorUpper
public import Zygmund.Continuous.FreeScaleLower
public import Zygmund.FixedFamily.Forward

/-!
# One-factor dyadic maximal lower bound and converse of the estimates after adjoining an independent side

The converse direction of the estimates after adjoining an independent side,
including the exponent `β = 0`.

For a dyadic cube grid `𝒟` in `ℝ^k` (`k ≥ 1`), fix `Q = Q₀ ∈ 𝒟` and let `Q_j` be its `j`th
ancestor. On `Q_j` (and in particular on the shell `Q_j \ Q_{j-1}` for `j ≥ 1`), averaging `1_Q`
over `Q_j` gives `M_𝒟 1_Q ≥ 2^{-j k}`. Summing over `Q₀` and the disjoint shells `Q_j \ Q_{j-1}`
yields, for `1 < p ≤ 2`,

  `‖M_𝒟 1_Q‖_p^p / |Q| ≥ 1 + (1 - 2^{-k}) ∑_{j=1}^∞ 2^{-j k (p - 1)} ≳_k p'`,

hence `‖M_𝒟‖_{p → p} ≳_k (p')^{1/p} ∼ p'`.

Combining this one-factor lower bound with the tensor-product norm identity
`‖M_{E' × 𝒟^m, ν ⊗ dy}‖_{p → p} = ‖M_{E', ν}‖_{p → p} · ‖M_{𝒟^m}‖_{p → p}` of `TensorUpper`
and the passage from the endpoint to strong L^p (`FixedFamily.fixedEndpointStrong`) yields the converse of
the estimates after adjoining an independent side: if the product family `E' × 𝒟^m` satisfies the Lebesgue endpoint
estimate with logarithmic power `β ≥ 0`, then `‖M_{E' × 𝒟^m}‖_{p → p} ≲ (p')^{β + 1}` for
`1 < p ≤ 2`, and dividing by `‖M_{𝒟^m}‖_{p → p} ≳_{d_m} p'` gives
`‖M_{E'}‖_{p → p} ≲ (p')^β` for `1 < p ≤ 2`.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal BigOperators

namespace Zygmund.DyadicFamilies.HalfOpen.Factors.DyadicLower

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.HalfOpen.Factors.TensorUpper

/-! ## One-factor dyadic maximal lower bound -/

/-- The family `allGridCubes D` of all cubes across integer scales of a dyadic cube grid is
countable. -/
public theorem allGridCubes_countable {k : ℕ} (D : CubeGrid k) :
    (allGridCubes D).Countable := by
  have h1 : (gridRectangles (fun _ : Fin 1 => D)).Countable :=
    Weighted.gridRectangles_countable (fun _ : Fin 1 => D)
  refine (h1.preimage (f := fun Q : Box (Fin k) => (fun _ : Fin 1 => Q)) ?_).mono ?_
  · intro Q₁ Q₂ h
    exact congrFun h 0
  · intro Q hQ _
    exact hQ

/-- Pointwise ancestor lower bound for the one-factor dyadic maximal function of `1_Q`: if
`Q ∈ D.cubes l₀` and `Q_j` is its `j`th ancestor (`ancestor D Q (l₀ + j)`), then
`M_D 1_Q ≥ 2^{-j k}` on `Q_j` (and in particular on the shell `Q_j \ Q_{j-1}` for `j ≥ 1`). -/
public theorem cubeFamilyMaximal_indicator_ge_on_ancestor {k : ℕ} (D : CubeGrid k)
    {l₀ : ℤ} {Q : Box (Fin k)} (hQ : Q ∈ D.cubes l₀) (j : ℕ)
    {y : Fin k → ℝ} (hy : y ∈ (_root_.Zygmund.DyadicFamilies.Continuous.ancestor D Q (l₀ + (j : ℤ)) : Set (Fin k → ℝ))) :
    ENNReal.ofReal (((2 : ℝ) ^ (j * k))⁻¹) ≤
      cubeFamilyMaximal (allGridCubes D) ((Q : Set (Fin k → ℝ)).indicator fun _ => (1 : ℝ)) y := by
  set Q_j : Box (Fin k) := _root_.Zygmund.DyadicFamilies.Continuous.ancestor D Q (l₀ + (j : ℤ))
  have hQj_cubes : Q_j ∈ D.cubes (l₀ + (j : ℤ)) :=
    _root_.Zygmund.DyadicFamilies.Continuous.ancestor_mem D Q (l₀ + (j : ℤ))
  have hQj_mem : Q_j ∈ allGridCubes D := ⟨l₀ + (j : ℤ), hQj_cubes⟩
  have hsub : (Q : Set (Fin k → ℝ)) ⊆ (Q_j : Set (Fin k → ℝ)) :=
    _root_.Zygmund.DyadicFamilies.Continuous.subset_ancestor D hQ (by omega)
  have hvol_rel : volume (Q_j : Set (Fin k → ℝ)) =
      ENNReal.ofReal ((2 : ℝ) ^ (j * k)) * volume (Q : Set (Fin k → ℝ)) := by
    rw [_root_.Zygmund.DyadicFamilies.Continuous.volume_cube D hQj_cubes, _root_.Zygmund.DyadicFamilies.Continuous.volume_cube D hQ,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
      ENNReal.ofReal_mul (by positivity), mul_pow, mul_comm,
      ← ENNReal.ofReal_pow (by positivity), ← pow_mul]
  have hint : ∫⁻ z in (Q_j : Set (Fin k → ℝ)),
        ENNReal.ofReal |((Q : Set (Fin k → ℝ)).indicator fun _ => (1 : ℝ)) z| ∂volume =
      volume (Q : Set (Fin k → ℝ)) := by
    have hfun : ∀ z, ENNReal.ofReal |((Q : Set (Fin k → ℝ)).indicator fun _ => (1 : ℝ)) z| =
        (Q : Set (Fin k → ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) z := by
      intro z
      by_cases hz : z ∈ (Q : Set (Fin k → ℝ)) <;> simp [hz]
    simp_rw [hfun]
    rw [lintegral_indicator (Weighted.measurableSet_box Q),
      Measure.restrict_restrict (Weighted.measurableSet_box Q), inter_eq_left.2 hsub,
      setLIntegral_const, one_mul]
  have hQ0 : volume (Q : Set (Fin k → ℝ)) ≠ 0 := _root_.Zygmund.DyadicFamilies.Continuous.volume_box_ne_zero Q
  have hQtop : volume (Q : Set (Fin k → ℝ)) ≠ ⊤ := _root_.Zygmund.DyadicFamilies.Continuous.volume_box_ne_top Q
  have havg : (∫⁻ z in (Q_j : Set (Fin k → ℝ)),
        ENNReal.ofReal |((Q : Set (Fin k → ℝ)).indicator fun _ => (1 : ℝ)) z| ∂volume) /
        volume (Q_j : Set (Fin k → ℝ)) =
      ENNReal.ofReal (((2 : ℝ) ^ (j * k))⁻¹) := by
    rw [hint, hvol_rel, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top),
      mul_assoc, ENNReal.inv_mul_cancel hQ0 hQtop, mul_one,
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [← havg]
  unfold cubeFamilyMaximal
  exact le_iSup₂_of_le Q_j hQj_mem (le_iSup_of_le hy le_rfl)

/-- Shell-sum lower bound for `‖M_D 1_Q‖_p^p / |Q|` (the estimates after adjoining an independent side, proof): for
`k ≥ 1`, `Q ∈ D.cubes l₀`, and `1 < p ≤ 2`,
`‖M_D 1_Q‖_p^p / |Q| ≥ 1 + (1 - 2^{-k}) ∑_{j=1}^∞ 2^{-j k (p - 1)}`. -/
public theorem lintegral_cubeFamilyMaximal_indicator_div_ge_series {k : ℕ} (hk : 1 ≤ k)
    (D : CubeGrid k) {l₀ : ℤ} {Q : Box (Fin k)} (hQ : Q ∈ D.cubes l₀)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ENNReal.ofReal (1 + (1 - ((2 : ℝ) ^ k)⁻¹) *
        ∑' j : ℕ, (((2 : ℝ) ^ ((j + 1) * k))⁻¹) ^ (p - 1)) ≤
      (∫⁻ y, cubeFamilyMaximal (allGridCubes D)
          ((Q : Set (Fin k → ℝ)).indicator fun _ => (1 : ℝ)) y ^ p ∂volume) /
        volume (Q : Set (Fin k → ℝ)) := by
  set M : (Fin k → ℝ) → ℝ≥0∞ :=
    cubeFamilyMaximal (allGridCubes D) ((Q : Set (Fin k → ℝ)).indicator fun _ => (1 : ℝ))
  set A : ℕ → Box (Fin k) := fun j => _root_.Zygmund.DyadicFamilies.Continuous.ancestor D Q (l₀ + (j : ℤ))
  have hA0 : A 0 = Q := by
    simp only [A, Nat.cast_zero, add_zero]
    exact (_root_.Zygmund.DyadicFamilies.Continuous.eq_ancestor D hQ subset_rfl).symm
  have hAmono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → (A j₁ : Set (Fin k → ℝ)) ⊆ A j₂ := fun h =>
    _root_.Zygmund.DyadicFamilies.Continuous.ancestor_mono D Q (by omega)
  have hvolQ0 : volume (Q : Set (Fin k → ℝ)) ≠ 0 := _root_.Zygmund.DyadicFamilies.Continuous.volume_box_ne_zero Q
  have hvolQt : volume (Q : Set (Fin k → ℝ)) ≠ ⊤ := _root_.Zygmund.DyadicFamilies.Continuous.volume_box_ne_top Q
  have hvolA : ∀ j : ℕ,
      volume (A j : Set (Fin k → ℝ)) =
        ENNReal.ofReal ((2 : ℝ) ^ (j * k)) * volume (Q : Set (Fin k → ℝ)) := by
    intro j
    rw [_root_.Zygmund.DyadicFamilies.Continuous.volume_cube D (_root_.Zygmund.DyadicFamilies.Continuous.ancestor_mem D Q (l₀ + (j : ℤ))),
      _root_.Zygmund.DyadicFamilies.Continuous.volume_cube D hQ, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
      ENNReal.ofReal_mul (by positivity), mul_pow, mul_comm,
      ← ENNReal.ofReal_pow (by positivity), ← pow_mul]
  set S : ℕ → Set (Fin k → ℝ) := fun j => (A (j + 1) : Set (Fin k → ℝ)) \ (A j : Set (Fin k → ℝ))
  have hSmeas : ∀ j : ℕ, MeasurableSet (S j) := fun j =>
    (Weighted.measurableSet_box _).diff (Weighted.measurableSet_box _)
  have hvolS : ∀ j : ℕ,
      volume (S j) =
        ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * k) - (2 : ℝ) ^ (j * k)) *
          volume (Q : Set (Fin k → ℝ)) := by
    intro j
    have hpow_le : (2 : ℝ) ^ (j * k) ≤ (2 : ℝ) ^ ((j + 1) * k) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right k (Nat.le_succ j))
    have hadd : ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * k) - (2 : ℝ) ^ (j * k)) *
          volume (Q : Set (Fin k → ℝ)) + volume (A j : Set (Fin k → ℝ)) =
        volume (A (j + 1) : Set (Fin k → ℝ)) := by
      rw [hvolA j, hvolA (j + 1), ← add_mul,
        ← ENNReal.ofReal_add (sub_nonneg.2 hpow_le) (by positivity), sub_add_cancel]
    rw [show S j = (A (j + 1) : Set (Fin k → ℝ)) \ (A j : Set (Fin k → ℝ)) from rfl,
      measure_sdiff (hAmono (Nat.le_succ j)) (Weighted.measurableSet_box _).nullMeasurableSet
        (_root_.Zygmund.DyadicFamilies.Continuous.volume_box_ne_top _)]
    exact (ENNReal.eq_sub_of_add_eq (_root_.Zygmund.DyadicFamilies.Continuous.volume_box_ne_top _) hadd).symm
  have hdisj_Q : ∀ j : ℕ, Disjoint (Q : Set (Fin k → ℝ)) (S j) := fun j =>
    Set.disjoint_left.2 fun x hxQ hxS => hxS.2 (hAmono (Nat.zero_le j) (hA0.symm ▸ hxQ))
  have hdisj_S : ∀ j₁ j₂ : ℕ, j₁ ≠ j₂ → Disjoint (S j₁) (S j₂) := by
    intro j₁ j₂ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Set.disjoint_left.2 fun x h1 h2 => h2.2 (hAmono (Nat.succ_le_of_lt h) h1.1)
    · exact Set.disjoint_left.2 fun x h1 h2 => h1.2 (hAmono (Nat.succ_le_of_lt h) h2.1)
  let c : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (((2 : ℝ) ^ ((j + 1) * k))⁻¹) ^ p
  have hterm : ∀ j : ℕ,
      c j * volume (S j) =
        ENNReal.ofReal ((1 - ((2 : ℝ) ^ k)⁻¹) * (((2 : ℝ) ^ ((j + 1) * k))⁻¹) ^ (p - 1)) *
          volume (Q : Set (Fin k → ℝ)) := by
    intro j
    rw [hvolS j, ← mul_assoc]
    congr 1
    simp only [c]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
      ← ENNReal.ofReal_mul (by positivity), _root_.Zygmund.DyadicFamilies.Continuous.shell_identity (n := k) j p]
  have hpart_div : ∀ N : ℕ,
      1 + ∑ j ∈ Finset.range N,
          ENNReal.ofReal ((1 - ((2 : ℝ) ^ k)⁻¹) * (((2 : ℝ) ^ ((j + 1) * k))⁻¹) ^ (p - 1)) ≤
        (∫⁻ y, M y ^ p ∂volume) / volume (Q : Set (Fin k → ℝ)) := by
    intro N
    rw [ENNReal.le_div_iff_mul_le (Or.inl hvolQ0) (Or.inl hvolQt)]
    have hpoint : ∀ y : Fin k → ℝ,
        (Q : Set (Fin k → ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) y +
            ∑ j ∈ Finset.range N, (S j).indicator (fun _ => c j) y ≤
          M y ^ p := by
      intro y
      by_cases hyQ : y ∈ (Q : Set (Fin k → ℝ))
      · rw [indicator_of_mem hyQ,
          Finset.sum_eq_zero fun j _ =>
            indicator_of_notMem (Set.disjoint_left.1 (hdisj_Q j) hyQ) _,
          add_zero]
        have h1 : (1 : ℝ≥0∞) ≤ M y := by
          have hyA0 : y ∈ (_root_.Zygmund.DyadicFamilies.Continuous.ancestor D Q (l₀ + ((0 : ℕ) : ℤ)) : Set (Fin k → ℝ)) := by
            rw [show _root_.Zygmund.DyadicFamilies.Continuous.ancestor D Q (l₀ + ((0 : ℕ) : ℤ)) = Q from hA0]
            exact hyQ
          simpa using cubeFamilyMaximal_indicator_ge_on_ancestor D hQ 0 hyA0
        calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ p := (ENNReal.one_rpow p).symm
          _ ≤ M y ^ p := ENNReal.rpow_le_rpow h1 (by linarith)
      · rw [indicator_of_notMem hyQ, zero_add]
        by_cases hS : ∃ j ∈ Finset.range N, y ∈ S j
        · obtain ⟨j, hj, hyj⟩ := hS
          rw [Finset.sum_eq_single_of_mem j hj fun l _ hlj =>
              indicator_of_notMem
                (fun hyl => Set.disjoint_left.1 (hdisj_S j l (Ne.symm hlj)) hyj hyl) _,
            indicator_of_mem hyj]
          exact ENNReal.rpow_le_rpow
            (cubeFamilyMaximal_indicator_ge_on_ancestor D hQ (j + 1) hyj.1) (by linarith)
        · simp only [not_exists, not_and] at hS
          rw [Finset.sum_eq_zero fun l hl => indicator_of_notMem (hS l hl) _]
          exact zero_le
    calc (1 + ∑ j ∈ Finset.range N,
            ENNReal.ofReal ((1 - ((2 : ℝ) ^ k)⁻¹) * (((2 : ℝ) ^ ((j + 1) * k))⁻¹) ^ (p - 1))) *
          volume (Q : Set (Fin k → ℝ))
        = volume (Q : Set (Fin k → ℝ)) + ∑ j ∈ Finset.range N, c j * volume (S j) := by
          rw [add_mul, one_mul, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun j _ => (hterm j).symm
      _ = ∫⁻ y, ((Q : Set (Fin k → ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) y +
            ∑ j ∈ Finset.range N, (S j).indicator (fun _ => c j) y) ∂volume := by
          rw [lintegral_add_left (measurable_const.indicator (Weighted.measurableSet_box Q)),
            lintegral_indicator_const (Weighted.measurableSet_box Q), one_mul,
            lintegral_finsetSum (Finset.range N) fun j _ =>
              measurable_const.indicator (hSmeas j)]
          congr 1
          exact Finset.sum_congr rfl fun j _ => (lintegral_indicator_const (hSmeas j) (c j)).symm
      _ ≤ ∫⁻ y, M y ^ p ∂volume := lintegral_mono hpoint
  set R : ℝ≥0∞ := (∫⁻ y, M y ^ p ∂volume) / volume (Q : Set (Fin k → ℝ))
  have h1R : (1 : ℝ≥0∞) ≤ R := by simpa using hpart_div 0
  have htsum : ∑' j : ℕ,
      ENNReal.ofReal ((1 - ((2 : ℝ) ^ k)⁻¹) * (((2 : ℝ) ^ ((j + 1) * k))⁻¹) ^ (p - 1)) ≤
      R - 1 := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    have hN : (∑ j ∈ Finset.range N,
        ENNReal.ofReal ((1 - ((2 : ℝ) ^ k)⁻¹) * (((2 : ℝ) ^ ((j + 1) * k))⁻¹) ^ (p - 1))) + 1 ≤
        (R - 1) + 1 := by
      rw [add_comm _ 1, add_comm (R - 1) 1, add_tsub_cancel_of_le h1R]
      exact hpart_div N
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 hN
  have haddR : 1 + ∑' j : ℕ,
      ENNReal.ofReal ((1 - ((2 : ℝ) ^ k)⁻¹) * (((2 : ℝ) ^ ((j + 1) * k))⁻¹) ^ (p - 1)) ≤ R :=
    (add_le_add le_rfl htsum).trans_eq (add_tsub_cancel_of_le h1R)
  have hsum := (_root_.Zygmund.DyadicFamilies.Continuous.summable_and_le_tsum_shell hk hp1 hp2).1
  have h1sub : (0 : ℝ) ≤ 1 - ((2 : ℝ) ^ k)⁻¹ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
  rw [ENNReal.ofReal_add zero_le_one (mul_nonneg h1sub (tsum_nonneg fun _ => by positivity)),
    ENNReal.ofReal_one, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg h1sub (by positivity)) (hsum.mul_left _)]
  exact haddR

/-- Evaluation of the geometric series in `‖M_D 1_Q‖_p^p / |Q|`: for `k ≥ 1`, `Q ∈ D.cubes l₀`,
and `1 < p ≤ 2`, `‖M_D 1_Q‖_p^p / |Q| ≥ 2^{-(k + 2)} p'`. -/
public theorem lintegral_cubeFamilyMaximal_indicator_div_ge_conj {k : ℕ} (hk : 1 ≤ k)
    (D : CubeGrid k) {l₀ : ℤ} {Q : Box (Fin k)} (hQ : Q ∈ D.cubes l₀)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ENNReal.ofReal (((2 : ℝ) ^ (k + 2))⁻¹ * (p / (p - 1))) ≤
      (∫⁻ y, cubeFamilyMaximal (allGridCubes D)
          ((Q : Set (Fin k → ℝ)).indicator fun _ => (1 : ℝ)) y ^ p ∂volume) /
        volume (Q : Set (Fin k → ℝ)) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (lintegral_cubeFamilyMaximal_indicator_div_ge_series hk D hQ hp1 hp2)
  obtain ⟨_, hle⟩ := _root_.Zygmund.DyadicFamilies.Continuous.summable_and_le_tsum_shell hk hp1 hp2
  have h2k : (2 : ℝ) ≤ 2 ^ k := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hhalf : (1 : ℝ) / 2 ≤ 1 - ((2 : ℝ) ^ k)⁻¹ := by
    have : ((2 : ℝ) ^ k)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2k
    linarith
  have hp1' : 0 < p - 1 := by linarith
  have hseries : ((2 : ℝ) ^ (k + 2))⁻¹ * (p / (p - 1)) ≤
      (1 - ((2 : ℝ) ^ k)⁻¹) * ∑' j : ℕ, (((2 : ℝ) ^ ((j + 1) * k))⁻¹) ^ (p - 1) := by
    calc ((2 : ℝ) ^ (k + 2))⁻¹ * (p / (p - 1))
        = 1 / 2 * (((2 : ℝ) ^ (k + 1))⁻¹ * (p / (p - 1))) := by
          rw [pow_succ 2 (k + 1)]
          ring
      _ ≤ (1 - ((2 : ℝ) ^ k)⁻¹) * ∑' j : ℕ, (((2 : ℝ) ^ ((j + 1) * k))⁻¹) ^ (p - 1) :=
          mul_le_mul hhalf hle (by positivity) (by linarith)
  linarith

/-- Equivalence `(p')^{1/p} ∼ p'` for `p > 1`: `p' / 2 ≤ (p')^{1/p} ≤ p'`. -/
public theorem conj_rpow_one_div_equiv {p : ℝ} (hp : 1 < p) :
    (p / (p - 1)) / 2 ≤ (p / (p - 1)) ^ (1 / p) ∧
      (p / (p - 1)) ^ (1 / p) ≤ p / (p - 1) := by
  constructor
  · have h := _root_.Zygmund.DyadicFamilies.Continuous.le_rpow_one_div (c₀ := 1) (p := p) 1 zero_lt_one le_rfl hp
    calc (p / (p - 1)) / 2 = 1 / 2 ^ 1 * (p / (p - 1)) ^ 1 := by ring
      _ ≤ (1 * (p / (p - 1)) ^ 1) ^ (1 / p) := h
      _ = (p / (p - 1)) ^ (1 / p) := by rw [one_mul, pow_one]
  · have hp0 : 0 < p := by linarith
    have hp1 : 0 < p - 1 := by linarith
    have hq1 : 1 ≤ p / (p - 1) := by
      rw [le_div_iff₀ hp1]
      linarith
    have hinv : 1 / p ≤ 1 := by
      rw [div_le_one hp0]
      linarith
    calc (p / (p - 1)) ^ (1 / p) ≤ (p / (p - 1)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq1 hinv
      _ = p / (p - 1) := Real.rpow_one _

/-- One-factor dyadic maximal norm lower bound in `(p')^{1/p}` form: for `k ≥ 1`, any dyadic
cube grid `D` in `ℝ^k`, and `1 < p ≤ 2`, `‖M_D‖_{p → p} ≥ (2^{-(k + 2)} p')^{1/p}`. -/
public theorem cubeFamilyOpNorm_allGridCubes_ge_rpow {k : ℕ} (hk : 1 ≤ k)
    (D : CubeGrid k) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ENNReal.ofReal ((((2 : ℝ) ^ (k + 2))⁻¹ * (p / (p - 1))) ^ (1 / p)) ≤
      cubeFamilyOpNorm (allGridCubes D) p := by
  obtain ⟨Q, hQ, _⟩ := D.covers 0 0
  set h : (Fin k → ℝ) → ℝ := (Q : Set (Fin k → ℝ)).indicator fun _ => (1 : ℝ)
  have hh_meas : Measurable h := measurable_const.indicator (Weighted.measurableSet_box Q)
  have hp0 : 0 < p := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hM_meas : Measurable (cubeFamilyMaximal (allGridCubes D) h) := by
    unfold cubeFamilyMaximal
    refine Measurable.biSup (allGridCubes D) (allGridCubes_countable D) fun R _ => ?_
    have hind : (fun y : Fin k → ℝ =>
        ⨆ (_ : y ∈ (R : Set (Fin k → ℝ))),
          (∫⁻ z in (R : Set (Fin k → ℝ)), ENNReal.ofReal |h z| ∂volume) /
            volume (R : Set (Fin k → ℝ))) =
        (R : Set (Fin k → ℝ)).indicator fun _ =>
          (∫⁻ z in (R : Set (Fin k → ℝ)), ENNReal.ofReal |h z| ∂volume) /
            volume (R : Set (Fin k → ℝ)) := by
      funext y
      by_cases hy : y ∈ (R : Set (Fin k → ℝ)) <;> simp [hy]
    rw [hind]
    exact measurable_const.indicator (Weighted.measurableSet_box R)
  have hh_norm : eLpNorm h (ENNReal.ofReal p) volume = volume (Q : Set (Fin k → ℝ)) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
        hh_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    congr 1
    have hfun : ∀ y, ‖h y‖ₑ ^ p = (Q : Set (Fin k → ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      intro y
      by_cases hy : y ∈ (Q : Set (Fin k → ℝ))
      · simp [h, hy]
      · simp [h, hy, ENNReal.zero_rpow_of_pos hp0]
    simp_rw [hfun]
    rw [lintegral_indicator_const (Weighted.measurableSet_box Q), one_mul]
  have hM_norm : eLpNorm (cubeFamilyMaximal (allGridCubes D) h) (ENNReal.ofReal p) volume =
      (∫⁻ y, cubeFamilyMaximal (allGridCubes D) h y ^ p ∂volume) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
        hM_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    simp only [eNorm_eq_self]
  have hbase : 0 ≤ ((2 : ℝ) ^ (k + 2))⁻¹ * (p / (p - 1)) :=
    mul_nonneg (by positivity) (div_nonneg hp0.le (by linarith))
  have hdiv := lintegral_cubeFamilyMaximal_indicator_div_ge_conj hk D hQ hp1 hp2
  calc ENNReal.ofReal ((((2 : ℝ) ^ (k + 2))⁻¹ * (p / (p - 1))) ^ (1 / p))
      = ENNReal.ofReal (((2 : ℝ) ^ (k + 2))⁻¹ * (p / (p - 1))) ^ (1 / p) :=
        (ENNReal.ofReal_rpow_of_nonneg hbase (by positivity)).symm
    _ ≤ ((∫⁻ y, cubeFamilyMaximal (allGridCubes D) h y ^ p ∂volume) /
          volume (Q : Set (Fin k → ℝ))) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hdiv (by positivity)
    _ = (∫⁻ y, cubeFamilyMaximal (allGridCubes D) h y ^ p ∂volume) ^ (1 / p) /
          volume (Q : Set (Fin k → ℝ)) ^ (1 / p) :=
        ENNReal.div_rpow_of_nonneg _ _ (by positivity)
    _ = eLpNorm (cubeFamilyMaximal (allGridCubes D) h) (ENNReal.ofReal p) volume /
          eLpNorm h (ENNReal.ofReal p) volume := by
        rw [hM_norm, hh_norm]
    _ ≤ cubeFamilyOpNorm (allGridCubes D) p := by
        unfold cubeFamilyOpNorm
        exact le_iSup₂_of_le h hh_meas.aemeasurable le_rfl

/-- One-factor dyadic maximal norm lower bound (the estimates after adjoining an independent side, proof): for `k ≥ 1`,
any dyadic cube grid `D` in `ℝ^k`, and `1 < p ≤ 2`, `‖M_D‖_{p → p} ≥ 2^{-(k + 3)} p'`. -/
public theorem cubeFamilyOpNorm_allGridCubes_ge {k : ℕ} (hk : 1 ≤ k)
    (D : CubeGrid k) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ENNReal.ofReal (((2 : ℝ) ^ (k + 3))⁻¹ * (p / (p - 1))) ≤
      cubeFamilyOpNorm (allGridCubes D) p := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (cubeFamilyOpNorm_allGridCubes_ge_rpow hk D hp1 hp2)
  have hc0 : (0 : ℝ) < ((2 : ℝ) ^ (k + 2))⁻¹ := by positivity
  have hc1 : ((2 : ℝ) ^ (k + 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have h := _root_.Zygmund.DyadicFamilies.Continuous.le_rpow_one_div 1 hc0 hc1 hp1
  calc ((2 : ℝ) ^ (k + 3))⁻¹ * (p / (p - 1))
      = ((2 : ℝ) ^ (k + 2))⁻¹ / 2 ^ 1 * (p / (p - 1)) ^ 1 := by
        rw [pow_succ 2 (k + 2), pow_one, pow_one]
        ring
    _ ≤ (((2 : ℝ) ^ (k + 2))⁻¹ * (p / (p - 1)) ^ 1) ^ (1 / p) := h
    _ = (((2 : ℝ) ^ (k + 2))⁻¹ * (p / (p - 1))) ^ (1 / p) := by rw [pow_one]

/-! ## Factoring out the independent dyadic factor and converse of the estimates after adjoining an independent side -/

/-- Tensor lower bound for adjoining a full dyadic grid in the last coordinate: for a locally
finite Borel measure `ν`, countable `E'`, `1 ≤ d_m`, and `1 < p ≤ 2`,
`2^{-(d_m + 3)} p' · ‖M_{E', ν}‖_{p → p} ≤ ‖M_{E' × 𝒟^m, ν ⊗ dy}‖_{p → p}`. -/
public theorem maximalOpNorm_productFamily_allGridCubes_ge {n : ℕ} {d : Fin (n + 1) → ℕ}
    (hd_last : 1 ≤ d (Fin.last n))
    (ν : Measure (Point (fun i : Fin n => d i.castSucc))) [IsLocallyFiniteMeasure ν]
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))} (hE' : E'.Countable)
    (D_last : CubeGrid (d (Fin.last n))) {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ENNReal.ofReal (((2 : ℝ) ^ (d (Fin.last n) + 3))⁻¹ * (p / (p - 1))) *
        maximalOpNorm ν E' p ≤
      maximalOpNorm (prodLastMeasure ν) (productFamily E' (allGridCubes D_last)) p := by
  rw [maximalOpNorm_productFamily ν hE' (allGridCubes_countable D_last) hp1,
    mul_comm (maximalOpNorm ν E' p)]
  exact mul_le_mul' (cubeFamilyOpNorm_allGridCubes_ge hd_last D_last hp1 hp2) le_rfl

/-- Dividing out `‖M_{𝒟^m}‖_{p → p} ≳_{d_m} p'` at a fixed exponent `1 < p ≤ 2`: a strong `Lᵖ`
bound `B` for `M_{E' × 𝒟^m, ν ⊗ dy}` yields the strong `Lᵖ` bound `2^{d_m + 3} (B / p')` for
`M_{E', ν}`. -/
public theorem strongBound_of_productFamily_strongBound {n : ℕ} {d : Fin (n + 1) → ℕ}
    (hd_last : 1 ≤ d (Fin.last n))
    (ν : Measure (Point (fun i : Fin n => d i.castSucc))) [IsLocallyFiniteMeasure ν]
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))} (hE' : E'.Countable)
    (D_last : CubeGrid (d (Fin.last n))) {p B : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hB : FixedFamily.StrongBound (prodLastMeasure ν) rectangle
      (productFamily E' (allGridCubes D_last)) p B) :
    FixedFamily.StrongBound ν rectangle E' p
      ((2 : ℝ) ^ (d (Fin.last n) + 3) * (B / (p / (p - 1)))) := by
  have hprod_op : maximalOpNorm (prodLastMeasure ν) (productFamily E' (allGridCubes D_last)) p ≤
      ENNReal.ofReal B := by
    refine iSup₂_le fun f hf => ?_
    have hle : eLpNorm (Weighted.measureMaximal (prodLastMeasure ν)
          (productFamily E' (allGridCubes D_last)) f) (ENNReal.ofReal p) (prodLastMeasure ν) ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) (prodLastMeasure ν) := hB f hf
    rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) (prodLastMeasure ν)) 0 with hf0 | hf0
    · rw [hf0, mul_zero, nonpos_iff_eq_zero] at hle
      rw [hle, ENNReal.zero_div]
      exact zero_le
    · rcases eq_or_ne (eLpNorm f (ENNReal.ofReal p) (prodLastMeasure ν)) ⊤ with hft | hft
      · rw [hft, ENNReal.div_top]
        exact zero_le
      · calc eLpNorm (Weighted.measureMaximal (prodLastMeasure ν)
                (productFamily E' (allGridCubes D_last)) f) (ENNReal.ofReal p) (prodLastMeasure ν) /
              eLpNorm f (ENNReal.ofReal p) (prodLastMeasure ν)
            ≤ (ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) (prodLastMeasure ν)) /
                eLpNorm f (ENNReal.ofReal p) (prodLastMeasure ν) := ENNReal.div_le_div_right hle _
          _ = ENNReal.ofReal B * (eLpNorm f (ENNReal.ofReal p) (prodLastMeasure ν) /
                eLpNorm f (ENNReal.ofReal p) (prodLastMeasure ν)) := mul_div_assoc _ _ _
          _ = ENNReal.ofReal B := by rw [ENNReal.div_self hf0 hft, mul_one]
  set c : ℝ := ((2 : ℝ) ^ (d (Fin.last n) + 3))⁻¹ * (p / (p - 1)) with hc_def
  have hc_pos : 0 < c := mul_pos (by positivity) (div_pos (by linarith) (by linarith))
  have hmul : ENNReal.ofReal c * maximalOpNorm ν E' p ≤ ENNReal.ofReal B :=
    (maximalOpNorm_productFamily_allGridCubes_ge hd_last ν hE' D_last hp1 hp2).trans hprod_op
  have hop : maximalOpNorm ν E' p ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d (Fin.last n) + 3) * (B / (p / (p - 1)))) := by
    rcases le_or_gt B 0 with hB0 | _
    · rw [ENNReal.ofReal_eq_zero.2 hB0, nonpos_iff_eq_zero, mul_eq_zero] at hmul
      rcases hmul with hc0 | h0
      · exact absurd hc0 (ENNReal.ofReal_pos.2 hc_pos).ne'
      · rw [h0]
        exact zero_le
    · calc maximalOpNorm ν E' p
          = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * maximalOpNorm ν E' p) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc_pos).ne'
              ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal B := mul_le_mul' le_rfl hmul
        _ = ENNReal.ofReal ((2 : ℝ) ^ (d (Fin.last n) + 3) * (B / (p / (p - 1)))) := by
            rw [← ENNReal.ofReal_inv_of_pos hc_pos, ← ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le)]
            congr 1
            rw [hc_def]
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hp1' : p - 1 ≠ 0 := by linarith
            field_simp
  exact (maximalBound_iff_maximalOpNorm_le ν hE' hp1).2 hop

/-- Strong-estimate descent across an independent dyadic factor: if `M_{E' × 𝒟^m}` satisfies the
Lebesgue strong estimate with power `β + 1` and constant `B`, then `M_{E'}` satisfies the
Lebesgue strong estimate with power `β` and constant `2^{d_m + 3} B`. -/
public theorem strongEstimate_of_productFamily_strongEstimate {n : ℕ} {d : Fin (n + 1) → ℕ}
    (hd_last : 1 ≤ d (Fin.last n))
    {E' : Set (Rectangle (fun i : Fin n => d i.castSucc))} (hE' : E'.Countable)
    (D_last : CubeGrid (d (Fin.last n))) {β B : ℝ}
    (hstrong : FixedFamily.StrongEstimate volume rectangle
      (productFamily E' (allGridCubes D_last)) (β + 1) B) :
    FixedFamily.StrongEstimate volume rectangle E' β ((2 : ℝ) ^ (d (Fin.last n) + 3) * B) := by
  have hvol_prod : prodLastMeasure (d := d) volume = volume := by
    rw [prodLastMeasure]
    exact (Endpoint.measurePreserving_appendLastPoint (d := d)).map_eq
  intro p hp1 hp2
  have hBp : FixedFamily.StrongBound (prodLastMeasure volume) rectangle
      (productFamily E' (allGridCubes D_last)) p (B * (p / (p - 1)) ^ (β + 1)) := by
    rw [hvol_prod]
    exact hstrong p hp1 hp2
  have hdesc := strongBound_of_productFamily_strongBound hd_last volume hE' D_last hp1 hp2 hBp
  have hq : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  have hconst : (2 : ℝ) ^ (d (Fin.last n) + 3) *
        (B * (p / (p - 1)) ^ (β + 1) / (p / (p - 1))) =
      ((2 : ℝ) ^ (d (Fin.last n) + 3) * B) * (p / (p - 1)) ^ β := by
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1' : p - 1 ≠ 0 := by linarith
    rw [Real.rpow_add_one hq.ne']
    field_simp
  rwa [hconst] at hdesc

/-- **Converse of the estimates after adjoining an independent side (countable families)**: if `E'` is countable and
`E' × 𝒟^m` satisfies the Lebesgue endpoint estimate with logarithmic power `β ≥ 0` and constant
`C`, then `E'` satisfies the Lebesgue strong estimate with power `β` and a constant `B` depending
only on `d_m`, `β` and `C`. -/
public theorem independentFactor_converse_of_countable {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hd_last : 1 ≤ d (Fin.last n)) (β C : ℝ) (hβ : 0 ≤ β) :
    ∃ B : ℝ,
      ∀ (D_last : CubeGrid (d (Fin.last n)))
        (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
        E'.Countable →
        FixedFamily.EndpointEstimate volume rectangle
          (productFamily E' (allGridCubes D_last)) β C →
        FixedFamily.StrongEstimate volume rectangle E' β B := by
  obtain ⟨C', hC'⟩ := FixedFamily.fixedEndpointStrong β C hβ
  refine ⟨(2 : ℝ) ^ (d (Fin.last n) + 3) * C', fun D_last E' hE' hend => ?_⟩
  have hprod_count : (productFamily E' (allGridCubes D_last)).Countable := by
    have hinj : Function.Injective
        (fun R : Rectangle d => (initialProjection R, R (Fin.last n))) := by
      intro R₁ R₂ h12
      funext i
      induction i using Fin.lastCases with
      | last => exact congrArg Prod.snd h12
      | cast i => exact congrFun (congrArg Prod.fst h12) i
    exact (hE'.prod (allGridCubes_countable D_last)).preimage hinj
  have hvol_ne_top : ∀ R : Rectangle d, volume (rectangle R) ≠ ⊤ := by
    intro R
    have h1 : Weighted.weightedMeasure (fun _ : Point d => (1 : ℝ)) = volume := by
      rw [Weighted.weightedMeasure]
      simp only [ENNReal.ofReal_one]
      exact withDensity_one
    rw [← h1]
    exact Weighted.weightedMeasure_rectangle_ne_top (locallyIntegrable_const (1 : ℝ)) R
  have hstrong_prod : FixedFamily.StrongEstimate volume rectangle
      (productFamily E' (allGridCubes D_last)) (β + 1) C' :=
    hC' (n + 1) d volume rectangle (productFamily E' (allGridCubes D_last)) inferInstance
      (fun R _ => ⟨Weighted.measurableSet_rectangle R, hvol_ne_top R⟩)
      (FixedFamily.finiteExhaustion_of_countable hprod_count) hend
  exact strongEstimate_of_productFamily_strongEstimate hd_last hE' D_last hstrong_prod

/-- **Adjoining an independent dyadic factor, converse direction** (the estimates after adjoining an independent side),
for fixed block dimensions `d` with `m = n + 1 ≥ 2` and `β ≥ 0` (including `β = 0`): if the
product family `E' × 𝒟^m` satisfies the Lebesgue endpoint estimate with power `β` and constant
`C`, then `‖M_{E'}‖_{Lᵖ → Lᵖ} ≤ B (p')^β` for `1 < p ≤ 2`, with `B` depending only on `d_m`, `β`
and `C`. -/
public theorem independentFactor_converse_of_dims {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (β C : ℝ) (hβ : 0 ≤ β) :
    ∃ B : ℝ,
      ∀ (D : ∀ i, CubeGrid (d i))
        (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
        E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc) →
        FixedFamily.EndpointEstimate volume rectangle
          (productFamily E' (allGridCubes (D (Fin.last n)))) β C →
        FixedFamily.StrongEstimate volume rectangle E' β B := by
  let _ := hn
  obtain ⟨B, hB⟩ := independentFactor_converse_of_countable d (hd (Fin.last n)) β C hβ
  refine ⟨B, fun D E' hE' hend => hB (D (Fin.last n)) E' ?_ hend⟩
  exact (Weighted.gridRectangles_countable (fun i : Fin n => D i.castSucc)).mono hE'

/-- **Adjoining an independent dyadic factor, converse direction** (the estimates after adjoining an independent side),
uniform over all block dimension tuples `d` of a given total dimension `totalDim`, for all
`m = n + 1 ≥ 2` and `β ≥ 0` (including `β = 0`). -/
public theorem independentFactor_converse {n : ℕ} (hn : 1 ≤ n) (totalDim : ℕ)
    (β C : ℝ) (hβ : 0 ≤ β) :
    ∃ B : ℝ,
      ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) → ∑ i, d i = totalDim →
        ∀ (D : ∀ i, CubeGrid (d i))
          (E' : Set (Rectangle (fun i : Fin n => d i.castSucc))),
          E' ⊆ gridRectangles (fun i : Fin n => D i.castSucc) →
          FixedFamily.EndpointEstimate volume rectangle
            (productFamily E' (allGridCubes (D (Fin.last n)))) β C →
          FixedFamily.StrongEstimate volume rectangle E' β B := by
  exact Slicing.exists_uniform_of_dims totalDim _
    (fun d B B' hBB' h D E' hE' hend p hp1 hp2 f hf =>
      (h D E' hE' hend p hp1 hp2 f hf).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hBB'
            (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) β))) le_rfl))
    (fun d hd => independentFactor_converse_of_dims hn d hd β C hβ)

end Zygmund.DyadicFamilies.HalfOpen.Factors.DyadicLower
