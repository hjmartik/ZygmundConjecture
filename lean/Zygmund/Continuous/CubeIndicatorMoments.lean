module

public import Zygmund.Continuous.Soria
public import Zygmund.Weights.StrongMaximal

/-! # The exact dyadic cube-indicator moment from integration over ancestor differences. -/

open BoxIntegral MeasureTheory
open scoped ENNReal BigOperators
open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted
open Zygmund.DyadicFamilies.Continuous

namespace Zygmund.WeightedFamilies.Continuous

/-- The exact dyadic cube-indicator moment from integration over ancestor differences. -/
public theorem cubeIndicator_shellMoment {n : ℕ} (hn : 0 < n)
    (D : CubeGrid n) {k : ℤ} {P : Box (Fin n)} (hP : P ∈ D.cubes k)
    (p : ℝ) (hp : 1 < p) (hp₂ : p ≤ 2) :
  (∫⁻ x, (cubeMaximal volume D
    ((P : Set (Fin n → ℝ)).indicator (fun _ => (1 : ℝ≥0∞))) x) ^ p) =
    volume (P : Set (Fin n → ℝ)) *
      ENNReal.ofReal (1 + (1 - ((2 : ℝ) ^ n)⁻¹) *
        ∑' j : ℕ, (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * n * (p - 1)))) := by
  let F : (Fin n → ℝ) → ℝ≥0∞ := (P : Set (Fin n → ℝ)).indicator (fun _ => (1 : ℝ≥0∞))
  let M : (Fin n → ℝ) → ℝ≥0∞ := cubeMaximal volume D F
  -- Ascending ancestor chain of `P`, successive ancestor differences, and their union.
  let A : ℕ → Box (Fin n) := fun j => ancestor D P (k + (j : ℤ))
  let E : ℕ → Set (Fin n → ℝ) := fun j => (A (j + 1) : Set (Fin n → ℝ)) \ (A j : Set (Fin n → ℝ))
  let U : Set (Fin n → ℝ) := ⋃ j : ℕ, (A j : Set (Fin n → ℝ))
  let c : ℝ := 1 - ((2 : ℝ) ^ n)⁻¹
  let a : ℕ → ℝ := fun j => (2 : ℝ) ^ (-(((j + 1 : ℕ) : ℝ) * n * (p - 1)))
  have hmeas_box : ∀ Q : Box (Fin n), MeasurableSet (Q : Set (Fin n → ℝ)) := fun Q => by
    have hEq : (Q : Set (Fin n → ℝ)) = Set.univ.pi fun i => Set.Ioc (Q.lower i) (Q.upper i) := by
      ext x
      simp only [Set.mem_univ_pi]
      rfl
    rw [hEq]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hA_mem : ∀ j : ℕ, A j ∈ D.cubes (k + (j : ℤ)) := fun j =>
    ancestor_mem D P (k + (j : ℤ))
  have hA0 : A 0 = P := by
    simpa [A] using (eq_ancestor D hP Set.Subset.rfl).symm
  have hA_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ →
      (A j₁ : Set (Fin n → ℝ)) ⊆ (A j₂ : Set (Fin n → ℝ)) := fun h =>
    ancestor_mono D P (by omega)
  have hP_sub_A : ∀ j : ℕ, (P : Set (Fin n → ℝ)) ⊆ (A j : Set (Fin n → ℝ)) := fun j =>
    subset_ancestor D hP (by omega)
  have hvol_ne_zero : ∀ {m : ℤ} {Q : Box (Fin n)}, Q ∈ D.cubes m →
      volume (Q : Set (Fin n → ℝ)) ≠ 0 := fun {m _} hQ => by
    rw [volume_cube D hQ]
    exact pow_ne_zero n (ENNReal.ofReal_pos.mpr (zpow_pos (by norm_num : (0 : ℝ) < 2) m)).ne'
  have hvol_ne_top : ∀ {m : ℤ} {Q : Box (Fin n)}, Q ∈ D.cubes m →
      volume (Q : Set (Fin n → ℝ)) ≠ ⊤ := fun hQ => by
    rw [volume_cube D hQ]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  -- Exact volumes of ancestors and shells `A (j + 1) \ A j`.
  have hvol_A : ∀ j : ℕ,
      volume (A j : Set (Fin n → ℝ)) =
        volume (P : Set (Fin n → ℝ)) * ENNReal.ofReal ((2 : ℝ) ^ (j * n)) := fun j => by
    rw [volume_cube D (hA_mem j), volume_cube D hP,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast,
      ENNReal.ofReal_mul (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k),
      mul_pow, ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j), ← pow_mul]
  have hratio_A : ∀ j : ℕ,
      volume (P : Set (Fin n → ℝ)) / volume (A j : Set (Fin n → ℝ)) =
        ENNReal.ofReal (((2 : ℝ) ^ (j * n))⁻¹) := fun j => by
    have hPA : volume (P : Set (Fin n → ℝ)) =
        ENNReal.ofReal (((2 : ℝ) ^ (j * n))⁻¹) * volume (A j : Set (Fin n → ℝ)) := by
      rw [hvol_A j, mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]
    rw [hPA, div_eq_mul_inv, mul_assoc,
      ENNReal.mul_inv_cancel (hvol_ne_zero (hA_mem j)) (hvol_ne_top (hA_mem j)), mul_one]
  have hc_nonneg : 0 ≤ c := by
    dsimp only [c]
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hvol_E : ∀ j : ℕ,
      volume (E j) =
        volume (P : Set (Fin n → ℝ)) * ENNReal.ofReal ((2 : ℝ) ^ ((j + 1) * n) * c) := fun j => by
    have hsub : (A j : Set (Fin n → ℝ)) ⊆ (A (j + 1) : Set (Fin n → ℝ)) :=
      hA_mono (Nat.le_succ j)
    have hunion : volume (A j : Set (Fin n → ℝ)) + volume (E j) =
        volume (A (j + 1) : Set (Fin n → ℝ)) := by
      dsimp only [E]
      rw [add_comm, ← measure_union Set.disjoint_sdiff_left (hmeas_box (A j)),
        Set.sdiff_union_of_subset hsub]
    refine (ENNReal.add_right_inj (hvol_ne_top (hA_mem j))).mp ?_
    rw [hunion, hvol_A (j + 1), hvol_A j, ← mul_add,
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hc_nonneg)]
    congr 2
    dsimp only [c]
    have h2pow : (2 : ℝ) ^ ((j + 1) * n) = (2 : ℝ) ^ (j * n) * (2 : ℝ) ^ n := by
      rw [add_mul, one_mul, pow_add]
    rw [h2pow, mul_sub, mul_one, mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0), mul_one]
    ring
  -- Cube averages of the indicator `F = 1_P`.
  have h_avg : ∀ Q : Box (Fin n),
      cubeAverage volume Q F =
        volume ((P : Set (Fin n → ℝ)) ∩ (Q : Set (Fin n → ℝ))) /
          volume (Q : Set (Fin n → ℝ)) := fun Q => by
    rw [cubeAverage]
    dsimp only [F]
    rw [lintegral_indicator (hmeas_box P), lintegral_one,
      Measure.restrict_apply_univ, Measure.restrict_apply (hmeas_box P)]
  have h_avg_le_one : ∀ {m : ℤ} {Q : Box (Fin n)}, Q ∈ D.cubes m →
      cubeAverage volume Q F ≤ 1 := fun hQ => by
    rw [h_avg, ← ENNReal.div_self (hvol_ne_zero hQ) (hvol_ne_top hQ)]
    exact ENNReal.div_le_div_right (measure_mono Set.inter_subset_right) _
  -- Measurability and disjointness of the partition `Uᶜ`, `P`, and `E j`.
  have hmeas_U : MeasurableSet U := MeasurableSet.iUnion fun j => hmeas_box (A j)
  have hmeas_E : ∀ j : ℕ, MeasurableSet (E j) := fun j =>
    (hmeas_box (A (j + 1))).diff (hmeas_box (A j))
  have hdisj_E : Pairwise fun i j => Disjoint (E i) (E j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (hA_mono (Nat.succ_le_of_lt hlt) hxi.1)
    · exact hxi.2 (hA_mono (Nat.succ_le_of_lt hgt) hxj.1)
  have hdisj_P_E : Disjoint (P : Set (Fin n → ℝ)) (⋃ j : ℕ, E j) := by
    rw [Set.disjoint_left]
    intro x hxP hxE
    rcases Set.mem_iUnion.mp hxE with ⟨j, hxj⟩
    exact hxj.2 (hP_sub_A j hxP)
  have hU_eq : U = (P : Set (Fin n → ℝ)) ∪ ⋃ j : ℕ, E j := by
    ext x
    constructor
    · intro hx
      have hex : ∃ j : ℕ, x ∈ (A j : Set (Fin n → ℝ)) := Set.mem_iUnion.mp hx
      classical
      let j₀ := Nat.find hex
      have hj₀ : x ∈ (A j₀ : Set (Fin n → ℝ)) := Nat.find_spec hex
      cases h : j₀ with
      | zero =>
        left
        rw [h, hA0] at hj₀
        exact hj₀
      | succ j =>
        right
        refine Set.mem_iUnion.mpr ⟨j, ?_, ?_⟩
        · rw [h] at hj₀
          exact hj₀
        · exact Nat.find_min hex (by omega : j < j₀)
    · rintro (hxP | hxE)
      · exact Set.mem_iUnion.mpr ⟨0, by rwa [hA0]⟩
      · rcases Set.mem_iUnion.mp hxE with ⟨j, hxj⟩
        exact Set.mem_iUnion.mpr ⟨j + 1, hxj.1⟩
  -- Pointwise value of `cubeMaximal` on `Uᶜ`, `P`, and each shell `E j`.
  have hM_compl : ∀ x ∈ Uᶜ, M x = 0 := fun x hxU => by
    refine le_antisymm ?_ zero_le
    rw [show M x = cubeMaximal volume D F x from rfl, cubeMaximal]
    refine iSup_le fun m => iSup_le fun Q => iSup_le fun hQ => iSup_le fun hxQ => ?_
    rcases D.nested k m P Q hP hQ with hdisj | hPQ | hQP
    · rw [h_avg, hdisj.inter_eq, measure_empty, ENNReal.zero_div]
    · exfalso
      apply hxU
      have hQeq : Q = ancestor D P m := eq_ancestor D hQ hPQ
      rcases le_or_gt m k with hmk | hkm
      · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        have hsub : (Q : Set (Fin n → ℝ)) ⊆ (A 0 : Set (Fin n → ℝ)) := by
          rw [hQeq]
          simpa [A] using ancestor_mono D P hmk
        exact hsub hxQ
      · refine Set.mem_iUnion.mpr ⟨(m - k).toNat, ?_⟩
        have hm_eq : k + ((m - k).toNat : ℤ) = m := by omega
        have hQeq' : Q = A (m - k).toNat := by
          dsimp only [A]
          rw [hm_eq]
          exact hQeq
        rwa [← hQeq']
    · exfalso
      apply hxU
      exact Set.mem_iUnion.mpr ⟨0, by rw [hA0]; exact hQP hxQ⟩
  have hM_P : ∀ x ∈ (P : Set (Fin n → ℝ)), M x = 1 := fun x hxP => by
    refine le_antisymm ?_ ?_
    · rw [show M x = cubeMaximal volume D F x from rfl, cubeMaximal]
      exact iSup_le fun m => iSup_le fun Q => iSup_le fun hQ => iSup_le fun _ =>
        h_avg_le_one hQ
    · rw [show M x = cubeMaximal volume D F x from rfl, cubeMaximal]
      have havgP : cubeAverage volume P F = 1 := by
        rw [h_avg, Set.inter_self, ENNReal.div_self (hvol_ne_zero hP) (hvol_ne_top hP)]
      exact le_iSup_of_le k <| le_iSup_of_le P <| le_iSup_of_le hP <| le_iSup_of_le hxP havgP.ge
  have hM_E : ∀ j : ℕ, ∀ x ∈ E j,
      M x = ENNReal.ofReal (((2 : ℝ) ^ ((j + 1) * n))⁻¹) := fun j x hx => by
    refine le_antisymm ?_ ?_
    · rw [show M x = cubeMaximal volume D F x from rfl, cubeMaximal]
      refine iSup_le fun m => iSup_le fun Q => iSup_le fun hQ => iSup_le fun hxQ => ?_
      rcases D.nested k m P Q hP hQ with hdisj | hPQ | hQP
      · rw [h_avg, hdisj.inter_eq, measure_empty, ENNReal.zero_div]
        exact zero_le
      · have hQeq : Q = ancestor D P m := eq_ancestor D hQ hPQ
        have hlt : k + (j : ℤ) < m := by
          by_contra hle
          have hsub : (Q : Set (Fin n → ℝ)) ⊆ (A j : Set (Fin n → ℝ)) := by
            rw [hQeq]
            exact ancestor_mono D P (by omega)
          exact hx.2 (hsub hxQ)
        have hsub : (A (j + 1) : Set (Fin n → ℝ)) ⊆ (Q : Set (Fin n → ℝ)) := by
          rw [hQeq]
          exact ancestor_mono D P (by omega)
        rw [h_avg, Set.inter_eq_left.mpr hPQ, ← hratio_A (j + 1)]
        exact ENNReal.div_le_div_left (measure_mono hsub) _
      · exfalso
        exact hx.2 (hP_sub_A j (hQP hxQ))
    · rw [show M x = cubeMaximal volume D F x from rfl, cubeMaximal]
      have havgA : cubeAverage volume (A (j + 1)) F =
          ENNReal.ofReal (((2 : ℝ) ^ ((j + 1) * n))⁻¹) := by
        rw [h_avg, Set.inter_eq_left.mpr (hP_sub_A (j + 1)), hratio_A (j + 1)]
      exact le_iSup_of_le (k + ((j + 1 : ℕ) : ℤ)) <|
        le_iSup_of_le (A (j + 1)) <| le_iSup_of_le (hA_mem (j + 1)) <|
        le_iSup_of_le hx.1 havgA.ge
  -- Integrate `(M x) ^ p` over `Uᶜ`, `P`, and each shell `E j`.
  have hint_compl : ∫⁻ x in Uᶜ, (M x) ^ p = 0 := by
    have hcongr : ∫⁻ x in Uᶜ, (M x) ^ p = ∫⁻ _ in Uᶜ, (0 : ℝ≥0∞) := by
      refine lintegral_congr_ae ((ae_restrict_mem hmeas_U.compl).mono fun x hx => ?_)
      dsimp only
      rw [hM_compl x hx, ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
    rw [hcongr, lintegral_zero]
  have hint_P : ∫⁻ x in (P : Set (Fin n → ℝ)), (M x) ^ p = volume (P : Set (Fin n → ℝ)) := by
    have hcongr : ∫⁻ x in (P : Set (Fin n → ℝ)), (M x) ^ p =
        ∫⁻ _ in (P : Set (Fin n → ℝ)), (1 : ℝ≥0∞) := by
      refine lintegral_congr_ae ((ae_restrict_mem (hmeas_box P)).mono fun x hx => ?_)
      dsimp only
      rw [hM_P x hx, ENNReal.one_rpow]
    rw [hcongr, lintegral_one, Measure.restrict_apply_univ]
  have hterm_eq : ∀ j : ℕ,
      ((((2 : ℝ) ^ ((j + 1) * n))⁻¹) ^ p) * ((2 : ℝ) ^ ((j + 1) * n) * c) = c * a j := fun j => by
    dsimp only [a]
    have h1 : (((2 : ℝ) ^ ((j + 1) * n))⁻¹) ^ p =
        (2 : ℝ) ^ (-(((j + 1) * n : ℕ) : ℝ) * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (2 : ℝ) ^ ((j + 1) * n) = (2 : ℝ) ^ (((j + 1) * n : ℕ) : ℝ) :=
      (Real.rpow_natCast 2 ((j + 1) * n)).symm
    rw [h1, ← mul_assoc, mul_comm _ c]
    congr 1
    rw [h2, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  have hint_E : ∀ j : ℕ,
      ∫⁻ x in E j, (M x) ^ p = volume (P : Set (Fin n → ℝ)) * ENNReal.ofReal (c * a j) := fun j => by
    have hcongr : ∫⁻ x in E j, (M x) ^ p =
        ∫⁻ _ in E j, ENNReal.ofReal ((((2 : ℝ) ^ ((j + 1) * n))⁻¹) ^ p) := by
      refine lintegral_congr_ae ((ae_restrict_mem (hmeas_E j)).mono fun x hx => ?_)
      dsimp only
      rw [hM_E j x hx]
      exact ENNReal.ofReal_rpow_of_pos (by positivity)
    rw [hcongr, lintegral_const, Measure.restrict_apply_univ, hvol_E j,
      mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) p), hterm_eq j]
  -- Summability of the geometric shell series via `summable_and_le_tsum_shell`.
  have ha_eq : ∀ j : ℕ, (((2 : ℝ) ^ ((j + 1) * n))⁻¹) ^ (p - 1) = a j := fun j => by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have ha_summable : Summable a :=
    (summable_and_le_tsum_shell (Nat.succ_le_of_lt hn) hp hp₂).1.congr ha_eq
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j =>
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  -- Sum the contributions from `Uᶜ`, `P`, and the ancestor differences `E j`.
  calc
    (∫⁻ x, (M x) ^ p)
        = ∫⁻ x in U ∪ Uᶜ, (M x) ^ p := by
            rw [Set.union_compl_self, Measure.restrict_univ]
    _ = (∫⁻ x in U, (M x) ^ p) + (∫⁻ x in Uᶜ, (M x) ^ p) :=
          lintegral_union hmeas_U.compl disjoint_compl_right
    _ = ∫⁻ x in (P : Set (Fin n → ℝ)) ∪ ⋃ j : ℕ, E j, (M x) ^ p := by
          rw [hint_compl, add_zero, hU_eq]
    _ = (∫⁻ x in (P : Set (Fin n → ℝ)), (M x) ^ p) +
          ∫⁻ x in ⋃ j : ℕ, E j, (M x) ^ p :=
          lintegral_union (MeasurableSet.iUnion hmeas_E) hdisj_P_E
    _ = volume (P : Set (Fin n → ℝ)) + ∑' j : ℕ, ∫⁻ x in E j, (M x) ^ p := by
          rw [hint_P, lintegral_iUnion hmeas_E hdisj_E]
    _ = volume (P : Set (Fin n → ℝ)) +
          ∑' j : ℕ, volume (P : Set (Fin n → ℝ)) * ENNReal.ofReal (c * a j) := by
          simp_rw [hint_E]
    _ = volume (P : Set (Fin n → ℝ)) +
          volume (P : Set (Fin n → ℝ)) * (ENNReal.ofReal c * ∑' j : ℕ, ENNReal.ofReal (a j)) := by
          rw [ENNReal.tsum_mul_left]
          simp_rw [ENNReal.ofReal_mul hc_nonneg]
          rw [ENNReal.tsum_mul_left]
    _ = volume (P : Set (Fin n → ℝ)) *
          ENNReal.ofReal (1 + c * ∑' j : ℕ, a j) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg ha_nonneg ha_summable,
            ← ENNReal.ofReal_mul hc_nonneg,
            ENNReal.ofReal_add zero_le_one (mul_nonneg hc_nonneg (tsum_nonneg ha_nonneg)),
            ENNReal.ofReal_one, mul_add, mul_one]

end Zygmund.WeightedFamilies.Continuous
