module

public import Zygmund.Counting.SignedCounts.Intersection
public import Zygmund.FixedFamily.Forward
import Mathlib.Analysis.Complex.ExponentialBounds

open MeasureTheory
open scoped BigOperators ENNReal Classical Function

namespace Zygmund.HalfOpen

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

noncomputable section

/-- The dyadic layers of a real-valued function on the selected shadow. -/
@[expose] public def endpointLayer {X : Type*} (U : Set X) (f : X → ℝ) (j : ℕ) : Set X :=
  U ∩ {x | (2 : ℝ) ^ ((j : ℝ) - 1) ≤ f x ∧ f x < (2 : ℝ) ^ j}

/-- Rectangles with density at least `2⁻ᴷ`, using the specified realization of their sets. -/
@[expose] public def endpointDensityFamily {X ι : Type*} [MeasurableSpace X]
    (μ : Measure X) (R : ι → Set X) (E : Set X) (K : ℝ) (G : Finset ι) : Finset ι :=
  G.filter fun I => ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (R I) ≤ μ (E ∩ R I)

private theorem measurableSet_endpointLayer {X : Type*} [MeasurableSpace X]
    {U : Set X} (hU : MeasurableSet U) {f : X → ℝ} (hf : Measurable f) (j : ℕ) :
    MeasurableSet (endpointLayer U f j) :=
  hU.inter ((measurableSet_le measurable_const hf).inter (measurableSet_lt hf measurable_const))

private theorem exists_endpointLayer {X : Type*} {U : Set X} {f : X → ℝ} {x : X}
    (hx : x ∈ U) (hfx : 1 / 2 ≤ f x) : ∃ j, x ∈ endpointLayer U f j := by
  have hp : 0 < f x := by linarith
  have hl : (-1 : ℝ) ≤ Real.logb 2 (f x) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) hp).2
    simpa [Real.rpow_neg_one, one_div] using hfx
  let j := ⌊Real.logb 2 (f x) + 1⌋₊
  have hj₁ := Nat.floor_le (show 0 ≤ Real.logb 2 (f x) + 1 by linarith)
  have hj₂ := Nat.lt_floor_add_one (Real.logb 2 (f x) + 1)
  refine ⟨j, hx, (Real.le_logb_iff_rpow_le (by norm_num) hp).1 ?_, ?_⟩
  · change (j : ℝ) - 1 ≤ Real.logb 2 (f x)
    exact sub_le_iff_le_add.2 hj₁
  · rw [← Real.rpow_natCast]
    apply (Real.logb_lt_iff_lt_rpow (by norm_num) hp).1
    change Real.logb 2 (f x) < (j : ℝ)
    exact lt_of_add_lt_add_right hj₂

private theorem endpointLayer_disjoint {X : Type*} (U : Set X) (f : X → ℝ) :
    Pairwise (Disjoint on (endpointLayer U f)) := by
  have hdisj {j k : ℕ} (h : j < k) : Disjoint (endpointLayer U f j) (endpointLayer U f k) := by
    refine Set.disjoint_left.2 fun x hj hk => (not_le_of_gt hj.2.2) ?_
    rw [← Real.rpow_natCast]
    have hcast : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_sub_iff_add_le.2 hcast)).trans hk.2.1
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact hdisj h
  · exact (hdisj h).symm

private theorem tsum_sum_ennreal {ι : Type*} (G : Finset ι) (a : ι → ℕ → ℝ≥0∞) :
    (∑ I ∈ G, ∑' j, a I j) = ∑' j, ∑ I ∈ G, a I j := by
  induction G using Finset.induction_on with
  | empty => simp
  | insert I G hI ih =>
      simp only [Finset.sum_insert hI, ih, tsum_add]

private theorem layer_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U R : Set X} (hU : MeasurableSet U) (hR : R ⊆ U) {f : X → ℝ} (hf : Measurable f) :
    ∫⁻ x in R, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal (1 / 2) * μ R +
      ∑' j : ℕ, (2 : ℝ≥0∞) ^ j * μ (endpointLayer U f j ∩ R) := by
  let a : ℕ → X → ℝ≥0∞ := fun j =>
    (endpointLayer U f j).indicator (fun _ => (2 : ℝ≥0∞) ^ j)
  have ha (j : ℕ) : Measurable (a j) :=
    measurable_const.indicator (measurableSet_endpointLayer hU hf j)
  have hpt : ∀ x ∈ R, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (1 / 2) + ∑' j, a j x := by
    intro x hx
    by_cases hfx : 1 / 2 ≤ f x
    · obtain ⟨j, hj⟩ := exists_endpointLayer (hR hx) hfx
      have hjx := ENNReal.ofReal_le_ofReal hj.2.2.le
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at hjx
      calc ENNReal.ofReal (f x) ≤ a j x := by simpa [a, hj] using hjx
        _ ≤ ∑' k, a k x := le_tsum (fun k => a k x) j
        _ ≤ _ := le_add_left (le_refl _)
    · exact (ENNReal.ofReal_le_ofReal (le_of_not_ge hfx)).trans le_self_add
  calc
    ∫⁻ x in R, ENNReal.ofReal (f x) ∂μ
      ≤ ∫⁻ x in R, (ENNReal.ofReal (1 / 2) + ∑' j, a j x) ∂μ :=
        setLIntegral_mono (measurable_const.add (Measurable.tsum ha)) hpt
    _ = _ := by
      rw [lintegral_add_left measurable_const, setLIntegral_const,
        lintegral_tsum (fun j => (ha j).aemeasurable)]
      congr 1
      refine tsum_congr fun j => ?_
      dsimp only [a]
      rw [lintegral_indicator_const (measurableSet_endpointLayer hU hf j),
        Measure.restrict_apply (measurableSet_endpointLayer hU hf j)]

private theorem layer_rejected_mass_le {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (R : ι → Set X) (G : Finset ι) (E : Set X) (K : ℝ) :
    (∑ I ∈ G, μ (E ∩ R I)) ≤
      (∑ I ∈ endpointDensityFamily μ R E K G, μ (E ∩ R I)) +
        ENNReal.ofReal ((2 : ℝ) ^ (-K)) * ∑ I ∈ G, μ (R I) := by
  let P : ι → Prop := fun I => ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (R I) ≤ μ (E ∩ R I)
  have hsmall : (∑ I ∈ G.filter (fun I => ¬ P I), μ (E ∩ R I)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-K)) * ∑ I ∈ G, μ (R I) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun I hI =>
      (lt_of_not_ge (Finset.mem_filter.mp hI).2).le).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  rw [← Finset.sum_filter_add_sum_filter_not G P (fun I => μ (E ∩ R I))]
  exact add_le_add le_rfl hsmall

private theorem density_error_tsum :
    (∑' j : ℕ, (2 : ℝ≥0∞) ^ j * ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (j : ℝ) + 3)))) =
      ENNReal.ofReal (1 / 4) := by
  have hterm (j : ℕ) : (2 : ℝ≥0∞) ^ j *
      ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (j : ℝ) + 3))) =
        ENNReal.ofReal (1 / 8) * (ENNReal.ofReal (1 / 2)) ^ j := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num)]
    rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [show (j : ℝ) + -(2 * (j : ℝ) + 3) = (-3 : ℝ) + -(j : ℝ) by ring,
      Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_ofNat,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
    norm_num
    simpa only [one_div] using (inv_pow (2 : ℝ) j).symm
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- The testing sum in the endpoint argument for the counting principle with `K_j = 2j+3`. -/
public theorem endpoint_testing_sum {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (G : Finset ι) (R : ι → Set X) (U : Set X) (hU : MeasurableSet U) {f : X → ℝ}
    (hf : Measurable f) (hR : ∀ I ∈ G, R I ⊆ U) (hfin : ∀ I ∈ G, μ (R I) ≠ ∞)
    (havg : ∀ I ∈ G, μ (R I) ≤ ∫⁻ x in R I, ENNReal.ofReal (f x) ∂μ) :
    (∑ I ∈ G, μ (R I)) ≤ 4 * ∑' j : ℕ, (2 : ℝ≥0∞) ^ j *
      ∑ I ∈ endpointDensityFamily μ R (endpointLayer U f j) (2 * (j : ℝ) + 3) G,
        μ (endpointLayer U f j ∩ R I) := by
  let M := ∑ I ∈ G, μ (R I)
  have hM : M ≠ ∞ := ENNReal.sum_ne_top.2 hfin
  let E := endpointLayer U f
  let a : ℕ → ℝ≥0∞ := fun j => (2 : ℝ≥0∞) ^ j *
    ∑ I ∈ endpointDensityFamily μ R (E j) (2 * (j : ℝ) + 3) G, μ (E j ∩ R I)
  have hsplit : M ≤ ENNReal.ofReal (1 / 2) * M +
      ∑' j : ℕ, (2 : ℝ≥0∞) ^ j * ∑ I ∈ G, μ (E j ∩ R I) := by
    calc
      M ≤ ∑ I ∈ G, (ENNReal.ofReal (1 / 2) * μ (R I) +
          ∑' j : ℕ, (2 : ℝ≥0∞) ^ j * μ (E j ∩ R I)) :=
        Finset.sum_le_sum fun I hI => (havg I hI).trans (layer_integral_le hU (hR I hI) hf)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, tsum_sum_ennreal]
        simp_rw [← Finset.mul_sum]
        rfl
  have hhigh : (∑' j : ℕ, (2 : ℝ≥0∞) ^ j * ∑ I ∈ G, μ (E j ∩ R I)) ≤
      (∑' j, a j) + ENNReal.ofReal (1 / 4) * M := by
    calc
      _ ≤ ∑' j : ℕ, (a j + ((2 : ℝ≥0∞) ^ j *
          ENNReal.ofReal ((2 : ℝ) ^ (-(2 * (j : ℝ) + 3)))) * M) := by
        apply tsum_le_tsum
        intro j
        simpa only [a, mul_add, mul_assoc] using
          mul_le_mul' (le_refl ((2 : ℝ≥0∞) ^ j))
            (layer_rejected_mass_le μ R G (E j) (2 * (j : ℝ) + 3))
      _ = _ := by rw [tsum_add, ENNReal.tsum_mul_right, density_error_tsum]
  have heq : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hthree : M = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 4)) * M +
      ENNReal.ofReal (1 / 4) * M := by rw [← add_mul, heq, one_mul]
  have habs : ENNReal.ofReal (1 / 4) * M ≤ ∑' j, a j := by
    apply (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hM)).1
    rw [← hthree, add_mul]
    exact hsplit.trans ((add_le_add (le_refl (ENNReal.ofReal (1 / 2) * M)) hhigh).trans_eq (by ac_rfl))
  calc
    M = 4 * (ENNReal.ofReal (1 / 4) * M) := by
      rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ ≤ _ := mul_le_mul' le_rfl habs

/-- The width count is nondecreasing in its label budget. -/
public theorem pairwiseWidthCount_budget_mono {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) : Monotone (pairwiseWidthCount E) := by
  intro a b hab
  obtain ⟨H, r, hr, hW⟩ := exists_ambientWidth_eq_pairwiseWidthCount E a
  obtain ⟨A, hA, hanti, hcard⟩ :=
    exists_incomparable_card_eq_ambientWidth (Zygmund.DyadicFamilies.LabelCounting.labelImage r H)
  let e := Fin.castLEOrderEmb (Nat.succ_le_succ hab)
  let v : (Fin m → Fin (a + 1)) ↪ (Fin m → Fin (b + 1)) :=
    ⟨fun u i => e (u i), fun u w h => funext fun i => e.injective (congrFun h i)⟩
  let r' : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (b + 1) := fun i Q => e (r i Q)
  have hr' : AdmissiblePairwiseLabels E b H r' :=
    ⟨hr.1, hr.2.1, fun i Q hQ Q' hQ' hsub => e.monotone (hr.2.2 i Q hQ Q' hQ' hsub)⟩
  have hAV : A.map v ⊆ Zygmund.DyadicFamilies.LabelCounting.labelImage r' H := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (hA hw)
    exact Finset.mem_image.2 ⟨I, hI, rfl⟩
  have hanti' : IsIncomparable (A.map v) := by
    intro u hu w hw hne hle
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.1 hw
    exact hanti hu' hw' (fun heq => hne (congrArg v heq)) fun i =>
      e.le_iff_le.1 (hle i)
  calc
    pairwiseWidthCount E a = (A.map v).card := by rw [Finset.card_map, hcard, hW]
    _ ≤ ambientWidth (Zygmund.DyadicFamilies.LabelCounting.labelImage r' H) :=
      card_le_ambientWidth hAV hanti'
    _ ≤ pairwiseWidthCount E b := ambientWidth_labelImage_le_pairwiseWidthCount hr'

private theorem endpointLayer_scale {X : Type*} {U : Set X} {f : X → ℝ} {j : ℕ} {x : X}
    (hx : x ∈ endpointLayer U f j) :
    (2 : ℝ) ^ j ≤ 2 * f x ∧ 1 ≤ Real.logb 2 (Real.exp 1 + f x) ∧
      2 * (j : ℝ) + 4 ≤ 8 * Real.logb 2 (Real.exp 1 + f x) := by
  have hfx : 0 < f x := (Real.rpow_pos_of_pos (by norm_num) _).trans_le hx.2.1
  have hsum : 0 < Real.exp 1 + f x := by positivity
  have hlog1 : 1 ≤ Real.logb 2 (Real.exp 1 + f x) := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) hsum).2
    rw [Real.rpow_one]
    linarith [Real.exp_one_gt_d9]
  have hlog : (j : ℝ) - 1 ≤ Real.logb 2 (Real.exp 1 + f x) :=
    (Real.le_logb_iff_rpow_le (by norm_num) hsum).2
      (hx.2.1.trans (le_add_of_nonneg_left (Real.exp_pos _).le))
  refine ⟨?_, hlog1, by linarith⟩
  calc
    (2 : ℝ) ^ j = (2 : ℝ) ^ ((j : ℝ) - 1) * 2 := by
      calc
        (2 : ℝ) ^ j = (2 : ℝ) ^ (((j : ℝ) - 1) + 1) := by
          rw [sub_add_cancel, Real.rpow_natCast]
        _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ ≤ _ := by rw [mul_comm 2 (f x)]; exact mul_le_mul_of_nonneg_right hx.2.1 (by norm_num)

/-- The local width estimate under small mutual overlap and the rescaling inequality
for the width count give the modular bound on the selected family. -/
public theorem endpoint_modular_of_local_width {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {E : Set (Rectangle d)} (G : Finset (Rectangle d))
    {f : Point d → ℝ} (hf : Measurable f)
    (hfin : ∀ I ∈ G, μ (rectangleIco I) ≠ ∞)
    (havg : ∀ I ∈ G, μ (rectangleIco I) ≤ ∫⁻ x in rectangleIco I, ENNReal.ofReal (f x) ∂μ)
    {C Cₘ A : ℝ} (hCₘ : 0 ≤ Cₘ) (hA : 1 ≤ A)
    (hlocal : ∀ S : Set (Point d), MeasurableSet S → μ S < ∞ → ∀ K : ℝ, 0 ≤ K →
      (∑ I ∈ endpointDensityFamily μ rectangleIco S K G, μ (S ∩ rectangleIco I)) ≤
        ENNReal.ofReal C * (pairwiseWidthCount E ⌊Cₘ * (K + 1)⌋₊ : ℝ≥0∞) * μ S)
    (hscale : ∀ T L : ℝ, 0 ≤ T → T ≤ L →
      (pairwiseWidthCount E ⌊L⌋₊ : ℝ) ≤
        A * ((1 + L) / (1 + T)) ^ m * (pairwiseWidthCount E ⌊T⌋₊ : ℝ)) :
    (∑ I ∈ G, μ (rectangleIco I)) ≤
      (8 * ENNReal.ofReal C * ENNReal.ofReal (A * (1 + 8 * Cₘ) ^ m)) *
        ∫⁻ x in setShadow rectangleIco (G : Set (Rectangle d)),
          ENNReal.ofReal (f x) * (pairwiseWidthCount E ⌊Real.logb 2 (Real.exp 1 + f x)⌋₊ : ℝ≥0∞) ∂μ := by
  let U := setShadow rectangleIco (G : Set (Rectangle d))
  let S := endpointLayer U f
  let M : Point d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (f x) * (pairwiseWidthCount E ⌊Real.logb 2 (Real.exp 1 + f x)⌋₊ : ℝ≥0∞)
  let B := A * (1 + 8 * Cₘ) ^ m
  have hB : 1 ≤ B := by
    have h₁ : 1 ≤ 1 + 8 * Cₘ := by linarith
    exact one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ h₁)
  have hU : MeasurableSet U := MeasurableSet.iUnion fun I : (G : Set (Rectangle d)) =>
    measurableSet_rectangleIco I.1
  have hRU : ∀ I ∈ G, rectangleIco I ⊆ U := fun I hI =>
    Set.subset_iUnion (fun J : (G : Set (Rectangle d)) => rectangleIco J.1) ⟨I, hI⟩
  have hUf : μ U < ∞ := by
    refine (measure_iUnion_le (μ := μ) _).trans_lt ?_
    rw [Finset.tsum_subtype' G (fun I => μ (rectangleIco I))]
    exact lt_top_iff_ne_top.2 (ENNReal.sum_ne_top.2 hfin)
  have hSm (j : ℕ) : MeasurableSet (S j) := measurableSet_endpointLayer hU hf j
  let D := 2 * ENNReal.ofReal C * ENNReal.ofReal B
  have hDfin : D ≠ ∞ := by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hband (j : ℕ) : (2 : ℝ≥0∞) ^ j *
      (∑ I ∈ endpointDensityFamily μ rectangleIco (S j) (2 * (j : ℝ) + 3) G,
        μ (S j ∩ rectangleIco I)) ≤ D * ∫⁻ x in S j, M x ∂μ := by
    let L := Cₘ * (2 * (j : ℝ) + 4)
    have hloc := hlocal (S j) (hSm j)
      ((measure_mono (Set.inter_subset_left)).trans_lt hUf) (2 * (j : ℝ) + 3) (by positivity)
    have hL : Cₘ * (2 * (j : ℝ) + 3 + 1) = L := by dsimp only [L]; ring
    rw [hL] at hloc
    have hpt : ∀ x ∈ S j,
        (2 : ℝ≥0∞) ^ j * (ENNReal.ofReal C * (pairwiseWidthCount E ⌊L⌋₊ : ℝ≥0∞)) ≤ D * M x := by
      intro x hx
      obtain ⟨hu, hT, hj⟩ := endpointLayer_scale hx
      let T := Real.logb 2 (Real.exp 1 + f x)
      have hcount : (pairwiseWidthCount E ⌊L⌋₊ : ℝ) ≤ B * (pairwiseWidthCount E ⌊T⌋₊ : ℝ) := by
        rcases le_total L T with hLT | hTL
        · exact ((by exact_mod_cast pairwiseWidthCount_budget_mono E (Nat.floor_mono hLT)) :
            (pairwiseWidthCount E ⌊L⌋₊ : ℝ) ≤ (pairwiseWidthCount E ⌊T⌋₊ : ℝ)).trans
            (le_mul_of_one_le_left (by positivity) hB)
        · have hratio : (1 + L) / (1 + T) ≤ 1 + 8 * Cₘ := by
            apply (div_le_iff₀ (by change 0 < 1 + Real.logb 2 (Real.exp 1 + f x); linarith)).2
            have hLT : L ≤ 8 * Cₘ * T := by
              dsimp only [L, T]
              calc Cₘ * (2 * (j : ℝ) + 4) ≤ Cₘ * (8 * Real.logb 2 (Real.exp 1 + f x)) :=
                    mul_le_mul_of_nonneg_left hj hCₘ
                _ = _ := by ring
            have hT₀ : 0 ≤ T := by change 0 ≤ Real.logb 2 (Real.exp 1 + f x); linarith
            nlinarith
          exact (hscale T L (by change 0 ≤ Real.logb 2 (Real.exp 1 + f x); linarith) hTL).trans
            (by dsimp only [B]; gcongr)
      have hcount' := ENNReal.ofReal_le_ofReal hcount
      rw [ENNReal.ofReal_natCast, ENNReal.ofReal_mul (le_trans zero_le_one hB),
        ENNReal.ofReal_natCast] at hcount'
      have hu' := ENNReal.ofReal_le_ofReal hu
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at hu'
      calc
        _ ≤ (2 * ENNReal.ofReal (f x)) *
            (ENNReal.ofReal C * (ENNReal.ofReal B * (pairwiseWidthCount E ⌊T⌋₊ : ℝ≥0∞))) :=
          mul_le_mul' hu' (mul_le_mul' le_rfl hcount')
        _ = _ := by dsimp only [D, M, T]; ac_rfl
    calc
      _ ≤ (2 : ℝ≥0∞) ^ j *
          (ENNReal.ofReal C * (pairwiseWidthCount E ⌊L⌋₊ : ℝ≥0∞) * μ (S j)) :=
        mul_le_mul' le_rfl hloc
      _ = ∫⁻ _ in S j, (2 : ℝ≥0∞) ^ j *
          (ENNReal.ofReal C * (pairwiseWidthCount E ⌊L⌋₊ : ℝ≥0∞)) ∂μ := by
        rw [setLIntegral_const]
        ac_rfl
      _ ≤ ∫⁻ x in S j, D * M x ∂μ := setLIntegral_mono' (hSm j) hpt
      _ = _ := lintegral_const_mul' _ _ hDfin
  have hUnion : (⋃ j, S j) ⊆ U := Set.iUnion_subset fun _ => Set.inter_subset_left
  calc
    _ ≤ 4 * ∑' j : ℕ, (2 : ℝ≥0∞) ^ j *
        ∑ I ∈ endpointDensityFamily μ rectangleIco (S j) (2 * (j : ℝ) + 3) G,
          μ (S j ∩ rectangleIco I) :=
      endpoint_testing_sum G rectangleIco U hU hf hRU hfin havg
    _ ≤ 4 * ∑' j : ℕ, D * ∫⁻ x in S j, M x ∂μ := mul_le_mul' le_rfl (tsum_le_tsum hband)
    _ = (4 * D) * ∫⁻ x in ⋃ j, S j, M x ∂μ := by
      rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hSm (endpointLayer_disjoint U f)]
      ac_rfl
    _ ≤ _ := by
      have h4D : 4 * D = 8 * ENNReal.ofReal C * ENNReal.ofReal B := by
        dsimp only [D]
        rw [← mul_assoc, ← mul_assoc, show (4 : ℝ≥0∞) * 2 = 8 by norm_num]
      rw [h4D]
      exact mul_le_mul' le_rfl (lintegral_mono_set hUnion)

end

end Zygmund.HalfOpen
