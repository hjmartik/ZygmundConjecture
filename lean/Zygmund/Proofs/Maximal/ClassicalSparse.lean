module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.ZygmundAndRey
import Zygmund.FixedFamily.Implications.FullGridStrong
import Zygmund.FixedFamily.Exhaustion.FixedFamily
import Zygmund.DyadicFamilies.SignedEstimates.VolumeOne
import Zygmund.SparseOverlap.Sharpness.Growth
import Zygmund.Weights.ExponentialIntegral
import Mathlib.Tactic

/-! # Classical sparse overlap for dyadic rectangles -/

open BoxIntegral MeasureTheory Filter Zygmund.Specification
open scoped BigOperators Classical ENNReal Topology
open Zygmund.DyadicFamilies (halfSparseExponential_of_strongEstimate halfOpenGrid_familyData)
open Zygmund.DyadicFamilies.EstimateImplications (halfOpenGridRectangles_countable
  strongBound_rectangleIco_of_maximalBound)
open Zygmund.DyadicFamilies.FixedFamily (measurableSet_rectangleIco)
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.FixedFamily (generalHalfSparseExponential_iff_halfSparseExponential)

namespace Zygmund.Proofs

private theorem ordinaryStrong {m : ℕ} {d : Fin m → ℕ} (hm : 1 ≤ m) (hd : ∀ i, 0 < d i)
    (H : ∀ i, Zygmund.DyadicFamilies.HalfOpenGrid (d i)) (p : ℝ) (hp : 1 < p) :
    Zygmund.DyadicFamilies.FixedFamily.StrongBound volume rectangleIco
      (Zygmund.DyadicFamilies.halfOpenGridRectangles H) p ((p / (p-1)) ^ m) :=
  strongBound_rectangleIco_of_maximalBound (G := H) Set.Subset.rfl
    (Zygmund.DyadicFamilies.LabelCounting.maximalBound_volume_gridRectangles hm hd _ hp)

private def originRectangle {m : ℕ} (d : Fin m → ℕ) {r : ℝ} (hr : 0 < r)
    (a : Fin m → ℕ) : Rectangle d :=
  fun i => ⟨fun _ => 0, fun _ => r ^ a i, fun _ => pow_pos hr _⟩

private def outerRectangle {m : ℕ} (d : Fin m → ℕ) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (a : Fin m → ℕ) : Rectangle d :=
  fun i => ⟨fun _ => r ^ (a i + 1), fun _ => r ^ a i, fun _ => by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hr _) hr'⟩

private theorem volume_scaled {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d)
    (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i j, (R i).upper j - (R i).lower j = w i) :
    volume (rectangleIco R) = ENNReal.ofReal (∏ i, w i ^ d i) := by
  change volume (Zygmund.RectangleGeometry.rectangleIco R) = _
  rw [Zygmund.DyadicFamilies.Signed.rectangleIco_eq_univ_pi, Real.volume_pi_Ico]
  simp only [h]
  calc
    _ = ∏ p : (i : Fin m) × Fin (d i), ENNReal.ofReal (w p.1) :=
      Equiv.prod_comp finSigmaFinEquiv.symm _
    _ = ∏ i : Fin m, ∏ _ : Fin (d i), ENNReal.ofReal (w i) := Fintype.prod_sigma _
    _ = ∏ i, ENNReal.ofReal (w i ^ d i) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (hw _)]
    _ = _ := (ENNReal.ofReal_prod_of_nonneg (fun i _ => pow_nonneg (hw i) _)).symm

private theorem volume_origin_const {m : ℕ} (d : Fin m → ℕ) {r : ℝ} (hr : 0 < r)
    (N : ℕ) :
    volume (rectangleIco (originRectangle d hr fun _ => N)) =
      ENNReal.ofReal ((r ^ ∑ i, d i) ^ N) := by
  rw [volume_scaled _ (fun _ => r ^ N) (fun _ => (pow_pos hr _).le)
    (fun _ _ => sub_zero _)]
  congr 1
  rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem outer_volume {m : ℕ} (d : Fin m → ℕ) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) (a : Fin m → ℕ) :
    volume (rectangleIco (outerRectangle d hr hr' a)) =
      ENNReal.ofReal ((1-r) ^ ∑ i, d i) * volume (rectangleIco (originRectangle d hr a)) := by
  rw [volume_scaled _ (fun i => (1-r) * r ^ a i)
      (fun _ => mul_nonneg (sub_nonneg.mpr hr'.le) (pow_pos hr _).le) (fun i j => by
        change r ^ a i - r ^ (a i + 1) = _
        rw [pow_succ]
        ring),
    volume_scaled _ (fun i => r ^ a i) (fun _ => (pow_pos hr _).le)
      (fun _ _ => sub_zero _),
    ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hr'.le) _)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem origin_mem_standard {m : ℕ} (d : Fin m → ℕ) {r : ℝ}
    (hr : 0 < r) (s : ℕ) (hs : r = (2 : ℝ) ^ (-(s : ℤ))) (a : Fin m → ℕ) :
    originRectangle d hr a ∈ standardDyadicRectangles d := by
  intro i
  refine ⟨-(s : ℤ) * (a i : ℤ), fun _ => 0, fun _ => ⟨by simp [originRectangle], ?_⟩⟩
  change r ^ a i = 0 + (2 : ℝ) ^ (-(s : ℤ) * (a i : ℤ))
  rw [zero_add, hs, zpow_mul, zpow_natCast]

private theorem origin_injective {m N : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Function.Injective (fun a : Fin m → Fin (N + 1) =>
      originRectangle d hr fun i => (a i : ℕ)) := by
  intro a b hab
  funext i
  apply Fin.ext
  have h := congrArg (fun R : Rectangle d => (R i).upper ⟨0, hd i⟩) hab
  change r ^ (a i : ℕ) = r ^ (b i : ℕ) at h
  exact (pow_right_injective₀ hr hr'.ne) h

private theorem chainFamilySparse {m N : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (hsparse : (1/2 : ℝ) ≤ (1-r) ^ ∑ i, d i) :
    SetSparse volume rectangleIco (1/2)
      (Set.range fun a : Fin m → Fin (N + 1) => originRectangle d hr fun i => (a i : ℕ)) := by
  let rect := fun a : Fin m → Fin (N + 1) => originRectangle d hr fun i => (a i : ℕ)
  let E (R : Rectangle d) :=
    rectangleIco (outerRectangle d hr hr' fun i => (Function.invFun rect R i : ℕ))
  have inj : Function.Injective rect := origin_injective hd hr hr'
  have hE (a : Fin m → Fin (N + 1)) :
      E (rect a) = rectangleIco (outerRectangle d hr hr' fun i => (a i : ℕ)) := by
    dsimp only [E]
    rw [Function.leftInverse_invFun inj a]
  refine ⟨E, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [hE a]
    refine ⟨(measurableSet_rectangleIco _).nullMeasurableSet, ?_, ?_⟩
    · intro x hx i j
      exact ⟨(pow_pos hr (a i + 1)).le.trans (hx i j).1, (hx i j).2⟩
    · rw [outer_volume]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hsparse) le_rfl
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [hE a, hE b]
    have hne : a ≠ b := fun h => hab (congrArg rect h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have compare {u v : Fin m → Fin (N + 1)} (h : u i < v i) :
        Disjoint (rectangleIco (outerRectangle d hr hr' fun j => (u j : ℕ)))
          (rectangleIco (outerRectangle d hr hr' fun j => (v j : ℕ))) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      let j : Fin (d i) := ⟨0, hd i⟩
      have hpow : r ^ (v i : ℕ) ≤ r ^ ((u i : ℕ) + 1) :=
        pow_le_pow_of_le_one hr.le hr'.le (Nat.succ_le_of_lt h)
      exact ((hy i j).2.trans_le hpow).not_ge (hx i j).1
    rcases lt_or_gt_of_ne hi with h | h
    · exact compare h
    · exact (compare h).symm

/-- Finite products of regularly spaced origin chains obstruct every larger power. -/
public theorem classicalSparseOverlapSharpByChains :
    ∀ m : ℕ, 1 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ ξ c C : ℝ, 0 < ξ → 0 < c → 0 < C →
      (∀ G ⊆ standardDyadicRectangles d, G.Finite →
        SetSparse volume rectangleIco (1 / 2) G → OverlapExponentialBound G ξ c C) →
      ξ ≤ 1 / (m : ℝ) := by
  intro m hm d hd ξ c C hξ hc hC test
  by_contra! hlarge
  let D := ∑ i, d i
  have hD : 0 < D := by
    let i : Fin m := ⟨0, hm⟩
    exact (hd i).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  obtain ⟨s, hs, hhalf⟩ := Zygmund.Dyadic.Sharpness.exists_retention_scale
    D hD (1/2) (by norm_num) (by norm_num)
  let r : ℝ := (2 : ℝ) ^ (-(s : ℤ))
  have hr : 0 < r := zpow_pos two_pos _
  have hr' : r < 1 := zpow_lt_one_of_neg₀ one_lt_two (by omega)
  let q : ℝ := r ^ D
  have hq : 0 < q := pow_pos hr _
  have hq' : q < 1 := pow_lt_one₀ hr.le hr' hD.ne'
  have growth := Zygmund.Dyadic.Sharpness.tendsto_retained_exp_lower_bound
    m hm q c ξ hq hq' hc hlarge
  obtain ⟨J, hJlarge, hJ⟩ :=
    ((growth.eventually_ge_atTop (C + 1)).and (eventually_ge_atTop (1 : ℕ))).exists
  let N := J - 1
  have hN : N + 1 = J := Nat.sub_add_cancel hJ
  let A := Fin m → Fin (N + 1)
  let rect (a : A) := originRectangle d hr fun i => (a i : ℕ)
  let G := Set.range rect
  let inner := rectangleIco (originRectangle d hr fun _ => N)
  let top := rectangleIco (originRectangle d hr fun _ => 0)
  have inj : Function.Injective rect := origin_injective hd hr hr'
  have hG : G ⊆ standardDyadicRectangles d := by
    rintro _ ⟨a, rfl⟩
    exact origin_mem_standard d hr s rfl _
  have hshadow : setShadow rectangleIco G ⊆ top := by
    intro x hx
    obtain ⟨R, hR⟩ := Set.mem_iUnion.mp hx
    obtain ⟨a, ha⟩ := R.property
    have hRa : x ∈ rectangleIco (rect a) := ha ▸ hR
    intro i j
    refine ⟨(hRa i j).1, ?_⟩
    have b : r ^ (a i : ℕ) ≤ r ^ (0 : ℕ) :=
      pow_le_pow_of_le_one hr.le hr'.le (Nat.zero_le _)
    exact (hRa i j).2.trans_le b
  have hall (x : Point d) (hx : x ∈ inner) (a : A) : x ∈ rectangleIco (rect a) := by
    intro i j
    have b : r ^ N ≤ r ^ (a i : ℕ) :=
      pow_le_pow_of_le_one hr.le hr'.le (Nat.le_of_lt_succ (a i).isLt)
    exact ⟨(hx i j).1, (hx i j).2.trans_le b⟩
  have hinner : inner ⊆ setShadow rectangleIco G := by
    intro x hx
    let a : A := fun _ => ⟨0, Nat.zero_lt_succ _⟩
    exact Set.mem_iUnion.mpr ⟨⟨rect a, a, rfl⟩, hall x hx a⟩
  have hoverlap (x : Point d) (hx : x ∈ inner) :
      setOverlap rectangleIco G x = ((J ^ m : ℕ) : ℝ≥0∞) := by
    let e : A ≃ G := Equiv.ofInjective rect inj
    unfold setOverlap
    rw [← e.tsum_eq, tsum_fintype]
    have he (a : A) : (e a).val = rect a := rfl
    simp only [he, hall x hx, Set.indicator_of_mem, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hN]
  have hmeasure : volume inner = ENNReal.ofReal (q ^ N) := volume_origin_const d hr N
  have htop : volume top = 1 := by
    rw [volume_origin_const d hr 0, pow_zero, ENNReal.ofReal_one]
  have hpow : (((J ^ m : ℕ) : ℝ) ^ ξ) = (J : ℝ) ^ ((m : ℝ) * ξ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg J)]
  unfold OverlapExponentialBound at test
  have bound := test G hG (Set.finite_range rect) (chainFamilySparse hd hr hr' hhalf)
  have compare : ENNReal.ofReal
      (q ^ N * Real.exp (c * (J : ℝ) ^ ((m : ℝ) * ξ))) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x in inner, ENNReal.ofReal (Real.exp (c * (J : ℝ) ^ ((m : ℝ) * ξ))) := by
        rw [setLIntegral_const, hmeasure, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ∫⁻ x in inner, exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ ξ) := by
        refine setLIntegral_mono' (measurableSet_rectangleIco _) fun x hx => ?_
        rw [hoverlap x hx, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hξ.le, ← ENNReal.ofReal_mul hc.le, hpow]
        exact (Zygmund.Weighted.exp_ofReal (by positivity)).ge
      _ ≤ ∫⁻ x in setShadow rectangleIco G, exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ ξ) :=
        lintegral_mono_set hinner
      _ ≤ _ := bound.trans (by
        simpa only [htop, mul_one] using mul_le_mul' (a := ENNReal.ofReal C) le_rfl (measure_mono (μ := (volume : Measure (Point d))) hshadow))
  have realCompare := (ENNReal.ofReal_le_ofReal_iff hC.le).mp compare
  have mass : q ^ (m * (J - 1)) ≤ q ^ N :=
    pow_le_pow_of_le_one hq.le hq'.le (Nat.le_mul_of_pos_left _ hm)
  have he : 0 ≤ Real.exp (c * (J : ℝ) ^ ((m : ℝ) * ξ)) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
  have hle : q ^ (m * (J - 1)) * (Real.exp (c * (J : ℝ) ^ ((m : ℝ) * ξ)) - 1) ≤ C :=
    (mul_le_mul_of_nonneg_right mass he).trans
      ((mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (pow_nonneg hq.le _)).trans realCompare)
  exact (not_le_of_gt (lt_add_of_pos_right C zero_lt_one)) (hJlarge.trans hle)

/-- The classical exponential estimate and its sharp exponent. -/
public theorem classicalSparseOverlap : ClassicalSparseOverlap := by
  constructor
  · intro m _ hm
    have hm' : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    obtain ⟨c, K, hc, transfer⟩ := halfSparseExponential_of_strongEstimate (B := 1) hm'
    refine ⟨c, max K 1, hc, lt_max_of_lt_right zero_lt_one, fun d hd _ D G hG hsp => ?_⟩
    let H : ∀ i, Zygmund.DyadicFamilies.HalfOpenGrid (d i) := fun i =>
      (D i).toProofGrid
    let E := Zygmund.DyadicFamilies.halfOpenGridRectangles H
    obtain ⟨measureData, exhaustion⟩ := halfOpenGrid_familyData H (E := E) Set.Subset.rfl
    have bound := transfer m d volume rectangleIco E inferInstance measureData exhaustion
      (fun p hp _ => by rw [one_mul, Real.rpow_natCast]; exact ordinaryStrong hm hd H p hp)
    have allBounds := (generalHalfSparseExponential_iff_halfSparseExponential
      (Or.inl ⟨halfOpenGridRectangles_countable H, fun R hR => (measureData R hR).1⟩)
      hm' hc.le).2 bound
    exact (allBounds G hG hsp).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left K 1)) le_rfl)
  · exact classicalSparseOverlapSharpByChains

end Zygmund.Proofs
