module

public import Zygmund.DyadicFamilies.Signed.VolumeOne

/-! # Volume-one rectangles indexed by the free scales -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne
open Zygmund.Endpoint.Specification (setAverageMaximal)

namespace Zygmund.WeightedFamilies

noncomputable section

private def originBox {m : ℕ} (d : Fin m → ℕ) (k : Fin m → ℤ) : Rectangle d :=
  fun i => ⟨fun _ => 0, fun _ => (2 : ℝ) ^ k i, fun _ => zpow_pos zero_lt_two _⟩

private def upperCorner {m : ℕ} (d : Fin m → ℕ) (k : Fin m → ℤ) : Rectangle d :=
  fun i => ⟨fun _ => (2 : ℝ) ^ (k i - 1), fun _ => (2 : ℝ) ^ k i,
    fun _ => (zpow_lt_zpow_iff_right₀ one_lt_two).2 (sub_one_lt _)⟩

private theorem volume_of_exponents {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) (k : Fin m → ℤ)
    (h : ∀ i j, (R i).upper j - (R i).lower j = (2 : ℝ) ^ k i) :
    volume (rectangleIco R) = ENNReal.ofReal ((2 : ℝ) ^ ∑ i, (d i : ℤ) * k i) := by
  rw [_root_.Zygmund.DyadicFamilies.Signed.rectangleIco_eq_univ_pi, Real.volume_pi_Ico]
  simp_rw [h]
  calc
    _ = ∏ p : (i : Fin m) × Fin (d i), ENNReal.ofReal ((2 : ℝ) ^ k p.1) :=
      Equiv.prod_comp finSigmaFinEquiv.symm _
    _ = ∏ i : Fin m, ∏ _ : Fin (d i), ENNReal.ofReal ((2 : ℝ) ^ k i) := Fintype.prod_sigma _
    _ = ∏ i : Fin m, ENNReal.ofReal ((2 : ℝ) ^ ((d i : ℤ) * k i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity), ← zpow_natCast, ← zpow_mul, mul_comm]
    _ = ENNReal.ofReal ((2 : ℝ) ^ ∑ i, (d i : ℤ) * k i) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity), _root_.Zygmund.DyadicFamilies.Signed.prod_two_zpow]

private theorem volume_originBox {m : ℕ} (d : Fin m → ℕ) (k : Fin m → ℤ) :
    volume (rectangleIco (originBox d k)) = ENNReal.ofReal ((2 : ℝ) ^ ∑ i, (d i : ℤ) * k i) :=
  volume_of_exponents _ k (fun _ _ => sub_zero _)

private theorem volume_upperCorner {m : ℕ} (d : Fin m → ℕ) (k : Fin m → ℤ)
    (hk : ∑ i, (d i : ℤ) * k i = 0) :
    volume (rectangleIco (upperCorner d k)) = ENNReal.ofReal ((2 : ℝ) ^ (-(∑ i, d i : ℕ) : ℤ)) := by
  have hdiff (i : Fin m) : (2 : ℝ) ^ k i - (2 : ℝ) ^ (k i - 1) = (2 : ℝ) ^ (k i - 1) := by
    rw [zpow_sub_one₀ two_ne_zero]
    ring
  rw [volume_of_exponents _ (fun i => k i - 1) (fun i _ => hdiff i)]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hk, zero_sub, Nat.cast_sum]

private def freeExponents {n : ℕ} (d : Fin (n + 1) → ℕ) {J : ℕ}
    (a : Fin n → Fin (J + 1)) : Fin (n + 1) → ℤ :=
  Fin.snoc (fun i => (d (Fin.last n) : ℤ) * (a i : ℕ))
    (-(∑ i : Fin n, (d i.castSucc : ℤ) * (a i : ℕ)))

private theorem freeExponents_sum {n J : ℕ} (d : Fin (n + 1) → ℕ)
    (a : Fin n → Fin (J + 1)) :
    ∑ i, (d i : ℤ) * freeExponents d a i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [freeExponents, Fin.snoc_castSucc, Fin.snoc_last, mul_neg]
  have h (i : Fin n) : (d i.castSucc : ℤ) * ((d (Fin.last n) : ℤ) * (a i : ℕ)) =
      (d (Fin.last n) : ℤ) * ((d i.castSucc : ℤ) * (a i : ℕ)) := by ring
  simp only [h, ← Finset.mul_sum, add_neg_cancel]

private theorem originBox_mem_volumeOne {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (k : Fin m → ℤ) (hk : ∑ i, (d i : ℤ) * k i = 0) :
    originBox d k ∈ volumeOneDyadic d := by
  refine (mem_volumeOneDyadic_iff d hd _).2 ⟨k, fun i => ?_, hk⟩
  exact ⟨fun _ => 0, fun j => ⟨by simp [originBox], by simp [originBox]⟩⟩

private theorem disjoint_corners_of_lt {m : ℕ} (d : Fin m → ℕ) {k l : Fin m → ℤ}
    (i : Fin m) (hi : 0 < d i) (hkl : k i < l i) :
    Disjoint (rectangleIco (upperCorner d k)) (rectangleIco (upperCorner d l)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hside : (2 : ℝ) ^ k i ≤ (2 : ℝ) ^ (l i - 1) :=
    (zpow_le_zpow_iff_right₀ one_lt_two).2 (by omega)
  exact ((hx i ⟨0, hi⟩).2.trans_le hside).not_ge (hy i ⟨0, hi⟩).1

private theorem disjoint_free_corners {n J : ℕ} (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) :
    Pairwise (Function.onFun Disjoint fun a : Fin n → Fin (J + 1) =>
      rectangleIco (upperCorner d (freeExponents d a))) := by
  intro a b hab
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
  have hpos : (0 : ℤ) < d (Fin.last n) := by exact_mod_cast hd (Fin.last n)
  rcases lt_or_gt_of_ne hi with h | h
  · apply disjoint_corners_of_lt d i.castSucc (hd _)
    have h' : ((a i : ℕ) : ℤ) < (b i : ℕ) := by exact_mod_cast (Fin.lt_def.1 h)
    simpa only [freeExponents, Fin.snoc_castSucc] using mul_lt_mul_of_pos_left h' hpos
  · apply Disjoint.symm
    apply disjoint_corners_of_lt d i.castSucc (hd _)
    have h' : ((b i : ℕ) : ℤ) < (a i : ℕ) := by exact_mod_cast (Fin.lt_def.1 h)
    simpa only [freeExponents, Fin.snoc_castSucc] using mul_lt_mul_of_pos_left h' hpos

private def testExponents {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ) : Fin (n + 1) → ℤ :=
  Fin.snoc (fun _ => 0) (-((J : ℤ) * ∑ i : Fin n, (d i.castSucc : ℤ)))

private def testBox {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ) : Set (Point d) :=
  rectangleIco (originBox d (testExponents d J))

private def testIndicator {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ) : Point d → ℝ :=
  (testBox d J).indicator (fun _ => 1)

private def dimProduct {n : ℕ} (d : Fin (n + 1) → ℕ) : ℕ :=
  d (Fin.last n) * ∑ i : Fin n, d i.castSucc

private def testLevel {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((dimProduct d * J : ℕ) : ℤ) - 1)

private theorem volume_testBox {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ) :
    volume (testBox d J) = ENNReal.ofReal ((2 : ℝ) ^ (-((dimProduct d * J : ℕ) : ℤ))) := by
  rw [testBox, volume_originBox, Fin.sum_univ_castSucc]
  simp only [testExponents, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, Finset.sum_const_zero, zero_add,
    dimProduct, Nat.cast_mul, Nat.cast_sum]
  congr 2
  ring

private theorem testBox_subset {n J : ℕ} (d : Fin (n + 1) → ℕ) (a : Fin n → Fin (J + 1)) :
    testBox d J ⊆ rectangleIco (originBox d (freeExponents d a)) := by
  intro x hx i j
  have h : testExponents d J i ≤ freeExponents d a i := by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · simp only [testExponents, freeExponents, Fin.snoc_castSucc]
      positivity
    · simp only [testExponents, freeExponents, Fin.snoc_last, neg_le_neg_iff, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm (J : ℤ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ (a i).isLt) (by positivity)
  exact ⟨(hx i j).1, (hx i j).2.trans_le ((zpow_le_zpow_iff_right₀ one_lt_two).2 h)⟩

private theorem corner_subset_origin {m : ℕ} (d : Fin m → ℕ) (k : Fin m → ℤ) :
    rectangleIco (upperCorner d k) ⊆ rectangleIco (originBox d k) := by
  intro x hx i j
  exact ⟨(zpow_nonneg zero_le_two _).trans (hx i j).1, (hx i j).2⟩

private theorem mass_test_lt {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ) :
    ENNReal.ofReal (testLevel d J) < volume (testBox d J) := by
  rw [volume_testBox, ENNReal.ofReal_lt_ofReal_iff (by positivity), testLevel,
    zpow_lt_zpow_iff_right₀ one_lt_two]
  exact sub_one_lt _

private theorem testIndicator_average {n : ℕ} (d : Fin (n + 1) → ℕ) (J : ℕ) (R : Rectangle d)
    (hR : volume (rectangleIco R) = 1) (hsub : testBox d J ⊆ rectangleIco R) :
    (∫⁻ x in rectangleIco R, ENNReal.ofReal |testIndicator d J x|) / volume (rectangleIco R) =
      volume (testBox d J) := by
  have hmeas : MeasurableSet (testBox d J) :=
    _root_.Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco (originBox d (testExponents d J))
  have h (x : Point d) : ENNReal.ofReal |testIndicator d J x| =
      (testBox d J).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    by_cases hx : x ∈ testBox d J <;> simp [testIndicator, hx]
  simp_rw [h]
  rw [hR, div_one, lintegral_indicator_const hmeas, one_mul, Measure.restrict_apply hmeas,
    Set.inter_eq_left.2 hsub]

/-- The free-scale boxes give a level set of measure at least
the number of free tuples times the measure of one upper corner. -/
private theorem volumeOne_levelSet_lower {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) (J : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(∑ i, d i : ℕ) : ℤ) * ((J : ℝ) + 1) ^ n) ≤
      volume {x | ENNReal.ofReal (testLevel d J) <
        setAverageMaximal volume rectangleIco (volumeOneDyadic d) (testIndicator d J) x} := by
  classical
  let A := Fin n → Fin (J + 1)
  let corner := fun a : A => rectangleIco (upperCorner d (freeExponents d a))
  have hsub : (⋃ a : A, corner a) ⊆ {x | ENNReal.ofReal (testLevel d J) <
      setAverageMaximal volume rectangleIco (volumeOneDyadic d) (testIndicator d J) x} := by
    refine iUnion_subset fun a x hx => ?_
    let R := originBox d (freeExponents d a)
    have hmem : R ∈ volumeOneDyadic d :=
      originBox_mem_volumeOne d hd _ (freeExponents_sum d a)
    have havg := testIndicator_average d J R hmem.2 (testBox_subset d a)
    change _ < ⨆ I ∈ volumeOneDyadic d, ⨆ (_ : x ∈ rectangleIco I),
      (∫⁻ y in rectangleIco I, ENNReal.ofReal |testIndicator d J y|) / volume (rectangleIco I)
    refine (mass_test_lt d J).trans_le ?_
    rw [← havg]
    exact le_iSup₂_of_le R hmem (le_iSup_of_le (corner_subset_origin d _ hx) le_rfl)
  calc
    _ = ∑ _ : A, ENNReal.ofReal ((2 : ℝ) ^ (-(∑ i, d i : ℕ) : ℤ)) := by
      rw [← Nat.cast_add_one, ← Nat.cast_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
    _ = ∑ a : A, volume (corner a) := by
      exact Finset.sum_congr rfl fun a _ => (volume_upperCorner d _ (freeExponents_sum d a)).symm
    _ = volume (⋃ a : A, corner a) :=
      ((measure_iUnion (disjoint_free_corners d hd) fun _ =>
        _root_.Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco _).trans (tsum_fintype _)).symm
    _ ≤ _ := measure_mono hsub

private theorem indicator_logIntegral {n : ℕ} (d : Fin (n + 1) → ℕ)
    (J : ℕ) (α : ℝ) :
    _root_.Zygmund.DyadicFamilies.Signed.logIntegral α (testLevel d J) (testIndicator d J) =
      ENNReal.ofReal (2 * Real.log (Real.exp 1 + (2 : ℝ) ^ (dimProduct d * J + 1)) ^ α) := by
  let t : ℝ := (2 : ℝ) ^ (dimProduct d * J + 1)
  let L := Real.log (Real.exp 1 + t) ^ α
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hL : 0 ≤ L := Real.rpow_nonneg (zero_le_one.trans (_root_.Zygmund.DyadicFamilies.Signed.one_le_log_exp_add ht)) _
  have hinv : (testLevel d J)⁻¹ = t := by
    dsimp [testLevel, t]
    rw [← zpow_neg, ← zpow_natCast]
    congr 1
    push_cast
    ring
  have hmeas : MeasurableSet (testBox d J) :=
    _root_.Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco (originBox d (testExponents d J))
  have h : (fun x => ENNReal.ofReal (|testIndicator d J x| / testLevel d J *
        Real.log (Real.exp 1 + |testIndicator d J x| / testLevel d J) ^ α)) =
      (testBox d J).indicator (fun _ => ENNReal.ofReal (t * L)) := by
    funext x
    by_cases hx : x ∈ testBox d J
    · simp only [testIndicator, Set.indicator_of_mem hx, abs_one, one_div, hinv, L]
    · simp [testIndicator, hx]
  unfold _root_.Zygmund.DyadicFamilies.Signed.logIntegral
  rw [h, lintegral_indicator_const hmeas, volume_testBox,
    ← ENNReal.ofReal_mul (mul_nonneg ht hL)]
  congr 1
  dsimp [t, L]
  rw [zpow_neg, ← Nat.cast_mul, zpow_natCast, pow_succ]
  field_simp

private theorem le_of_power_le_log {n A : ℕ} (hn : 1 ≤ n) {c K α : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K)
    (h : ∀ J : ℕ, 1 ≤ J → c * ((J : ℝ) + 1) ^ n ≤
      K * Real.log (Real.exp 1 + (2 : ℝ) ^ (A * J + 1)) ^ α) :
    (n : ℝ) ≤ α := by
  by_contra hnα
  set β := max α 0 with hβ
  have hβ0 : 0 ≤ β := le_max_right _ _
  have hβn : β < (n : ℝ) := max_lt (not_le.1 hnα) (by exact_mod_cast hn)
  let M : ℝ := A + 3
  have hM : 0 < M := by dsimp [M]; positivity
  have hlog (J : ℕ) (hJ : 1 ≤ J) :
      Real.log (Real.exp 1 + (2 : ℝ) ^ (A * J + 1)) ≤ M * J := by
    have he : Real.exp 1 < 3 := Real.exp_one_lt_three
    have h₁ : (1 : ℝ) ≤ (2 : ℝ) ^ (A * J + 1) := one_le_pow₀ one_le_two
    have h₄ : (2 : ℝ) ^ (A * J + 1 + 2) = 4 * (2 : ℝ) ^ (A * J + 1) := by
      rw [pow_add]
      ring
    have h₂ : Real.exp 1 + (2 : ℝ) ^ (A * J + 1) ≤ (2 : ℝ) ^ (A * J + 1 + 2) := by
      rw [h₄]
      linarith
    have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (A * J + 1 + 2)) := Real.log_le_log (by positivity) h₂
      _ = ((A * J + 1 + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
      _ ≤ ((A * J + 1 + 2 : ℕ) : ℝ) * 1 := by
        gcongr
        linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      _ ≤ M * J := by dsimp [M]; push_cast; nlinarith
  have hbound (J : ℕ) (hJ : 1 ≤ J) : (J : ℝ) ^ ((n : ℝ) - β) ≤ K * M ^ β / c := by
    have hJpos : 0 < (J : ℝ) := by exact_mod_cast hJ
    have hpow : Real.log (Real.exp 1 + (2 : ℝ) ^ (A * J + 1)) ^ α ≤
        M ^ β * (J : ℝ) ^ β := by
      calc
        _ ≤ Real.log (Real.exp 1 + (2 : ℝ) ^ (A * J + 1)) ^ β :=
          Real.rpow_le_rpow_of_exponent_le (_root_.Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity))
            (le_max_left _ _)
        _ ≤ (M * J) ^ β :=
          Real.rpow_le_rpow (zero_le_one.trans (_root_.Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity)))
            (hlog J hJ) hβ0
        _ = _ := Real.mul_rpow hM.le hJpos.le
    have hJpow : (J : ℝ) ^ n ≤ ((J : ℝ) + 1) ^ n :=
      pow_le_pow_left₀ hJpos.le (by linarith) n
    have hmain : c * (J : ℝ) ^ n ≤ K * (M ^ β * (J : ℝ) ^ β) :=
      (mul_le_mul_of_nonneg_left hJpow hc.le).trans
        ((h J hJ).trans (mul_le_mul_of_nonneg_left hpow hK))
    rw [Real.rpow_sub hJpos, Real.rpow_natCast,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hJpos _) hc]
    calc
      _ = c * (J : ℝ) ^ n := mul_comm _ _
      _ ≤ K * (M ^ β * (J : ℝ) ^ β) := hmain
      _ = _ := by ring
  have hT := (tendsto_rpow_atTop (sub_pos.2 hβn)).comp tendsto_natCast_atTop_atTop
  obtain ⟨J, hJ, h'⟩ := ((Filter.eventually_ge_atTop 1).and
    (hT.eventually_gt_atTop (K * M ^ β / c))).exists
  exact (not_lt_of_ge (hbound J hJ)) h'

/-- The dyadic volume-one rectangles force endpoint power at least m−1.
The test boxes are indexed by the m−1 free side lengths. -/
public theorem volumeOneDyadic_endpointPower_ge {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (α C : ℝ)
    (h : EndpointEstimate volume rectangleIco (volumeOneDyadic d) α C) :
    (n : ℝ) ≤ α := by
  refine le_of_power_le_log (A := dimProduct d) (by omega) (c := (2 : ℝ) ^ (-(∑ i, d i : ℕ) : ℤ))
    (K := max C 0 * 2) (by positivity) (by positivity) fun J _ => ?_
  have hloc : LocallyIntegrable (testIndicator d J) volume :=
    (locallyIntegrable_const 1).indicator
      (_root_.Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco (originBox d (testExponents d J)))
  have h1 := (volumeOne_levelSet_lower d hd J).trans
    (h (testIndicator d J) hloc (testLevel d J) (by unfold testLevel; positivity))
  change ENNReal.ofReal ((2 : ℝ) ^ (-(∑ i, d i : ℕ) : ℤ) * ((J : ℝ) + 1) ^ n) ≤
    ENNReal.ofReal C * _root_.Zygmund.DyadicFamilies.Signed.logIntegral α (testLevel d J) (testIndicator d J) at h1
  rw [indicator_logIntegral] at h1
  have h2 := _root_.Zygmund.DyadicFamilies.Signed.le_max_mul_of_ofReal_le
    (mul_nonneg zero_le_two (Real.rpow_nonneg
      (zero_le_one.trans (_root_.Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity))) _)) h1
  exact h2.trans_eq (by ring)

private theorem openRectangle_ae_eq_Ico {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) :
    _root_.Zygmund.DyadicFamilies.Continuous.openRectangle R =ᵐ[volume] rectangleIco R :=
  (_root_.Zygmund.DyadicFamilies.Continuous.openRectangle_ae_eq R).trans
    (Endpoint.rectangleIco_ae_eq_rectangle Measure.AbsolutelyContinuous.rfl R).symm

private theorem volumeOneDyadic_subset_continuous {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) :
    volumeOneDyadic d ⊆ zygmundRectangles d (volumeOnePhiReal d) := by
  intro R hR
  refine (mem_zygmundRectangles_volumeOnePhiReal_iff d hd R).2 ⟨?_, ?_⟩
  · intro i j j'
    obtain ⟨k, hk⟩ := hR.1 i
    exact ((standardProductGrid d i).side_length k _ hk j).trans
      ((standardProductGrid d i).side_length k _ hk j').symm
  · exact (measure_congr (openRectangle_ae_eq_Ico R)).trans hR.2

private theorem volumeOneDyadic_maximal_ae_le_continuous {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) (f : Point d → ℝ) :
    setAverageMaximal volume rectangleIco (volumeOneDyadic d) f ≤ᵐ[volume]
      setAverageMaximal volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
        (zygmundRectangles d (volumeOnePhiReal d)) f := by
  have hcount : (volumeOneDyadic d).Countable :=
    (_root_.Zygmund.DyadicFamilies.FixedFamily.gridRectangles_countable (standardProductGrid d)).mono fun _ hR => hR.1
  filter_upwards [(ae_ball_iff hcount).2 fun R _ => openRectangle_ae_eq_Ico R] with x hx
  unfold setAverageMaximal
  refine iSup₂_le fun R hR => iSup_le fun hmem => ?_
  have hsame := openRectangle_ae_eq_Ico R
  rw [← setLIntegral_congr hsame, ← measure_congr hsame]
  exact le_iSup₂_of_le R (volumeOneDyadic_subset_continuous d hd hR)
    (le_iSup_of_le ((hx R hR).mpr hmem) le_rfl)

/-- Passing to the interiors of the dyadic test rectangles gives the
same necessary power for the continuous volume-one family. -/
public theorem volumeOneContinuous_endpointPower_ge {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (α C : ℝ)
    (h : EndpointEstimate volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
      (zygmundRectangles d (volumeOnePhiReal d)) α C) :
    (n : ℝ) ≤ α := by
  apply volumeOneDyadic_endpointPower_ge hn d hd α C
  intro f hf lam hlam
  refine (measure_mono_ae ?_).trans (h f hf lam hlam)
  filter_upwards [volumeOneDyadic_maximal_ae_le_continuous d hd f] with x hx
  exact fun hmem => hmem.trans_le hx

/-- The volume-one sharpness proposition on the standard dyadic grid and
its continuous counterpart. -/
public theorem volumeOne_rectangles {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) :
    (∀ I ∈ volumeOneDyadic d, ∀ J ∈ volumeOneDyadic d, rectangleIco I ⊆ rectangleIco J → I = J) ∧
    (∀ P : Finset (Fin (n + 1)), P.Nonempty → Pᶜ.Nonempty →
      ∃ I ∈ volumeOneDyadic d, ∃ J ∈ volumeOneDyadic d,
        _root_.Zygmund.DyadicFamilies.RectanglesIntersect I J ∧
        (∀ i ∈ P, _root_.Zygmund.DyadicFamilies.FactorSSubset I J i) ∧
        (∀ i ∉ P, _root_.Zygmund.DyadicFamilies.FactorSSubset J I i)) ∧
    volumeOneDyadic d ⊆ dyadicZygmundRectangles (standardProductGrid d) (volumeOnePhiInt d) ∧
    (∀ α C : ℝ, EndpointEstimate volume rectangleIco (volumeOneDyadic d) α C → (n : ℝ) ≤ α) ∧
    ∀ α C : ℝ, EndpointEstimate volume _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
        (zygmundRectangles d (volumeOnePhiReal d)) α C → (n : ℝ) ≤ α := by
  refine ⟨incomparableIco_volumeOneDyadic d hd, ?_, volumeOneDyadic_subset_dyadicZygmund d hd,
    volumeOneDyadic_endpointPower_ge hn d hd, volumeOneContinuous_endpointPower_ge hn d hd⟩
  intro P hP hPc
  obtain ⟨hI, hJ, hint, hp, hm⟩ := volumeOneDyadic_realizes_mixed_pattern d hd P hP hPc
  exact ⟨unitBlockBox d, hI, mixedVolumeOneBox d P, hJ, hint, hp, hm⟩

end

end Zygmund.WeightedFamilies
