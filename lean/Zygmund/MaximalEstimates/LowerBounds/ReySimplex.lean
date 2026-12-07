module

public import Zygmund.DyadicFamilies.Signed.VolumeOne
public import Zygmund.FixedFamily.Definitions
import Zygmund.MaximalEstimates.Sharpness.Selection

open MeasureTheory
open scoped BigOperators ENNReal
open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne

namespace Zygmund.Sharpness

/-- The translated exponent indices of the volume-one rectangles in the simplex. -/
@[expose] public def reySimplexIndices (n J : ℕ) : Type :=
  {a : Fin (n + 1) → ℕ // ∑ i, a i = (n + 1) * J}

/-- A half-sparse selection from the origin-anchored volume-one simplex has
order (J^n) members, all containing the same testing box. -/
public theorem reySimplexSelection {n : ℕ} (hn : 1 ≤ n) (d : Fin (n + 1) → ℕ)
    (hd : ∀ i, 0 < d i) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ J : ℕ, 1 ≤ J →
      ∃ F : Finset (Rectangle d),
        (∀ R ∈ F, ∃ a : reySimplexIndices n J, R = volumeOneBlockBox d J a.1) ∧
        SetSparse volume rectangleIco (1 / 2) (F : Set (Rectangle d)) ∧
        c * (J : ℝ) ^ n ≤ (F.card : ℝ) ∧
        volume (setShadow rectangleIco (F : Set (Rectangle d))) ≤ ENNReal.ofReal (C * (J : ℝ) ^ n) ∧
        (∀ x ∈ smallBlock d J, setOverlap rectangleIco (F : Set (Rectangle d)) x = F.card) ∧
        volume (smallBlock d J) =
          ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * lcmDims d * J : ℕ) : ℤ))) := by
  classical
  open Zygmund.DyadicFamilies Zygmund.DyadicFamilies.HalfOpen
    Zygmund.DyadicFamilies.HalfOpen.Witnesses Zygmund.Weighted in
  · have hDpos : 0 < lcmDims d := by
      have hne : ∀ s : Finset (Fin (n + 1)), s.lcm d ≠ 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.lcm_insert]
          intro h0
          rcases (lcm_eq_zero_iff _ _).1 h0 with h0 | h0
          · exact (hd a).ne' h0
          · exact ih h0
      exact Nat.pos_of_ne_zero (hne Finset.univ)
    have hstep : ∀ i, 1 ≤ blockStep d i := fun i => by
      have hmul : d i * blockStep d i = lcmDims d :=
        Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
      by_contra h
      have h0 : blockStep d i = 0 := by omega
      rw [h0, mul_zero] at hmul
      omega
    obtain ⟨K, hK⟩ := LabelCounting.labelSelection hd 2 one_lt_two 1 (1 / 2)
      (by norm_num) (by norm_num)
    have hK1 : (0 : ℝ) < max K 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hs0 : (0 : ℝ) < (2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) := zpow_pos zero_lt_two _
    refine ⟨(2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) / ((n.factorial : ℝ) * max K 1),
      ((2 * n + 1 : ℕ) : ℝ) ^ n, div_pos hs0 (mul_pos hfact hK1), by positivity,
      fun J hJ => ?_⟩
    have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    let A := {a : Fin (n + 1) → ℕ // ∑ i, a i = (n + 1) * J}
    let _ : Fintype A :=
      Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin (n + 1)) ((n + 1) * J))
    have hcard : Fintype.card A = ((n + 1) * J + n).choose n := by
      rw [Fintype.card_eq_nat_card]
      exact _root_.Zygmund.DyadicFamilies.Signed.natCard_sum_eq n ((n + 1) * J)
    let E : Finset (Rectangle d) :=
      (Finset.univ : Finset A).image fun a => volumeOneBlockBox d J a.1
    have hmemE : ∀ R ∈ E, ∃ a : A, R = volumeOneBlockBox d J a.1 := by
      intro R hR
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hR
      exact ⟨a, rfl⟩
    have hEcard : E.card ≤ ((n + 1) * J + n).choose n := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, hcard]
    have hBI : ∀ a : A, smallBlock d J ⊆ rectangleIco (volumeOneBlockBox d J a.1) := by
      intro a
      rw [_root_.Zygmund.DyadicFamilies.Signed.rectangleIco_eq_univ_pi]
      refine Set.pi_mono fun k _ => Set.Ico_subset_Ico_right ?_
      refine (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).2 ?_
      unfold blockSideExp
      push_cast
      have h0 : (0 : ℤ) ≤ (blockStep d (finSigmaFinEquiv.symm k).1 : ℤ) *
          (a.1 (finSigmaFinEquiv.symm k).1 : ℤ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    have hEgrid : (E : Set (Rectangle d)) ⊆
        halfOpenGridRectangles fun i => _root_.Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid (d i) := by
      intro R hR i
      obtain ⟨a, rfl⟩ := hmemE R (Finset.mem_coe.1 hR)
      obtain ⟨k, hk, -⟩ :=
        (mem_volumeOneDyadic_iff d hd _).1 (volumeOneBlockBox_mem_volumeOneDyadic d hd a.2)
      exact ⟨k i, hk i⟩
    have hunit : Weighted.rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤
        ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]
      exact Weighted.rectangularCharacteristic_one_le 2
    obtain ⟨F, hFE, hoverlap, hshadow⟩ := hK _ Weighted.isWeight_one hunit
      (fun i => (_root_.Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid (d i)).toCubeGrid) E hEgrid
    rw [Weighted.weightedMeasure_one] at hshadow
    have hsparseF : Sparse (1 / 2) (F : Set (Rectangle d)) := by
      refine ⟨fun R => rectangle R \ shadow ((F : Set (Rectangle d)) \ {R}),
        fun R hR => ?_, fun R hR S hS hRS => ?_⟩
      · have hs : MeasurableSet (shadow ((F : Set (Rectangle d)) \ {R})) :=
          measurableSet_shadow (F.countable_toSet.mono Set.sdiff_subset)
        refine ⟨((measurableSet_rectangle R).diff hs).nullMeasurableSet, Set.sdiff_subset, ?_⟩
        have he : ((F : Set (Rectangle d)) \ {R}) = (F.erase R : Set (Rectangle d)) :=
          (Finset.coe_erase R F).symm
        change ENNReal.ofReal (1 / 2) * volume (rectangle R) ≤
          volume (rectangle R \ shadow ((F : Set (Rectangle d)) \ {R}))
        rw [he]
        have hp := hoverlap R hR
        rw [he] at hp
        have hd' : volume (rectangle R \ shadow (F.erase R : Set (Rectangle d))) ≠ ⊤ :=
          measure_ne_top_of_subset Set.sdiff_subset (volume_rectangle_ne_top R)
        have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (volume_rectangle_ne_top R)) hp
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ))] at hreal
        have hsplit := LabelCounting.Selection.toReal_inter_add_diff R (F.erase R)
        rw [← ENNReal.ofReal_toReal (volume_rectangle_ne_top R),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_toReal hd']
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · refine Set.disjoint_left.2 fun x hxR hxS => hxR.2 ?_
        exact mem_shadow_iff.2 ⟨S, ⟨hS, by simpa using hRS.symm⟩, hxS.1⟩
    have hsparse := _root_.Zygmund.DyadicFamilies.EstimateImplications.setSparse_rectangleIco_of_sparse hsparseF
    have hhalo : volume (setShadow rectangleIco (E : Set (Rectangle d))) ≤
        ENNReal.ofReal (max K 1) * volume (setShadow rectangleIco (F : Set (Rectangle d))) := by
      rw [measure_congr (_root_.Zygmund.DyadicFamilies.EstimateImplications.setShadow_rectangleIco_ae_eq E.countable_toSet),
        measure_congr (_root_.Zygmund.DyadicFamilies.EstimateImplications.setShadow_rectangleIco_ae_eq F.countable_toSet)]
      refine hshadow.trans ?_
      gcongr
      exact le_max_left _ _
    have hFvol : ∀ R ∈ F, volume (rectangleIco R) = 1 := by
      intro R hR
      obtain ⟨a, rfl⟩ := hmemE R (hFE hR)
      exact (volumeOneBlockBox_mem_volumeOneDyadic d hd a.2).2
    have hvolB : volume (smallBlock d J) =
        ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * lcmDims d * J : ℕ) : ℤ))) := by
      rw [smallBlock, Real.volume_pi_Ico]
      simp only [sub_zero]
      calc ∏ k : Fin (∑ i, d i),
              ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d (finSigmaFinEquiv.symm k).1 * J : ℕ) : ℤ)))
          = ∏ p : (i : Fin (n + 1)) × Fin (d i),
              ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d p.1 * J : ℕ) : ℤ))) :=
            Equiv.prod_comp finSigmaFinEquiv.symm
              (fun p => ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d p.1 * J : ℕ) : ℤ))))
        _ = ∏ i : Fin (n + 1), ∏ _ : Fin (d i),
              ENNReal.ofReal ((2 : ℝ) ^ (-((blockStep d i * J : ℕ) : ℤ))) := Fintype.prod_sigma _
        _ = ∏ i : Fin (n + 1), ENNReal.ofReal ((2 : ℝ) ^ (-((lcmDims d * J : ℕ) : ℤ))) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← ENNReal.ofReal_pow (by positivity), ← zpow_natCast, ← zpow_mul]
            congr 2
            have hmul : d i * blockStep d i = lcmDims d :=
              Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
            have hmulZ : (d i : ℤ) * (blockStep d i : ℤ) = (lcmDims d : ℤ) := by
              exact_mod_cast hmul
            push_cast
            rw [← hmulZ]
            ring
        _ = ENNReal.ofReal (∏ _ : Fin (n + 1), (2 : ℝ) ^ (-((lcmDims d * J : ℕ) : ℤ))) :=
            (ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity).symm
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1) * lcmDims d * J : ℕ) : ℤ))) := by
            rw [_root_.Zygmund.DyadicFamilies.Signed.prod_two_zpow, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            congr 2
            push_cast
            ring
    have hvolC : ∀ a : Fin (n + 1) → ℕ, ∑ i, a i = (n + 1) * J →
        volume (blockCorner d J a) = ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ))) := by
      intro a ha
      rw [blockCorner, Real.volume_pi_Ico]
      have hdiff : ∀ i : Fin (n + 1),
          (2 : ℝ) ^ blockSideExp d J a i - (2 : ℝ) ^ (blockSideExp d J a i - 1) =
          (2 : ℝ) ^ (blockSideExp d J a i - 1) := fun i => by
        rw [zpow_sub_one₀ two_ne_zero]
        ring
      simp_rw [hdiff]
      have hsum0 : ∑ i, (d i : ℤ) * blockSideExp d J a i = 0 := by
        have hterm : ∀ i : Fin (n + 1),
            (d i : ℤ) * blockSideExp d J a i = (lcmDims d : ℤ) * ((a i : ℤ) - J) := by
          intro i
          have hmul : d i * blockStep d i = lcmDims d :=
            Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_univ i))
          have hmulZ : (d i : ℤ) * (blockStep d i : ℤ) = (lcmDims d : ℤ) := by
            exact_mod_cast hmul
          rw [blockSideExp, ← mul_assoc, hmulZ]
        simp_rw [hterm]
        rw [← Finset.mul_sum, _root_.Zygmund.DyadicFamilies.Signed.sum_exponents_eq_zero ha, mul_zero]
      calc ∏ k : Fin (∑ i, d i),
              ENNReal.ofReal ((2 : ℝ) ^ (blockSideExp d J a (finSigmaFinEquiv.symm k).1 - 1))
          = ∏ p : (i : Fin (n + 1)) × Fin (d i),
              ENNReal.ofReal ((2 : ℝ) ^ (blockSideExp d J a p.1 - 1)) :=
            Equiv.prod_comp finSigmaFinEquiv.symm
              (fun p => ENNReal.ofReal ((2 : ℝ) ^ (blockSideExp d J a p.1 - 1)))
        _ = ∏ i : Fin (n + 1), ∏ _ : Fin (d i),
              ENNReal.ofReal ((2 : ℝ) ^ (blockSideExp d J a i - 1)) := Fintype.prod_sigma _
        _ = ∏ i : Fin (n + 1),
              ENNReal.ofReal ((2 : ℝ) ^ ((d i : ℤ) * blockSideExp d J a i - (d i : ℤ))) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← ENNReal.ofReal_pow (by positivity), ← zpow_natCast, ← zpow_mul]
            congr 2
            ring
        _ = ENNReal.ofReal (∏ i : Fin (n + 1),
              (2 : ℝ) ^ ((d i : ℤ) * blockSideExp d J a i - (d i : ℤ))) :=
            (ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity).symm
        _ = ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ))) := by
            rw [_root_.Zygmund.DyadicFamilies.Signed.prod_two_zpow, Finset.sum_sub_distrib, hsum0, zero_sub,
              Nat.cast_sum]
    have hdisjC : ∀ a b : Fin (n + 1) → ℕ, a ≠ b →
        Disjoint (blockCorner d J a) (blockCorner d J b) := by
      intro a b hab
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
      rw [Set.disjoint_left]
      intro x hxa hxb
      let k := finSigmaFinEquiv (n := d) ⟨i, ⟨0, hd i⟩⟩
      have ha := Set.mem_univ_pi.1 hxa k
      have hb := Set.mem_univ_pi.1 hxb k
      simp only [k, Equiv.symm_apply_apply] at ha hb
      have hsi : (1 : ℤ) ≤ blockStep d i := by exact_mod_cast hstep i
      rcases lt_or_gt_of_ne hi with h | h
      · have hle : blockSideExp d J a i ≤ blockSideExp d J b i - 1 := by
          unfold blockSideExp
          have : (a i : ℤ) + 1 ≤ (b i : ℤ) := by omega
          nlinarith
        have h' : (2 : ℝ) ^ blockSideExp d J a i ≤ (2 : ℝ) ^ (blockSideExp d J b i - 1) :=
          (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).2 hle
        exact lt_irrefl _ (ha.2.trans_le (h'.trans hb.1))
      · have hle : blockSideExp d J b i ≤ blockSideExp d J a i - 1 := by
          unfold blockSideExp
          have : (b i : ℤ) + 1 ≤ (a i : ℤ) := by omega
          nlinarith
        have h' : (2 : ℝ) ^ blockSideExp d J b i ≤ (2 : ℝ) ^ (blockSideExp d J a i - 1) :=
          (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).2 hle
        exact lt_irrefl _ (hb.2.trans_le (h'.trans ha.1))
    have hdisj : Pairwise (Function.onFun Disjoint fun a : A => blockCorner d J a.1) :=
      fun a b hab => hdisjC a.1 b.1 fun h => hab (Subtype.ext h)
    have hcornerSub : (⋃ a : A, blockCorner d J a.1) ⊆
        setShadow rectangleIco (E : Set (Rectangle d)) := by
      refine Set.iUnion_subset fun a x hx => ?_
      have hxI : x ∈ rectangleIco (volumeOneBlockBox d J a.1) := by
        rw [_root_.Zygmund.DyadicFamilies.Signed.rectangleIco_eq_univ_pi]
        exact Set.pi_mono (fun k _ => Set.Ico_subset_Ico_left (zpow_pos zero_lt_two _).le) hx
      unfold setShadow
      exact Set.mem_iUnion.2 ⟨⟨volumeOneBlockBox d J a.1, Finset.mem_coe.2
        (Finset.mem_image_of_mem (fun a : A => volumeOneBlockBox d J a.1)
          (Finset.mem_univ a))⟩, hxI⟩
    have hlowE : ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) *
        (((n + 1) * J + n).choose n : ℝ)) ≤
          volume (setShadow rectangleIco (E : Set (Rectangle d))) :=
      calc ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) *
            (((n + 1) * J + n).choose n : ℝ))
          = ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ))) *
              (((n + 1) * J + n).choose n : ℝ≥0∞) := by
            rw [ENNReal.ofReal_mul (zpow_nonneg zero_le_two _), ENNReal.ofReal_natCast]
        _ = ∑ _ : A, ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ))) := by
            rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_comm]
        _ = ∑ a : A, volume (blockCorner d J a.1) :=
            Finset.sum_congr rfl fun a _ => (hvolC a.1 a.2).symm
        _ = volume (⋃ a : A, blockCorner d J a.1) :=
            ((measure_iUnion hdisj fun _ =>
              MeasurableSet.univ_pi fun _ => measurableSet_Ico).trans (tsum_fintype _)).symm
        _ ≤ _ := measure_mono hcornerSub
    have hchain : (2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) * (((n + 1) * J + n).choose n : ℝ) ≤
        max K 1 * (F.card : ℝ) := by
      have hmulF : ENNReal.ofReal (max K 1) *
          volume (setShadow rectangleIco (F : Set (Rectangle d))) ≤
          ENNReal.ofReal (max K 1) * (F.card : ℝ≥0∞) := by
        gcongr
        exact volume_setShadow_le_card hFvol
      have h := hlowE.trans (hhalo.trans hmulF)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hK1.le,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK1.le (Nat.cast_nonneg _))] at h
      exact h
    have hch : (J : ℝ) ^ n / n.factorial ≤ (((n + 1) * J + n).choose n : ℝ) := by
      have hc' := Nat.pow_le_choose (α := ℝ) n ((n + 1) * J + n)
      have hsub : (n + 1) * J + n + 1 - n = (n + 1) * J + 1 :=
        Nat.sub_eq_of_eq_add (by ring)
      rw [hsub] at hc'
      refine le_trans ?_ hc'
      gcongr
      nlinarith
    have hFcardN : F.card ≤ ((n + 1) * J + n).choose n := by
      exact (Finset.card_le_card hFE).trans hEcard
    have hchooseN : ((n + 1) * J + n).choose n ≤ ((n + 1) * J + n) ^ n := by
      exact Nat.choose_le_pow _ n
    have hNle : (n + 1) * J + n ≤ (2 * n + 1) * J := by
      nlinarith [hJ, Nat.zero_le n]
    have hcardR : (F.card : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ n * (J : ℝ) ^ n := by
      have h1 : F.card ≤ ((2 * n + 1) * J) ^ n :=
        hFcardN.trans (hchooseN.trans (Nat.pow_le_pow_left hNle n))
      rw [← mul_pow]
      exact_mod_cast h1
    refine ⟨F, fun R hR => ?_, hsparse, ?_, ?_, ?_, hvolB⟩
    · obtain ⟨a, rfl⟩ := hmemE R (hFE hR)
      exact ⟨(⟨a.1, a.2⟩ : {a : Fin (n + 1) → ℕ // ∑ i, a i = (n + 1) * J}), rfl⟩
    · have h1 : (2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) * ((J : ℝ) ^ n / n.factorial) ≤
          max K 1 * (F.card : ℝ) :=
        (mul_le_mul_of_nonneg_left hch hs0.le).trans hchain
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hfact hK1)]
      calc (2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) * (J : ℝ) ^ n
          = (2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) * ((J : ℝ) ^ n / n.factorial) *
              n.factorial := by
            rw [mul_assoc, div_mul_cancel₀ _ hfact.ne']
        _ ≤ max K 1 * (F.card : ℝ) * n.factorial := mul_le_mul_of_nonneg_right h1 hfact.le
        _ = (F.card : ℝ) * (n.factorial * max K 1) := by ring
    · refine (volume_setShadow_le_card hFvol).trans ?_
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hcardR
    · intro x hx
      have hx' : ∀ R ∈ F, x ∈ rectangleIco R := by
        intro R hR
        obtain ⟨a, rfl⟩ := hmemE R (hFE hR)
        exact hBI a hx
      have hterm : ∀ R : (F : Set (Rectangle d)),
          (rectangleIco R.1).indicator (fun _ => (1 : ℝ≥0∞)) x = 1 :=
        fun R => Set.indicator_of_mem (hx' R.1 (Finset.mem_coe.1 R.2)) _
      simp only [setOverlap, hterm]
      rw [Finset.tsum_subtype' F (fun _ => (1 : ℝ≥0∞))]
      simp

end Zygmund.Sharpness
