module

public import Zygmund.Specification.DependentSideExamples
import Zygmund.Proofs.MainBounds
import Zygmund.Proofs.DependentSides.ProjectionExclusions
import Zygmund.Proofs.ReverseCountProduct
import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds
import Zygmund.Continuous.Monomial
import Zygmund.Endpoint.SliceInjectivity
import Mathlib.Tactic

/-! # Reciprocal pairs of dyadic sides -/

namespace Zygmund.Proofs
open Zygmund.Specification MeasureTheory _root_.Zygmund.Specification.LabelCounts
open scoped Classical BigOperators ENNReal

private abbrev dims : Fin 4 → ℕ := fun _ => 1

private theorem reciprocal_excludes (D : ∀ _ : Fin 4, HalfOpenGrid 1)
    (P N : Set (Fin 4)) (hP : ((0 : Fin 4) ∈ P ∧ (1 : Fin 4) ∈ P) ∨
      ((2 : Fin 4) ∈ P ∧ (3 : Fin 4) ∈ P)) :
    ExcludesContainmentPattern (dyadicScaleRectangles (d := dims) D reciprocalPairDyadicSideLengths) P N := by
  rintro ⟨I, ⟨_, ⟨u, rfl⟩, hI⟩, J, ⟨_, ⟨v, rfl⟩, hJ⟩, -, hp, -⟩
  have hstrict (i : Fin 4) (hi : i ∈ P) :
      (![u.1, -u.1, u.2, -u.2] : Fin 4 → ℤ) i <
      (![v.1, -v.1, v.2, -v.2] : Fin 4 → ℤ) i :=
    (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1
      (Zygmund.DyadicFamilies.Continuous.side_lt_of_ssubset
        ((D i).side_length _ _ (hI i)) ((D i).side_length _ _ (hJ i))
        (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 (hp i hi)))
  rcases hP with h | h
  · have h0 := hstrict 0 h.1
    have h1 := hstrict 1 h.2
    change u.1 < v.1 at h0
    change -u.1 < -v.1 at h1
    omega
  · have h0 := hstrict 2 h.1
    have h1 := hstrict 3 h.2
    change u.2 < v.2 at h0
    change -u.2 < -v.2 at h1
    omega

private theorem reciprocalProjection (D : ∀ _ : Fin 4, HalfOpenGrid 1) :
    HasDyadicProjectionExclusions
      (dyadicScaleRectangles (d := dims) D reciprocalPairDyadicSideLengths) 2 := by
  intro A hA
  have htriple : ∀ A : Finset (Fin 4), A.card = 3 →
      A = {0,1,2} ∨ A = {0,1,3} ∨ A = {0,2,3} ∨ A = {1,2,3} := by decide
  rcases htriple A hA with rfl | rfl | rfl | rfl
  · exact ⟨{0,1}, {2}, by refine ⟨Set.disjoint_left.2 (fun i hi hj => by fin_cases i <;> simp_all), ?_⟩; ext i; fin_cases i <;> decide, reciprocal_excludes D _ _ (by decide)⟩
  · exact ⟨{0,1}, {3}, by refine ⟨Set.disjoint_left.2 (fun i hi hj => by fin_cases i <;> simp_all), ?_⟩; ext i; fin_cases i <;> decide, reciprocal_excludes D _ _ (by decide)⟩
  · exact ⟨{2,3}, {0}, by refine ⟨Set.disjoint_left.2 (fun i hi hj => by fin_cases i <;> simp_all), ?_⟩; ext i; fin_cases i <;> decide, reciprocal_excludes D _ _ (by decide)⟩
  · exact ⟨{2,3}, {1}, by refine ⟨Set.disjoint_left.2 (fun i hi hj => by fin_cases i <;> simp_all), ?_⟩; ext i; fin_cases i <;> decide, reciprocal_excludes D _ _ (by decide)⟩

private def reciprocalLabels {L : ℕ} (a : Fin (L + 1) × Fin (L + 1)) : Fin 4 → Fin (L + 1) :=
  ![a.1, a.1.rev, a.2, a.2.rev]

private theorem reciprocalLabelWitness (D : ∀ _ : Fin 4, HalfOpenGrid 1) (L : ℕ) :
    let E := dyadicScaleRectangles (d := dims) D reciprocalPairDyadicSideLengths
    ∃ H r, H.Nonempty ∧ AdmissiblePairwiseLabels E L H r ∧
      (∀ i, ∃ n : Fin (L + 1), (coordCubes H i).image (r i) = Finset.Iic n) ∧
      (labelImage r H).card = (L + 1) ^ 2 ∧
      (∀ u ∈ labelImage r H, ∑ i, (u i).val = 2 * L) := by
  intro E
  let offset : Fin 4 → ℤ := ![0, -(L : ℤ), 0, -(L : ℤ)]
  let scale (i : Fin 4) (a : Fin (L+1)) := (a.val : ℤ) + offset i
  choose Q hQ using fun (i : Fin 4) (a : Fin (L+1)) => (D i).covers (scale i a) 0
  have hQinj (i : Fin 4) : Function.Injective (Q i) := by
    intro a b hab
    have ha := (D i).side_length _ _ (hQ i a).1 0
    have hb := (D i).side_length _ _ (hQ i b).1 0
    rw [hab, hb] at ha
    have hEq := zpow_right_injective₀ (two_pos : (0 : ℝ) < 2) (by norm_num) ha
    apply Fin.ext
    dsimp only [scale] at hEq
    omega
  let R (a : Fin (L+1) × Fin (L+1)) : Rectangle dims :=
    fun i => Q i (reciprocalLabels a i)
  let H := Finset.univ.image R
  let r (i : Fin 4) (B : BoxIntegral.Box (Fin 1)) : Fin (L+1) :=
    if h : ∃ a, Q i a = B then h.choose else 0
  have hr (i : Fin 4) (a : Fin (L+1)) : r i (Q i a) = a := by
    have hex : ∃ v, Q i v = Q i a := ⟨a,rfl⟩
    simp only [r, dite_eq_left hex]
    exact hQinj i hex.choose_spec
  have hre (a : Fin (L+1) × Fin (L+1)) : labelVector r (R a) = reciprocalLabels a :=
    funext fun i => hr i (reciprocalLabels a i)
  have hlabel_eq : labelImage r H = Finset.univ.image reciprocalLabels := by
    dsimp [labelImage, H]
    rw [Finset.image_image]
    congr 1
    exact funext hre
  have hconcat (a : Fin (L+1) × Fin (L+1)) :
      (fun i => scale i (reciprocalLabels a i)) =
        ![(a.1.val : ℤ), -(a.1.val : ℤ), (a.2.val : ℤ), -(a.2.val : ℤ)] := by
    funext i
    fin_cases i <;> simp [scale, reciprocalLabels, offset, Fin.val_rev] <;> omega
  refine ⟨H, r, ⟨R (0,0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hI
    exact ⟨_, ⟨(a.1.val, a.2.val), (hconcat a).symm⟩, fun i => (hQ i _).1⟩
  · intro I hI J hJ
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hJ
    refine ⟨0, fun i j => ?_, fun i j => ?_⟩
    · exact (hQ i (reciprocalLabels a i)).2 j
    · exact (hQ i (reciprocalLabels b i)).2 j
  · intro i B hB C hC hsub
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hC
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hJ
    change r i (Q i (reciprocalLabels a i)) ≤ r i (Q i (reciprocalLabels b i))
    rw [hr, hr]
    have hle := Zygmund.Endpoint.cubeIco_subset_cubeIco_iff.1 hsub
    have hside := BoxIntegral.Box.le_iff_bounds.1 hle
    have ha := (D i).side_length _ _ (hQ i (reciprocalLabels a i)).1 0
    have hb := (D i).side_length _ _ (hQ i (reciprocalLabels b i)).1 0
    have hreal : (2 : ℝ) ^ scale i (reciprocalLabels a i) ≤ (2 : ℝ) ^ scale i (reciprocalLabels b i) := by
      linarith [hside.1 0, hside.2 0]
    have hInt := (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 hreal
    change (reciprocalLabels a i).val ≤ (reciprocalLabels b i).val
    dsimp only [scale] at hInt
    omega
  · intro i
    refine ⟨Fin.last L, ?_⟩
    ext t
    refine ⟨fun _ => Finset.mem_Iic.2 (Fin.le_last _), fun _ => ?_⟩
    have hsurj : ∀ i : Fin 4, ∀ t : Fin (L + 1),
        ∃ a : Fin (L+1) × Fin (L+1), reciprocalLabels a i = t := by
      intro i t
      fin_cases i
      · exact ⟨(t,0), rfl⟩
      · exact ⟨(t.rev,0), Fin.rev_rev t⟩
      · exact ⟨(0,t), rfl⟩
      · exact ⟨(0,t.rev), Fin.rev_rev t⟩
    obtain ⟨a, ha⟩ := hsurj i t
    exact Finset.mem_image.2 ⟨R a i, Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)), (congrFun (hre a) i).trans ha⟩
  · rw [hlabel_eq, Finset.card_image_of_injective]
    · simp [pow_two]
    · intro a b hab
      exact Prod.ext (congrFun hab 0) (congrFun hab 2)
  · intro u hu
    rw [hlabel_eq] at hu
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.1 hu
    simp [Fin.sum_univ_succ, reciprocalLabels, Fin.val_rev]
    omega

private theorem reciprocal_endpoint_test (D : ∀ _ : Fin 4, HalfOpenGrid 1)
    (α B : ℝ) (hB : 0 < B)
    (hE : EndpointEstimate volume rectangleIco
      (dyadicScaleRectangles (d := dims) D reciprocalPairDyadicSideLengths) α B) :
    ∀ J : ℕ, ((J : ℝ) + 1) ^ 2 ≤ 32 * B *
      Real.log (Real.exp 1 + 2 ^ (2 * J + 1)) ^ α := by
  intro J
  obtain ⟨H,r,hH,hr,hc,hcard,hsum⟩ := reciprocalLabelWitness D J
  obtain ⟨base, _, hm, hp, hfin, F, hdis, hF⟩ :=
    _root_.Zygmund.Statements.dyadicProductTest (fun _ => Nat.zero_lt_one) D reciprocalPairDyadicSideLengths J H r hH hr hc
  let A : Set (Point dims) := {x | ∀ i, (fun j => x (finSigmaFinEquiv (n := dims) ⟨i,j⟩)) ∈ base i}
  let f : Point dims → ℝ := A.indicator (fun _ => 1)
  let lam : ℝ := ((2 : ℝ) ^ (2 * J + 1))⁻¹
  have hlam : 0 < lam := by positivity
  have hthresh : ENNReal.ofReal lam < ((2 : ℝ≥0∞) ^ (2 * J))⁻¹ := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact inv_lt_inv₀ (by positivity) (by positivity) |>.2 (by rw [pow_succ]; linarith [pow_pos (two_pos : (0 : ℝ) < 2) (2*J)])
  let G := dyadicScaleRectangles (d := dims) D reciprocalPairDyadicSideLengths
  let region := {x | ENNReal.ofReal lam < setAverageMaximal volume rectangleIco G f x}
  have hregions : ∀ u ∈ labelImage r H, F u ⊆ region := by
    intro u hu x hx
    have h := (hF u hu).2.2 x hx
    rw [hsum u hu] at h
    exact hthresh.trans_le h
  have hσ : ∑ u ∈ labelImage r H, volume (F u) ≤ volume region := by
    rw [← measure_biUnion_finset hdis (fun i hi => (hF i hi).1)]
    exact measure_mono (Set.iUnion₂_subset hregions)
  have hmain : ENNReal.ofReal (((J : ℝ)+1)^2 * (2:ℝ) ^ (2*J) / 16) * volume A ≤ volume region := by
    apply le_trans _ hσ
    calc
      _ = ∑ _u ∈ labelImage r H, (2 : ℝ≥0∞) ^ (2*J) * volume A / 2 ^ (4 : ℕ) := by
        have hn : (((J : ℝ) + 1) ^ 2) = ((↑((J + 1) ^ 2) : ℕ) : ℝ) := by push_cast; rfl
        rw [hn, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
        simp only [Finset.sum_const, hcard, nsmul_eq_mul]
        norm_num
        simp only [div_eq_mul_inv]
        ring
      _ ≤ _ := Finset.sum_le_sum fun u hu => by rw [← hsum u hu]; exact (hF u hu).2.1
  have hloc : LocallyIntegrable f volume := (locallyIntegrable_const 1).indicator hm
  let L := Real.log (Real.exp 1 + (2 : ℝ) ^ (2*J+1)) ^ α
  have hL : 0 ≤ L := Real.rpow_nonneg
    ((zero_le_one : (0 : ℝ) ≤ 1).trans (Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity))) _
  have hfun : (fun x => ENNReal.ofReal (logPowerOrlicz α (|f x| / lam))) =
      A.indicator fun _ => ENNReal.ofReal ((2 : ℝ) ^ (2*J+1) * L) := by
    funext x
    by_cases hx : x ∈ A <;> simp [logPowerOrlicz, f, lam, L, hx]
  have hup := hE f hloc lam hlam
  change volume region ≤ ENNReal.ofReal B * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz α (|f x| / lam)) at hup
  rw [hfun, lintegral_indicator_const hm] at hup
  have hcanc : ENNReal.ofReal (((J : ℝ)+1)^2 * (2:ℝ) ^ (2*J) / 16) ≤
      ENNReal.ofReal B * ENNReal.ofReal ((2 : ℝ) ^ (2*J+1) * L) := by
    have hl := hmain.trans hup
    rw [← mul_assoc] at hl
    exact (ENNReal.mul_le_mul_iff_left hp.ne' hfin.ne).1 hl
  rw [← ENNReal.ofReal_mul hB.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcanc
  rw [pow_succ (2 : ℝ) (2*J)] at hcanc
  exact (le_of_mul_le_mul_right (by nlinarith : ((J : ℝ)+1)^2 * (2:ℝ) ^ (2*J) ≤
    (32 * B * L) * (2:ℝ) ^ (2*J)) (pow_pos (by norm_num) _))

private theorem reciprocalEndpointLower (D : ∀ _ : Fin 4, HalfOpenGrid 1) :
    EndpointPowerLowerBound volume rectangleIco (dyadicScaleRectangles (d := dims) D reciprocalPairDyadicSideLengths) 2 := by
  intro α B hα hB hE
  have htest := reciprocal_endpoint_test D α B hB hE
  by_contra! hα'
  have hbound (J : ℕ) : ((J : ℝ)+1) ^ (2 - α) ≤ 32 * B * 4 ^ α := by
    have hh : Real.log (Real.exp 1 + (2 : ℝ) ^ (2*J+1)) ≤ 4 * ((J : ℝ)+1) := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h₁ : (1 : ℝ) ≤ 2 ^ (2*J+1) := one_le_pow₀ one_le_two
      have h₂ : Real.exp 1 + (2 : ℝ) ^ (2*J+1) ≤ 2 ^ (2*J+3) := by
        rw [show 2*J+3 = (2*J+1)+2 by omega, pow_add (2 : ℝ) (2*J+1) 2]
        norm_num
        linarith
      calc
        _ ≤ Real.log ((2 : ℝ) ^ (2*J+3)) := Real.log_le_log (by positivity) h₂
        _ = ((2*J+3 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
        _ ≤ ((2*J+3 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left
          (by linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]) (by positivity)
        _ ≤ _ := by push_cast; linarith
    have hlog := (zero_le_one : (0 : ℝ) ≤ 1).trans
      (Zygmund.DyadicFamilies.Signed.one_le_log_exp_add (by positivity : 0 ≤ (2 : ℝ) ^ (2*J+1)))
    have huv := (htest J).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog hh hα)
      (mul_nonneg (by norm_num) hB.le))
    rw [Real.mul_rpow (by norm_num) (by positivity)] at huv
    rw [Real.rpow_sub (by positivity), Real.rpow_two, div_le_iff₀ (by positivity)]
    convert huv using 1
    ring
  have hlim := (tendsto_rpow_atTop (sub_pos.2 hα')).comp
    (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  obtain ⟨J, hJ⟩ := (hlim.eventually_gt_atTop (32 * B * 4 ^ α)).exists
  exact (hbound J).not_gt hJ

public theorem reciprocalPairEndpoint : ReciprocalPairEndpoint := by
  obtain ⟨C, hC, h⟩ := signedDyadicMaximalEstimateAndSharpness.mixedEndpoint 4 4 (by decide) 2 1 one_lt_two
  refine ⟨C, hC, fun D => ⟨reciprocal_excludes D _ _ (by decide),
    reciprocal_excludes D _ _ (by decide), reciprocal_excludes D _ _ (by decide),
    reciprocal_excludes D _ _ (by decide), reciprocalProjection D, ?_, reciprocalEndpointLower D⟩⟩
  let E := dyadicScaleRectangles (d := dims) D reciprocalPairDyadicSideLengths
  have hgrid : E ⊆ halfOpenGridRectangles D := by
    rintro R ⟨u, _, hu⟩ i
    exact ⟨u i, hu i⟩
  let P : Set (Fin 4) := {0,1}
  have hmix : WeaklyIncomparableWithMixedSigns E P :=
    ⟨⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩, reciprocal_excludes D _ _ (by decide)⟩
  have hw : HasRectangularWeightBound 2 1 (fun _ : Point dims => 1) := by
    refine ⟨⟨Zygmund.Weighted.isWeight_one.2, ae_of_all _ (fun _ => zero_lt_one)⟩, ?_⟩
    unfold ApBound
    rw [rectangularCharacteristic_eq_library]
    exact Zygmund.DyadicFamilies.HalfOpen.rectangularCharacteristic_one_le_ofReal_one
  have h' := h dims (fun _ => Nat.zero_lt_one) (by decide) (fun _ => 1) hw D E hgrid P hmix
  have heq : weightedMeasure (fun _ : Point dims => 1) = volume := Zygmund.Weighted.weightedMeasure_one
  rw [heq] at h'
  norm_num at h'
  exact h'

end Zygmund.Proofs
