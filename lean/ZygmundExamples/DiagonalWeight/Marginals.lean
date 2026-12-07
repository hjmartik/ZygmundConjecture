module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! The interval calculation for the diagonal singularity and failure of the
normalized joint density to be dominated by the marginals on the unit square. -/

open MeasureTheory Set intervalIntegral
open scoped ENNReal

namespace Zygmund.Examples.DiagonalWeight

@[expose] public section

private theorem positivePowerLIntegral (δ R : ℝ) (hδ : δ < 1) (hR : 0 < R) :
    (∫⁻ x in Ioc (0 : ℝ) R, ENNReal.ofReal (x ^ (-δ))) =
      ENNReal.ofReal (R ^ (1 - δ) / (1 - δ)) := by
  have h := intervalIntegrable_rpow' (a := (0 : ℝ)) (b := R) (r := -δ) (by linarith)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1 h
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] (fun x : ℝ => x ^ (-δ)) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Real.rpow_nonneg hx.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le hR.le,
    integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -δ)), Real.zero_rpow (by linarith : -δ + 1 ≠ 0),
    sub_zero, add_comm (-δ) 1, ← sub_eq_add_neg]

/-- The integral of the power singularity over an interval centred at the origin. -/
theorem absPowerLIntegral (δ R : ℝ) (hδ : δ < 1) (hR : 0 < R) :
    (∫⁻ x in Icc (-R) R, ENNReal.ofReal (|x| ^ (-δ))) =
      ENNReal.ofReal (2 * R ^ (1 - δ) / (1 - δ)) := by
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (|x| ^ (-δ))
  change (∫⁻ x in Icc (-R) R, f x) = _
  have hsplit : Ioc (-R) (0 : ℝ) ∪ Ioc 0 R = Ioc (-R) R := by
    ext x
    simp only [mem_union, mem_Ioc]
    constructor
    · rintro (⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩) <;> constructor <;> linarith
    · intro hx
      by_cases h0 : x ≤ 0
      · exact Or.inl ⟨hx.1, h0⟩
      · exact Or.inr ⟨lt_of_not_ge h0, hx.2⟩
  have hdisj : Disjoint (Ioc (-R) (0 : ℝ)) (Ioc 0 R) := by
    rw [Set.disjoint_left]
    exact fun x hx hy => (not_lt_of_ge hx.2) hy.1
  have hpos : (∫⁻ x in Ioc (0 : ℝ) R, f x) = ENNReal.ofReal (R ^ (1 - δ) / (1 - δ)) := by
    rw [← positivePowerLIntegral δ R hδ hR]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp [f, abs_of_pos hx.1]
  have hneg : (∫⁻ x in Ioc (-R) (0 : ℝ), f x) = ∫⁻ x in Ioc (0 : ℝ) R, f x := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Ico (0 : ℝ) R = Ioc (-R) 0 := by
      ext x
      simp only [mem_preimage, mem_Ico, mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith
    have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      measurableEmbedding_neg f (Ico (0 : ℝ) R)
    rw [hpre, restrict_Ico_eq_restrict_Ioc] at hn
    simpa [f] using hn
  rw [← restrict_Ioc_eq_restrict_Icc, ← hsplit, lintegral_union measurableSet_Ioc hdisj, hneg, hpos,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- An interval contained within radius `R` of the singularity has at most the centred mass. -/
theorem shiftedAbsPowerLIntegral_le (δ R t : ℝ) (hδ : δ < 1) (hR : 0 < R)
    (I : Set ℝ) (hI : ∀ x ∈ I, |x - t| ≤ R) :
    (∫⁻ x in I, ENNReal.ofReal (|x - t| ^ (-δ))) ≤
      ENNReal.ofReal (2 * R ^ (1 - δ) / (1 - δ)) := by
  have hincl : I ⊆ (fun x : ℝ => x + -t) ⁻¹' Icc (-R) R := by
    intro x hx
    change x + -t ∈ Icc (-R) R
    rw [← sub_eq_add_neg]
    exact abs_le.mp (hI x hx)
  calc
    _ ≤ ∫⁻ x in (fun x : ℝ => x + -t) ⁻¹' Icc (-R) R, ENNReal.ofReal (|x - t| ^ (-δ)) :=
      lintegral_mono_set hincl
    _ = ∫⁻ x in Icc (-R) R, ENNReal.ofReal (|x| ^ (-δ)) := by
      simp only [sub_eq_add_neg]
      exact (measurePreserving_add_right (volume : Measure ℝ) (-t)).setLIntegral_comp_preimage_emb
        (Homeomorph.addRight (-t)).isClosedEmbedding.measurableEmbedding
        (fun x : ℝ => ENNReal.ofReal (|x| ^ (-δ))) (Icc (-R) R)
    _ = _ := absPowerLIntegral δ R hδ hR

/-- Singleton sections give the diagonal Lebesgue measure zero. -/
theorem volumePairDiagonal :
    volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  change ((volume : Measure ℝ).prod volume) {p : ℝ × ℝ | p.1 = p.2} = 0
  rw [Measure.prod_apply hmeas]
  have heq (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
    ext y
    simp [eq_comm]
  simp [heq]

/-- The absolute difference to the power `-δ`, with the real-power convention at zero. -/
noncomputable def rawDiagonalWeight (δ : ℝ) (x : ℝ × ℝ) : ℝ :=
  |x.1 - x.2| ^ (-δ)

theorem measurable_rawDiagonalWeight (δ : ℝ) : Measurable (rawDiagonalWeight δ) :=
  ((continuous_fst.sub continuous_snd).abs.measurable).pow_const _

/-- Each superlevel set of the singular density in the unit square has positive measure. -/
theorem diagonalPower_essentiallyUnboundedOnUnitSquare {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    0 < volume {p ∈ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) | C < rawDiagonalWeight δ p} := by
  let a := max 2 (C + 1)
  have ha : 1 < a := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  have hCa : C < a := (lt_add_one C).trans_le (le_max_right _ _)
  let r := a ^ (-δ⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos (zero_lt_one.trans ha) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg ha (neg_neg_of_pos (inv_pos.2 hδ))
  have hra : r ^ (-δ) = a := by
    dsimp [r]
    rw [← Real.rpow_mul (zero_lt_one.trans ha).le]
    have he : -δ⁻¹ * -δ = 1 := by field_simp
    rw [he, Real.rpow_one]
  let U := Ioo (0 : ℝ) (r / 2) ×ˢ Ioo (r / 2) r
  have hvol : 0 < volume U := by
    change 0 < ((volume : Measure ℝ).prod volume) U
    rw [show U = Ioo 0 (r / 2) ×ˢ Ioo (r / 2) r from rfl,
      Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact pos_iff_ne_zero.2 (mul_ne_zero (ENNReal.ofReal_pos.2 (by linarith)).ne'
      (ENNReal.ofReal_pos.2 (by linarith)).ne')
  refine hvol.trans_le (measure_mono ?_)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  refine ⟨⟨⟨hx.1.le, by linarith [hx.2]⟩, ⟨by linarith [hy.1], hy.2.trans hr1⟩⟩, ?_⟩
  simp only [rawDiagonalWeight]
  rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hx.2.trans hy.1))]
  exact hCa.trans (hra ▸ Real.rpow_lt_rpow_of_neg (by linarith [hx.2, hy.1]) (by linarith [hx.1, hy.2])
    (neg_lt_zero.2 hδ))

/-- The unnormalized marginal density in either coordinate of the unit square. -/
noncomputable def diagonalUnitMarginal (δ t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ico (0 : ℝ) 1, ENNReal.ofReal (|x - t| ^ (-δ))

theorem diagonalUnitMarginal_bounds {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (ht : t ∈ Ico (0 : ℝ) 1) :
    1 ≤ diagonalUnitMarginal δ t ∧ diagonalUnitMarginal δ t ≤ ENNReal.ofReal (2 / (1 - δ)) := by
  have hd (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) : |x - t| ≤ 1 :=
    abs_le.2 ⟨by linarith [hx.1, ht.2], by linarith [hx.2, ht.1]⟩
  constructor
  · have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := ae_iff.2 (by simp)
    have hle : (∫⁻ _ in Ico (0 : ℝ) 1, (1 : ℝ≥0∞)) ≤ diagonalUnitMarginal δ t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ico (a := (0 : ℝ)) (b := 1)),
        ae_restrict_of_ae hne (s := Ico (0 : ℝ) 1)] with x hx hne
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos (abs_pos.2 (sub_ne_zero.2 hne)) (hd x hx) (neg_nonpos.2 hδ.le)
    simpa [setLIntegral_const, Real.volume_Ico] using hle
  · simpa only [diagonalUnitMarginal, Real.one_rpow, mul_one] using
      shiftedAbsPowerLIntegral_le δ 1 t hδ1 one_pos (Ico 0 1) hd

/-- The total mass of the unit square. -/
noncomputable def diagonalUnitMass (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, ENNReal.ofReal (rawDiagonalWeight δ p)

theorem diagonalUnitMass_bounds {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ diagonalUnitMass δ ∧ diagonalUnitMass δ ≤ ENNReal.ofReal (2 / (1 - δ)) := by
  let I := Ico (0 : ℝ) 1
  have hI : volume I = 1 := by simp [I, Real.volume_Ico]
  have hEq : diagonalUnitMass δ = ∫⁻ x in I, diagonalUnitMarginal δ x := by
    change (∫⁻ p in I ×ˢ I, ENNReal.ofReal (rawDiagonalWeight δ p) ∂(volume : Measure ℝ).prod volume) = _
    rw [setLIntegral_prod _ (measurable_rawDiagonalWeight δ).ennreal_ofReal.aemeasurable]
    apply lintegral_congr
    intro x
    unfold diagonalUnitMarginal
    exact lintegral_congr fun y => by simp only [rawDiagonalWeight, abs_sub_comm x y]
  rw [hEq]
  have hle := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
  constructor
  · have h := lintegral_mono_ae (hle.mono fun x hx => (diagonalUnitMarginal_bounds hδ hδ1 hx).1)
    rwa [setLIntegral_const, hI, mul_one] at h
  · have h := lintegral_mono_ae (hle.mono fun x hx => (diagonalUnitMarginal_bounds hδ hδ1 hx).2)
    rwa [setLIntegral_const, hI, mul_one] at h

/-- On the fixed unit square the normalized joint density exceeds any
nonnegative multiple of the product of its normalized marginals on a set of positive measure. -/
theorem normalizedDiagonalWeight_essentiallyUndominated {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {C : ℝ} (hC : 0 ≤ C) :
    let Z := (diagonalUnitMass δ).toReal
    0 < volume {p ∈ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) |
      C * ((diagonalUnitMarginal δ p.1).toReal / Z * ((diagonalUnitMarginal δ p.2).toReal / Z)) <
        rawDiagonalWeight δ p / Z} := by
  intro Z
  let M := 2 / (1 - δ)
  have hM : 0 ≤ M := div_nonneg two_pos.le (sub_pos.2 hδ1).le
  obtain ⟨hZlo, hZhi⟩ := diagonalUnitMass_bounds hδ hδ1
  have hZfin : diagonalUnitMass δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hZhi
  have hZ1 : 1 ≤ Z := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hZfin hZlo
  have hZ : 0 < Z := zero_lt_one.trans_le hZ1
  refine (diagonalPower_essentiallyUnboundedOnUnitSquare hδ (C * (M * M) / Z)).trans_le (measure_mono ?_)
  intro p hp
  obtain ⟨hp, hlt⟩ := hp
  refine ⟨hp, ?_⟩
  let m₁ := (diagonalUnitMarginal δ p.1).toReal
  let m₂ := (diagonalUnitMarginal δ p.2).toReal
  have hm₁ : m₁ ≤ M :=
    ENNReal.toReal_le_of_le_ofReal hM (diagonalUnitMarginal_bounds hδ hδ1 hp.1).2
  have hm₂ : m₂ ≤ M :=
    ENNReal.toReal_le_of_le_ofReal hM (diagonalUnitMarginal_bounds hδ hδ1 hp.2).2
  have hm : m₁ * m₂ ≤ M * M := mul_le_mul hm₁ hm₂ ENNReal.toReal_nonneg hM
  change C * (m₁ / Z * (m₂ / Z)) < rawDiagonalWeight δ p / Z
  calc
    C * (m₁ / Z * (m₂ / Z)) = C * (m₁ * m₂) / (Z * Z) := by ring
    _ ≤ C * (M * M) / (Z * Z) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hC) (mul_pos hZ hZ).le
    _ < (rawDiagonalWeight δ p * Z) / (Z * Z) :=
      (div_lt_div_iff_of_pos_right (mul_pos hZ hZ)).2 ((div_lt_iff₀ hZ).1 hlt)
    _ = rawDiagonalWeight δ p / Z := by field_simp

/-- The same density with value one on the diagonal. -/
noncomputable def diagonalWeight (δ : ℝ) (x : ℝ × ℝ) : ℝ :=
  if x.1 = x.2 then 1 else rawDiagonalWeight δ x

theorem diagonalWeight_pos (δ : ℝ) (x : ℝ × ℝ) : 0 < diagonalWeight δ x := by
  unfold diagonalWeight
  split_ifs with h
  · exact one_pos
  · exact Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 h)) _

theorem measurable_diagonalWeight (δ : ℝ) : Measurable (diagonalWeight δ) :=
  measurable_const.ite (isClosed_eq continuous_fst continuous_snd).measurableSet
    (measurable_rawDiagonalWeight δ)

theorem diagonalWeight_ae_eq_raw (δ : ℝ) :
    diagonalWeight δ =ᵐ[volume] rawDiagonalWeight δ := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 volumePairDiagonal] with x hx
  simp only [diagonalWeight, ite_eq_right hx]

/-- Changing the value on the diagonal preserves the mass of the square. -/
theorem diagonalUnitMass_positiveRepresentative (δ : ℝ) :
    (∫⁻ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, ENNReal.ofReal (diagonalWeight δ p)) =
      diagonalUnitMass δ :=
  lintegral_congr_ae ((ae_restrict_of_ae (diagonalWeight_ae_eq_raw δ)).mono
    fun _ h => congrArg ENNReal.ofReal h)

/-- Changing the value on the diagonal also preserves both marginals, since
each one-dimensional section of the diagonal is a singleton. -/
theorem diagonalUnitMarginal_positiveRepresentative (δ t : ℝ) :
    (∫⁻ x in Ico (0 : ℝ) 1, ENNReal.ofReal (diagonalWeight δ (x, t))) =
      diagonalUnitMarginal δ t := by
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := ae_iff.2 (by simp)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hne (s := Ico (0 : ℝ) 1)] with x hx
  simp [diagonalWeight, rawDiagonalWeight, hx]

theorem diagonalUnitMarginal_positiveRepresentative_other (δ t : ℝ) :
    (∫⁻ x in Ico (0 : ℝ) 1, ENNReal.ofReal (diagonalWeight δ (t, x))) =
      diagonalUnitMarginal δ t := by
  have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t := ae_iff.2 (by simp)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hne (s := Ico (0 : ℝ) 1)] with x hx
  simp [diagonalWeight, rawDiagonalWeight, Ne.symm hx, abs_sub_comm t x]

/-- The positive representative gives the same failure of domination on the
fixed unit square. Both normalized marginals use the mass of that square. -/
theorem normalizedPositiveDiagonalWeight_essentiallyUndominated {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) {C : ℝ} (hC : 0 ≤ C) :
    let Z := (∫⁻ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
      ENNReal.ofReal (diagonalWeight δ p)).toReal
    let M₁ := fun t => (∫⁻ x in Ico (0 : ℝ) 1, ENNReal.ofReal (diagonalWeight δ (t, x))).toReal
    let M₂ := fun t => (∫⁻ x in Ico (0 : ℝ) 1, ENNReal.ofReal (diagonalWeight δ (x, t))).toReal
    0 < volume {p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 |
      C * (M₁ p.1 / Z * (M₂ p.2 / Z)) < diagonalWeight δ p / Z} := by
  simp only [diagonalUnitMass_positiveRepresentative, diagonalUnitMarginal_positiveRepresentative,
    diagonalUnitMarginal_positiveRepresentative_other]
  have hset :
      {p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 |
        C * ((diagonalUnitMarginal δ p.1).toReal / (diagonalUnitMass δ).toReal *
          ((diagonalUnitMarginal δ p.2).toReal / (diagonalUnitMass δ).toReal)) <
          diagonalWeight δ p / (diagonalUnitMass δ).toReal} =ᵐ[volume]
      {p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 |
        C * ((diagonalUnitMarginal δ p.1).toReal / (diagonalUnitMass δ).toReal *
          ((diagonalUnitMarginal δ p.2).toReal / (diagonalUnitMass δ).toReal)) <
          rawDiagonalWeight δ p / (diagonalUnitMass δ).toReal} :=
    (diagonalWeight_ae_eq_raw δ).mono fun p hp => by simp only [mem_ofPred_eq, hp]
  rw [measure_congr hset]
  exact normalizedDiagonalWeight_essentiallyUndominated hδ hδ1 hC

end
end Zygmund.Examples.DiagonalWeight
