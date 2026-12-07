module

public import Zygmund.FixedFamily.Weighted.PrescribedOrderAndMoments
public import Zygmund.FixedFamily.HalfOpen.StrongConverse

namespace Zygmund.HalfOpen.FixedFamily

/-- The strong bound deduced from a single sparse overlap moment. -/
public theorem singleMomentStrong : SingleMomentStrong := by
  open MeasureTheory Set Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
    Zygmund.DyadicFamilies.FixedFamily in
  open scoped ENNReal in
  intro m d μ _ S E hEcov hE p hp K A hK hA hhalo hmom
  have hp0 : 0 < p := by linarith
  have h1p : 0 ≤ 1 / p := by positivity
  set q := p / (p - 1) with hq_def
  have hq1 : 1 ≤ q := by
    rw [hq_def, one_le_div (by linarith)]
    linarith
  have hq0 : 0 < q := by linarith
  have hp2q : 1 < 2 * q := by linarith
  have hp2q0 : 0 < 2 * q := by linarith
  set Φ := ENNReal.ofReal (4 * A) with hΦ_def
  have hΦ : Φ ≠ 0 := by
    rw [hΦ_def]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  -- Step 1: Single-exponent coefficient inequality (the coefficient estimate from sparse overlap) with constant `4 * A`.
  have hcoef : ∀ Gf : Finset (Rectangle d), (↑Gf : Set (Rectangle d)) ⊆ E →
      SetSparse μ S (1 / 2) ↑Gf → ∀ c : Rectangle d → ℝ, (∀ R, 0 ≤ c R) →
        eLpNorm (fun x => ∑ R ∈ Gf, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x)
            (ENNReal.ofReal q) μ ≤
          Φ * (∑ R ∈ Gf, ENNReal.ofReal (c R ^ q) * μ (S R)) ^ (1 / q) := by
    intro Gf hGfE hsp c hc
    -- Discard null rectangles and restrict `μ` to the shadow of the remaining family.
    set Tp := Gf.filter (fun R => μ (S R) ≠ 0) with hTp
    have hTpGf : Tp ⊆ Gf := Finset.filter_subset _ _
    have hSm : ∀ R ∈ Gf, MeasurableSet (S R) := fun R hR => (hE R (hGfE hR)).1
    have hSfin : ∀ R ∈ Gf, μ (S R) ≠ ⊤ := fun R hR => (hE R (hGfE hR)).2
    have hsumRHS : ∑ R ∈ Gf, ENNReal.ofReal (c R ^ q) * μ (S R) =
        ∑ R ∈ Tp, ENNReal.ofReal (c R ^ q) * μ (S R) :=
      (Finset.sum_filter_of_ne fun R _ h => right_ne_zero_of_mul h).symm
    have hN : μ (⋃ R ∈ Gf.filter (fun R => μ (S R) = 0), S R) = 0 :=
      (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun R hR => (Finset.mem_filter.1 hR).2
    have hae : (fun x => ∑ R ∈ Gf, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x) =ᵐ[μ]
        fun x => ∑ R ∈ Tp, ENNReal.ofReal (c R) * (S R).indicator (fun _ => 1) x := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with x hx
      refine (Finset.sum_filter_of_ne fun R hR h => ?_).symm
      intro h0
      have hxR : x ∈ S R := by
        by_contra hxR; simp [indicator_of_notMem hxR] at h
      exact hx (mem_biUnion (Finset.mem_filter.2 ⟨hR, h0⟩) hxR)
    rw [eLpNorm_congr_ae hae, hsumRHS]
    set U := ⋃ R ∈ Tp, S R with hU
    have hUfin : μ U ≠ ⊤ :=
      ((measure_biUnion_finset_le Tp S).trans_lt
        (ENNReal.sum_lt_top.2 fun R hR => (hSfin R (hTpGf hR)).lt_top)).ne
    have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.2 hUfin
    have hSU : ∀ R ∈ Tp, S R ⊆ U := fun R hR => subset_biUnion_of_mem (u := S) hR
    have hrestrict : ∀ R ∈ Tp, μ.restrict U (S R) = μ (S R) := fun R hR => by
      rw [Measure.restrict_apply (hSm R (hTpGf hR)), inter_eq_left.2 (hSU R hR)]
    set H := fun x => ∑ R ∈ Tp, ENNReal.ofReal (c R) * (S R).indicator (fun _ => (1 : ℝ≥0∞)) x
      with hH_def
    have hHm : Measurable H :=
      Finset.measurable_sum Tp fun R hR => measurable_const.mul
        (measurable_const.indicator (hSm R (hTpGf hR)))
    have hsupp : Function.support H ⊆ U := by
      intro x hx
      obtain ⟨R, hR, hxR⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      have : x ∈ S R := by
        by_contra hxR'; simp [indicator_of_notMem hxR'] at hxR
      exact mem_biUnion hR this
    rw [← eLpNorm_restrict_eq_of_support_subset hHm.aestronglyMeasurable hsupp]
    set ν := μ.restrict U with hν_def
    have hmom' : ∀ T' ⊆ Tp,
        eLpNorm (setOverlap S ↑T') (ENNReal.ofReal (2 * q)) ν ≤
          ENNReal.ofReal A * ν (setShadow S ↑T') ^ (1 / (2 * q)) := by
      intro T' hT'
      have hT'Gf : (↑T' : Set (Rectangle d)) ⊆ ↑Gf := by
        exact_mod_cast hT'.trans hTpGf
      have hshU : setShadow S ↑T' ⊆ U := by
        rw [setShadow_eq_biUnion]
        exact biUnion_subset_biUnion_left fun R hR => hT' hR
      have hshm : MeasurableSet (setShadow S ↑T') := by
        rw [setShadow_eq_biUnion]
        exact Finset.measurableSet_biUnion T' fun R hR => hSm R (hTpGf (hT' hR))
      rw [hν_def, Measure.restrict_apply hshm, inter_eq_left.2 hshU]
      refine le_trans (eLpNorm_mono_measure _ Measure.restrict_le_self) ?_
      exact hmom ↑T' (hT'Gf.trans hGfE) T'.finite_toSet (hsp.mono hT'Gf)
    have hpos' : ∀ R ∈ Tp, ν (S R) ≠ 0 := fun R hR => by
      rw [hν_def, hrestrict R hR]; exact (Finset.mem_filter.1 hR).2
    -- Distribution bound with `D = 2 * A` using Minkowski and Chebyshev at exponent `2 * q`.
    set D := 2 * A with hD_def
    have hD : 0 < D := by rw [hD_def]; positivity
    set V : ℝ → ℝ≥0∞ := fun s => ∑ R ∈ Tp, (Iio (c R)).indicator (fun _ => ν (S R)) s
      with hV_def
    have hVm : Measurable V :=
      Finset.measurable_sum Tp fun R _ => measurable_const.indicator measurableSet_Iio
    have hVfin : ∀ s, V s ≠ ⊤ := by
      intro s
      refine ENNReal.sum_ne_top.2 fun R _ => ?_
      by_cases hs : s ∈ Iio (c R)
      · rw [indicator_of_mem hs]; exact measure_ne_top ν _
      · rw [indicator_of_notMem hs]; exact ENNReal.zero_ne_top
    have hV_filter : ∀ s, V s = ∑ R ∈ Tp.filter (fun R => s < c R), ν (S R) := by
      intro s
      rw [Finset.sum_filter (s := Tp) (p := fun R => s < c R)]
      simp only [hV_def, indicator_apply, mem_Iio]
    have hdist : ∀ t > 0, ν {x | ENNReal.ofReal (D * t) < H x} ≤
        V t + ENNReal.ofReal (A / D) ^ (2 * q) *
          (∫⁻ u in Ioc 0 1, V (t * u) ^ (1 / (2 * q))) ^ (2 * q) := by
      intro t ht
      set K0 : ℝ≥0∞ := ENNReal.ofReal A with hK0
      have hK0ne : K0 ≠ 0 := (ENNReal.ofReal_pos.2 hA).ne'
      set G : Point d → ℝ → ℝ≥0∞ := fun x u =>
        ∑ R ∈ Tp, (S R).indicator (fun _ => 1) x * (Iio (c R / t)).indicator 1 u with hG_def
      have hGm : Measurable (Function.uncurry G) := by
        show Measurable fun z : Point d × ℝ => ∑ R ∈ Tp,
          (S R).indicator (fun _ => (1 : ℝ≥0∞)) z.1 * (Iio (c R / t)).indicator 1 z.2
        exact Finset.measurable_sum Tp fun R hR =>
          ((measurable_const.indicator (hSm R (hTpGf hR))).comp measurable_fst).mul
            ((measurable_one.indicator measurableSet_Iio).comp measurable_snd)
      have hG_overlap : ∀ u x, G x u = setOverlap S ↑(Tp.filter (fun R => u < c R / t)) x := by
        intro u x
        rw [setOverlap_coe_finset, Finset.sum_filter]
        refine Finset.sum_congr rfl fun R _ => ?_
        by_cases hu : u < c R / t
        · simp [hu]
        · simp [hu]
      set J : Point d → ℝ≥0∞ := fun x => ∫⁻ u in Ioc 0 1, G x u with hJ_def
      have hJm : Measurable J := hGm.lintegral_prod_right'
      set Tt := Tp.filter (fun R => t < c R) with hTt
      have hHJ : ∀ x, x ∉ setShadow S ↑Tt → H x = ENNReal.ofReal t * J x := by
        intro x hx
        have hJx : J x = ∑ R ∈ Tp, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x *
            ∫⁻ u in Ioc 0 1, (Iio (c R / t)).indicator 1 u := by
          simp only [hJ_def, hG_def]
          rw [lintegral_finsetSum Tp (f := fun R u => (S R).indicator (fun _ => (1 : ℝ≥0∞)) x *
              (Iio (c R / t)).indicator 1 u) fun R _ =>
            measurable_const.mul (measurable_one.indicator measurableSet_Iio)]
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Iio)]
        rw [hH_def, hJx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R hR => ?_
        by_cases hxR : x ∈ S R
        · have hcR : c R ≤ t := by
            by_contra h
            have hlt : t < c R := not_le.1 h
            apply hx
            rw [setShadow_eq_biUnion]
            exact mem_biUnion (show R ∈ (↑Tt : Set _) by simp [hTt, hR, hlt]) hxR
          have h1 : c R / t ≤ 1 := (div_le_one ht).2 hcR
          rw [indicator_of_mem hxR, lintegral_Ioc_indicator_Iio h1, mul_one, one_mul,
            ← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ _ ht.ne']
        · simp [indicator_of_notMem hxR]
      have hsh : ν (setShadow S ↑Tt) ≤ V t := by
        rw [hV_filter]; exact measure_setShadow_coe_finset_le ν S Tt
      set Z : Set ℝ := (fun u => V (t * u)) ⁻¹' {0}ᶜ with hZ_def
      have hZm : MeasurableSet Z :=
        (measurableSet_singleton 0).compl.preimage (hVm.comp (measurable_const_mul t))
      have hGZ : ∀ x u, u ∉ Z → G x u = 0 := by
        intro x u hu
        have hV0 : V (t * u) = 0 := by simpa [hZ_def] using hu
        rw [hV_filter] at hV0
        rw [hG_overlap, setOverlap_coe_finset]
        refine Finset.sum_eq_zero fun R hR => ?_
        have hR' := Finset.mem_filter.1 hR
        exfalso
        have : ν (S R) = 0 := (Finset.sum_eq_zero_iff.1 hV0) R (Finset.mem_filter.2
          ⟨hR'.1, by rw [lt_div_iff₀ ht, mul_comm] at hR'; exact hR'.2⟩)
        exact hpos' R hR'.1 this
      have hJZ : ∀ x, J x = ∫⁻ u in Z ∩ Ioc 0 1, G x u := by
        intro x
        rw [hJ_def, ← Measure.restrict_restrict hZm, ← lintegral_indicator hZm]
        refine lintegral_congr fun u => ?_
        by_cases hu : u ∈ Z
        · rw [indicator_of_mem hu]
        · rw [indicator_of_notMem hu, hGZ x u hu]
      set r : ℝ → ℝ≥0∞ := fun u => K0 * V (t * u) ^ (1 / (2 * q)) with hr_def
      have hrm : Measurable r := measurable_const.mul
        ((hVm.comp (measurable_const_mul t)).pow_const _)
      have hr0 : ∀ᵐ u ∂(volume.restrict (Z ∩ Ioc 0 1)), r u ≠ 0 := by
        filter_upwards [ae_restrict_mem (hZm.inter measurableSet_Ioc)] with u hu
        have hVu : V (t * u) ≠ 0 := hu.1
        exact mul_ne_zero hK0ne
          (ENNReal.rpow_pos (pos_iff_ne_zero.2 hVu) (hVfin _)).ne'
      have hrtop : ∀ᵐ u ∂(volume.restrict (Z ∩ Ioc 0 1)), r u ≠ ⊤ :=
        ae_of_all _ fun u => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hVfin _))
      have hslice : ∀ᵐ u ∂(volume.restrict (Z ∩ Ioc 0 1)),
          ∫⁻ x, G x u ^ (2 * q) ∂ν ≤ r u ^ (2 * q) * 1 := by
        refine ae_of_all _ fun u => ?_
        set T' := Tp.filter (fun R => u < c R / t)
        have hT'm : Measurable (setOverlap S ↑T') := by
          have : setOverlap S ↑T' = fun x => ∑ R ∈ T', (S R).indicator (fun _ => (1 : ℝ≥0∞)) x :=
            funext (setOverlap_coe_finset S T')
          rw [this]
          exact Finset.measurable_sum T' fun R hR =>
            measurable_const.indicator (hSm R (hTpGf (Finset.mem_filter.1 hR).1))
        have hmomu := hmom' T' (Finset.filter_subset _ _)
        have h2q : (ENNReal.ofReal (2 * q)).toReal = 2 * q := ENNReal.toReal_ofReal hp2q0.le
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp2q0) ENNReal.ofReal_ne_top
          hT'm.aestronglyMeasurable, h2q] at hmomu
        simp only [eNorm_eq_self] at hmomu
        have hpow := ENNReal.rpow_le_rpow hmomu hp2q0.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp2q0.ne', ENNReal.rpow_one,
          ENNReal.mul_rpow_of_nonneg _ _ hp2q0.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp2q0.ne', ENNReal.rpow_one] at hpow
        have hshT' : ν (setShadow S ↑T') ≤ V (t * u) := by
          rw [hV_filter]
          refine (measure_setShadow_coe_finset_le ν S T').trans (le_of_eq ?_)
          congr 1
          ext R
          simp only [Finset.mem_filter, T']
          rw [lt_div_iff₀ ht, mul_comm]
        calc ∫⁻ x, G x u ^ (2 * q) ∂ν = ∫⁻ x, setOverlap S ↑T' x ^ (2 * q) ∂ν := by
              simp only [hG_overlap u]; rfl
          _ ≤ K0 ^ (2 * q) * ν (setShadow S ↑T') := hpow
          _ ≤ K0 ^ (2 * q) * V (t * u) := by gcongr
          _ = r u ^ (2 * q) * 1 := by
              rw [mul_one, hr_def, ENNReal.mul_rpow_of_nonneg _ _ hp2q0.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel hp2q0.ne', ENNReal.rpow_one]
      have hmink := lintegral_rpow_lintegral_le_of_slice (μ := ν)
        (ν := volume.restrict (Z ∩ Ioc 0 1)) hp2q hGm hrm hr0 hrtop hslice
      set I := ∫⁻ u in Ioc 0 1, V (t * u) ^ (1 / (2 * q)) with hI
      have hJint : ∫⁻ x, J x ^ (2 * q) ∂ν ≤ (K0 * I) ^ (2 * q) := by
        calc ∫⁻ x, J x ^ (2 * q) ∂ν
            = ∫⁻ x, (∫⁻ u in Z ∩ Ioc 0 1, G x u) ^ (2 * q) ∂ν := by simp only [hJZ]
          _ ≤ (∫⁻ u in Z ∩ Ioc 0 1, r u) ^ (2 * q) * 1 := hmink
          _ ≤ (∫⁻ u in Ioc 0 1, r u) ^ (2 * q) := by
              rw [mul_one]
              gcongr
              exact inter_subset_right
          _ = (K0 * I) ^ (2 * q) := by
              congr 1
              exact lintegral_const_mul K0 ((hVm.comp (measurable_const_mul t)).pow_const _)
      have hDne : ENNReal.ofReal D ^ (2 * q) ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hD) ENNReal.ofReal_ne_top).ne'
      have hDtop : ENNReal.ofReal D ^ (2 * q) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hp2q0.le ENNReal.ofReal_ne_top
      have hcheb : ν {x | ENNReal.ofReal D ≤ J x} ≤
          ENNReal.ofReal (A / D) ^ (2 * q) * I ^ (2 * q) := by
        have h1 := mul_meas_ge_le_lintegral₀ ((hJm.pow_const (2 * q)).aemeasurable (μ := ν))
          (ENNReal.ofReal D ^ (2 * q))
        have hset : {x | ENNReal.ofReal D ^ (2 * q) ≤ J x ^ (2 * q)} =
            {x | ENNReal.ofReal D ≤ J x} := by
          ext x
          exact ENNReal.rpow_le_rpow_iff hp2q0
        rw [hset] at h1
        have h2 : ν {x | ENNReal.ofReal D ≤ J x} ≤
            (K0 * I) ^ (2 * q) / ENNReal.ofReal D ^ (2 * q) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hDne) (Or.inl hDtop), mul_comm]
          exact h1.trans hJint
        refine h2.trans (le_of_eq ?_)
        rw [ENNReal.ofReal_div_of_pos hD, ENNReal.div_rpow_of_nonneg _ _ hp2q0.le,
          ENNReal.mul_rpow_of_nonneg _ _ hp2q0.le, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
      have hcont : {x | ENNReal.ofReal (D * t) < H x} ⊆
          setShadow S ↑Tt ∪ {x | ENNReal.ofReal D ≤ J x} := by
        intro x hx
        by_cases hxs : x ∈ setShadow S ↑Tt
        · exact Or.inl hxs
        · right
          have hx' : ENNReal.ofReal (D * t) < ENNReal.ofReal t * J x := by
            rw [← hHJ x hxs]; exact hx
          show ENNReal.ofReal D ≤ J x
          refine le_of_not_gt fun hJD => lt_irrefl _ (hx'.trans_le ?_)
          calc ENNReal.ofReal t * J x ≤ ENNReal.ofReal t * ENNReal.ofReal D :=
                mul_le_mul_of_nonneg_left hJD.le (by positivity)
            _ = ENNReal.ofReal (D * t) := by rw [← ENNReal.ofReal_mul ht.le, mul_comm]
      calc ν {x | ENNReal.ofReal (D * t) < H x}
          ≤ ν (setShadow S ↑Tt ∪ {x | ENNReal.ofReal D ≤ J x}) := measure_mono hcont
        _ ≤ ν (setShadow S ↑Tt) + ν {x | ENNReal.ofReal D ≤ J x} := measure_union_le _ _
        _ ≤ V t + ENNReal.ofReal (A / D) ^ (2 * q) * I ^ (2 * q) := by
            gcongr
    -- Integrate the distribution bound against `q t^{q-1} dt` and take the `q`-th root.
    have hint := lintegral_rpow_le_of_distribution (μ := ν) hHm.aemeasurable hq1 hD hVm
      (K := A / D) hdist
    have hKcoef : 2 * (A / D) = 1 := by
      rw [hD_def]
      field_simp
    have hX : ∑ R ∈ Tp, ENNReal.ofReal (c R ^ q) * ν (S R) =
        ∑ R ∈ Tp, ENNReal.ofReal (c R ^ q) * μ (S R) :=
      Finset.sum_congr rfl fun R hR => by rw [hν_def, hrestrict R hR]
    rw [hKcoef, ENNReal.ofReal_one, ENNReal.one_rpow, one_add_one_eq_two,
      lintegral_Ioi_sum_indicator_rpow ν S Tp c hc hq0, hX] at hint
    set X := ∑ R ∈ Tp, ENNReal.ofReal (c R ^ q) * μ (S R)
    have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
      hHm.aestronglyMeasurable, hqr]
    simp only [eNorm_eq_self]
    have h1q : 0 ≤ 1 / q := by positivity
    calc (∫⁻ x, H x ^ q ∂ν) ^ (1 / q)
        ≤ (ENNReal.ofReal (D ^ q) * 2 * X) ^ (1 / q) := ENNReal.rpow_le_rpow hint h1q
      _ = ENNReal.ofReal D * 2 ^ (1 / q) * X ^ (1 / q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h1q, ENNReal.mul_rpow_of_nonneg _ _ h1q,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hD.le _) h1q, one_div,
            Real.rpow_rpow_inv hD.le hq0.ne']
      _ ≤ ENNReal.ofReal D * 2 * X ^ (1 / q) := by
          gcongr
          calc (2 : ℝ≥0∞) ^ (1 / q) ≤ 2 ^ (1 : ℝ) :=
                ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by
                  rw [div_le_one hq0]; exact hq1)
            _ = 2 := ENNReal.rpow_one 2
      _ = Φ * X ^ (1 / q) := by
          congr 1
          rw [hΦ_def, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hD.le, hD_def]
          congr 1
          ring
  -- Step 2 & 3: Pass from finite subfamilies to `E` (the reduction to finite families), using
  -- ordered selection, layer-cake integration, and discrete duality on each finite subfamily.
  refine strongBound_of_finite_subfamilies hEcov (fun R hR => (hE R hR).1) hp0 ?_
  intro F hFE hF f hf
  have hlint := lintegral_setAverageMaximal_finite_rpow_le_of_halo hE hhalo hFE hF hp hΦ hcoef hf
  have hMm : Measurable (setAverageMaximal μ S F f) :=
    measurable_setAverageMaximal hF.countable (fun R hR => (hE R (hFE hR)).1) f
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
    hMm.aestronglyMeasurable, hpr]
  simp only [eNorm_eq_self]
  set N := eLpNorm f (ENNReal.ofReal p) μ
  calc (∫⁻ x, setAverageMaximal μ S F f x ^ p ∂μ) ^ (1 / p)
      ≤ (ENNReal.ofReal K * (Φ ^ p * N ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint h1p
    _ = ENNReal.ofReal K ^ (1 / p) * (Φ * N) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1p, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
    _ = ENNReal.ofReal (4 * K ^ (1 / p) * A) * N := by
        rw [hΦ_def, ENNReal.ofReal_rpow_of_nonneg hK h1p, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hK _)]
        congr 2
        ring

end Zygmund.HalfOpen.FixedFamily
