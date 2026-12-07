module

public import Zygmund.DependentSides.MonomialSides.IndependentAndZeroColumns
public import Zygmund.DependentSides.IndependentSide.EndpointStatements
import Zygmund.DependentSides.IndependentSide.Bounds
import Zygmund.Continuous.Slicing.SliceCriteria
import Zygmund.DependentSides.IndependentFactors.Dilations
import Zygmund.Continuous.Monomial

public section

namespace Zygmund.DyadicFamilies.HalfOpen.MonomialSides

/-- The zero-column argument uses the fixed-side strong estimate and a continuous
independent-side endpoint. -/
theorem realZeroEndpoint_of_transfer (hTransfer : IndependentSide.RectangularEndpoint) :
    RealZeroColumn := by
  intro m d hd k hk1 hkm s A hs
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hβ : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  -- For each omitted coordinate `i₀`, choose a block permutation sending `Fin.last n` to `i₀`
  -- and preserving the order of the remaining `n` coordinates.
  choose σ hσlast hσsucc using fun i₀ : Fin (n + 1) =>
    Zygmund.DyadicFamilies.Slicing.exists_perm_last i₀
  have hσcast : ∀ (i₀ : Fin (n + 1)) (j : Fin n), σ i₀ j.castSucc = i₀.succAbove j := by
    intro i₀ j
    rw [← Fin.succAbove_last_apply j]
    exact hσsucc i₀ j
  -- Uniform Lebesgue strong bound on all rounded base families across all `i₀` and matrices `a'`.
  have hBaseUnif : ∃ B : ℝ, ∀ (i₀ : Fin (n + 1)) (a' : Fin n → Fin n → ℝ),
      IndependentSide.BaseStrong (fun j : Fin n => d (σ i₀ j.castSucc))
        (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales (k - 1) a') ((k : ℝ) - 1) B := by
    by_cases hk2 : 2 ≤ k
    · -- Case `k ≥ 2`: apply the dyadic label-projection strong bound in `n` parameters.
      have hEach : ∀ i₀ : Fin (n + 1), ∃ B₀ : ℝ, ∀ a' : Fin n → Fin n → ℝ,
          IndependentSide.BaseStrong (fun j : Fin n => d (σ i₀ j.castSucc))
            (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales (k - 1) a') ((k : ℝ) - 1) B₀ := by
        intro i₀
        let d₀ : Fin n → ℕ := fun j => d (σ i₀ j.castSucc)
        have hd₀ : ∀ j, 0 < d₀ j := fun j => hd (σ i₀ j.castSucc)
        obtain ⟨B₀, hB₀⟩ :=
          LabelCounting.labelProjectionsStrong d₀ (by omega : 2 ≤ n) hd₀ 2 one_lt_two 1
            (k - 1) (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n)
        refine ⟨B₀, fun a' τ' p hp1 hp2 f hf => ?_⟩
        let D' : ∀ j, _root_.Zygmund.RectangleGeometry.CubeGrid (d₀ j) := fun j => Endpoint.shiftedGrid (τ' j)
        let E' : Set (_root_.Zygmund.RectangleGeometry.Rectangle d₀) :=
          _root_.Zygmund.DyadicFamilies.Continuous.roundedFamily τ' (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales (k - 1) a')
        have hE'_sub : E' ⊆ _root_.Zygmund.RectangleGeometry.gridRectangles D' :=
          _root_.Zygmund.DyadicFamilies.Continuous.roundedFamily_subset_shiftedRectangles τ' _
        have hex : _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E' (k - 1) :=
          _root_.Zygmund.DyadicFamilies.Continuous.excludesOnSubsets_of_excludesOnEverySubset
            ((Continuous.SliceCriteria.scaleExcludesPattern_monomialScales_and_rounded
              (d := d₀) (k := k - 1) a').2 τ')
        have hbound := hB₀ _ isWeight_one rectangularCharacteristic_one_le_ofReal_one
          D' E' hE'_sub hex p hp1 hp2 f (by rwa [weightedMeasure_one])
        rw [weightedMeasure_one] at hbound
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        rw [hcast] at hbound
        have hae := _root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq
          (MeasureTheory.Measure.AbsolutelyContinuous.rfl
            (μ := (MeasureTheory.volume : MeasureTheory.Measure (_root_.Zygmund.RectangleGeometry.Point d₀))))
          (Continuous.SliceCriteria.roundedFamily_countable τ'
            (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales (k - 1) a')) f
        rw [MeasureTheory.eLpNorm_congr_ae hae]
        exact hbound
      choose B₀ hB₀ using hEach
      let B : ℝ := Finset.univ.sup' ⟨Fin.last n, Finset.mem_univ _⟩ B₀
      refine ⟨B, fun i₀ a' τ' p hp1 hp2 f hf => ?_⟩
      refine (hB₀ i₀ a' τ' p hp1 hp2 f hf).trans ?_
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      exact mul_le_mul_of_nonneg_right
        (Finset.le_sup' B₀ (Finset.mem_univ i₀))
        (Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _)
    · -- Case `k = 1`: `β = 0`, `B = 1`; each rounded base family is a countable partition at scale `2`.
      have hk_eq : k = 1 := by omega
      subst hk_eq
      refine ⟨1, fun i₀ a' τ' p hp1 _ f hf => ?_⟩
      let d₀ : Fin n → ℕ := fun j => d (σ i₀ j.castSucc)
      let D' : ∀ j, _root_.Zygmund.RectangleGeometry.CubeGrid (d₀ j) := fun j => Endpoint.shiftedGrid (τ' j)
      let S' : Set (Fin n → ℝ) := _root_.Zygmund.DyadicFamilies.Continuous.monomialScales 0 a'
      let E' : Set (_root_.Zygmund.RectangleGeometry.Rectangle d₀) := _root_.Zygmund.DyadicFamilies.Continuous.roundedFamily τ' S'
      have hcount : E'.Countable := Continuous.SliceCriteria.roundedFamily_countable τ' S'
      have hae := _root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq
        (MeasureTheory.Measure.AbsolutelyContinuous.rfl
          (μ := (MeasureTheory.volume : MeasureTheory.Measure (_root_.Zygmund.RectangleGeometry.Point d₀))))
        hcount f
      rw [MeasureTheory.eLpNorm_congr_ae hae]
      have hconst1 : (1 : ℝ) * (p / (p - 1)) ^ ((1 : ℕ) - 1 : ℝ) = 1 := by simp
      rw [hconst1, ENNReal.ofReal_one, one_mul]
      -- Identify `E'` with the generation-`2` cubes of the shifted product grid.
      have hround1 := (Endpoint.rounding_eq_iff zero_lt_one (2 : ℤ)).2 (by norm_num)
      have hmemE' : ∀ R : _root_.Zygmund.RectangleGeometry.Rectangle d₀,
          R ∈ E' ↔ ∀ j : Fin n, R j ∈ (D' j).cubes 2 := by
        intro R
        constructor
        · rintro ⟨t, ht, hRt⟩ j
          have htj : t j = 1 := by
            have h := ht.2 j (Nat.zero_le _)
            simpa using h
          have hRj := hRt j
          rwa [htj, hround1] at hRj
        · intro hR
          refine ⟨fun _ => 1, ⟨fun _ => zero_lt_one, fun j _ => by simp⟩, fun j => ?_⟩
          rw [hround1]
          exact hR j
      -- The `(lower, upper]` rectangles of `E'` form a countable measurable partition of `Point d₀`.
      have hdisj : Pairwise (Function.onFun Disjoint fun R : E' => _root_.Zygmund.RectangleGeometry.rectangle R.1) := by
        intro R₁ R₂ hne
        have hne' : R₁.1 ≠ R₂.1 := fun h => hne (Subtype.ext h)
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hne'
        have hdj := (D' j).pairwise_disjoint 2 ((hmemE' R₁.1).1 R₁.2 j)
          ((hmemE' R₂.1).1 R₂.2 j) hj
        refine Set.disjoint_left.2 fun x hx₁ hx₂ => ?_
        exact Set.disjoint_left.1 hdj
          (fun l => hx₁ j l) (fun l => hx₂ j l)
      have hcov : Set.iUnion (fun R : E' => _root_.Zygmund.RectangleGeometry.rectangle R.1) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        choose Q hQ hxQ using fun j : Fin n =>
          (D' j).covers 2 (fun l => x (finSigmaFinEquiv (n := d₀) ⟨j, l⟩))
        refine ⟨⟨Q, (hmemE' Q).2 hQ⟩, fun j l => hxQ j l⟩
      -- On each cell `R ∈ E'`, `M_{E'} f` equals the constant average of `|f|` on `rectangle R`.
      have hcell_eq : ∀ (R : E') (x : _root_.Zygmund.RectangleGeometry.Point d₀), x ∈ _root_.Zygmund.RectangleGeometry.rectangle R.1 →
          Endpoint.Specification.setAverageMaximal MeasureTheory.volume _root_.Zygmund.RectangleGeometry.rectangle E' f x =
            MeasureTheory.lintegral (MeasureTheory.volume.restrict (_root_.Zygmund.RectangleGeometry.rectangle R.1))
              (fun y => ENNReal.ofReal |f y|) /
              MeasureTheory.volume (_root_.Zygmund.RectangleGeometry.rectangle R.1) := by
        intro R x hx
        refine le_antisymm ?_ (le_iSup₂_of_le R.1 R.2 (le_iSup_of_le hx le_rfl))
        refine iSup₂_le fun R' hR' => iSup_le fun hx' => ?_
        have hEq : R' = R.1 := by
          by_contra hne
          have hsub : (⟨R', hR'⟩ : E') ≠ R := fun h => hne (congrArg Subtype.val h)
          exact Set.disjoint_left.1 (hdisj hsub) hx' hx
        subst hEq
        exact le_rfl
      -- Hölder's inequality on each cell `R ∈ E'`.
      have hp0 : 0 < p := by linarith
      have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
      set q : ℝ := p / (p - 1)
      have hpq : p.HolderConjugate q := by
        refine Real.holderConjugate_iff.2 ⟨hp1, ?_⟩
        have hp_ne : p ≠ 0 := hp0.ne'
        have hp1_ne : p - 1 ≠ 0 := by linarith
        dsimp only [q]
        field_simp
        ring
      have hcell_le : ∀ R : E',
          MeasureTheory.lintegral (MeasureTheory.volume.restrict (_root_.Zygmund.RectangleGeometry.rectangle R.1))
              (fun x => Endpoint.Specification.setAverageMaximal
                MeasureTheory.volume _root_.Zygmund.RectangleGeometry.rectangle E' f x ^ p) ≤
            MeasureTheory.lintegral (MeasureTheory.volume.restrict (_root_.Zygmund.RectangleGeometry.rectangle R.1))
              (fun x => ENNReal.ofReal |f x| ^ p) := by
        intro R
        let g : _root_.Zygmund.RectangleGeometry.Point d₀ → ENNReal := fun y => ENNReal.ofReal |f y|
        let μR : MeasureTheory.Measure (_root_.Zygmund.RectangleGeometry.Point d₀) :=
          MeasureTheory.volume.restrict (_root_.Zygmund.RectangleGeometry.rectangle R.1)
        let V : ENNReal := MeasureTheory.volume (_root_.Zygmund.RectangleGeometry.rectangle R.1)
        have hV0 : V ≠ 0 := Weighted.volume_rectangle_ne_zero R.1
        have hVtop : V ≠ ⊤ := Weighted.volume_rectangle_ne_top R.1
        have hcongr : MeasureTheory.lintegral μR
              (fun x => Endpoint.Specification.setAverageMaximal
                MeasureTheory.volume _root_.Zygmund.RectangleGeometry.rectangle E' f x ^ p) =
            (MeasureTheory.lintegral μR g / V) ^ p * V := by
          dsimp only [μR, V]
          rw [MeasureTheory.setLIntegral_congr_fun (Weighted.measurableSet_rectangle R.1)
                (fun x hx => congrArg (· ^ p) (hcell_eq R x hx)),
              MeasureTheory.setLIntegral_const]
        rw [hcongr]
        have hg_meas : AEMeasurable g μR :=
          (continuous_abs.measurable.comp_aemeasurable hf.restrict).ennreal_ofReal
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μR hpq hg_meas
          (aemeasurable_const (b := (1 : ENNReal)))
        simp only [Pi.mul_apply, mul_one] at hholder
        have hrhs : MeasureTheory.lintegral μR (fun _ => (1 : ENNReal) ^ q) = V := by
          dsimp only [μR, V]
          rw [MeasureTheory.lintegral_congr fun _ => ENNReal.one_rpow q,
              MeasureTheory.setLIntegral_const, one_mul]
        rw [hrhs] at hholder
        have hIp : (MeasureTheory.lintegral μR g) ^ p ≤
            MeasureTheory.lintegral μR (fun y => g y ^ p) * V ^ (p - 1) := by
          calc (MeasureTheory.lintegral μR g) ^ p
              ≤ ((MeasureTheory.lintegral μR (fun y => g y ^ p)) ^ (1 / p) * V ^ (1 / q)) ^ p :=
                ENNReal.rpow_le_rpow hholder hp0.le
            _ = (MeasureTheory.lintegral μR (fun y => g y ^ p)) ^ (1 / p * p) *
                  V ^ (1 / q * p) := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            _ = MeasureTheory.lintegral μR (fun y => g y ^ p) * V ^ (p - 1) := by
                have h1 : 1 / p * p = 1 := one_div_mul_cancel hp0.ne'
                have h2 : 1 / q * p = p - 1 := by
                  have hp_ne : p ≠ 0 := hp0.ne'
                  dsimp only [q]
                  field_simp
                rw [h1, h2, ENNReal.rpow_one]
        have hVp0 : V ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hV0) hVtop).ne'
        have hVptop : V ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le hVtop
        have hVpow : V ^ (p - 1) * V = V ^ p := by
          calc V ^ (p - 1) * V = V ^ (p - 1) * V ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
            _ = V ^ ((p - 1) + 1) := (ENNReal.rpow_add _ _ hV0 hVtop).symm
            _ = V ^ p := by rw [sub_add_cancel]
        calc (MeasureTheory.lintegral μR g / V) ^ p * V
            = (MeasureTheory.lintegral μR g) ^ p / V ^ p * V := by
              rw [ENNReal.div_rpow_of_nonneg _ _ hp0.le]
          _ ≤ (MeasureTheory.lintegral μR (fun y => g y ^ p) * V ^ (p - 1)) / V ^ p * V := by
              gcongr
          _ = MeasureTheory.lintegral μR (fun y => g y ^ p) * (V ^ (p - 1) * V / V ^ p) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              ring
          _ = MeasureTheory.lintegral μR (fun y => g y ^ p) := by
              rw [hVpow, ENNReal.div_self hVp0 hVptop, mul_one]
      -- Sum over the countable disjoint partition `E'` and take `p`-th roots.
      have : Countable E' := hcount.to_subtype
      have hM_meas : Measurable
          (Endpoint.Specification.setAverageMaximal MeasureTheory.volume _root_.Zygmund.RectangleGeometry.rectangle E' f) :=
        Continuous.SliceCriteria.measurable_setAverageMaximal_of_countable MeasureTheory.volume
          hcount (fun R _ => Weighted.measurableSet_rectangle R) f
      have htot : MeasureTheory.lintegral MeasureTheory.volume
            (fun x => Endpoint.Specification.setAverageMaximal
              MeasureTheory.volume _root_.Zygmund.RectangleGeometry.rectangle E' f x ^ p) ≤
          MeasureTheory.lintegral MeasureTheory.volume (fun x => ENNReal.ofReal |f x| ^ p) := by
        rw [← MeasureTheory.setLIntegral_univ (μ := MeasureTheory.volume),
            ← MeasureTheory.setLIntegral_univ (μ := MeasureTheory.volume)
              (f := fun x => ENNReal.ofReal |f x| ^ p),
            ← hcov,
            MeasureTheory.lintegral_iUnion
              (fun R : E' => Weighted.measurableSet_rectangle R.1) hdisj,
            MeasureTheory.lintegral_iUnion
              (fun R : E' => Weighted.measurableSet_rectangle R.1) hdisj]
        exact tsum_le_tsum hcell_le
      rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
            hM_meas.aestronglyMeasurable,
          MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
            hf.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le]
      simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.rpow_le_rpow htot (by positivity)
  obtain ⟨B, hBase⟩ := hBaseUnif
  obtain ⟨C, hC⟩ := hTransfer n (Finset.univ.sum d) hn s A B ((k : ℝ) - 1) hs hβ
  refine ⟨C, fun a ⟨i₀, hi₀, ha0⟩ w hw hA => ?_⟩
  let dσ : Fin (n + 1) → ℕ := fun i => d (σ i₀ i)
  have hdσ : ∀ i, 0 < dσ i := fun i => hd (σ i₀ i)
  have hsum : Finset.univ.sum dσ = Finset.univ.sum d := Equiv.sum_comp (σ i₀) d
  let a' : Fin n → Fin n → ℝ := fun j r => a (i₀.succAbove j) (i₀.succAbove r)
  -- Index correspondence under `i₀.succAbove` since `i₀ < k`.
  have hsucc_lt : ∀ j : Fin n, ((i₀.succAbove j : Fin (n + 1)) : ℕ) < k ↔ (j : ℕ) < k - 1 := by
    intro j
    by_cases hji : j.castSucc < i₀
    · rw [Fin.succAbove_of_castSucc_lt i₀ j hji]
      simp only [Fin.val_castSucc]
      have hlt : (j : ℕ) < (i₀ : ℕ) := hji
      omega
    · rw [Fin.succAbove_of_le_castSucc i₀ j (not_lt.1 hji)]
      simp only [Fin.val_succ]
      have hle : (i₀ : ℕ) ≤ (j : ℕ) := not_lt.1 hji
      omega
  have hsucc_ge : ∀ j : Fin n, k ≤ ((i₀.succAbove j : Fin (n + 1)) : ℕ) ↔ k - 1 ≤ (j : ℕ) := by
    intro j
    have := hsucc_lt j
    omega
  -- Dropping the zero-exponent factor `i₀` from the monomial product.
  have hprod_eq : ∀ (u : Fin (n + 1) → ℝ) (j : Fin n), k - 1 ≤ (j : ℕ) →
      (Finset.univ.filter (fun r : Fin (n + 1) => (r : ℕ) < k)).prod
          (fun r => u r ^ a (i₀.succAbove j) r) =
        (Finset.univ.filter (fun r : Fin n => (r : ℕ) < k - 1)).prod
          (fun r => u (i₀.succAbove r) ^ a' j r) := by
    intro u j hj
    let F₁ : Finset (Fin (n + 1)) := Finset.univ.filter (fun r : Fin (n + 1) => (r : ℕ) < k)
    let F₂ : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => (r : ℕ) < k - 1)
    have hi₀_mem : i₀ ∈ F₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
    have herase : F₁.erase i₀ = F₂.image i₀.succAbove := by
      ext r
      simp only [F₁, F₂, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hne, hrk⟩
        obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hne
        exact ⟨r', (hsucc_lt r').1 hrk, rfl⟩
      · rintro ⟨r', hr', rfl⟩
        exact ⟨Fin.succAbove_ne i₀ r', (hsucc_lt r').2 hr'⟩
    calc F₁.prod (fun r => u r ^ a (i₀.succAbove j) r)
        = u i₀ ^ a (i₀.succAbove j) i₀ *
            (F₁.erase i₀).prod (fun r => u r ^ a (i₀.succAbove j) r) :=
          (Finset.mul_prod_erase F₁ (fun r => u r ^ a (i₀.succAbove j) r) hi₀_mem).symm
      _ = (F₁.erase i₀).prod (fun r => u r ^ a (i₀.succAbove j) r) := by
          rw [ha0 (i₀.succAbove j) ((hsucc_ge j).2 hj), Real.rpow_zero, one_mul]
      _ = (F₂.image i₀.succAbove).prod (fun r => u r ^ a (i₀.succAbove j) r) := by
          rw [herase]
      _ = F₂.prod (fun r => u (i₀.succAbove r) ^ a' j r) := by
          rw [Finset.prod_image (fun x _ y _ hxy => Fin.succAbove_right_injective hxy)]
  -- Scale-set identity: permuting `i₀` to the last coordinate splits off a free side.
  have hscale : (fun u => u ∘ σ i₀) '' _root_.Zygmund.DyadicFamilies.Continuous.monomialScales k a =
      adjoinFreeSide (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales (k - 1) a') := by
    ext t
    constructor
    · rintro ⟨u, ⟨hupos, humon⟩, rfl⟩
      refine ⟨⟨fun j => hupos (σ i₀ j.castSucc), fun j hj => ?_⟩, hupos (σ i₀ (Fin.last n))⟩
      change u (σ i₀ j.castSucc) =
        (Finset.univ.filter (fun r : Fin n => (r : ℕ) < k - 1)).prod
          (fun r => u (σ i₀ r.castSucc) ^ a' j r)
      simp_rw [hσcast i₀]
      rw [humon (i₀.succAbove j) ((hsucc_ge j).2 hj)]
      exact hprod_eq u j hj
    · rintro ⟨⟨htpos, htmon⟩, htlast⟩
      refine ⟨t ∘ (σ i₀).symm, ⟨?_, ?_⟩, funext fun i => by simp⟩
      · intro r
        exact Fin.lastCases (motive := fun q => 0 < t q) htlast htpos ((σ i₀).symm r)
      · intro r hr
        have hne : r ≠ i₀ := by
          intro h
          subst h
          omega
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        have hj : k - 1 ≤ (j : ℕ) := (hsucc_ge j).1 hr
        have hval : ∀ q : Fin n, (t ∘ (σ i₀).symm) (i₀.succAbove q) = Fin.init t q := by
          intro q
          rw [Function.comp_apply, ← hσcast i₀ q, Equiv.symm_apply_apply]
          rfl
        rw [hprod_eq (t ∘ (σ i₀).symm) j hj]
        simp_rw [hval]
        exact htmon j hj
  -- Apply the permuted free-side endpoint and transport back via `σ i₀`.
  have hperm := hC dσ hdσ hsum (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales (k - 1) a')
    (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales_pos a') (hBase i₀ a')
    (w ∘ (Slicing.permPoint (σ i₀)).symm)
    (Slicing.isWeight_comp_permPoint_symm (σ i₀) hw)
    (by rwa [Uncoupled.rectangularCharacteristic_comp_permPoint_symm])
  change _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound
    (Weighted.weightedMeasure (w ∘ (Slicing.permPoint (σ i₀)).symm))
    _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
    (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles
      (adjoinFreeSide (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales (k - 1) a')))
    ((k : ℝ) - 1) C at hperm
  rw [← hscale, ← Uncoupled.image_permRect_scaleRectangles (d := d) (σ i₀)] at hperm
  exact Uncoupled.endpointBound_of_perm (σ i₀) hperm

/-- A zero monomial column gives the continuous endpoint of power k − 1. -/
theorem realZeroEndpoint : RealZeroColumn :=
  realZeroEndpoint_of_transfer IndependentSide.independentSide.2.1

end Zygmund.DyadicFamilies.HalfOpen.MonomialSides
