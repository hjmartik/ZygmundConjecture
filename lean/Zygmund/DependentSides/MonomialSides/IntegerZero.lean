module

public import Zygmund.DependentSides.MonomialSides.IndependentAndZeroColumns
import Zygmund.DependentSides.IndependentSide.Slices
import Zygmund.FixedFamily.ProductFactors.Powers
import Zygmund.DependentSides.LowerBounds.IntegerMonomial
import Zygmund.DependentSides.IndependentFactors.Dilations
import Zygmund.Continuous.Monomial

public section

namespace Zygmund.DyadicFamilies.HalfOpen.MonomialSides

/-- The dyadic family given by integer exponent tuples has the zero-column
endpoint estimate in every product grid. -/
theorem integerZeroEndpoint : IntegerGridIdentity ∧ IntegerZeroColumn := by
  have hGridId : IntegerGridIdentity := by
    intro m d hd k a D
    let aR : Fin m → Fin m → ℝ := fun j i => (a j i : ℝ)
    have hpow_prod : ∀ (u : Fin m → ℤ) (j : Fin m),
        (2 : ℝ) ^ (Finset.sum (Finset.univ.filter fun i : Fin m => (i : ℕ) < k)
            fun i => a j i * u i) =
          Finset.prod (Finset.univ.filter fun i : Fin m => (i : ℕ) < k)
            fun i => ((2 : ℝ) ^ (u i)) ^ aR j i := by
      intro u j
      rw [← Real.rpow_intCast, Int.cast_sum, Real.rpow_sum_of_pos two_pos]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_intCast 2 (u i), ← Real.rpow_mul zero_le_two]
      congr 1
      simp only [aR]
      push_cast
      ring
    ext R
    constructor
    · rintro ⟨hRgrid, s, ⟨_, hsmon⟩, hsides⟩
      choose u hu using hRgrid
      have hs_eq : ∀ i, s i = (2 : ℝ) ^ (u i) := fun i => by
        have h1 := hsides i ⟨0, hd i⟩
        have h2 := (D i).side_length (u i) (R i) (hu i) ⟨0, hd i⟩
        exact h1.symm.trans h2
      refine ⟨u, fun j hj => ?_, hu⟩
      have hpow : (2 : ℝ) ^ (u j) =
          (2 : ℝ) ^ (Finset.sum (Finset.univ.filter fun i : Fin m => (i : ℕ) < k)
            fun i => a j i * u i) := by
        calc (2 : ℝ) ^ (u j)
            = s j := (hs_eq j).symm
          _ = Finset.prod (Finset.univ.filter fun i : Fin m => (i : ℕ) < k)
                fun i => s i ^ aR j i := hsmon j hj
          _ = Finset.prod (Finset.univ.filter fun i : Fin m => (i : ℕ) < k)
                fun i => ((2 : ℝ) ^ (u i)) ^ aR j i :=
              Finset.prod_congr rfl fun i _ => by rw [hs_eq i]
          _ = (2 : ℝ) ^ (Finset.sum (Finset.univ.filter fun i : Fin m => (i : ℕ) < k)
                fun i => a j i * u i) := (hpow_prod u j).symm
      exact le_antisymm ((zpow_le_zpow_iff_right₀ one_lt_two).1 hpow.le)
        ((zpow_le_zpow_iff_right₀ one_lt_two).1 hpow.ge)
    · rintro ⟨u, huΓ, hRu⟩
      refine ⟨fun i => ⟨u i, hRu i⟩, fun i => (2 : ℝ) ^ (u i),
        ⟨fun i => zpow_pos two_pos (u i), fun j hj => ?_⟩,
        fun i l => (D i).side_length (u i) (R i) (hRu i) l⟩
      exact (congrArg (fun v : ℤ => (2 : ℝ) ^ v) (huΓ j hj)).trans (hpow_prod u j)
  refine ⟨hGridId, ?_⟩
  intro m d hd k hk1 hkm s A hs
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hβ : 0 ≤ (k : ℝ) - 1 := by
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have h_per_i0 : ∀ i₀ : Fin (n + 1), (i₀ : ℕ) < k →
      ∃ C : ℝ, ∀ (a : Fin (n + 1) → Fin (n + 1) → ℤ) (D : ∀ i, _root_.Zygmund.RectangleGeometry.CubeGrid (d i)),
        (∀ j : Fin (n + 1), k ≤ (j : ℕ) → a j i₀ = 0) →
        ∀ w : _root_.Zygmund.RectangleGeometry.Point d → ℝ, Weighted.IsWeight w →
          Weighted.rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          FixedFamily.EndpointEstimate (Weighted.weightedMeasure w) _root_.Zygmund.RectangleGeometry.rectangle
            (_root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a)) ((k : ℝ) - 1) C := by
    intro i₀ hi₀
    obtain ⟨σ, hσ_last, hσ_succ⟩ := Slicing.exists_perm_last i₀
    have hσ_cast : ∀ j : Fin n, σ j.castSucc = i₀.succAbove j := fun j => by
      rw [← Fin.succAbove_last_apply j]
      exact hσ_succ j
    let dσ : Fin (n + 1) → ℕ := fun i => d (σ i)
    let dσ' : Fin n → ℕ := fun j => dσ j.castSucc
    have hdσ : ∀ i, 0 < dσ i := fun i => hd (σ i)
    have hdσ' : ∀ j, 0 < dσ' j := fun j => hdσ j.castSucc
    have hBase : ∃ B : ℝ, ∀ (a' : Fin n → Fin n → ℤ) (D' : ∀ j, _root_.Zygmund.RectangleGeometry.CubeGrid (dσ' j)),
        FixedFamily.StrongEstimate MeasureTheory.volume _root_.Zygmund.RectangleGeometry.rectangle
          (_root_.Zygmund.DyadicFamilies.scaleRectangles D' (integerMonomialTuples (k - 1) a')) ((k : ℝ) - 1) B := by
      by_cases hk2 : 2 ≤ k
      · obtain ⟨hupD, -⟩ := Continuous.monomialStrongDyadic n dσ' hdσ' (k - 1) (by omega) (by omega)
        obtain ⟨B, hB⟩ := hupD 2 1 one_lt_two
        refine ⟨B, fun a' D' => ?_⟩
        have h := hB a' D' (fun _ => 1) Weighted.isWeight_one
          _root_.Zygmund.DyadicFamilies.HalfOpen.rectangularCharacteristic_one_le_ofReal_one
        rw [Weighted.weightedMeasure_one, hGridId n dσ' hdσ' (k - 1) a' D',
          Nat.cast_sub hk1, Nat.cast_one] at h
        exact h
      · have hk_eq : k = 1 := by omega
        rw [hk_eq]
        refine ⟨1, fun a' D' p hp1 _hp2 f hf => ?_⟩
        simp only [Nat.sub_self, Nat.cast_one, sub_self, Real.rpow_zero, mul_one,
          ENNReal.ofReal_one, one_mul]
        set E' : Set (_root_.Zygmund.RectangleGeometry.Rectangle dσ') :=
          _root_.Zygmund.DyadicFamilies.scaleRectangles D' (integerMonomialTuples 0 a')
        have hE'_mem : ∀ R : _root_.Zygmund.RectangleGeometry.Rectangle dσ',
            R ∈ E' ↔ ∀ j : Fin n, R j ∈ (D' j).cubes 0 := by
          intro R
          constructor
          · rintro ⟨u, hu, hRu⟩ j
            have huj : u j = 0 := by
              have h := hu j (Nat.zero_le _)
              simpa using h
            simpa [huj] using hRu j
          · intro hR
            exact ⟨fun _ => 0, fun j _ => by simp, hR⟩
        have hE'_sub : E' ⊆ _root_.Zygmund.RectangleGeometry.gridRectangles D' := fun _ ⟨u, _, hu⟩ j => ⟨u j, hu j⟩
        have hE'_count : E'.Countable := (Weighted.gridRectangles_countable D').mono hE'_sub
        have hE'_disj : ∀ R₁ ∈ E', ∀ R₂ ∈ E', R₁ ≠ R₂ →
            Disjoint (_root_.Zygmund.RectangleGeometry.rectangle R₁) (_root_.Zygmund.RectangleGeometry.rectangle R₂) := by
          intro R₁ hR₁ R₂ hR₂ hne
          rw [Set.disjoint_left]
          intro x hx₁ hx₂
          apply hne
          funext j
          by_contra hne_j
          have hdisj := (D' j).pairwise_disjoint 0 ((hE'_mem R₁).1 hR₁ j)
            ((hE'_mem R₂).1 hR₂ j) hne_j
          have hx₁' : (fun l => x (finSigmaFinEquiv ⟨j, l⟩)) ∈
              (R₁ j : Set (Fin (dσ' j) → ℝ)) := (BoxIntegral.Box.mem_coe _).2 (hx₁ j)
          have hx₂' : (fun l => x (finSigmaFinEquiv ⟨j, l⟩)) ∈
              (R₂ j : Set (Fin (dσ' j) → ℝ)) := (BoxIntegral.Box.mem_coe _).2 (hx₂ j)
          exact Set.disjoint_left.1 hdisj hx₁' hx₂'
        have hE'_cover : (Set.iUnion fun R : E' => _root_.Zygmund.RectangleGeometry.rectangle R.1) = Set.univ := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          choose Q hQ hxQ using fun j : Fin n =>
            (D' j).covers 0 (fun l => x (finSigmaFinEquiv ⟨j, l⟩))
          exact ⟨⟨Q, (hE'_mem Q).2 hQ⟩, fun j l => hxQ j l⟩
        have hM_on : ∀ R ∈ E', ∀ x ∈ _root_.Zygmund.RectangleGeometry.rectangle R,
            Endpoint.Specification.setAverageMaximal MeasureTheory.volume _root_.Zygmund.RectangleGeometry.rectangle E' f x =
              (MeasureTheory.lintegral (MeasureTheory.volume.restrict (_root_.Zygmund.RectangleGeometry.rectangle R))
                fun y => ENNReal.ofReal |f y|) /
                MeasureTheory.volume (_root_.Zygmund.RectangleGeometry.rectangle R) := by
          intro R hR x hx
          unfold Endpoint.Specification.setAverageMaximal
          refine le_antisymm ?_ (le_iSup₂_of_le R hR (le_iSup_of_le hx le_rfl))
          refine iSup₂_le fun R' hR' => iSup_le fun hx' => ?_
          have heq : R' = R := by
            by_contra hne
            exact Set.disjoint_left.1 (hE'_disj R' hR' R hR hne) hx' hx
          subst heq
          exact le_rfl
        have hp0 : 0 < p := by linarith
        have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
        have hM_meas : Measurable (Endpoint.Specification.setAverageMaximal MeasureTheory.volume
            _root_.Zygmund.RectangleGeometry.rectangle E' f) :=
          Weighted.measurable_measureMaximal MeasureTheory.volume hE'_count f
        rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
            hM_meas.aestronglyMeasurable,
          MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
            hf.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le]
        simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs]
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        have : Countable E' := hE'_count.to_subtype
        have hmeas_R : ∀ R : E', MeasurableSet (_root_.Zygmund.RectangleGeometry.rectangle R.1) :=
          fun R => Weighted.measurableSet_rectangle R.1
        have hpair : Pairwise (Function.onFun Disjoint fun R : E' => _root_.Zygmund.RectangleGeometry.rectangle R.1) :=
          fun R₁ R₂ hne => hE'_disj R₁.1 R₁.2 R₂.1 R₂.2 (fun h => hne (Subtype.ext h))
        rw [← MeasureTheory.setLIntegral_univ, ← hE'_cover,
          MeasureTheory.lintegral_iUnion hmeas_R hpair,
          ← MeasureTheory.setLIntegral_univ (f := fun x => ENNReal.ofReal |f x| ^ p),
          ← hE'_cover,
          MeasureTheory.lintegral_iUnion hmeas_R hpair]
        refine tsum_le_tsum fun R => ?_
        have hconst : MeasureTheory.lintegral (MeasureTheory.volume.restrict (_root_.Zygmund.RectangleGeometry.rectangle R.1))
              (fun x => Endpoint.Specification.setAverageMaximal MeasureTheory.volume
                _root_.Zygmund.RectangleGeometry.rectangle E' f x ^ p) =
            ((MeasureTheory.lintegral (MeasureTheory.volume.restrict (_root_.Zygmund.RectangleGeometry.rectangle R.1))
                fun y => ENNReal.ofReal |f y|) /
              MeasureTheory.volume (_root_.Zygmund.RectangleGeometry.rectangle R.1)) ^ p *
              MeasureTheory.volume (_root_.Zygmund.RectangleGeometry.rectangle R.1) := by
          rw [MeasureTheory.setLIntegral_congr_fun (Weighted.measurableSet_rectangle R.1)
              (fun x hx => by rw [hM_on R.1 R.2 x hx]),
            MeasureTheory.setLIntegral_const]
        rw [hconst]
        have havg_pow : ((MeasureTheory.lintegral (MeasureTheory.volume.restrict (_root_.Zygmund.RectangleGeometry.rectangle R.1))
              fun y => ENNReal.ofReal |f y|) /
            MeasureTheory.volume (_root_.Zygmund.RectangleGeometry.rectangle R.1)) ^ p ≤
            (MeasureTheory.lintegral (MeasureTheory.volume.restrict (_root_.Zygmund.RectangleGeometry.rectangle R.1))
              fun y => ENNReal.ofReal (|f y| ^ p)) /
            MeasureTheory.volume (_root_.Zygmund.RectangleGeometry.rectangle R.1) := by
          have hH := FixedFamily.setLIntegral_ofReal_abs_div_le (S := _root_.Zygmund.RectangleGeometry.rectangle R.1) hf hp1.le
          have hpow := ENNReal.rpow_le_rpow hH hp0.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
        calc ((MeasureTheory.lintegral (MeasureTheory.volume.restrict (_root_.Zygmund.RectangleGeometry.rectangle R.1))
                fun y => ENNReal.ofReal |f y|) /
              MeasureTheory.volume (_root_.Zygmund.RectangleGeometry.rectangle R.1)) ^ p *
              MeasureTheory.volume (_root_.Zygmund.RectangleGeometry.rectangle R.1)
            ≤ (MeasureTheory.lintegral (MeasureTheory.volume.restrict (_root_.Zygmund.RectangleGeometry.rectangle R.1))
                fun y => ENNReal.ofReal (|f y| ^ p)) /
              MeasureTheory.volume (_root_.Zygmund.RectangleGeometry.rectangle R.1) *
              MeasureTheory.volume (_root_.Zygmund.RectangleGeometry.rectangle R.1) :=
              mul_le_mul' havg_pow le_rfl
          _ = MeasureTheory.lintegral (MeasureTheory.volume.restrict (_root_.Zygmund.RectangleGeometry.rectangle R.1))
                fun y => ENNReal.ofReal (|f y| ^ p) :=
              ENNReal.div_mul_cancel (Weighted.volume_rectangle_ne_zero R.1)
                (Weighted.volume_rectangle_ne_top R.1)
          _ = MeasureTheory.lintegral (MeasureTheory.volume.restrict (_root_.Zygmund.RectangleGeometry.rectangle R.1))
                fun y => ENNReal.ofReal |f y| ^ p :=
              MeasureTheory.lintegral_congr fun y =>
                (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le).symm
    obtain ⟨B, hB⟩ := hBase
    obtain ⟨C, hC⟩ := (Factors.Powers.independentFactor_of_dims hn dσ hdσ s A B ((k : ℝ) - 1) hs hβ).1
    refine ⟨C, fun a D ha0 w hw hchar => ?_⟩
    let Dσ : ∀ i : Fin (n + 1), _root_.Zygmund.RectangleGeometry.CubeGrid (dσ i) := Slicing.permGrid σ D
    let Dσ' : ∀ j : Fin n, _root_.Zygmund.RectangleGeometry.CubeGrid (dσ' j) := fun j => Dσ j.castSucc
    let a' : Fin n → Fin n → ℤ := fun j r => a (i₀.succAbove j) (i₀.succAbove r)
    have hsucc_lt : ∀ j : Fin n, (i₀.succAbove j : ℕ) < k ↔ (j : ℕ) < k - 1 := by
      intro j
      by_cases hj : j.castSucc < i₀
      · rw [Fin.succAbove_of_castSucc_lt i₀ j hj, Fin.val_castSucc]
        have hj' : (j : ℕ) < (i₀ : ℕ) := hj
        omega
      · rw [Fin.succAbove_of_le_castSucc i₀ j (le_of_not_gt hj), Fin.val_succ]
        have hj' : (i₀ : ℕ) ≤ (j : ℕ) := le_of_not_gt hj
        omega
    have hsucc_ge : ∀ j : Fin n, k ≤ (i₀.succAbove j : ℕ) ↔ k - 1 ≤ (j : ℕ) := fun j => by
      rw [← not_lt, ← not_lt, hsucc_lt j]
    have hsum_eq : ∀ (v : Fin (n + 1) → ℤ) (j : Fin n), k - 1 ≤ (j : ℕ) →
        Finset.sum (Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) < k)
            (fun i => a (i₀.succAbove j) i * v i) =
          Finset.sum (Finset.univ.filter fun r : Fin n => (r : ℕ) < k - 1)
            (fun r => a' j r * v (i₀.succAbove r)) := by
      intro v j hj
      have hj' : k ≤ (i₀.succAbove j : ℕ) := (hsucc_ge j).2 hj
      have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) < k :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
      rw [← Finset.add_sum_erase _ _ hi₀_mem, ha0 (i₀.succAbove j) hj', zero_mul, zero_add]
      have herase : (Finset.univ.filter fun i : Fin (n + 1) => (i : ℕ) < k).erase i₀ =
          (Finset.univ.filter fun r : Fin n => (r : ℕ) < k - 1).map
            ⟨i₀.succAbove, Fin.succAbove_right_injective⟩ := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hne, hik⟩
          obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨r, (hsucc_lt r).1 hik, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          exact ⟨Fin.succAbove_ne i₀ r, (hsucc_lt r).2 hr⟩
      rw [herase, Finset.sum_map]
      rfl
    have hFamEq : Slicing.permRect σ '' _root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a) =
        Factors.TensorUpper.productFamily
          (_root_.Zygmund.DyadicFamilies.scaleRectangles Dσ' (integerMonomialTuples (k - 1) a'))
          (Factors.TensorUpper.allGridCubes (Dσ (Fin.last n))) := by
      ext R'
      constructor
      · rintro ⟨R, ⟨u, huΓ, hRu⟩, rfl⟩
        refine ⟨⟨fun j => u (i₀.succAbove j), fun j hj => ?_, fun j => ?_⟩,
          ⟨u (σ (Fin.last n)), hRu (σ (Fin.last n))⟩⟩
        · dsimp only
          rw [huΓ (i₀.succAbove j) ((hsucc_ge j).2 hj), hsum_eq u j hj]
        · change R (σ j.castSucc) ∈ (D (σ j.castSucc)).cubes (u (i₀.succAbove j))
          rw [← hσ_cast j]
          exact hRu (σ j.castSucc)
      · intro hR'
        obtain ⟨R, rfl⟩ := Uncoupled.permRect_surjective σ R'
        obtain ⟨⟨u', hu'Γ, hRu'⟩, ⟨l₀, hRl₀⟩⟩ := hR'
        let v : Fin (n + 1) → ℤ := Fin.lastCases l₀ u'
        let u : Fin (n + 1) → ℤ := fun i => v (σ.symm i)
        have hu_succ : ∀ j : Fin n, u (i₀.succAbove j) = u' j := fun j => by
          dsimp only [u, v]
          rw [← hσ_cast j, Equiv.symm_apply_apply, Fin.lastCases_castSucc]
        refine ⟨R, ⟨u, fun i hi => ?_, fun i => ?_⟩, rfl⟩
        · have hne : i ≠ i₀ := fun h => by
            subst h
            omega
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          have hj : k - 1 ≤ (j : ℕ) := (hsucc_ge j).1 hi
          rw [hsum_eq u j hj, hu_succ j, hu'Γ j hj]
          exact Finset.sum_congr rfl fun r _ => by rw [hu_succ r]
        · obtain ⟨p, rfl⟩ := σ.surjective i
          dsimp only [u, v]
          rw [Equiv.symm_apply_apply]
          induction p using Fin.lastCases with
          | last =>
            rw [Fin.lastCases_last]
            exact hRl₀
          | cast j =>
            rw [Fin.lastCases_castSucc]
            exact hRu' j
    let w' : _root_.Zygmund.RectangleGeometry.Point dσ → ℝ := w ∘ (Slicing.permPoint σ).symm
    have hw' : Weighted.IsWeight w' := Slicing.isWeight_comp_permPoint_symm σ hw
    have hchar' : Weighted.rectangularCharacteristic s w' ≤ ENNReal.ofReal A := by
      rw [Uncoupled.rectangularCharacteristic_comp_permPoint_symm]
      exact hchar
    have hslice' : Slicing.SliceCoordinateWeight (Fin.last n) s A w' :=
      IndependentSide.rectangularWeight_lastSlice hn hdσ hs hw' hchar'
    have hE'_sub : _root_.Zygmund.DyadicFamilies.scaleRectangles Dσ' (integerMonomialTuples (k - 1) a') ⊆
        _root_.Zygmund.RectangleGeometry.gridRectangles Dσ' := fun _ ⟨u, _, hu⟩ j => ⟨u j, hu j⟩
    have hend' := hC Dσ (_root_.Zygmund.DyadicFamilies.scaleRectangles Dσ' (integerMonomialTuples (k - 1) a'))
      hE'_sub (hB a' Dσ') w' hw' hslice'
    rw [← hFamEq] at hend'
    intro f hf lam hlam
    dsimp only [w'] at hend'
    rw [Slicing.weightedMeasure_comp_permPoint_symm] at hend'
    have h' := hend' (f ∘ (Slicing.permPoint σ).symm)
      (Slicing.locallyIntegrable_comp_permPoint_symm σ hf) lam hlam
    rw [MeasurableEquiv.map_apply, MeasureTheory.lintegral_map_equiv] at h'
    simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] at h'
    have hset : Slicing.permPoint σ ⁻¹' {y | ENNReal.ofReal lam <
        Endpoint.Specification.setAverageMaximal
          ((Weighted.weightedMeasure w).map (Slicing.permPoint σ))
          _root_.Zygmund.RectangleGeometry.rectangle
          (Slicing.permRect σ '' _root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a))
          (f ∘ (Slicing.permPoint σ).symm) y} =
        {x | ENNReal.ofReal lam <
          Endpoint.Specification.setAverageMaximal (Weighted.weightedMeasure w)
            _root_.Zygmund.RectangleGeometry.rectangle
            (_root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a)) f x} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Slicing.setAverageMaximal_map_permPoint]
    rw [← hset]
    exact h'
  classical
  let Cfn : Fin (n + 1) → ℝ := fun i₀ =>
    if hi : (i₀ : ℕ) < k then Classical.choose (h_per_i0 i₀ hi) else 0
  let C : ℝ := Finset.univ.sup' ⟨Fin.last n, Finset.mem_univ _⟩ Cfn
  refine ⟨C, fun a D ⟨i₀, hi₀, ha0⟩ w hw hchar => ?_⟩
  have hle : Cfn i₀ ≤ C := Finset.le_sup' Cfn (Finset.mem_univ i₀)
  have hspec := Classical.choose_spec (h_per_i0 i₀ hi₀) a D ha0 w hw hchar
  have hCfn : Cfn i₀ = Classical.choose (h_per_i0 i₀ hi₀) := by
    simp only [Cfn, hi₀, ↓reduceDIte]
  exact _root_.Zygmund.DyadicFamilies.HalfOpen.endpointEstimate_of_le hspec (hCfn ▸ hle)

end Zygmund.DyadicFamilies.HalfOpen.MonomialSides
