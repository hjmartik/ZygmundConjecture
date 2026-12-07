module

public import Zygmund.Slicing.Geometry
public import Zygmund.Weights.StrongMaximalInduction

open MeasureTheory
open Zygmund.RectangleGeometry
open scoped ENNReal

public section

namespace Zygmund.DyadicFamilies.HalfOpen.IndependentSide

/-- Almost every slice in the complementary blocks inherits the full
rectangular characteristic bound of the original weight. -/
theorem rectangularWeight_lastSlice {n : ℕ} (_hn : 1 ≤ n) {d : Fin (n + 1) → ℕ}
    (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) {w : Point d → ℝ}
    (hw : Weighted.IsWeight w) (hA : Weighted.rectangularCharacteristic s w ≤ ENNReal.ofReal A) :
    Slicing.SliceCoordinateWeight (Fin.last n) s A w := by
  -- Step 1: Reduce `SliceCoordinateWeight (Fin.last n)` to `appendLastPoint` on the first `n` blocks.
  let d' : Fin n → ℕ := fun i => d i.castSucc
  have hgoal_iff : Slicing.SliceCoordinateWeight (Fin.last n) s A w ↔
      ∀ᵐ t : Fin (d (Fin.last n)) → ℝ ∂volume,
        Weighted.rectangularCharacteristic s (fun x' : Point d' => w (appendLastPoint x' t)) ≤
          ENNReal.ofReal A := by
    unfold Slicing.SliceCoordinateWeight
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun t => ?_)
    rw [Slicing.rectangularCharacteristic_slice_last]
  rw [hgoal_iff]
  -- Step 2: Construct a strictly positive measurable representative `w₀` of `w`.
  have hwm : AEMeasurable w volume := hw.2.aestronglyMeasurable.aemeasurable
  let u : Point d → ℝ := hwm.mk w
  let w₀ : Point d → ℝ := fun x => if 0 < u x then u x else 1
  have hw₀_meas : Measurable w₀ :=
    Measurable.ite (measurableSet_lt measurable_const hwm.measurable_mk)
      hwm.measurable_mk measurable_const
  have hw₀_pos : ∀ x, 0 < w₀ x := by
    intro x
    dsimp only [w₀]
    split_ifs with h
    · exact h
    · exact zero_lt_one
  have hw_ae : w =ᵐ[volume] w₀ := by
    filter_upwards [hwm.ae_eq_mk] with x hx
    dsimp only [w₀, u]
    split_ifs with h
    · exact hx
    · exact absurd (hx ▸ hw.1 x) h
  have hw₀_loc : LocallyIntegrable w₀ volume := by
    intro x
    obtain ⟨U, hU, hint⟩ := hw.2 x
    exact ⟨U, hU, hint.congr (ae_restrict_of_ae hw_ae)⟩
  have hA₀ : Weighted.rectangularCharacteristic s w₀ ≤ ENNReal.ofReal A := by
    rwa [← Weighted.rectangularCharacteristic_congr_ae s hw_ae]
  -- Measure-preserving equivalence `(Point d' × ℝ^{d (last n)}) ≃ᵐ Point d` realizing `appendLastPoint`.
  let eIdx : Fin (∑ i : Fin n, d' i) ⊕ Fin (d (Fin.last n)) ≃ Fin (∑ i : Fin (n + 1), d i) :=
    finSumFinEquiv.trans (finCongr (Fin.sum_univ_castSucc d).symm)
  have happend_eq : ∀ (x' : Point d') (t : Fin (d (Fin.last n)) → ℝ)
      (k : Fin (∑ i : Fin (n + 1), d i)),
      appendLastPoint x' t k = Sum.elim x' t (eIdx.symm k) := by
    intro x' t k
    unfold appendLastPoint
    have hsymm : eIdx.symm k = finSumFinEquiv.symm (Fin.cast (Fin.sum_univ_castSucc d) k) := rfl
    rw [hsymm]
    generalize Fin.cast (Fin.sum_univ_castSucc d) k = j
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left, ← finSumFinEquiv_apply_left, Equiv.symm_apply_apply, Sum.elim_inl]
    | right j =>
      rw [Fin.addCases_right, ← finSumFinEquiv_apply_right, Equiv.symm_apply_apply, Sum.elim_inr]
  let eAppend : Point d' × (Fin (d (Fin.last n)) → ℝ) ≃ᵐ Point d :=
    { toFun := fun p => appendLastPoint p.1 p.2
      invFun := fun x => (fun j => x (eIdx (Sum.inl j)), fun j => x (eIdx (Sum.inr j)))
      left_inv := by
        rintro ⟨x', t⟩
        ext j
        · dsimp only
          rw [happend_eq, Equiv.symm_apply_apply, Sum.elim_inl]
        · dsimp only
          rw [happend_eq, Equiv.symm_apply_apply, Sum.elim_inr]
      right_inv := by
        intro x
        funext k
        dsimp only
        rw [happend_eq]
        have hk : eIdx (eIdx.symm k) = k := Equiv.apply_symm_apply eIdx k
        cases h : eIdx.symm k with
        | inl j =>
          rw [h] at hk
          simpa [Sum.elim_inl] using congrArg x hk
        | inr j =>
          rw [h] at hk
          simpa [Sum.elim_inr] using congrArg x hk
      measurable_toFun := by
        refine measurable_pi_iff.2 fun k => ?_
        change Measurable (fun p : Point d' × (Fin (d (Fin.last n)) → ℝ) =>
          appendLastPoint p.1 p.2 k)
        have hfun : (fun p : Point d' × (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2 k) =
            fun p => Sum.elim p.1 p.2 (eIdx.symm k) :=
          funext fun p => happend_eq p.1 p.2 k
        rw [hfun]
        cases eIdx.symm k with
        | inl j => exact (measurable_pi_apply j).comp measurable_fst
        | inr j => exact (measurable_pi_apply j).comp measurable_snd
      measurable_invFun := by
        refine Measurable.prodMk ?_ ?_
        · exact measurable_pi_iff.2 fun j => measurable_pi_apply (eIdx (Sum.inl j))
        · exact measurable_pi_iff.2 fun j => measurable_pi_apply (eIdx (Sum.inr j)) }
  have hmp_append : MeasurePreserving (fun p : Point d' × (Fin (d (Fin.last n)) → ℝ) =>
      appendLastPoint p.1 p.2) (volume.prod volume) volume := by
    refine ⟨eAppend.measurable, ?_⟩
    refine (Measure.pi_eq fun s _ => ?_).symm
    change ((volume.prod volume).map eAppend) (Set.univ.pi s) = ∏ k, volume (s k)
    rw [MeasurableEquiv.map_apply]
    have hpre : eAppend ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun j => s (eIdx (Sum.inl j))) ×ˢ
          (Set.univ.pi fun j => s (eIdx (Sum.inr j))) := by
      ext ⟨x', t⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      constructor
      · intro h
        exact ⟨fun j => by
            have := h (eIdx (Sum.inl j))
            change appendLastPoint x' t (eIdx (Sum.inl j)) ∈ s (eIdx (Sum.inl j)) at this
            rwa [happend_eq, Equiv.symm_apply_apply, Sum.elim_inl] at this,
          fun j => by
            have := h (eIdx (Sum.inr j))
            change appendLastPoint x' t (eIdx (Sum.inr j)) ∈ s (eIdx (Sum.inr j)) at this
            rwa [happend_eq, Equiv.symm_apply_apply, Sum.elim_inr] at this⟩
      · rintro ⟨h1, h2⟩ k
        change appendLastPoint x' t k ∈ s k
        rw [happend_eq]
        cases hk : eIdx.symm k with
        | inl j =>
          simp only [Sum.elim_inl]
          have hkj : eIdx (Sum.inl j) = k := by rw [← hk, Equiv.apply_symm_apply]
          simpa only [hkj] using h1 j
        | inr j =>
          simp only [Sum.elim_inr]
          have hkj : eIdx (Sum.inr j) = k := by rw [← hk, Equiv.apply_symm_apply]
          simpa only [hkj] using h2 j
    rw [hpre, Measure.prod_prod]
    change (Measure.pi fun _ : Fin (∑ i : Fin n, d' i) => (volume : Measure ℝ))
        (Set.univ.pi fun j => s (eIdx (Sum.inl j))) *
      (Measure.pi fun _ : Fin (d (Fin.last n)) => (volume : Measure ℝ))
        (Set.univ.pi fun j => s (eIdx (Sum.inr j))) = ∏ k, volume (s k)
    rw [Measure.pi_pi, Measure.pi_pi,
      ← Fintype.prod_sum_type (fun q => volume (s (eIdx q)))]
    exact Equiv.prod_comp eIdx (fun k => volume (s k))
  have hmeas_append : Measurable (fun p : Point d' × (Fin (d (Fin.last n)) → ℝ) =>
      appendLastPoint p.1 p.2) := hmp_append.measurable
  -- Fubini transfer of `w =ᵐ w₀` to slices.
  have ht_eq : ∀ᵐ t : Fin (d (Fin.last n)) → ℝ ∂volume,
      (fun x' : Point d' => w (appendLastPoint x' t)) =ᵐ[volume]
        (fun x' : Point d' => w₀ (appendLastPoint x' t)) := by
    have hprod : ∀ᵐ p : Point d' × (Fin (d (Fin.last n)) → ℝ) ∂(volume.prod volume),
        w (appendLastPoint p.1 p.2) = w₀ (appendLastPoint p.1 p.2) :=
      hmp_append.quasiMeasurePreserving.ae hw_ae
    have hswap : ∀ᵐ p : (Fin (d (Fin.last n)) → ℝ) × Point d' ∂(volume.prod volume),
        w (appendLastPoint p.2 p.1) = w₀ (appendLastPoint p.2 p.1) :=
      (Measure.measurePreserving_swap (μ := volume) (ν := volume)).quasiMeasurePreserving.ae hprod
    exact Measure.ae_ae_of_ae_prod hswap
  -- Step 3: Set up `W = ofReal w₀`, `V = ofReal (w₀ ^ (-(s - 1)⁻¹))`, and a dyadic cube grid on the last block.
  have hs1 : 0 < s - 1 := sub_pos.2 hs
  let W : Point d → ℝ≥0∞ := fun x => ENNReal.ofReal (w₀ x)
  let V : Point d → ℝ≥0∞ := fun x => ENNReal.ofReal (w₀ x ^ (-(s - 1)⁻¹))
  have hW_meas : Measurable W := hw₀_meas.ennreal_ofReal
  have hV_meas : Measurable V := (hw₀_meas.pow_const _).ennreal_ofReal
  have hW_pos : ∀ x, 0 < W x := fun x => ENNReal.ofReal_pos.2 (hw₀_pos x)
  have hV_pos : ∀ x, 0 < V x := fun x =>
    ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hw₀_pos x) _)
  -- Helper: positive measurable function has positive integral over any non-null set.
  have setLIntegral_ne_zero_of_pos : ∀ {m : ℕ} {dm : Fin m → ℕ} {F : Point dm → ℝ≥0∞},
      Measurable F → (∀ x, 0 < F x) → ∀ R : Rectangle dm,
        ∫⁻ x in rectangle R, F x ∂volume ≠ 0 := by
    intro m dm F hFm hFp R h0
    have hae : ∀ᵐ x ∂(volume.restrict (rectangle R)), F x = 0 :=
      (lintegral_eq_zero_iff hFm).1 h0
    rw [ae_iff] at hae
    have hsub : rectangle R ⊆ {x | ¬ F x = 0} := fun x _ => (hFp x).ne'
    have hnull : volume.restrict (rectangle R) (rectangle R) = 0 := measure_mono_null hsub hae
    rw [Measure.restrict_apply_self] at hnull
    exact Weighted.volume_rectangle_ne_zero R hnull
  -- Helper: `W` and `V` have finite `measureAverage` on every cube product `R ∈ cubeRectangles d`.
  have hW_avg_ne_top : ∀ R : Rectangle d, Weighted.measureAverage volume R W ≠ ∞ := by
    intro R
    unfold Weighted.measureAverage
    have hK : IsCompact (Set.univ.pi fun k : Fin (∑ i, d i) =>
        Set.Icc ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
          ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : rectangle R ⊆ Set.univ.pi fun k : Fin (∑ i, d i) =>
        Set.Icc ((R (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
          ((R (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) := by
      intro x hx k _
      have hxk := hx (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
      rw [Equiv.apply_symm_apply] at hxk
      exact ⟨hxk.1.le, hxk.2⟩
    have hint : IntegrableOn w₀ (rectangle R) volume :=
      (hw₀_loc.integrableOn_isCompact hK).mono_set hsub
    have htop : ∫⁻ x in rectangle R, W x ∂volume ≠ ∞ := by
      refine ne_top_of_le_ne_top hint.2.ne (lintegral_mono fun x => ?_)
      simp only [W, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact ENNReal.div_ne_top htop (Weighted.volume_rectangle_ne_zero R)
  have hW_avg_ne_zero : ∀ R : Rectangle d, Weighted.measureAverage volume R W ≠ 0 := by
    intro R
    unfold Weighted.measureAverage
    exact ENNReal.div_ne_zero.2
      ⟨setLIntegral_ne_zero_of_pos hW_meas hW_pos R, Weighted.volume_rectangle_ne_top R⟩
  have hAp_rect : ∀ R ∈ Weighted.cubeRectangles d,
      Weighted.measureAverage volume R W * (Weighted.measureAverage volume R V) ^ (s - 1) ≤
        ENNReal.ofReal A := by
    intro R hR
    refine le_trans ?_ hA₀
    unfold Weighted.rectangularCharacteristic
    exact le_iSup₂_of_le R hR le_rfl
  have hV_avg_ne_top : ∀ R ∈ Weighted.cubeRectangles d, Weighted.measureAverage volume R V ≠ ∞ := by
    intro R hR htop
    have hprod := hAp_rect R hR
    rw [htop, ENNReal.top_rpow_of_pos hs1, ENNReal.mul_top (hW_avg_ne_zero R)] at hprod
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hprod)
  -- Construct the standard dyadic `CubeGrid` on the last block `ℝ^{d (Fin.last n)}`.
  let kLast : ℕ := d (Fin.last n)
  let dyadicBox (l : ℤ) (m : Fin kLast → ℤ) : BoxIntegral.Box (Fin kLast) :=
    ⟨fun j => (m j : ℝ) * (2 : ℝ) ^ l,
     fun j => ((m j : ℝ) + 1) * (2 : ℝ) ^ l,
     fun j => by
       have h2 : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
       nlinarith⟩
  let Dlast : CubeGrid kLast :=
    { cubes := fun l => Set.range (dyadicBox l)
      side_length := by
        rintro l _ ⟨m, rfl⟩ j
        dsimp only [dyadicBox]
        ring
      pairwise_disjoint := by
        intro l Q hQ R hR hne
        rcases hQ with ⟨m₁, rfl⟩
        rcases hR with ⟨m₂, rfl⟩
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        apply hne
        have hm : m₁ = m₂ := by
          funext j
          have h2 : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
          have h1a : (m₁ j : ℝ) * (2 : ℝ) ^ l < x j := ((BoxIntegral.Box.mem_coe _).1 hx₁ j).1
          have h1b : x j ≤ ((m₁ j : ℝ) + 1) * (2 : ℝ) ^ l := ((BoxIntegral.Box.mem_coe _).1 hx₁ j).2
          have h2a : (m₂ j : ℝ) * (2 : ℝ) ^ l < x j := ((BoxIntegral.Box.mem_coe _).1 hx₂ j).1
          have h2b : x j ≤ ((m₂ j : ℝ) + 1) * (2 : ℝ) ^ l := ((BoxIntegral.Box.mem_coe _).1 hx₂ j).2
          have hlt1 : (m₁ j : ℝ) < (m₂ j : ℝ) + 1 := by nlinarith
          have hlt2 : (m₂ j : ℝ) < (m₁ j : ℝ) + 1 := by nlinarith
          have hi1 : m₁ j < m₂ j + 1 := by exact_mod_cast hlt1
          have hi2 : m₂ j < m₁ j + 1 := by exact_mod_cast hlt2
          omega
        subst hm
        rfl
      covers := by
        intro l x
        let m : Fin kLast → ℤ := fun j => ⌈x j / (2 : ℝ) ^ l⌉ - 1
        refine ⟨dyadicBox l m, ⟨m, rfl⟩, fun j => ?_⟩
        have h2 : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
        dsimp only [dyadicBox, m]
        have hlt : (⌈x j / (2 : ℝ) ^ l⌉ : ℝ) - 1 < x j / (2 : ℝ) ^ l := by
          linarith [Int.ceil_lt_add_one (x j / (2 : ℝ) ^ l)]
        have hle : x j / (2 : ℝ) ^ l ≤ (⌈x j / (2 : ℝ) ^ l⌉ : ℝ) := Int.le_ceil _
        constructor
        · push_cast
          exact (lt_div_iff₀ h2).1 hlt
        · push_cast
          have h1 : x j ≤ (⌈x j / (2 : ℝ) ^ l⌉ : ℝ) * (2 : ℝ) ^ l := (div_le_iff₀ h2).1 hle
          linarith
      nested := by
        intro l₁ l₂ Q R hQ hR
        rcases hQ with ⟨m₁, rfl⟩
        rcases hR with ⟨m₂, rfl⟩
        by_cases hdis : Disjoint (dyadicBox l₁ m₁ : Set (Fin kLast → ℝ)) (dyadicBox l₂ m₂)
        · exact Or.inl hdis
        · rw [Set.not_disjoint_iff] at hdis
          obtain ⟨x, hx₁, hx₂⟩ := hdis
          rcases le_total l₁ l₂ with hle | hle
          · refine Or.inr (Or.inl fun y hy => ?_)
            intro j
            have h2₁ : (0 : ℝ) < (2 : ℝ) ^ l₁ := by positivity
            have hr : (2 : ℝ) ^ l₂ = (2 : ℝ) ^ (l₂ - l₁).toNat * (2 : ℝ) ^ l₁ := by
              have hsub : l₂ = ((l₂ - l₁).toNat : ℤ) + l₁ := by omega
              conv_lhs => rw [hsub, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
            have h1a : (m₁ j : ℝ) * (2 : ℝ) ^ l₁ < x j := ((BoxIntegral.Box.mem_coe _).1 hx₁ j).1
            have h1b : x j ≤ ((m₁ j : ℝ) + 1) * (2 : ℝ) ^ l₁ := ((BoxIntegral.Box.mem_coe _).1 hx₁ j).2
            have h2a : (m₂ j : ℝ) * (2 : ℝ) ^ l₂ < x j := ((BoxIntegral.Box.mem_coe _).1 hx₂ j).1
            have h2b : x j ≤ ((m₂ j : ℝ) + 1) * (2 : ℝ) ^ l₂ := ((BoxIntegral.Box.mem_coe _).1 hx₂ j).2
            rw [hr] at h2a h2b
            have hlt1 : ((m₂ j * (2 : ℤ) ^ (l₂ - l₁).toNat : ℤ) : ℝ) < ((m₁ j + 1 : ℤ) : ℝ) := by
              push_cast
              nlinarith
            have hlt2 : (m₁ j : ℝ) < (((m₂ j + 1) * (2 : ℤ) ^ (l₂ - l₁).toNat : ℤ) : ℝ) := by
              push_cast
              nlinarith
            have hi1 : m₂ j * (2 : ℤ) ^ (l₂ - l₁).toNat ≤ m₁ j := by
              have : m₂ j * (2 : ℤ) ^ (l₂ - l₁).toNat < m₁ j + 1 := by exact_mod_cast hlt1
              omega
            have hi2 : m₁ j + 1 ≤ (m₂ j + 1) * (2 : ℤ) ^ (l₂ - l₁).toNat := by
              have : m₁ j < (m₂ j + 1) * (2 : ℤ) ^ (l₂ - l₁).toNat := by exact_mod_cast hlt2
              omega
            have hy1 := ((BoxIntegral.Box.mem_coe _).1 hy j).1
            have hy2 := ((BoxIntegral.Box.mem_coe _).1 hy j).2
            dsimp only [dyadicBox] at hy1 hy2 ⊢
            rw [hr]
            have hhi1 : (m₂ j : ℝ) * (2 : ℝ) ^ (l₂ - l₁).toNat ≤ (m₁ j : ℝ) := by
              exact_mod_cast hi1
            have hhi2 : (m₁ j : ℝ) + 1 ≤ ((m₂ j : ℝ) + 1) * (2 : ℝ) ^ (l₂ - l₁).toNat := by
              exact_mod_cast hi2
            constructor <;> nlinarith
          · refine Or.inr (Or.inr fun y hy => ?_)
            intro j
            have h2₂ : (0 : ℝ) < (2 : ℝ) ^ l₂ := by positivity
            have hr : (2 : ℝ) ^ l₁ = (2 : ℝ) ^ (l₁ - l₂).toNat * (2 : ℝ) ^ l₂ := by
              have hsub : l₁ = ((l₁ - l₂).toNat : ℤ) + l₂ := by omega
              conv_lhs => rw [hsub, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
            have h1a : (m₁ j : ℝ) * (2 : ℝ) ^ l₁ < x j := ((BoxIntegral.Box.mem_coe _).1 hx₁ j).1
            have h1b : x j ≤ ((m₁ j : ℝ) + 1) * (2 : ℝ) ^ l₁ := ((BoxIntegral.Box.mem_coe _).1 hx₁ j).2
            have h2a : (m₂ j : ℝ) * (2 : ℝ) ^ l₂ < x j := ((BoxIntegral.Box.mem_coe _).1 hx₂ j).1
            have h2b : x j ≤ ((m₂ j : ℝ) + 1) * (2 : ℝ) ^ l₂ := ((BoxIntegral.Box.mem_coe _).1 hx₂ j).2
            rw [hr] at h1a h1b
            have hlt1 : ((m₁ j * (2 : ℤ) ^ (l₁ - l₂).toNat : ℤ) : ℝ) < ((m₂ j + 1 : ℤ) : ℝ) := by
              push_cast
              nlinarith
            have hlt2 : (m₂ j : ℝ) < (((m₁ j + 1) * (2 : ℤ) ^ (l₁ - l₂).toNat : ℤ) : ℝ) := by
              push_cast
              nlinarith
            have hi1 : m₁ j * (2 : ℤ) ^ (l₁ - l₂).toNat ≤ m₂ j := by
              have : m₁ j * (2 : ℤ) ^ (l₁ - l₂).toNat < m₂ j + 1 := by exact_mod_cast hlt1
              omega
            have hi2 : m₂ j + 1 ≤ (m₁ j + 1) * (2 : ℤ) ^ (l₁ - l₂).toNat := by
              have : m₂ j < (m₁ j + 1) * (2 : ℤ) ^ (l₁ - l₂).toNat := by exact_mod_cast hlt2
              omega
            have hy1 := ((BoxIntegral.Box.mem_coe _).1 hy j).1
            have hy2 := ((BoxIntegral.Box.mem_coe _).1 hy j).2
            dsimp only [dyadicBox] at hy1 hy2 ⊢
            rw [hr]
            have hhi1 : (m₁ j : ℝ) * (2 : ℝ) ^ (l₁ - l₂).toNat ≤ (m₂ j : ℝ) := by
              exact_mod_cast hi1
            have hhi2 : (m₂ j : ℝ) + 1 ≤ ((m₁ j : ℝ) + 1) * (2 : ℝ) ^ (l₁ - l₂).toNat := by
              exact_mod_cast hi2
            constructor <;> nlinarith }
  -- Step 4: For any fixed cube product `R' ∈ cubeRectangles d'`, differentiate in the last block.
  have hae_single : ∀ R' ∈ Weighted.cubeRectangles d',
      ∀ᵐ t : Fin kLast → ℝ ∂volume,
        Weighted.measureAverage volume R' (fun x' => W (appendLastPoint x' t)) *
          (Weighted.measureAverage volume R' (fun x' => V (appendLastPoint x' t))) ^ (s - 1) ≤
            ENNReal.ofReal A := by
    intro R' hR'
    let uW : (Fin kLast → ℝ) → ℝ≥0∞ := fun t => ∫⁻ x' in rectangle R', W (appendLastPoint x' t)
    let uV : (Fin kLast → ℝ) → ℝ≥0∞ := fun t => ∫⁻ x' in rectangle R', V (appendLastPoint x' t)
    have huW_meas : Measurable uW :=
      (hW_meas.comp hmeas_append).lintegral_prod_left'
    have huV_meas : Measurable uV :=
      (hV_meas.comp hmeas_append).lintegral_prod_left'
    have hsnoc_mem : ∀ (l : ℤ) (Q : BoxIntegral.Box (Fin kLast)), Q ∈ Dlast.cubes l →
        Fin.snoc R' Q ∈ Weighted.cubeRectangles d := by
      intro l Q hQ i j j'
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        rw [Dlast.side_length l Q hQ j, Dlast.side_length l Q hQ j']
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact hR' i j j'
    have hQ_vol_ne_top : ∀ Q : BoxIntegral.Box (Fin kLast),
        volume (Q : Set (Fin kLast → ℝ)) ≠ ∞ := by
      intro Q
      rw [BoxIntegral.Box.coe_eq_pi, Real.volume_pi_Ioc]
      exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
    have huW_fin : ∀ Q ∈ Dlast.cubes 0, ∫⁻ y in (Q : Set (Fin kLast → ℝ)), uW y ≠ ∞ := by
      intro Q hQ htop
      have havg := Weighted.measureAverage_snoc R' Q hW_meas
      have hne := hW_avg_ne_top (Fin.snoc R' Q)
      rw [havg] at hne
      apply hne
      have hc : Weighted.cubeAverage volume Q uW = ∞ := by
        unfold Weighted.cubeAverage
        rw [htop, ENNReal.top_div_of_ne_top (hQ_vol_ne_top Q)]
      rw [hc, ENNReal.top_div_of_ne_top (Weighted.volume_rectangle_ne_top R')]
    have huV_fin : ∀ Q ∈ Dlast.cubes 0, ∫⁻ y in (Q : Set (Fin kLast → ℝ)), uV y ≠ ∞ := by
      intro Q hQ htop
      have havg := Weighted.measureAverage_snoc R' Q hV_meas
      have hne := hV_avg_ne_top (Fin.snoc R' Q) (hsnoc_mem 0 Q hQ)
      rw [havg] at hne
      apply hne
      have hc : Weighted.cubeAverage volume Q uV = ∞ := by
        unfold Weighted.cubeAverage
        rw [htop, ENNReal.top_div_of_ne_top (hQ_vol_ne_top Q)]
      rw [hc, ENNReal.top_div_of_ne_top (Weighted.volume_rectangle_ne_top R')]
    filter_upwards [Weighted.ae_tendsto_cubeAverage Dlast huW_meas huW_fin,
      Weighted.ae_tendsto_cubeAverage Dlast huV_meas huV_fin] with t htW htV
    choose Q hQmem hQt using fun j : ℕ => Dlast.covers (-(j : ℤ)) t
    have htW' := htW Q hQmem (fun j => (BoxIntegral.Box.mem_coe _).2 (hQt j))
    have htV' := htV Q hQmem (fun j => (BoxIntegral.Box.mem_coe _).2 (hQt j))
    have hV0 : volume (rectangle R') ≠ 0 := Weighted.volume_rectangle_ne_zero R'
    have hVtop : volume (rectangle R') ≠ ∞ := Weighted.volume_rectangle_ne_top R'
    have hlimW : Filter.Tendsto
        (fun j => Weighted.measureAverage volume (Fin.snoc R' (Q j)) W) Filter.atTop
        (nhds (Weighted.measureAverage volume R' (fun x' => W (appendLastPoint x' t)))) := by
      have heq : (fun j => Weighted.measureAverage volume (Fin.snoc R' (Q j)) W) =
          (fun j => Weighted.cubeAverage volume (Q j) uW / volume (rectangle R')) :=
        funext fun j => Weighted.measureAverage_snoc R' (Q j) hW_meas
      rw [heq]
      exact ENNReal.Tendsto.div_const htW' (Or.inr hV0)
    have hlimV : Filter.Tendsto
        (fun j => (Weighted.measureAverage volume (Fin.snoc R' (Q j)) V) ^ (s - 1)) Filter.atTop
        (nhds ((Weighted.measureAverage volume R' (fun x' => V (appendLastPoint x' t))) ^ (s - 1))) := by
      have hdiv : Filter.Tendsto
          (fun j => Weighted.measureAverage volume (Fin.snoc R' (Q j)) V) Filter.atTop
          (nhds (uV t / volume (rectangle R'))) := by
        have heq : (fun j => Weighted.measureAverage volume (Fin.snoc R' (Q j)) V) =
            (fun j => Weighted.cubeAverage volume (Q j) uV / volume (rectangle R')) :=
          funext fun j => Weighted.measureAverage_snoc R' (Q j) hV_meas
        rw [heq]
        exact ENNReal.Tendsto.div_const htV' (Or.inr hV0)
      exact (ENNReal.continuous_rpow_const (y := s - 1)).continuousAt.tendsto.comp hdiv
    have hW_slice_ne_zero :
        Weighted.measureAverage volume R' (fun x' => W (appendLastPoint x' t)) ≠ 0 := by
      unfold Weighted.measureAverage
      have hmeas_t : Measurable (fun x' : Point d' => W (appendLastPoint x' t)) :=
        hW_meas.comp (hmeas_append.comp (measurable_id.prodMk measurable_const))
      exact ENNReal.div_ne_zero.2
        ⟨setLIntegral_ne_zero_of_pos hmeas_t (fun x' => hW_pos _) R', hVtop⟩
    have hV_slice_ne_zero :
        (Weighted.measureAverage volume R' (fun x' => V (appendLastPoint x' t))) ^ (s - 1) ≠ 0 := by
      have hmeas_t : Measurable (fun x' : Point d' => V (appendLastPoint x' t)) :=
        hV_meas.comp (hmeas_append.comp (measurable_id.prodMk measurable_const))
      have hbase_ne_zero :
          Weighted.measureAverage volume R' (fun x' => V (appendLastPoint x' t)) ≠ 0 := by
        unfold Weighted.measureAverage
        exact ENNReal.div_ne_zero.2
          ⟨setLIntegral_ne_zero_of_pos hmeas_t (fun x' => hV_pos _) R', hVtop⟩
      intro h0
      rw [ENNReal.rpow_eq_zero_iff] at h0
      rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hbase_ne_zero h1
      · linarith
    have hlim_prod : Filter.Tendsto
        (fun j => Weighted.measureAverage volume (Fin.snoc R' (Q j)) W *
          (Weighted.measureAverage volume (Fin.snoc R' (Q j)) V) ^ (s - 1)) Filter.atTop
        (nhds (Weighted.measureAverage volume R' (fun x' => W (appendLastPoint x' t)) *
          (Weighted.measureAverage volume R' (fun x' => V (appendLastPoint x' t))) ^ (s - 1))) :=
      ENNReal.Tendsto.mul hlimW (Or.inl hW_slice_ne_zero) hlimV (Or.inl hV_slice_ne_zero)
    exact le_of_tendsto hlim_prod
      (Filter.Eventually.of_forall fun j => hAp_rect _ (hsnoc_mem (-(j : ℤ)) (Q j) (hQmem j)))
  -- Step 5: Intersect over the countable family of rational cube products and the Fubini set.
  let RatCubeRect := (∀ i : Fin n, Fin (d' i) → ℚ) × (Fin n → {r : ℚ // 0 < r})
  let mkRatRect : RatCubeRect → Rectangle d' := fun p i =>
    ⟨fun j => (p.1 i j : ℝ),
     fun j => (p.1 i j : ℝ) + (p.2 i : ℝ),
     fun j => lt_add_of_pos_right _ (Rat.cast_pos.2 (p.2 i).2)⟩
  have hmkRat_mem : ∀ p : RatCubeRect, mkRatRect p ∈ Weighted.cubeRectangles d' := by
    intro p i j j'
    dsimp only [mkRatRect]
    ring
  have hall_rat : ∀ᵐ t : Fin kLast → ℝ ∂volume, ∀ p : RatCubeRect,
      Weighted.measureAverage volume (mkRatRect p) (fun x' => W (appendLastPoint x' t)) *
        (Weighted.measureAverage volume (mkRatRect p) (fun x' => V (appendLastPoint x' t))) ^ (s - 1) ≤
          ENNReal.ofReal A := by
    rw [ae_all_iff]
    exact fun p => hae_single (mkRatRect p) (hmkRat_mem p)
  -- Step 6: On the common full-measure set, pass from rational cube products to every `R' ∈ cubeRectangles d'`.
  filter_upwards [ht_eq, hall_rat] with t ht_eq_t hrat_t
  rw [Weighted.rectangularCharacteristic_congr_ae s ht_eq_t]
  unfold Weighted.rectangularCharacteristic
  refine iSup₂_le fun R' hR' => ?_
  change Weighted.measureAverage volume R' (fun x' => W (appendLastPoint x' t)) *
        (Weighted.measureAverage volume R' (fun x' => V (appendLastPoint x' t))) ^ (s - 1) ≤
      ENNReal.ofReal A
  -- Extract the side lengths `L i > 0` of `R'`.
  let j₀ : ∀ i : Fin n, Fin (d' i) := fun i => ⟨0, hd i.castSucc⟩
  let L : Fin n → ℝ := fun i => (R' i).upper (j₀ i) - (R' i).lower (j₀ i)
  have hL_pos : ∀ i : Fin n, 0 < L i := fun i => sub_pos.2 ((R' i).lower_lt_upper (j₀ i))
  have hL_eq : ∀ (i : Fin n) (j : Fin (d' i)), (R' i).upper j = (R' i).lower j + L i := by
    intro i j
    have h := hR' i j (j₀ i)
    dsimp only [L]
    linarith
  -- Choose a base dyadic precision `N` with `4 / 2^N < L i` for every `i : Fin n`.
  have hN_ex : ∀ i : Fin n, ∃ N : ℕ, (4 : ℝ) / (2 : ℝ) ^ N < L i := by
    intro i
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (hL_pos i) (by norm_num : (0 : ℝ) < 4))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, ?_⟩
    rw [one_div_pow] at hN
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).1 hN
    have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have := mul_lt_mul_of_pos_right hmul h2
    field_simp at this ⊢
    linarith
  choose Nf hNf using hN_ex
  let N : ℕ := Finset.univ.sup Nf
  have hN_bound : ∀ i : Fin n, (4 : ℝ) / (2 : ℝ) ^ N < L i := by
    intro i
    have hle : Nf i ≤ N := Finset.le_sup (Finset.mem_univ i)
    have hpow : (2 : ℝ) ^ Nf i ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hle
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow).trans_lt (hNf i)
  -- Explicit monotone inner dyadic-rational approximation `R'_k` increasing to the open rectangle of `R'`.
  let pSeq : ℕ → RatCubeRect := fun k =>
    (fun i j => ((⌊(R' i).lower j * (2 : ℝ) ^ (N + k)⌋ + 1 : ℤ) : ℚ) / (2 : ℚ) ^ (N + k),
     fun i =>
      ⟨((⌊L i * (2 : ℝ) ^ (N + k)⌋ - 2 : ℤ) : ℚ) / (2 : ℚ) ^ (N + k), by
        have hpow : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + k) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_add_right N k)
        have h4 : (4 : ℝ) < L i * (2 : ℝ) ^ (N + k) := by
          have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)).1 (hN_bound i)
          nlinarith [hL_pos i]
        have hfl : (4 : ℤ) ≤ ⌊L i * (2 : ℝ) ^ (N + k)⌋ := Int.le_floor.2 (by exact_mod_cast h4.le)
        have hnum : (0 : ℚ) < ((⌊L i * (2 : ℝ) ^ (N + k)⌋ - 2 : ℤ) : ℚ) := by
          have : (0 : ℤ) < ⌊L i * (2 : ℝ) ^ (N + k)⌋ - 2 := by omega
          exact_mod_cast this
        exact div_pos hnum (by positivity)⟩)
  let Rseq : ℕ → Rectangle d' := fun k => mkRatRect (pSeq k)
  have hRseq_lower : ∀ (k : ℕ) (i : Fin n) (j : Fin (d' i)),
      (Rseq k i).lower j = ((⌊(R' i).lower j * (2 : ℝ) ^ (N + k)⌋ : ℝ) + 1) / (2 : ℝ) ^ (N + k) := by
    intro k i j
    dsimp only [Rseq, mkRatRect, pSeq]
    push_cast
    rfl
  have hRseq_upper : ∀ (k : ℕ) (i : Fin n) (j : Fin (d' i)),
      (Rseq k i).upper j =
        ((⌊(R' i).lower j * (2 : ℝ) ^ (N + k)⌋ : ℝ) +
          (⌊L i * (2 : ℝ) ^ (N + k)⌋ : ℝ) - 1) / (2 : ℝ) ^ (N + k) := by
    intro k i j
    dsimp only [Rseq, mkRatRect, pSeq]
    push_cast
    ring
  -- Check monotonicity `rectangle (Rseq k) ⊆ rectangle (Rseq (k + 1))`.
  have hRseq_mono : Monotone (fun k => rectangle (Rseq k)) := by
    refine monotone_nat_of_le_succ fun k x hx => ?_
    intro i j
    have hxk := hx i j
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (N + k) := by positivity
    have h2' : (2 : ℝ) ^ (N + (k + 1)) = 2 * (2 : ℝ) ^ (N + k) := by
      rw [← Nat.add_assoc, pow_succ, mul_comm]
    have ha_fl1 : (⌊(R' i).lower j * (2 : ℝ) ^ (N + (k + 1))⌋ : ℤ) ≤
        2 * ⌊(R' i).lower j * (2 : ℝ) ^ (N + k)⌋ + 1 := by
      have hlt : (R' i).lower j * (2 : ℝ) ^ (N + (k + 1)) <
          ((2 * ⌊(R' i).lower j * (2 : ℝ) ^ (N + k)⌋ + 2 : ℤ) : ℝ) := by
        rw [h2']
        push_cast
        linarith [Int.lt_floor_add_one ((R' i).lower j * (2 : ℝ) ^ (N + k))]
      have hlt' : ⌊(R' i).lower j * (2 : ℝ) ^ (N + (k + 1))⌋ <
          2 * ⌊(R' i).lower j * (2 : ℝ) ^ (N + k)⌋ + 2 := Int.floor_lt.2 hlt
      omega
    have ha_fl2 : 2 * ⌊(R' i).lower j * (2 : ℝ) ^ (N + k)⌋ ≤
        ⌊(R' i).lower j * (2 : ℝ) ^ (N + (k + 1))⌋ := by
      refine Int.le_floor.2 ?_
      rw [h2']
      push_cast
      linarith [Int.floor_le ((R' i).lower j * (2 : ℝ) ^ (N + k))]
    have hL_fl2 : 2 * ⌊L i * (2 : ℝ) ^ (N + k)⌋ ≤ ⌊L i * (2 : ℝ) ^ (N + (k + 1))⌋ := by
      refine Int.le_floor.2 ?_
      rw [h2']
      push_cast
      linarith [Int.floor_le (L i * (2 : ℝ) ^ (N + k))]
    have hlow_le : (Rseq (k + 1) i).lower j ≤ (Rseq k i).lower j := by
      rw [hRseq_lower, hRseq_lower, h2']
      have hcast : (⌊(R' i).lower j * (2 : ℝ) ^ (N + (k + 1))⌋ : ℝ) ≤
          2 * (⌊(R' i).lower j * (2 : ℝ) ^ (N + k)⌋ : ℝ) + 1 := by exact_mod_cast ha_fl1
      rw [h2'] at hcast
      rw [div_le_div_iff₀ (by positivity) h2]
      nlinarith
    have hup_le : (Rseq k i).upper j ≤ (Rseq (k + 1) i).upper j := by
      rw [hRseq_upper, hRseq_upper, h2']
      have hcast1 : 2 * (⌊(R' i).lower j * (2 : ℝ) ^ (N + k)⌋ : ℝ) ≤
          (⌊(R' i).lower j * (2 : ℝ) ^ (N + (k + 1))⌋ : ℝ) := by exact_mod_cast ha_fl2
      have hcast2 : 2 * (⌊L i * (2 : ℝ) ^ (N + k)⌋ : ℝ) ≤
          (⌊L i * (2 : ℝ) ^ (N + (k + 1))⌋ : ℝ) := by exact_mod_cast hL_fl2
      rw [h2'] at hcast1 hcast2
      rw [div_le_div_iff₀ h2 (by positivity)]
      nlinarith
    exact ⟨lt_of_le_of_lt hlow_le hxk.1, le_trans hxk.2 hup_le⟩
  -- Identify `⋃ k, rectangle (Rseq k)` with the open product `openRect`.
  let openRect : Set (Point d') :=
    Set.univ.pi fun k : Fin (∑ i : Fin n, d' i) =>
      Set.Ioo ((R' (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
        ((R' (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2)
  have hrect_pi : rectangle R' =
      Set.univ.pi fun k : Fin (∑ i : Fin n, d' i) =>
        Set.Ioc ((R' (finSigmaFinEquiv.symm k).1).lower (finSigmaFinEquiv.symm k).2)
          ((R' (finSigmaFinEquiv.symm k).1).upper (finSigmaFinEquiv.symm k).2) := by
    ext x
    simp only [rectangle, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioc]
    constructor
    · intro hx k
      have h := hx (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
      rwa [Equiv.apply_symm_apply] at h
    · intro hx i j
      have h := hx (finSigmaFinEquiv ⟨i, j⟩)
      rwa [Equiv.symm_apply_apply] at h
  have hopen_ae : openRect =ᵐ[volume] rectangle R' := by
    rw [hrect_pi]
    exact (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ => volume)).trans
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ => volume)).symm
  have hunion : (⋃ k : ℕ, rectangle (Rseq k)) = openRect := by
    ext x
    simp only [Set.mem_iUnion, openRect, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo]
    constructor
    · rintro ⟨k, hxk⟩ q
      set i := (finSigmaFinEquiv.symm q).1
      set j := (finSigmaFinEquiv.symm q).2
      have hq : x q = x (finSigmaFinEquiv ⟨i, j⟩) := by rw [Equiv.apply_symm_apply]
      have hmem := hxk i j
      rw [← hq, hRseq_lower, hRseq_upper] at hmem
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (N + k) := by positivity
      have h1 : (R' i).lower j < ((⌊(R' i).lower j * (2 : ℝ) ^ (N + k)⌋ : ℝ) + 1) / (2 : ℝ) ^ (N + k) := by
        rw [lt_div_iff₀ h2]
        exact Int.lt_floor_add_one _
      have h2' : ((⌊(R' i).lower j * (2 : ℝ) ^ (N + k)⌋ : ℝ) +
          (⌊L i * (2 : ℝ) ^ (N + k)⌋ : ℝ) - 1) / (2 : ℝ) ^ (N + k) < (R' i).upper j := by
        rw [div_lt_iff₀ h2, hL_eq i j]
        have hf1 := Int.floor_le ((R' i).lower j * (2 : ℝ) ^ (N + k))
        have hf2 := Int.floor_le (L i * (2 : ℝ) ^ (N + k))
        linarith
      exact ⟨lt_trans h1 hmem.1, lt_of_le_of_lt hmem.2 h2'⟩
    · intro hx
      have hk_ex : ∀ q : Fin (∑ i : Fin n, d' i), ∃ k : ℕ,
          (3 : ℝ) / (2 : ℝ) ^ (N + k) <
            min (x q - (R' (finSigmaFinEquiv.symm q).1).lower (finSigmaFinEquiv.symm q).2)
              ((R' (finSigmaFinEquiv.symm q).1).upper (finSigmaFinEquiv.symm q).2 - x q) := by
        intro q
        have hmin_pos : 0 < min (x q - (R' (finSigmaFinEquiv.symm q).1).lower (finSigmaFinEquiv.symm q).2)
            ((R' (finSigmaFinEquiv.symm q).1).upper (finSigmaFinEquiv.symm q).2 - x q) :=
          lt_min (sub_pos.2 (hx q).1) (sub_pos.2 (hx q).2)
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hmin_pos (by norm_num : (0 : ℝ) < 3))
          (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨k, ?_⟩
        rw [one_div_pow] at hk
        have h1 : (3 : ℝ) / (2 : ℝ) ^ k <
            min (x q - (R' (finSigmaFinEquiv.symm q).1).lower (finSigmaFinEquiv.symm q).2)
              ((R' (finSigmaFinEquiv.symm q).1).upper (finSigmaFinEquiv.symm q).2 - x q) := by
          rw [div_lt_iff₀ (by positivity)]
          have hmul := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).1 hk
          have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have := mul_lt_mul_of_pos_right hmul h2k
          field_simp at this ⊢
          linarith
        have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (N + k) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_add_left k N)
        exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow).trans_lt h1
      choose kf hkf using hk_ex
      let K : ℕ := Finset.univ.sup kf
      refine ⟨K, fun i j => ?_⟩
      let q : Fin (∑ i : Fin n, d' i) := finSigmaFinEquiv ⟨i, j⟩
      have hq_eq : finSigmaFinEquiv.symm q = ⟨i, j⟩ := Equiv.symm_apply_apply _ _
      have hK_ge : kf q ≤ K := Finset.le_sup (Finset.mem_univ q)
      have hpow : (2 : ℝ) ^ (N + kf q) ≤ (2 : ℝ) ^ (N + K) :=
        pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hK_ge N)
      have h3 : (3 : ℝ) / (2 : ℝ) ^ (N + K) <
          min (x q - (R' i).lower j) ((R' i).upper j - x q) := by
        have h := (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow).trans_lt (hkf q)
        generalize hp : finSigmaFinEquiv.symm q = p at h
        rw [hq_eq] at hp
        subst hp
        exact h
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (N + K) := by positivity
      rw [hRseq_lower, hRseq_upper]
      have hlow_ub : ((⌊(R' i).lower j * (2 : ℝ) ^ (N + K)⌋ : ℝ) + 1) / (2 : ℝ) ^ (N + K) ≤
          (R' i).lower j + 1 / (2 : ℝ) ^ (N + K) := by
        rw [add_div]
        gcongr
        exact (div_le_iff₀ h2).2 (Int.floor_le _)
      have hup_lb : (R' i).upper j - 3 / (2 : ℝ) ^ (N + K) <
          ((⌊(R' i).lower j * (2 : ℝ) ^ (N + K)⌋ : ℝ) +
            (⌊L i * (2 : ℝ) ^ (N + K)⌋ : ℝ) - 1) / (2 : ℝ) ^ (N + K) := by
        rw [lt_div_iff₀ h2, hL_eq i j]
        have hf1 := Int.lt_floor_add_one ((R' i).lower j * (2 : ℝ) ^ (N + K))
        have hf2 := Int.lt_floor_add_one (L i * (2 : ℝ) ^ (N + K))
        have h3' : (3 : ℝ) / (2 : ℝ) ^ (N + K) * (2 : ℝ) ^ (N + K) = 3 := by field_simp
        nlinarith
      have hmin1 := lt_of_lt_of_le h3 (min_le_left _ _)
      have hmin2 := lt_of_lt_of_le h3 (min_le_right _ _)
      constructor
      · have : (1 : ℝ) / (2 : ℝ) ^ (N + K) < 3 / (2 : ℝ) ^ (N + K) :=
          div_lt_div_of_pos_right (by norm_num) h2
        linarith
      · linarith
  -- Pass to the limit in volume and both set lintegrals using `tendsto_measure_iUnion_atTop`.
  have hW_t_meas : Measurable (fun x' : Point d' => W (appendLastPoint x' t)) :=
    hW_meas.comp (hmeas_append.comp (measurable_id.prodMk measurable_const))
  have hV_t_meas : Measurable (fun x' : Point d' => V (appendLastPoint x' t)) :=
    hV_meas.comp (hmeas_append.comp (measurable_id.prodMk measurable_const))
  have hvol_lim : Filter.Tendsto (fun k => volume (rectangle (Rseq k))) Filter.atTop
      (nhds (volume (rectangle R'))) := by
    have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := (volume : Measure (Point d'))) hRseq_mono
    change Filter.Tendsto (fun k => volume (rectangle (Rseq k))) Filter.atTop
      (nhds (volume (⋃ k, rectangle (Rseq k)))) at h
    rwa [hunion, measure_congr hopen_ae] at h
  have hW_lim : Filter.Tendsto
      (fun k => ∫⁻ x' in rectangle (Rseq k), W (appendLastPoint x' t) ∂volume) Filter.atTop
      (nhds (∫⁻ x' in rectangle R', W (appendLastPoint x' t) ∂volume)) := by
    let μW : Measure (Point d') := volume.withDensity (fun x' => W (appendLastPoint x' t))
    have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μW) hRseq_mono
    change Filter.Tendsto (fun k => μW (rectangle (Rseq k))) Filter.atTop
      (nhds (μW (⋃ k, rectangle (Rseq k)))) at h
    rw [hunion] at h
    have hopen_m : MeasurableSet openRect :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have h1 : (fun k => μW (rectangle (Rseq k))) =
        (fun k => ∫⁻ x' in rectangle (Rseq k), W (appendLastPoint x' t) ∂volume) :=
      funext fun k => withDensity_apply _ (Weighted.measurableSet_rectangle (Rseq k))
    have h2 : μW openRect = ∫⁻ x' in rectangle R', W (appendLastPoint x' t) ∂volume := by
      rw [withDensity_apply _ hopen_m, setLIntegral_congr hopen_ae]
    rwa [h1, h2] at h
  have hV_lim : Filter.Tendsto
      (fun k => ∫⁻ x' in rectangle (Rseq k), V (appendLastPoint x' t) ∂volume) Filter.atTop
      (nhds (∫⁻ x' in rectangle R', V (appendLastPoint x' t) ∂volume)) := by
    let μV : Measure (Point d') := volume.withDensity (fun x' => V (appendLastPoint x' t))
    have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μV) hRseq_mono
    change Filter.Tendsto (fun k => μV (rectangle (Rseq k))) Filter.atTop
      (nhds (μV (⋃ k, rectangle (Rseq k)))) at h
    rw [hunion] at h
    have hopen_m : MeasurableSet openRect :=
      MeasurableSet.univ_pi fun _ => measurableSet_Ioo
    have h1 : (fun k => μV (rectangle (Rseq k))) =
        (fun k => ∫⁻ x' in rectangle (Rseq k), V (appendLastPoint x' t) ∂volume) :=
      funext fun k => withDensity_apply _ (Weighted.measurableSet_rectangle (Rseq k))
    have h2 : μV openRect = ∫⁻ x' in rectangle R', V (appendLastPoint x' t) ∂volume := by
      rw [withDensity_apply _ hopen_m, setLIntegral_congr hopen_ae]
    rwa [h1, h2] at h
  have hR'0 : volume (rectangle R') ≠ 0 := Weighted.volume_rectangle_ne_zero R'
  have hR'top : volume (rectangle R') ≠ ∞ := Weighted.volume_rectangle_ne_top R'
  have havgW_lim : Filter.Tendsto
      (fun k => Weighted.measureAverage volume (Rseq k) (fun x' => W (appendLastPoint x' t)))
      Filter.atTop
      (nhds (Weighted.measureAverage volume R' (fun x' => W (appendLastPoint x' t)))) :=
    ENNReal.Tendsto.div hW_lim (Or.inr hR'0) hvol_lim (Or.inl hR'top)
  have havgV_lim : Filter.Tendsto
      (fun k => (Weighted.measureAverage volume (Rseq k) (fun x' => V (appendLastPoint x' t))) ^ (s - 1))
      Filter.atTop
      (nhds ((Weighted.measureAverage volume R' (fun x' => V (appendLastPoint x' t))) ^ (s - 1))) :=
    (ENNReal.continuous_rpow_const (y := s - 1)).continuousAt.tendsto.comp
      (ENNReal.Tendsto.div hV_lim (Or.inr hR'0) hvol_lim (Or.inl hR'top))
  have hW_ne0 : Weighted.measureAverage volume R' (fun x' => W (appendLastPoint x' t)) ≠ 0 := by
    unfold Weighted.measureAverage
    exact ENNReal.div_ne_zero.2
      ⟨setLIntegral_ne_zero_of_pos hW_t_meas (fun x' => hW_pos _) R', hR'top⟩
  have hV_ne0 : (Weighted.measureAverage volume R' (fun x' => V (appendLastPoint x' t))) ^ (s - 1) ≠ 0 := by
    have hbase : Weighted.measureAverage volume R' (fun x' => V (appendLastPoint x' t)) ≠ 0 := by
      unfold Weighted.measureAverage
      exact ENNReal.div_ne_zero.2
        ⟨setLIntegral_ne_zero_of_pos hV_t_meas (fun x' => hV_pos _) R', hR'top⟩
    intro h0
    rw [ENNReal.rpow_eq_zero_iff] at h0
    rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hbase h1
    · linarith
  have hprod_lim : Filter.Tendsto
      (fun k => Weighted.measureAverage volume (Rseq k) (fun x' => W (appendLastPoint x' t)) *
        (Weighted.measureAverage volume (Rseq k) (fun x' => V (appendLastPoint x' t))) ^ (s - 1))
      Filter.atTop
      (nhds (Weighted.measureAverage volume R' (fun x' => W (appendLastPoint x' t)) *
        (Weighted.measureAverage volume R' (fun x' => V (appendLastPoint x' t))) ^ (s - 1))) :=
    ENNReal.Tendsto.mul havgW_lim (Or.inl hW_ne0) havgV_lim (Or.inl hV_ne0)
  exact le_of_tendsto hprod_lim (Filter.Eventually.of_forall fun k => hrat_t (pSeq k))

end Zygmund.DyadicFamilies.HalfOpen.IndependentSide
