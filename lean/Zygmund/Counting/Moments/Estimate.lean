module

public import Zygmund.Counting.Moments.Tail
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

open MeasureTheory Filter
open scoped ENNReal Classical Topology

public section

namespace Zygmund.HalfOpen

noncomputable section

universe u v

private theorem eLpNorm_tsum_le_of_one_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) {q : ℝ}
    (hq : 1 ≤ q) :
    eLpNorm (fun x => ∑' n, f n x) (ENNReal.ofReal q) μ ≤
      ∑' n, eLpNorm (f n) (ENNReal.ofReal q) μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let p := ENNReal.ofReal q
  have hp0 : p ≠ 0 := by positivity
  have hp1 : 1 ≤ p := by simpa [p] using ENNReal.ofReal_le_ofReal hq
  have hpr : p.toReal = q := ENNReal.toReal_ofReal hq0.le
  let F (k : ℕ) : X → ℝ≥0∞ := fun x => ∑ n ∈ Finset.range k, f n x
  have hF (k : ℕ) : Measurable (F k) := Finset.measurable_sum _ fun n _ => hf n
  have hMono : Monotone F := fun _ _ huv _ =>
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 huv)
  have hEq : eLpNorm (fun x => ∑' n, f n x) p μ = ⨆ k, eLpNorm (F k) p μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (Measurable.tsum hf).aestronglyMeasurable]
    simp_rw [eNorm_eq_self, hpr, ENNReal.tsum_eq_iSup_nat]
    change (∫⁻ x, (⨆ k, F k x) ^ q ∂μ) ^ (1 / q) = _
    simp_rw [ENNReal.iSup_rpow_of_pos hq0]
    rw [lintegral_iSup (fun k => (hF k).pow_const q)
      (fun _ _ hk x => ENNReal.rpow_le_rpow (hMono hk x) hq0.le)]
    rw [ENNReal.iSup_rpow_of_pos (one_div_pos.2 hq0)]
    refine iSup_congr fun k => ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (hF k).aestronglyMeasurable, hpr]
    simp
  change eLpNorm _ p μ ≤ _
  rw [hEq]
  refine iSup_le fun k => ?_
  calc
    eLpNorm (F k) p μ ≤ ∑ n ∈ Finset.range k, eLpNorm (f n) p μ := by
      have hFun : F k = ∑ n ∈ Finset.range k, f n := by
        funext x
        simp [F, Finset.sum_apply]
      rw [hFun]
      exact eLpNorm_sum_le hp1
    _ ≤ _ := sum_le_tsum _

private theorem ofReal_two_rpow_neg {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal ((2 : ℝ) ^ (-a)) = (2⁻¹ : ℝ≥0∞) ^ a := by
  rw [Real.rpow_neg_eq_inv_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) ha,
    ENNReal.ofReal_inv_of_pos zero_lt_two]
  norm_num

private theorem dyadic_tail_tendsto_zero {q : ℝ} (hq : 0 < q) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    Tendsto (fun n : ℕ =>
      ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * q))) * c) atTop (𝓝 0) := by
  have hBase : (2⁻¹ : ℝ≥0∞) ^ q < 1 := ENNReal.rpow_lt_one (by norm_num) hq
  have hDecay : Tendsto (fun n : ℕ => ((2⁻¹ : ℝ≥0∞) ^ q) ^ (n + 1)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hBase).comp (tendsto_add_atTop_nat 1)
  have hDecay' := ENNReal.Tendsto.mul_const hDecay (Or.inr hc)
  have hTerm (n : ℕ) :
      ENNReal.ofReal ((2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * q))) =
        ((2⁻¹ : ℝ≥0∞) ^ q) ^ (n + 1) := by
    rw [ofReal_two_rpow_neg (mul_nonneg (Nat.cast_nonneg _) hq.le), mul_comm _ q,
      ENNReal.rpow_mul, ENNReal.rpow_natCast]
  simpa only [hTerm, zero_mul] using hDecay'

private theorem measure_iInter_eq_zero_of_bounds {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {E : ℕ → Set X} {a : ℕ → ℝ≥0∞} (hE : Antitone E)
    (hMeas : ∀ n, MeasurableSet (E n)) (hFinite : μ (E 0) ≠ ⊤)
    (hBounds : ∀ n, μ (E n) ≤ a n) (hZero : Tendsto a atTop (𝓝 0)) :
    μ (⋂ n, E n) = 0 := by
  have hInter := tendsto_measure_iInter_atTop (fun n => (hMeas n).nullMeasurableSet) hE ⟨0, hFinite⟩
  exact le_antisymm (le_of_tendsto_of_tendsto' hInter hZero hBounds) zero_le

private def levelLayer {X : Type*} (S : Set X) (E : ℕ → Set X) : ℕ → Set X
  | 0 => S \ E 0
  | n + 1 => E n \ E (n + 1)

private theorem iUnion_levelLayer {X : Type*} {S : Set X} {E : ℕ → Set X}
    (hSub : ∀ n, E n ⊆ S) :
    (⋃ n, levelLayer S E n) = S \ ⋂ n, E n := by
  ext x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    rcases n with _ | n
    · exact ⟨hn.1, fun hi => hn.2 (Set.mem_iInter.1 hi 0)⟩
    · exact ⟨hSub n hn.1, fun hi => hn.2 (Set.mem_iInter.1 hi (n + 1))⟩
  · intro hx
    have hExit : ∃ n, x ∉ E n := by
      simpa only [Set.mem_iInter, not_forall] using hx.2
    have hOut := Nat.find_spec hExit
    rcases hk : Nat.find hExit with _ | n
    · exact Set.mem_iUnion.2 ⟨0, hx.1, hk ▸ hOut⟩
    · have hIn : x ∈ E n := by
        by_contra hNot
        have hMin := Nat.find_min' hExit hNot
        omega
      exact Set.mem_iUnion.2 ⟨n + 1, hIn, hk ▸ hOut⟩

private theorem disjoint_levelLayer {X : Type*} {S : Set X} {E : ℕ → Set X}
    (hAnti : Antitone E) : Pairwise (Function.onFun Disjoint (levelLayer S E)) := by
  suffices hOrdered : ∀ a b : ℕ, a < b → Disjoint (levelLayer S E a) (levelLayer S E b) by
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact hOrdered a b h
    · exact (hOrdered b a h).symm
  intro a b hab
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  apply Set.disjoint_left.2
  intro x hx hy
  rcases a with _ | a
  · exact hx.2 (hAnti (Nat.zero_le b) hy.1)
  · exact hx.2 (hAnti (by omega : a + 1 ≤ b) hy.1)

private theorem levelLayer_partition {X : Type*} {S : Set X} {E : ℕ → Set X}
    (hSub : ∀ n, E n ⊆ S) (hAnti : Antitone E) :
    (⋃ n, levelLayer S E n) = S \ ⋂ n, E n ∧
      Pairwise (Function.onFun Disjoint (levelLayer S E)) :=
  ⟨iUnion_levelLayer hSub, disjoint_levelLayer hAnti⟩

/-- The passage from local overlap to L^q. The decreasing levels at `K = jq` leave a null intersection.
Minkowski on their successive differences gives the dyadic series bound. -/
theorem localOverlapMoment : LocalOverlapMoment.{u, v} := by
  intro ι X _ _ μ I hI η hη hη1 hSparse A hA hMono hLocal q hq
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let r : ℝ := 1 / q
  have hr : 0 < r := one_div_pos.2 hq0
  let S := familyShadow I
  have hS : MeasurableSet S := MeasurableSet.iUnion hI
  let η' := ENNReal.ofReal η
  have hη' : η' ≠ 0 := by positivity
  have hη'fin : η' ≠ ⊤ := ENNReal.ofReal_ne_top
  have hη'invfin : η'⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hη'
  let K (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) * q
  have hK (n : ℕ) : 0 ≤ K n := by dsimp [K]; positivity
  let a (n : ℕ) := ENNReal.ofReal (A (K n))
  let b (n : ℕ) := (2⁻¹ : ℝ≥0∞) ^ (n + 1) * a n
  have hb0 : 0 < b 0 := by
    have ha : 0 < A (K 0) := zero_lt_one.trans_le (hA _ (hK 0))
    exact pos_iff_ne_zero.2 (mul_ne_zero (by norm_num) (ENNReal.ofReal_pos.2 ha).ne')
  have hSeries : momentSeries A q = ∑' n, b n := rfl
  by_cases hFin : μ S = ⊤
  · have hSeriesPos : momentSeries A q ≠ 0 := ne_of_gt
      (hb0.trans_le ((le_tsum b 0).trans_eq hSeries.symm))
    rw [show familyShadow I = S by rfl, hFin, ENNReal.top_rpow_of_pos hr]
    rw [ENNReal.mul_top (mul_ne_zero (by norm_num) (ne_of_gt (ENNReal.rpow_pos
      (pos_iff_ne_zero.2 hη') hη'fin))), ENNReal.top_mul hSeriesPos]
    exact le_top
  -- The density levels start at index zero.
  let E (n : ℕ) := {x | ENNReal.ofReal (2 * A (K n)) < familyOverlap I x}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_lt measurable_const (measurable_familyOverlap hI)
  have hSub (n : ℕ) : E n ⊆ S := by
    intro x hx
    by_contra hNot
    change ENNReal.ofReal (2 * A (K n)) < familyOverlap I x at hx
    rw [familyOverlap_eq_zero_of_notMem_shadow hNot] at hx
    exact (not_lt_of_ge zero_le) hx
  have hAnti : Antitone E := by
    intro n k hnk x hx
    have hKnk : K n ≤ K k := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hnk) hq0.le
    apply lt_of_le_of_lt _ (show ENNReal.ofReal (2 * A (K k)) < familyOverlap I x from hx)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hMono (hK n) (hK k) hKnk) two_pos.le)
  have hTail (n : ℕ) : μ (E n) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-K n)) * (η'⁻¹ * μ S) :=
    measure_level_local_overlap hI hη hSparse hLocal (lt_top_iff_ne_top.2 hFin) (hK n) (hA _ (hK n))
  have hNull : μ (⋂ n, E n) = 0 :=
    measure_iInter_eq_zero_of_bounds hAnti hE
      (ne_top_of_le_ne_top hFin (measure_mono (hSub 0))) hTail
      (dyadic_tail_tendsto_zero hq0 (ENNReal.mul_ne_top hη'invfin hFin))
  let L := levelLayer S E
  have hPartition : (⋃ n, L n) = S \ ⋂ n, E n := (levelLayer_partition hSub hAnti).1
  let g (n : ℕ) := (L n).indicator (fun _ => ENNReal.ofReal (2 * A (K n)))
  have hL (n : ℕ) : MeasurableSet (L n) := by
    cases n with
    | zero => exact hS.diff (hE 0)
    | succ n => exact (hE n).diff (hE (n + 1))
  have hg (n : ℕ) : Measurable (g n) := measurable_const.indicator (hL n)
  have hPointwise : ∀ᵐ x ∂μ, familyOverlap I x ≤ ∑' n, g n x := by
    have hOutside : ∀ᵐ x ∂μ, x ∉ ⋂ n, E n := by
      rw [ae_iff]
      convert hNull using 2
      ext x
      simp
    filter_upwards [hOutside] with x hx
    by_cases hxS : x ∈ S
    · have hxUnion : x ∈ ⋃ n, L n := hPartition.symm ▸ (show x ∈ S \ ⋂ n, E n from ⟨hxS, hx⟩)
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hxUnion
      have hNot : x ∉ E n := by
        cases n with
        | zero => exact hn.2
        | succ n => exact hn.2
      have hBound : familyOverlap I x ≤ ENNReal.ofReal (2 * A (K n)) := le_of_not_gt hNot
      have hgx : g n x = ENNReal.ofReal (2 * A (K n)) := Set.indicator_of_mem hn _
      exact hBound.trans (hgx ▸ le_tsum (fun n => g n x) n)
    · rw [familyOverlap_eq_zero_of_notMem_shadow hxS]
      exact zero_le
  let C := 4 * η' ^ (-r) * (μ S) ^ r
  have hηpow : 1 ≤ η' ^ (-r) := ENNReal.one_le_rpow_of_le_one_of_neg
    (by simpa only [η', ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hη1) (by linarith)
  have hNorm (n : ℕ) : eLpNorm (g n) (ENNReal.ofReal q) μ =
      (2 * a n) * (μ (L n)) ^ r := by
    have hExp : ENNReal.ofReal q ≠ 0 := by positivity
    rw [eLpNorm_indicator_const (hL n).nullMeasurableSet hExp ENNReal.ofReal_ne_top,
      eNorm_eq_self, ENNReal.toReal_ofReal hq0.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [a, r]
  have hFirst : (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by simp)
  have hLayerMeasure (n : ℕ) :
      (μ (L n)) ^ r ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ (n + 1) * η' ^ (-r) * (μ S) ^ r := by
    cases n with
    | zero =>
      rw [pow_one, hFirst, one_mul]
      refine (ENNReal.rpow_le_rpow (measure_mono Set.sdiff_subset) hr.le).trans ?_
      exact le_mul_of_one_le_left zero_le hηpow
    | succ n =>
      have hScale : (ENNReal.ofReal ((2 : ℝ) ^ (-K n))) ^ r = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
        rw [ofReal_two_rpow_neg (hK n), ← ENNReal.rpow_mul]
        have hKr : K n * r = ((n + 1 : ℕ) : ℝ) := by
          change (((n + 1 : ℕ) : ℝ) * q) * (1 / q) = _
          rw [mul_assoc, mul_one_div_cancel hq0.ne', mul_one]
        rw [hKr, ENNReal.rpow_natCast]
      have hMove : 2 * (2⁻¹ : ℝ≥0∞) ^ (n + 1 + 1) = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
        rw [pow_succ, ← mul_left_comm, hFirst, mul_one]
      rw [hMove]
      calc
        (μ (L (n + 1))) ^ r ≤ (μ (E n)) ^ r :=
          ENNReal.rpow_le_rpow (measure_mono Set.sdiff_subset) hr.le
        _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ (-K n)) * (η'⁻¹ * μ S)) ^ r :=
          ENNReal.rpow_le_rpow (hTail n) hr.le
        _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
            hScale, ENNReal.inv_rpow, ENNReal.rpow_neg, mul_assoc]
  have hTerm (n : ℕ) : eLpNorm (g n) (ENNReal.ofReal q) μ ≤ C * b n := by
    rw [hNorm]
    refine (mul_le_mul' le_rfl (hLayerMeasure n)).trans_eq ?_
    unfold C b
    calc
      _ = (2 * 2) * η' ^ (-r) * (μ S) ^ r * ((2⁻¹ : ℝ≥0∞) ^ (n + 1) * a n) := by ac_rfl
      _ = _ := by norm_num
  calc
    eLpNorm (familyOverlap I) (ENNReal.ofReal q) μ ≤
        eLpNorm (fun x => ∑' n, g n x) (ENNReal.ofReal q) μ :=
      eLpNorm_mono_eNorm_ae (measurable_familyOverlap hI).aestronglyMeasurable (by simpa using hPointwise)
    _ ≤ ∑' n, eLpNorm (g n) (ENNReal.ofReal q) μ := eLpNorm_tsum_le_of_one_le hg hq
    _ ≤ ∑' n, C * b n := tsum_le_tsum hTerm
    _ = _ := ENNReal.tsum_mul_left

end

end Zygmund.HalfOpen
