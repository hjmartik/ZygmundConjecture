module

public import Zygmund.Continuous.Comparison
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open BoxIntegral Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Zygmund.HalfOpen.Boundaries

open Zygmund.RectangleGeometry Zygmund.Endpoint Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.Continuous (openRectangle openRectangle_eq_interior scaleRectangles)

variable {m : ℕ} {d : Fin m → ℕ}

/-- The product of the closed coordinate intervals of a rectangle. -/
@[expose] public def closedRectangle (R : Rectangle d) : Set (Point d) :=
  Icc (lowerCoord R) (upperCoord R)

private theorem mem_closedRectangle (R : Rectangle d) (x : Point d) :
    x ∈ closedRectangle R ↔ ∀ i j,
      (R i).lower j ≤ x (finSigmaFinEquiv ⟨i, j⟩) ∧ x (finSigmaFinEquiv ⟨i, j⟩) ≤ (R i).upper j := by
  constructor
  · intro hx i j
    have h := And.intro (hx.1 (finSigmaFinEquiv ⟨i, j⟩)) (hx.2 (finSigmaFinEquiv ⟨i, j⟩))
    change lowerCoord R (finSigmaFinEquiv ⟨i, j⟩) ≤ x (finSigmaFinEquiv ⟨i, j⟩) ∧
      x (finSigmaFinEquiv ⟨i, j⟩) ≤ upperCoord R (finSigmaFinEquiv ⟨i, j⟩) at h
    rwa [lowerCoord, upperCoord, Equiv.symm_apply_apply] at h
  · intro hx
    constructor <;> intro k
    · obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
      change lowerCoord R (finSigmaFinEquiv ⟨i, j⟩) ≤ x (finSigmaFinEquiv ⟨i, j⟩)
      rw [lowerCoord, Equiv.symm_apply_apply]
      exact (hx i j).1
    · obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
      change x (finSigmaFinEquiv ⟨i, j⟩) ≤ upperCoord R (finSigmaFinEquiv ⟨i, j⟩)
      rw [upperCoord, Equiv.symm_apply_apply]
      exact (hx i j).2

private theorem openRectangle_subset_closed (R : Rectangle d) :
    openRectangle R ⊆ closedRectangle R := by
  intro x hx
  exact (mem_closedRectangle _ _).2 fun i j => ⟨(hx i j).1.le, (hx i j).2.le⟩

private theorem openRectangle_ae_eq_closed {μ : Measure (Point d)} (hμ : μ ≪ volume)
    (R : Rectangle d) : openRectangle R =ᵐ[μ] closedRectangle R := by
  have h : openRectangle R =ᵐ[(volume : Measure (Point d))] closedRectangle R := by
    rw [openRectangle_eq_interior, interior_rectangle, closedRectangle, volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc
  exact h.filter_mono hμ.ae_le

-- Away from the boundary, membership stabilizes under a translation tending to zero.
private theorem eventually_mem_open_translate {μ : Measure (Point d)}
    (hμ : μ ≪ volume) (R : Rectangle d) (h : ℕ → ∀ i, Fin (d i) → ℝ)
    (hzero : ∀ i j, Tendsto (fun n => h n i j) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      x ∈ openRectangle (translateRectangle R (h n)) ↔ x ∈ openRectangle R := by
  have hlow (i : Fin m) (j : Fin (d i)) :
      Tendsto (fun n => (translateRectangle R (h n) i).lower j) atTop (𝓝 ((R i).lower j)) := by
    simpa only [translateRectangle_lower, add_zero] using tendsto_const_nhds.add (hzero i j)
  have hupp (i : Fin m) (j : Fin (d i)) :
      Tendsto (fun n => (translateRectangle R (h n) i).upper j) atTop (𝓝 ((R i).upper j)) := by
    simpa only [translateRectangle_upper, add_zero] using tendsto_const_nhds.add (hzero i j)
  filter_upwards [Filter.eventuallyEqSet_iff.mp (openRectangle_ae_eq_closed hμ R)] with x hx
  by_cases ho : x ∈ openRectangle R
  · have hm (i : Fin m) (j : Fin (d i)) : ∀ᶠ n in atTop,
        (translateRectangle R (h n) i).lower j < x (finSigmaFinEquiv ⟨i, j⟩) ∧
        x (finSigmaFinEquiv ⟨i, j⟩) < (translateRectangle R (h n) i).upper j :=
      ((hlow i j).eventually_lt tendsto_const_nhds (ho i j).1).and
        (tendsto_const_nhds.eventually_lt (hupp i j) (ho i j).2)
    exact (Filter.eventually_all.2 fun i => Filter.eventually_all.2 (hm i)).mono
      fun _ hn => iff_of_true hn ho
  · have hc : x ∉ closedRectangle R := fun h => ho (hx.mpr h)
    have he : ∃ i j, x (finSigmaFinEquiv ⟨i, j⟩) < (R i).lower j ∨
        (R i).upper j < x (finSigmaFinEquiv ⟨i, j⟩) := by
      by_contra! hnone
      exact hc ((mem_closedRectangle R x).2 hnone)
    obtain ⟨i, j, hleft | hright⟩ := he
    · exact (tendsto_const_nhds.eventually_lt (hlow i j) hleft).mono
        fun _ hn => iff_of_false (fun hm => hn.not_gt (hm i j).1) ho
    · exact ((hupp i j).eventually_lt tendsto_const_nhds hright).mono
        fun _ hn => iff_of_false (fun hm => hn.not_gt (hm i j).2) ho

private theorem tendsto_openMass_translate {μ : Measure (Point d)} (hμ : μ ≪ volume)
    (R : Rectangle d) (h : ℕ → ∀ i, Fin (d i) → ℝ)
    (hzero : ∀ i j, Tendsto (fun n => h n i j) atTop (𝓝 0))
    {B : Set (Point d)} (hBm : MeasurableSet B) (hBfin : μ B ≠ ⊤)
    (hsub : ∀ n : ℕ, openRectangle (translateRectangle R (h n)) ⊆ B) :
    Tendsto (fun n => μ (openRectangle (translateRectangle R (h n)))) atTop
      (𝓝 (μ (openRectangle R))) := by
  have hm (Q : Rectangle d) : MeasurableSet (openRectangle Q) := by
    rw [openRectangle_eq_interior]
    exact isOpen_interior.measurableSet
  simp_rw [← lintegral_indicator_one (hm _)]
  refine tendsto_lintegral_filter_of_dominated_convergence (B.indicator (1 : Point d → ℝ≥0∞))
    (Eventually.of_forall fun n => measurable_const.indicator (hm (translateRectangle R (h n))))
    (Eventually.of_forall fun n => ae_of_all μ fun x => ?_) ?_ ?_
  · grw [hsub n]
  · rwa [lintegral_indicator_one hBm]
  · simpa only [Pi.one_def, tendsto_indicator_const_apply_iff_eventually] using
      eventually_mem_open_translate hμ R h hzero

private theorem tendsto_openAverage_translate {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    (hμ : μ ≪ volume) {f : Point d → ℝ} (hf : LocallyIntegrable f μ) (R : Rectangle d)
    (hR : μ (openRectangle R) ≠ 0) (h : ℕ → ∀ i, Fin (d i) → ℝ)
    (hzero : ∀ i j, Tendsto (fun n => h n i j) atTop (𝓝 0))
    (hsmall : ∀ n i j, |h n i j| ≤ ((R i).upper j - (R i).lower j) / 2) :
    Tendsto (fun n => (∫⁻ y in openRectangle (translateRectangle R (h n)),
      ENNReal.ofReal |f y| ∂μ) / μ (openRectangle (translateRectangle R (h n)))) atTop
      (𝓝 ((∫⁻ y in openRectangle R, ENNReal.ofReal |f y| ∂μ) / μ (openRectangle R))) := by
  let B : Set (Point d) := Icc
    (fun k => (3 * lowerCoord R k - upperCoord R k) / 2)
    (fun k => (3 * upperCoord R k - lowerCoord R k) / 2)
  have hB : IsCompact B := isCompact_Icc
  have hdouble : concentricDilate 2 R ⊆ B := by
    intro y hy
    constructor <;> intro k
    · change (3 * lowerCoord R k - upperCoord R k) / 2 ≤ y k
      obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
      rw [lowerCoord, upperCoord, Equiv.symm_apply_apply]
      linarith [(abs_lt.1 (hy i j)).1]
    · change y k ≤ (3 * upperCoord R k - lowerCoord R k) / 2
      obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
      rw [lowerCoord, upperCoord, Equiv.symm_apply_apply]
      linarith [(abs_lt.1 (hy i j)).2]
  have hsub : ∀ n : ℕ, openRectangle (translateRectangle R (h n)) ⊆ B := fun n => by
    rw [openRectangle_eq_interior]
    exact (interior_translateRectangle_subset_concentricDilate_two R (h n) (hsmall n)).trans hdouble
  have hm (Q : Rectangle d) : MeasurableSet (openRectangle Q) := by
    rw [openRectangle_eq_interior]
    exact isOpen_interior.measurableSet
  let ν := μ.withDensity (fun y => ENNReal.ofReal |f y|)
  have hν : ν ≪ volume := (withDensity_absolutelyContinuous μ _).trans hμ
  have hνB : ν B ≠ ⊤ := by
    rw [withDensity_apply _ hB.isClosed.measurableSet]
    simpa only [← Real.eNorm_eq_ofReal_abs] using (hf.integrableOn_isCompact hB).hasFiniteIntegral.ne
  have hLν := tendsto_openMass_translate hν R h hzero hB.isClosed.measurableSet hνB hsub
  have hLμ := tendsto_openMass_translate hμ R h hzero hB.isClosed.measurableSet
    hB.measure_lt_top.ne hsub
  have hRf : μ (openRectangle R) ≠ ⊤ :=
    ((measure_mono (openRectangle_subset_closed R)).trans_lt isCompact_Icc.measure_lt_top).ne
  have hdiv := ENNReal.Tendsto.div hLν (Or.inr hR) hLμ (Or.inl hRf)
  simpa only [ν, withDensity_apply _ (hm _)] using hdiv

/-- For a translation-invariant family, its open and closed maximal functions
agree at every point. Small translates with the point in their interior
approximate each closed-rectangle average. -/
public theorem setAverageMaximal_open_eq_closed {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    (hμ : μ ≪ volume) {G : Set (Rectangle d)}
    (hG : ∀ R ∈ G, ∀ h, translateRectangle R h ∈ G) {f : Point d → ℝ}
    (hf : LocallyIntegrable f μ) :
    setAverageMaximal μ openRectangle G f = setAverageMaximal μ closedRectangle G f := by
  funext x
  have havg (R : Rectangle d) :
      (∫⁻ y in openRectangle R, ENNReal.ofReal |f y| ∂μ) / μ (openRectangle R) =
        (∫⁻ y in closedRectangle R, ENNReal.ofReal |f y| ∂μ) / μ (closedRectangle R) := by
    have h := openRectangle_ae_eq_closed hμ R
    rw [Measure.restrict_congr_set h, measure_congr h]
  apply le_antisymm
  · refine iSup_le fun R => iSup_le fun hR => iSup_le fun hx => ?_
    rw [havg]
    exact le_iSup₂_of_le R hR (le_iSup_of_le (openRectangle_subset_closed R hx) le_rfl)
  · refine iSup_le fun R => iSup_le fun hR => iSup_le fun hx => ?_
    rw [← havg]
    by_cases hnull : μ (openRectangle R) = 0
    · rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure, ENNReal.zero_div]
      exact zero_le
    let shift (n : ℕ) (i : Fin m) (j : Fin (d i)) : ℝ :=
      (x (finSigmaFinEquiv ⟨i, j⟩) - ((R i).lower j + (R i).upper j) / 2) / ((n : ℝ) + 2)
    have hlarge : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hzero (i : Fin m) (j : Fin (d i)) : Tendsto (fun n => shift n i j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlarge
    have hxclosed (i : Fin m) (j : Fin (d i)) :
        |x (finSigmaFinEquiv ⟨i, j⟩) - ((R i).lower j + (R i).upper j) / 2| ≤
          ((R i).upper j - (R i).lower j) / 2 := by
      have h := (mem_closedRectangle _ _).1 hx i j
      rw [abs_le]
      constructor <;> linarith [h.1, h.2]
    have hsmall (n : ℕ) (i : Fin m) (j : Fin (d i)) :
        |shift n i j| ≤ ((R i).upper j - (R i).lower j) / 2 := by
      dsimp only [shift]
      rw [abs_div, abs_of_pos (by positivity : 0 < (n : ℝ) + 2)]
      have hn : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (div_le_self (abs_nonneg _) hn).trans (hxclosed i j)
    have hxopen (n : ℕ) : x ∈ openRectangle (translateRectangle R (shift n)) := by
      rw [openRectangle_eq_interior, mem_interior_rectangle_iff]
      intro i j
      let a := x (finSigmaFinEquiv ⟨i, j⟩) - ((R i).lower j + (R i).upper j) / 2
      let t := 1 / ((n : ℝ) + 2)
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [translateRectangle_side]
      simp only [translateRectangle_lower, translateRectangle_upper]
      have heq : x (finSigmaFinEquiv ⟨i, j⟩) -
          (((R i).lower j + shift n i j) + ((R i).upper j + shift n i j)) / 2 =
          a * (1 - t) := by dsimp [a, t, shift]; ring
      rw [heq, abs_mul, abs_of_pos (sub_pos.2 ht1)]
      have hw : 0 < ((R i).upper j - (R i).lower j) / 2 := by
        linarith [(R i).lower_lt_upper j]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hxclosed i j) (sub_nonneg.2 ht1.le))
        (mul_lt_of_lt_one_right hw (sub_lt_self _ ht0))
    apply le_of_tendsto (tendsto_openAverage_translate hμ hf R hnull shift hzero hsmall)
    exact Eventually.of_forall fun n =>
      le_iSup₂_of_le (translateRectangle R (shift n)) (hG R hR (shift n))
        (le_iSup_of_le (hxopen n) le_rfl)

/-- Open and closed products give the same maximal function for every prescribed
set of side lengths, including the continuous Zygmund families. -/
public theorem scaleMaximal_open_eq_closed {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    (hμ : μ ≪ volume) (S : Set (Fin m → ℝ)) {f : Point d → ℝ} (hf : LocallyIntegrable f μ) :
    setAverageMaximal μ openRectangle (scaleRectangles S) f =
      setAverageMaximal μ closedRectangle (scaleRectangles S) f :=
  setAverageMaximal_open_eq_closed hμ
    (fun _ hR h => _root_.Zygmund.DyadicFamilies.Continuous.translateRectangle_mem_scaleRectangles hR h) hf

/-- The pointwise equality for the continuous graph family and a density
integrable on compact sets. -/
public theorem weightedZygmundMaximal_open_eq_closed {n : ℕ} {e : Fin (n + 1) → ℕ}
    (phi : (Fin n → Ioi (0 : ℝ)) → Ioi (0 : ℝ))
    {w f : Point e → ℝ} (hw : LocallyIntegrable w volume)
    (hf : LocallyIntegrable f (Weighted.weightedMeasure w)) :
    setAverageMaximal (Weighted.weightedMeasure w) openRectangle (zygmundRectangles e phi) f =
      setAverageMaximal (Weighted.weightedMeasure w) closedRectangle (zygmundRectangles e phi) f := by
  let _ : IsLocallyFiniteMeasure (Weighted.weightedMeasure w) :=
    _root_.Zygmund.DyadicFamilies.Continuous.isLocallyFiniteMeasure_weightedMeasure hw
  have hμ : Weighted.weightedMeasure w ≪ volume := withDensity_absolutelyContinuous _ _
  exact setAverageMaximal_open_eq_closed hμ
    (fun _ hR h => translateRectangle_mem_zygmundRectangles hR h) hf

end Zygmund.HalfOpen.Boundaries
