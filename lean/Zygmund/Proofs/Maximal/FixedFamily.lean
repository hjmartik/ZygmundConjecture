module

public import Zygmund.Specification.FixedFamily
import Zygmund.FixedFamily.Exhaustion.FixedFamily
import Zygmund.HalfOpen.Boundaries.Continuous
import Zygmund.FixedFamily.Weighted.Absorption
import Zygmund.FixedFamily.Weighted.Levelset
import Zygmund.FixedFamily.Weighted.SingleMoment
import Zygmund.FixedFamily.OrderedSelection.Ordered
import all Zygmund.FixedFamily.HalfOpen.Selection
import Zygmund.FixedFamily.Exhaustion.SparseLimits

/-! # Maximal and overlap estimates on a fixed family -/

namespace Zygmund.Proofs.Supporting
open _root_.Zygmund.Specification
open MeasureTheory Set
open scoped ENNReal
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.FixedFamily

private theorem fixedFamilyGeometry {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)} (h : FixedRectangleFamily S E) :
    ((E.Countable ∧ ∀ R ∈ E, MeasurableSet (S R)) ∨ (∀ R ∈ E, IsOpen (S R))) ∧
      ∀ R ∈ E, S R ⊆ closedRectangle R := by
  rcases h with ⟨hE, hS⟩ | rfl
  · exact ⟨Or.inl ⟨hE, fun R hR => (hS R hR).1⟩, fun R hR => (hS R hR).2.2⟩
  · refine ⟨Or.inr fun R _ => ?_, ?_⟩
    · change IsOpen (Zygmund.DyadicFamilies.Continuous.openRectangle R)
      rw [Zygmund.DyadicFamilies.Continuous.openRectangle_eq_interior]
      exact isOpen_interior
    · intro R _ x hx i j
      exact ⟨(hx i j).1.le, (hx i j).2.le⟩

private theorem closedRectangle_eq_library {m : ℕ} {d : Fin m → ℕ} :
    (closedRectangle : Rectangle d → Set (Point d)) =
      Zygmund.HalfOpen.Boundaries.closedRectangle := by
  funext R
  ext x
  change (∀ i j, _) ↔ x ∈ Set.Icc (Zygmund.Endpoint.Specification.lowerCoord R)
    (Zygmund.Endpoint.Specification.upperCoord R)
  constructor
  · intro hx
    constructor <;> intro k <;> obtain ⟨⟨i, j⟩, rfl⟩ := (finSigmaFinEquiv (n := d)).surjective k
    · rw [Zygmund.Endpoint.Specification.lowerCoord, Equiv.symm_apply_apply]
      exact (hx i j).1
    · rw [Zygmund.Endpoint.Specification.upperCoord, Equiv.symm_apply_apply]
      exact (hx i j).2
  · intro hx i j
    have hs := And.intro (hx.1 (finSigmaFinEquiv ⟨i, j⟩)) (hx.2 (finSigmaFinEquiv ⟨i, j⟩))
    change Zygmund.Endpoint.Specification.lowerCoord R (finSigmaFinEquiv ⟨i, j⟩) ≤
      x (finSigmaFinEquiv ⟨i, j⟩) ∧ x (finSigmaFinEquiv ⟨i, j⟩) ≤
      Zygmund.Endpoint.Specification.upperCoord R (finSigmaFinEquiv ⟨i, j⟩) at hs
    rwa [Zygmund.Endpoint.Specification.lowerCoord,
      Zygmund.Endpoint.Specification.upperCoord, Equiv.symm_apply_apply] at hs

private theorem fixedFamilyMeasureData {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    [IsLocallyFiniteMeasure μ] {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (h : FixedRectangleFamily S E) : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤ := by
  obtain ⟨hS, hsub⟩ := fixedFamilyGeometry h
  intro R hR
  refine ⟨hS.elim (fun hc => hc.2 R hR) (fun ho => (ho R hR).measurableSet), ?_⟩
  apply measure_ne_top_of_subset (hsub R hR)
  rw [closedRectangle_eq_library, Zygmund.HalfOpen.Boundaries.closedRectangle]
  exact isCompact_Icc.measure_lt_top.ne

/-- Open and closed products differ only by null faces, and translations give the
same supremum also at a point on a face. -/
public theorem openClosedMaximalAgreement : OpenClosedMaximalAgreement := by
  intro m d _ w hw _ S f hf x
  let _ : IsLocallyFiniteMeasure (weightedMeasure w) :=
    Zygmund.DyadicFamilies.Continuous.isLocallyFiniteMeasure_weightedMeasure hw
  rw [closedRectangle_eq_library]
  exact congrFun (Zygmund.HalfOpen.Boundaries.scaleMaximal_open_eq_closed
    (μ := weightedMeasure w) (withDensity_absolutelyContinuous _ _) S hf) x

/-- The half-level halo follows from the second moment of the maximal function. -/
public theorem haloFromL2 : HaloFromL2 := by
  intro m d μ _ S E h B _ hB
  exact haloOfStrongBound_countable_or_isOpen (fixedFamilyGeometry h).1
    (fun R hR => (fixedFamilyMeasureData μ h R hR).2) hB

/-- The endpoint estimate yields the strong bound at every exponent greater than one. -/
public theorem endpointToStrong : EndpointToStrong := by
  intro α hα
  obtain ⟨C, hC⟩ := fixedEndpointStrong_all_p_countable_or_isOpen hα
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro m d μ _ S E h A hA he p hp
  refine Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange.strongBound_const_mono ?_
    (hC A hA.le m d μ S E (fixedFamilyGeometry h).1
      (fun R hR => (fixedFamilyMeasureData μ h R hR).2) he p hp)
  gcongr
  exact le_max_left _ _

/-- Exhaustion by finite subfamilies passes the maximal estimates to the fixed family. -/
public theorem fixedFamilyFiniteReduction : FixedFamilyFiniteReduction := by
  intro m d μ _ S E h
  have hE := (fixedFamilyGeometry h).1.imp And.left id
  refine ⟨?_, fun α C hf => Zygmund.DyadicFamilies.FixedFamily.endpointEstimate_of_finite_subfamilies hE hf, ?_⟩
  · intro f _
    obtain ⟨F, hmono, hF, _, hsup⟩ :=
      Zygmund.DyadicFamilies.FixedFamily.exists_monotone_finite_exhaustion_pointwise (μ := μ) hE f
    exact ⟨F, hmono, hF, hsup⟩
  · intro p B hp hfin
    exact Zygmund.DyadicFamilies.FixedFamily.strongBound_of_finite_subfamilies hE
      (fun R hR => (fixedFamilyMeasureData μ h R hR).1) (zero_lt_one.trans hp) hfin

/-- Apply the ordered selection to every prefix, retaining the occurrences of the
original finite sequence. -/
public theorem orderedSparseSelection : OrderedSparseSelection := by
  classical
  intro m d μ _ S E h N I hI
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨∅, fun j => j.elim0, ?_, ?_⟩
    · refine ⟨fun _ => ∅, ?_, ?_⟩
      · rintro R ⟨i, _, _⟩
        exact i.elim0
      · rintro R ⟨i, _, _⟩
        exact i.elim0
    · simp [selectedPrefixShadow]
  let r (j : ℕ) := if hj : j < N then I ⟨j, hj⟩ else I ⟨0, hN⟩
  let keep : ℕ → Prop := Zygmund.DyadicFamilies.FixedFamily.HaloKeepIndex μ S r
  let kept := Finset.univ.filter fun j : Fin N => keep j.val
  have hkept (j : Fin N) : j ∈ kept ↔ keep j.val := by simp [kept]
  have hr {j : ℕ} (hj : j < N) : r j = I ⟨j, hj⟩ := dite_eq_left hj
  have hprefix {n : ℕ} (hn : n ≤ N) :
      r '' Zygmund.DyadicFamilies.FixedFamily.haloKeptBefore μ S r n =
        I '' {j | j.val < n ∧ j ∈ kept} := by
    rw [Zygmund.DyadicFamilies.FixedFamily.haloKeptBefore_eq]
    ext R
    constructor
    · rintro ⟨j, ⟨hj, hk⟩, rfl⟩
      exact ⟨⟨j, hj.trans_le hn⟩, ⟨hj, (hkept _).mpr hk⟩, (hr (hj.trans_le hn)).symm⟩
    · rintro ⟨j, ⟨hj, hk⟩, rfl⟩
      exact ⟨j.val, ⟨hj, (hkept _).mp hk⟩, hr j.isLt⟩
  have hshadow {n : ℕ} (hn : n ≤ N) :
      (⋃ j ∈ Zygmund.DyadicFamilies.FixedFamily.haloKeptBefore μ S r n, S (r j)) =
        selectedPrefixShadow S I kept n := by
    change (⋃ j ∈ _, S (r j)) = (⋃ j ∈ {j | j.val < n ∧ j ∈ kept}, S (I j))
    rw [← Set.biUnion_image, hprefix hn, Set.biUnion_image]
  have hd {n : ℕ} (hn : n ≤ N) :=
    Zygmund.WeightedFamilies.FixedFamily.orderedSelectionWithRepetitions μ S E r n
      (fun j hj => hr (hj.trans_le hn) ▸ hI ⟨j, hj.trans_le hn⟩) (fixedFamilyMeasureData μ h)
  refine ⟨kept, ?_, ?_, ?_⟩
  · intro j
    rw [hkept]
    unfold keep Zygmund.DyadicFamilies.FixedFamily.HaloKeepIndex
    rw [hshadow j.isLt.le, hr j.isLt]
  · have hfull : r '' Zygmund.DyadicFamilies.FixedFamily.haloKeptBefore μ S r N =
        I '' (kept : Set (Fin N)) := by
      rw [hprefix le_rfl]
      congr 1
      ext j
      exact and_iff_right j.isLt
    exact hfull ▸ (hd le_rfl).1
  · intro n hn
    have hU :
        (⋃ j ∈ {j | j < n ∧ 0 < μ (S (r j))}, S (r j)) =
          (⋃ j : Fin N, ⋃ (_ : j.val < n ∧ 0 < μ (S (I j))), S (I j)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, ⟨hj, hm⟩, hx⟩
        rw [hr (hj.trans_le hn)] at hm hx
        exact ⟨⟨j, hj.trans_le hn⟩, ⟨hj, hm⟩, hx⟩
      · rintro ⟨j, ⟨hj, hm⟩, hx⟩
        exact ⟨j.val, ⟨hj, hr j.isLt ▸ hm⟩, hr j.isLt ▸ hx⟩
    have hV : (⋃ j ∈ Set.Iio n, S (r j)) = (⋃ j : Fin N, ⋃ (_ : j.val < n), S (I j)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iio]
      constructor
      · rintro ⟨j, hj, hx⟩
        rw [hr (hj.trans_le hn)] at hx
        exact ⟨⟨j, hj.trans_le hn⟩, hj, hx⟩
      · rintro ⟨j, hj, hx⟩
        exact ⟨j.val, hj, hr j.isLt ▸ hx⟩
    have hs : Zygmund.DyadicFamilies.FixedFamily.setShadow S
        (r '' Zygmund.DyadicFamilies.FixedFamily.haloKeptBefore μ S r n) =
          selectedPrefixShadow S I kept n := by
      rw [Zygmund.DyadicFamilies.FixedFamily.setShadow_eq_biUnion, Set.biUnion_image, hshadow hn]
    exact ⟨by simpa only [hU, hs] using! (hd hn).2.1,
      fun K hK => by simpa only [hV, hs] using! (hd hn).2.2 K hK⟩

/-- The moment bound at twice the conjugate exponent is sufficient for the strong estimate. -/
public theorem sparseOverlapToStrong : SparseOverlapToStrong := by
  intro m d μ _ S E h K p A hK hhalo hp hA hm
  exact Zygmund.HalfOpen.FixedFamily.singleMomentStrong μ S E
    ((fixedFamilyGeometry h).1.imp And.left id) (fixedFamilyMeasureData μ h)
    p hp K A hK.le hA hhalo hm

/-- Pairing the selected averages with the overlap gives the logarithmic integral. -/
public theorem selectedOverlapPairing : SelectedOverlapPairing := by
  intro c C γ hc hC hγ
  obtain ⟨B, hB, hb⟩ :=
    Zygmund.HalfOpen.FixedFamily.selectedPairing_of_levelset
      Zygmund.HalfOpen.FixedFamily.levelsetPairing c C γ hc hC hγ
  refine ⟨B, hB, ?_⟩
  intro m d μ _ S G h hGc hGfin f hf hpos lam hlam havg hexp
  exact hb μ S G hGc (fun R hR => (fixedFamilyMeasureData μ h R hR).1)
    hGfin f hf hpos lam hlam havg hexp

/-- The exponential estimate and the halo give the endpoint bound, with the halo
constant appearing as a single factor. -/
public theorem sparseOverlapToEndpoint : SparseOverlapToEndpoint := by
  intro γ c C hγ hc hC
  obtain ⟨B, hB, hyoung⟩ := Zygmund.DyadicFamilies.FixedFamily.young_log_exp γ c (1 / (2 * C)) hγ hc (by positivity)
  refine ⟨max (2 * B) 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro K hK m d μ _ S E h hhalo hexp
  apply (fixedFamilyFiniteReduction μ S E h).2.1
  intro F hFE hF f hf lam hlam
  let G : Set (Rectangle d) :=
    {R ∈ F | ENNReal.ofReal lam < setAverage μ (S R) fun x => ENNReal.ofReal |f x|}
  have hlevel : {x | ENNReal.ofReal lam < setAverageMaximal μ S F f x} = setShadow S G := by
    ext x
    change _ ↔ x ∈ Zygmund.DyadicFamilies.FixedFamily.setShadow S G
    rw [Zygmund.DyadicFamilies.FixedFamily.setShadow_eq_biUnion]
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [show (ENNReal.ofReal lam < setAverageMaximal μ S F f x) ↔ _ from
      Zygmund.DyadicFamilies.FixedFamily.lt_setAverageMaximal_iff]
    exact ⟨fun ⟨R, hR, hx, havg⟩ => ⟨R, ⟨hR, havg⟩, hx⟩,
      fun ⟨R, ⟨hR, havg⟩, hx⟩ => ⟨R, hR, hx, havg⟩⟩
  rw [hlevel]
  exact (Zygmund.DyadicFamilies.FixedFamily.measure_setShadow_le_of_average_gt_of_halo
    (fixedFamilyMeasureData μ h) hhalo hγ hc hC hexp hyoung hB hf.aestronglyMeasurable.aemeasurable hlam
    (F := G) (fun _ hR => hFE hR.1) (hF.subset fun _ hR => hR.1) (fun _ hR => hR.2)).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hK.le)) le_rfl)

/-- Moments and exponential integrability on a finite-measure shadow. -/
public theorem momentsAndExponentialIntegrability : MomentsAndExponentialIntegrability := by
  intro m d μ _ Ω _ hΩ H hH γ hγ
  let ν := μ.restrict Ω
  let _ : IsFiniteMeasure ν := ⟨by simpa [ν, Measure.restrict_apply_univ] using hΩ⟩
  constructor
  · intro B hB hm
    have hmoment := Zygmund.DyadicFamilies.FixedFamily.lintegral_exp_le_of_eLpNorm_le_sharp (ν := ν) hH.measurable_mk hγ hB
      (fun q hq => by
        rw [eLpNorm_congr_ae hH.ae_eq_mk.symm, show ν univ = μ Ω from Measure.restrict_apply_univ Ω]
        exact hm q hq)
    rw [← show ν univ = μ Ω from Measure.restrict_apply_univ Ω]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hmoment
    filter_upwards [hH.ae_eq_mk] with x hx
    rw [hx, neg_div]
    rfl
  · intro c C hc _ he q hq
    rw [← show ν univ = μ Ω from Measure.restrict_apply_univ Ω] at he ⊢
    exact Zygmund.DyadicFamilies.FixedFamily.eLpNorm_le_of_lintegral_exp_le_sharp hH hγ hc he hq

/-- The optimal strong and exponential powers agree. Each lies between the
optimal endpoint power and that power plus one. -/
public theorem fixedFamilyOptimalPowers : FixedFamilyOptimalPowers := by
  intro m d μ _ S E h K _ _ endpoint strong overlap he hs hx
  open Zygmund.DyadicFamilies.FixedFamily in
  have heq : endpoint = endpointPowers μ S E := by
    ext α
    constructor
    · rintro ⟨hα, C, _, hC⟩
      exact ⟨hα, C, hC⟩
    · rintro ⟨hα, C, hC⟩
      refine ⟨hα, max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
      intro f hf lam hlam
      exact (hC f hf lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange in
  have hsq : strong = fullStrongPowers μ S E := by
    ext β
    constructor
    · rintro ⟨hβ, C, _, hC⟩
      exact ⟨hβ, C, hC⟩
    · rintro ⟨hβ, C, hC⟩
      exact ⟨hβ, max C 1, zero_lt_one.trans_le (le_max_right _ _),
        fullStrongEstimate_const_mono (le_max_left _ _) hC⟩
  have hxq : overlap = generalExponentialPowers μ S E := by
    rw [generalExponentialPowers_eq_exponentialPowers (fixedFamilyGeometry h).1]
    ext γ
    constructor
    · rintro ⟨hγ, c, hc, C, _, hC⟩
      exact ⟨hγ, c, C, hc, hC⟩
    · rintro ⟨hγ, c, C, hc, hC⟩
      refine ⟨hγ, c, hc, max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
      intro G hG hfin hsp
      exact (hC G hG hfin hsp).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  have ⟨β, _, B, _, hB⟩ := hs
  rw [heq] at he
  rw [hsq] at hs
  rw [hxq] at hx
  rw [heq, hsq, hxq]
  exact optimalExponents_full_countable_or_isOpen (fixedFamilyGeometry h).1
    (fun R hR => (fixedFamilyMeasureData μ h R hR).2) (hB 2 (by norm_num)) he hs hx

/-- A strong maximal estimate gives normalized moments of sparse overlap.
For positive power the moment estimate also gives exponential integrability. -/
public theorem strongToSparseOverlap : StrongToSparseOverlap := by
  intro m d μ _ S E h β B hβ hB hstrong η hη _
  have hgeom := (fixedFamilyGeometry h).1
  have hdata := fixedFamilyMeasureData μ h
  have hmy {G : Set (Rectangle d)} (hGE : G ⊆ E) :
      (G.Countable ∧ ∀ R ∈ G, MeasurableSet (S R)) ∨ (∀ R ∈ G, IsOpen (S R)) :=
    hgeom.imp (fun h => ⟨h.1.mono hGE, fun R hR => h.2 R (hGE hR)⟩)
      (fun h R hR => h R (hGE hR))
  have hbind {G : Set (Rectangle d)} (hG : G ⊆ E) (hsp : SetSparse μ S η G) (hβp : 0 < β) :=
    fixedStrongOverlap_all_q_and_exp hβp hB hstrong hG (hmy hG)
      (fun R hR => (hdata R (hG hR)).2) hη hsp
  refine ⟨?_, fun hβp G hG hsp => ?_⟩
  · intro G hG hsp q hq
    rcases hβ.eq_or_lt with hzero | hpos
    · have hβ0 : β = 0 := hzero.symm
      rw [hβ0] at hstrong ⊢
      open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.SparseLimits in
      apply eLpNorm_setOverlap_le_of_finite (hmy hG) hη hsp (by linarith)
      intro F hFG hF
      let H : Point d → ℝ≥0∞ := fun x => ENNReal.ofReal η * setOverlap S F x
      have hFE := hFG.trans hG
      have hFdata := fun R hR => hdata R (hFE hR)
      have hFsp := setSparse_mono hsp hFG
      rcases hq.eq_or_lt with rfl | hq'
      · let U := setShadow S F
        have hU : MeasurableSet U :=
          Zygmund.DyadicFamilies.FixedFamily.measurableSet_setShadow hF.countable
            (fun R hR => (hFdata R hR).1)
        have hHm : Measurable H :=
          (Zygmund.DyadicFamilies.FixedFamily.measurable_setOverlap hF
            fun R hR => (hFdata R hR).1).const_mul _
        have hsup : Function.support H ⊆ U := by
          intro x hx
          by_contra h
          have hz : setOverlap S F x = 0 :=
            Zygmund.DyadicFamilies.FixedFamily.setOverlap_eq_zero_of_notMem h
          exact hx (by simp only [H, hz, mul_zero])
        have ht := sparse_moment_finite_of_fullStrongEstimate_gt_one hB.le hstrong hFE hF
          hFdata hFsp (q := 2) (by norm_num)
        change eLpNorm H (ENNReal.ofReal 2) μ ≤ _ at ht
        simp only [Real.rpow_zero, mul_one] at ht
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
          hHm.aestronglyMeasurable, ENNReal.toReal_ofReal (by norm_num)] at ht
        simp only [eNorm_eq_self] at ht
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict U)
          (show Real.HolderConjugate 2 2 from Real.HolderConjugate.two_two)
          (f := H) (g := fun _ => 1) hHm.aemeasurable.restrict aemeasurable_const
        simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
          Measure.restrict_apply_univ] at hhold
        have hcalc : (∫⁻ x in U, H x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal B * μ U ^ (1 / 2 : ℝ) :=
          (ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl)
            (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans ht
        change eLpNorm H (ENNReal.ofReal 1) μ ≤ _
        rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hHm.aestronglyMeasurable]
        simp only [eNorm_eq_self, Real.rpow_zero, mul_one, div_one, ENNReal.rpow_one]
        rw [← setLIntegral_eq_of_support_subset hsup]
        calc
          _ ≤ (ENNReal.ofReal B * μ U ^ (1 / 2 : ℝ)) * μ U ^ (1 / 2 : ℝ) :=
            hhold.trans (mul_le_mul' hcalc le_rfl)
          _ = _ := by
            rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num),
              show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
            rfl
      · exact sparse_moment_finite_of_fullStrongEstimate_gt_one hB.le hstrong hFE hF hFdata hFsp hq'
    · exact (hbind hG hsp hpos).1 q hq
  · simpa only [neg_div] using! (hbind hG hsp hβp).2

end Zygmund.Proofs.Supporting
