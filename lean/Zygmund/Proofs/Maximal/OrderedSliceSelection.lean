module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.Slicing
import Zygmund.Proofs.Maximal.FixedFamily
import Zygmund.Proofs.RectangularCharacteristic
import Zygmund.ChangeOfMeasure.EndpointWeights
import Zygmund.Slicing.WeightedEndpoint
import Zygmund.Weights.OrderedSelection
import Zygmund.Relabelling.PairedChildren
import Zygmund.DyadicFamilies.EstimateImplications
import Zygmund.FixedFamily.Exhaustion.SparseLimits
import Zygmund.Weights.Specification.AverageAndSparsityIdentities

/-! # The ordered half-open selection and its slices -/

open MeasureTheory BoxIntegral Set
open scoped BigOperators Classical ENNReal

namespace Zygmund.Proofs

open Zygmund.Specification

section
variable {n N : ℕ} {d : Fin (n + 1) → ℕ}

private theorem last_factor_subset (D : ∀ i, HalfOpenGrid (d i))
    (hd : 0 < d (Fin.last n)) {R S : Rectangle d}
    (hR : R ∈ halfOpenGridRectangles D) (hS : S ∈ halfOpenGridRectangles D)
    (hside : ∀ a, (R (Fin.last n)).upper a - (R (Fin.last n)).lower a ≤
      (S (Fin.last n)).upper a - (S (Fin.last n)).lower a)
    (ht : (cubeIco (R (Fin.last n)) ∩ cubeIco (S (Fin.last n))).Nonempty) :
    cubeIco (R (Fin.last n)) ⊆ cubeIco (S (Fin.last n)) := by
  let j := Fin.last n
  obtain ⟨a, ha⟩ := hR j
  obtain ⟨b, hb⟩ := hS j
  have hlen := hside ⟨0, hd⟩
  rw [(D j).side_length a (R j) ha, (D j).side_length b (S j) hb] at hlen
  have hab := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hlen
  obtain ⟨t, htR, htS⟩ := ht
  exact Zygmund.DyadicFamilies.cubeIco_subset_iff.mpr
    (Box.coe_subset_coe.mpr (Zygmund.Endpoint.le_of_mem_cubes_of_scale_le_Ico
      (D j).toProofGrid.toCubeGrid ⟨(D j).pairwise_disjoint, (D j).covers, (D j).nested⟩
      ha hb hab htR htS))

private theorem volumeIco_eq {k : ℕ} {e : Fin k → ℕ} (T : Rectangle e) :
    volume (rectangleIco T) = volume (Zygmund.RectangleGeometry.rectangle T) :=
  Zygmund.Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl T

private theorem measure_sdiff_ge_half {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAfinite : μ A ≠ ⊤)
    (hlt : μ (A ∩ B) ≤ (1 / 2 : ℝ≥0∞) * μ A) :
    ENNReal.ofReal (1 / 2) * μ A ≤ μ (A \ B) := by
  have hle : μ (A ∩ B) ≤ μ A := measure_mono Set.inter_subset_left
  have hAB : μ (A ∩ B) ≠ ⊤ := ne_top_of_le_ne_top hAfinite hle
  rw [show A \ B = A \ (A ∩ B) by
    rw [Set.inter_comm, Set.sdiff_inter_self_eq_sdiff],
    measure_sdiff Set.inter_subset_left (hA.inter hB).nullMeasurableSet hAB]
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
    one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_sub_iff_add_le_left hAB hle]
  rw [one_div, ← ENNReal.div_eq_inv_mul] at hlt
  exact (add_le_add_left hlt _).trans_eq (ENNReal.add_halves _)

/-- Every family kept by the ordered algorithm satisfies the selection conclusions. -/
public theorem isSliceSelection_of_chosen (D : ∀ i, HalfOpenGrid (d i)) (hd : ∀ i, 0 < d i)
    {F G : Set (Rectangle d)} (hF : F.Finite) (hFD : F ⊆ halfOpenGridRectangles D)
    (hsel : ChosenBySliceSelection F G) : IsSliceSelection D F G := by
  obtain ⟨N, R, kept, hRinj, hR, hord, hkeep, rfl⟩ := hsel
  let G := R '' (kept : Set (Fin N))
  let P (j : Fin N) := rectangleIco (initialProjection (R j))
  let L (j : Fin N) := cubeIco (R j (Fin.last n))
  let U (j : Fin N) := selectedPrefixShadow rectangleIco R kept j.val
  let B (j : Fin N) := ⋃ i : Fin N, ⋃ (_ : i < j ∧ i ∈ kept ∧ L j ⊆ L i), P i
  have hRm (j : Fin N) : R j ∈ {I ∈ F | ∀ J ∈ F, rectangleIco I ⊆ rectangleIco J → I = J} := by
    rw [← hR]
    exact ⟨j, rfl⟩
  have hRF (j : Fin N) : R j ∈ F := (hRm j).1
  have hRG (j : Fin N) (hj : j ∈ kept) : R j ∈ G := ⟨j, hj, rfl⟩
  have hGF : G ⊆ F := by rintro _ ⟨j, _, rfl⟩; exact hRF j
  have hinc : Incomparable G := by
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hij
    exact (hRm i).2 (R j) (hRF j) hij
  have hrectangle {k : ℕ} {e : Fin k → ℕ} (T : Rectangle e) :
      MeasurableSet (rectangleIco T) :=
    Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco T
  have hU (j : Fin N) : MeasurableSet (U j) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hrectangle _
  have hB (j : Fin N) : MeasurableSet (B j) :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hrectangle _
  let e := Zygmund.Endpoint.appendLastEquiv (d := d)
  have he : MeasurePreserving e (volume.prod volume) volume :=
    Zygmund.Endpoint.coe_appendLastEquiv (d := d) ▸
      Zygmund.Endpoint.measurePreserving_appendLastPoint
  have heR (j : Fin N) : e ⁻¹' rectangleIco (R j) = P j ×ˢ L j := by
    ext p
    change e p ∈ rectangleIco (R j) ↔ _
    rw [show e p = Zygmund.RectangleGeometry.appendLastPoint p.1 p.2 from
      congrFun Zygmund.Endpoint.coe_appendLastEquiv p]
    exact Zygmund.Endpoint.mem_rectangleIco_appendLastPoint
  have heU (j : Fin N) : e ⁻¹' (rectangleIco (R j) ∩ U j) = (P j ∩ B j) ×ˢ L j := by
    ext p
    rw [preimage_inter, heR]
    change ((p.1 ∈ P j ∧ p.2 ∈ L j) ∧ e p ∈ U j) ↔
      (p.1 ∈ P j ∧ p.1 ∈ B j) ∧ p.2 ∈ L j
    constructor
    · rintro ⟨⟨hx, ht⟩, hp⟩
      obtain ⟨i, ⟨hil, hi⟩, hiR⟩ := Set.mem_iUnion₂.mp hp
      have hiP : p ∈ P i ×ˢ L i := by rwa [← heR]
      have hsub := last_factor_subset D (hd _) (hFD (hRF j)) (hFD (hRF i))
        (hord i j hil) ⟨p.2, ht, hiP.2⟩
      exact ⟨⟨hx, Set.mem_iUnion₂.mpr ⟨i, ⟨hil, hi, hsub⟩, hiP.1⟩⟩, ht⟩
    · rintro ⟨⟨hx, hp⟩, ht⟩
      obtain ⟨i, ⟨hil, hi, hsub⟩, hxP⟩ := Set.mem_iUnion₂.mp hp
      have hiR : e p ∈ rectangleIco (R i) := by
        change p ∈ e ⁻¹' rectangleIco (R i)
        rw [heR]
        exact ⟨hxP, hsub ht⟩
      exact ⟨⟨hx, ht⟩, Set.mem_iUnion₂.mpr ⟨i, ⟨hil, hi⟩, hiR⟩⟩
  have hvolume (j : Fin N) :
      volume (rectangleIco (R j)) = volume (P j) * volume (L j) := by
    rw [← he.measure_preimage (hrectangle _).nullMeasurableSet, heR, Measure.prod_prod]
  have hoverlap (j : Fin N) :
      volume (rectangleIco (R j) ∩ U j) = volume (P j ∩ B j) * volume (L j) := by
    rw [← he.measure_preimage ((hrectangle _).inter (hU j)).nullMeasurableSet, heU, Measure.prod_prod]
  have hLvol (j : Fin N) : volume (L j) ≠ 0 ∧ volume (L j) ≠ ⊤ := by
    have hpi : L j = Set.univ.pi fun a =>
        Ico ((R j (Fin.last n)).lower a) ((R j (Fin.last n)).upper a) := by
      ext x
      simp [L, cubeIco]
    rw [hpi, Real.volume_pi_Ico]
    refine ⟨Finset.prod_ne_zero_iff.mpr fun a _ => ?_, ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top⟩
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ((R j (Fin.last n)).lower_lt_upper a))).ne'
  have hkeep' (j : Fin N) :
      j ∈ kept ↔ volume (P j ∩ B j) ≤ (1 / 2 : ℝ≥0∞) * volume (P j) := by
    rw [hkeep, hoverlap, hvolume, ← mul_assoc]
    rw [mul_comm _ (volume (L j)), mul_comm (_ * _) (volume (L j))]
    exact ENNReal.mul_le_mul_iff_right (hLvol j).1 (hLvol j).2
  have hRvol (j : Fin N) : volume (rectangleIco (R j)) ≠ ⊤ := by
    rw [volumeIco_eq]
    exact Zygmund.Weighted.volume_rectangle_ne_top _
  have hPvol (j : Fin N) : volume (P j) ≠ ⊤ := by
    change volume (rectangleIco (initialProjection (R j))) ≠ ⊤
    rw [volumeIco_eq]
    exact Zygmund.Weighted.volume_rectangle_ne_top _
  have hfull : SetSparse volume rectangleIco (1 / 2) G := by
    let index (T : Rectangle d) (hT : T ∈ G) := Classical.choose hT
    let piece (T : Rectangle d) := if hT : T ∈ G then
      rectangleIco (R (index T hT)) \ U (index T hT) else ∅
    have hp (T : Rectangle d) (hT : T ∈ G) :
        index T hT ∈ kept ∧ R (index T hT) = T := Classical.choose_spec hT
    have hpiece (i : Fin N) (hi : i ∈ kept) : piece (R i) = rectangleIco (R i) \ U i := by
      rw [show piece (R i) = _ from dite_eq_left (hRG i hi),
        hRinj (hp (R i) (hRG i hi)).2]
    refine ⟨piece, ?_, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩
      rw [hpiece i hi]
      exact ⟨((hrectangle _).diff (hU i)).nullMeasurableSet, Set.sdiff_subset,
        measure_sdiff_ge_half (hrectangle _) (hU i) (hRvol i) ((hkeep i).mp hi)⟩
    · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
      rw [hpiece i hi, hpiece j hj]
      rcases lt_or_gt_of_ne (fun h => hne (congrArg R h)) with hij | hji
      · exact Set.disjoint_left.mpr fun x hx hy => hy.2
          (Set.mem_iUnion₂.mpr ⟨i, ⟨hij, hi⟩, hx.1⟩)
      · exact Set.disjoint_left.mpr fun x hx hy => hx.2
          (Set.mem_iUnion₂.mpr ⟨j, ⟨hji, hj⟩, hy.1⟩)
  refine ⟨hGF, hinc, hfull, ?_⟩
  intro t
  have hslice (T : Rectangle (fun i : Fin n => d i.castSucc)) :
      T ∈ sliceFamilyIco G t ↔
      ∃ i : Fin N, i ∈ kept ∧ t ∈ L i ∧ initialProjection (R i) = T := by
    constructor
    · rintro ⟨_, ⟨⟨i, hi, rfl⟩, ht⟩, rfl⟩
      exact ⟨i, hi, ht, rfl⟩
    · rintro ⟨i, hi, ht, rfl⟩
      exact ⟨R i, ⟨hRG i hi, ht⟩, rfl⟩
  let index (T : Rectangle (fun i : Fin n => d i.castSucc)) (hT : T ∈ sliceFamilyIco G t) :=
    Classical.choose ((hslice T).mp hT)
  have hp (T : Rectangle (fun i : Fin n => d i.castSucc)) (hT : T ∈ sliceFamilyIco G t) :
      index T hT ∈ kept ∧ t ∈ L (index T hT) ∧ initialProjection (R (index T hT)) = T :=
    Classical.choose_spec ((hslice T).mp hT)
  let piece (T : Rectangle (fun i : Fin n => d i.castSucc)) :=
    if hT : T ∈ sliceFamilyIco G t then P (index T hT) \ B (index T hT) else ∅
  constructor
  · refine ⟨piece, ?_, ?_⟩
    · intro T hT
      let i := index T hT
      obtain ⟨hi, _, hTi⟩ := hp T hT
      have hPi : P i = rectangleIco T := congrArg rectangleIco hTi
      rw [show piece T = _ from dite_eq_left hT, ← hPi]
      exact ⟨((hrectangle _).diff (hB i)).nullMeasurableSet, Set.sdiff_subset,
        measure_sdiff_ge_half (hrectangle _) (hB i) (hPvol i) ((hkeep' i).mp hi)⟩
    · intro T hT S hS hTS
      let i := index T hT
      let j := index S hS
      obtain ⟨hi, htI, hTi⟩ := hp T hT
      obtain ⟨hj, htJ, hSj⟩ := hp S hS
      have hij : i ≠ j := by
        intro h
        apply hTS
        change initialProjection (R i) = T at hTi
        change initialProjection (R j) = S at hSj
        rw [h] at hTi
        exact hTi.symm.trans hSj
      rw [show piece T = _ from dite_eq_left hT, show piece S = _ from dite_eq_left hS]
      rcases lt_or_gt_of_ne hij with hij | hji
      · have hsub := last_factor_subset D (hd _) (hFD (hRF j)) (hFD (hRF i))
          (hord i j hij) ⟨t, htJ, htI⟩
        exact Set.disjoint_left.mpr fun x hx hy => hy.2
          (Set.mem_iUnion₂.mpr ⟨i, ⟨hij, hi, hsub⟩, hx.1⟩)
      · have hsub := last_factor_subset D (hd _) (hFD (hRF i)) (hFD (hRF j))
          (hord j i hji) ⟨t, htI, htJ⟩
        exact Set.disjoint_left.mpr fun x hx hy => hx.2
          (Set.mem_iUnion₂.mpr ⟨j, ⟨hji, hj, hsub⟩, hy.1⟩)
  · intro x hx
    have hSh (K : Set (Rectangle (fun i : Fin n => d i.castSucc))) (y : Point (fun i : Fin n => d i.castSucc)) :
        y ∈ setShadow rectangleIco K ↔ ∃ T ∈ K, y ∈ rectangleIco T := by
      constructor
      · intro h
        obtain ⟨T, ht⟩ := Set.mem_iUnion.mp h
        exact ⟨T.1, T.2, ht⟩
      · rintro ⟨T, hT, ht⟩
        exact Set.mem_iUnion.mpr ⟨⟨T, hT⟩, ht⟩
    obtain ⟨_, ⟨T, ⟨hT, ht⟩, rfl⟩, hxT⟩ := (hSh _ _).mp hx
    have hfin : {S | S ∈ F ∧ rectangleIco T ⊆ rectangleIco S}.Finite :=
      hF.subset fun _ h => h.1
    obtain ⟨S, ⟨hS, hTS⟩, hmax⟩ :=
      hfin.exists_maximalFor rectangleIco _ ⟨T, hT, Set.Subset.rfl⟩
    have hSm : S ∈ Set.range R := by
      rw [hR]
      refine ⟨hS, fun Q hQ hSQ => ?_⟩
      have heq := Set.Subset.antisymm hSQ (hmax ⟨hQ, hTS.trans hSQ⟩ hSQ)
      exact Zygmund.DyadicFamilies.HalfOpen.Exhaustion.SparseLimits.rectangleIco_injective heq
    obtain ⟨j, rfl⟩ := hSm
    have hxj : x ∈ P j ∧ t ∈ L j :=
      Zygmund.Endpoint.mem_rectangleIco_appendLastPoint.mp
        (hTS (Zygmund.Endpoint.mem_rectangleIco_appendLastPoint.mpr ⟨hxT, ht⟩))
    let H := setShadow rectangleIco (sliceFamilyIco G t)
    have hH : MeasurableSet H :=
      Zygmund.SingletonSlices.measurableSet_setShadow_of_finite
        Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco
        (Zygmund.SingletonSlices.sliceFamilyIco_finite
          ((kept.finite_toSet).image R) t)
    have hvol : (1 / 2 : ℝ≥0∞) * volume (P j) ≤ volume (H ∩ P j) := by
      by_cases hj : j ∈ kept
      · have hsub : P j ⊆ H := fun y hy =>
          (hSh _ _).mpr ⟨_, (hslice _).mpr ⟨j, hj, hxj.2, rfl⟩, hy⟩
        rw [Set.inter_eq_right.mpr hsub, one_div, ← ENNReal.div_eq_inv_mul]
        exact ENNReal.half_le_self
      · refine (lt_of_not_ge (fun h => hj ((hkeep' j).mpr h))).le.trans (measure_mono ?_)
        rintro y ⟨hy, hyB⟩
        obtain ⟨i, ⟨_, hi, hsub⟩, hyP⟩ := Set.mem_iUnion₂.mp hyB
        exact ⟨(hSh _ _).mpr ⟨_, (hslice _).mpr ⟨i, hi, hsub hxj.2, rfl⟩, hyP⟩, hy⟩
    have hPg : initialProjection (R j) ∈ halfOpenGridRectangles (fun i : Fin n => D i.castSucc) :=
      fun i => hFD (hRF j) i.castSucc
    have hPpos : volume (P j) ≠ 0 := by
      change volume (rectangleIco (initialProjection (R j))) ≠ 0
      rw [volumeIco_eq]
      exact Zygmund.Weighted.volume_rectangle_ne_zero _
    change (2 : ℝ≥0∞)⁻¹ ≤ setAverageMaximal volume rectangleIco
      (halfOpenGridRectangles fun i : Fin n => D i.castSucc) (H.indicator fun _ => 1) x
    unfold setAverageMaximal
    refine le_iSup_of_le (initialProjection (R j)) (le_iSup_of_le hPg (le_iSup_of_le hxj.1 ?_))
    unfold setAverage
    have heq : (fun y => ENNReal.ofReal |H.indicator (fun _ => (1 : ℝ)) y|) =
        H.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : y ∈ H <;> simp [hy]
    rw [heq, lintegral_indicator hH, Measure.restrict_restrict hH, lintegral_const,
      Measure.restrict_apply_univ, one_mul]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hPpos) (Or.inl (hPvol j))).mpr
      (by simpa [one_div] using hvol)

end

/-- The ordered selection is realized by the kept indices of the maximal members. -/
public theorem greedySliceSelection : GreedySliceSelection := by
  intro n _ d hd D F hF hFD
  obtain ⟨l, hl, hmem, hsort⟩ := Zygmund.Weighted.exists_list_sorted_lastSide
    (Zygmund.Weighted.maximalMembers_finite hF)
  have hRF (j : Fin l.length) : l.get j ∈ F :=
    Zygmund.Weighted.maximalMembers_subset _ ((hmem _).mp (List.get_mem _ _))
  have hFixed : FixedRectangleFamily rectangleIco F := by
    refine Or.inl ⟨hF.countable, fun R _ => ⟨Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco R, ?_, ?_⟩⟩
    · exact fun x hx i j => ⟨(hx i j).1.le, (hx i j).2⟩
    · exact fun x hx i j => ⟨(hx i j).1, (hx i j).2.le⟩
  obtain ⟨kept, hkeep, _, _⟩ :=
    Zygmund.Proofs.Supporting.orderedSparseSelection volume rectangleIco F hFixed l.length l.get hRF
  let G := l.get '' (kept : Set (Fin l.length))
  have hsel : ChosenBySliceSelection F G := by
    refine ⟨l.length, l.get, kept, hl.injective_get, ?_, ?_, hkeep, rfl⟩
    · ext R
      have heq : R ∈ Set.range l.get ↔ R ∈ l := by
        constructor
        · rintro ⟨i, rfl⟩
          exact List.get_mem _ _
        · intro h
          obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
          exact ⟨⟨i, hi⟩, he⟩
      rw [heq, hmem, Zygmund.Weighted.mem_maximalMembers_iff]
      refine and_congr_right fun _ => forall_congr' fun T => forall_congr' fun _ => ?_
      change ((Zygmund.RectangleGeometry.rectangle R ⊆ Zygmund.RectangleGeometry.rectangle T) → R = T) ↔
        ((Zygmund.RectangleGeometry.rectangleIco R ⊆ Zygmund.RectangleGeometry.rectangleIco T) → R = T)
      rw [Zygmund.DyadicFamilies.rectangleInclusionInBothConventions (n + 1) d R T]
    · intro i j hij a
      obtain ⟨u, hu⟩ := hFD (hRF i) (Fin.last n)
      obtain ⟨v, hv⟩ := hFD (hRF j) (Fin.last n)
      have h := hsort.rel_get_of_lt hij
      rw [Zygmund.Weighted.lastSide_eq_zpow ((D _).toProofGrid.toCubeGrid) hv (hd _),
        Zygmund.Weighted.lastSide_eq_zpow ((D _).toProofGrid.toCubeGrid) hu (hd _)] at h
      rw [(D _).side_length v _ hv, (D _).side_length u _ hu]
      exact h
  exact ⟨G, hsel, isSliceSelection_of_chosen D hd hF hFD hsel⟩

private theorem sliceApBound_to_library {n : ℕ} {d : Fin (n + 1) → ℕ} {s A : ℝ}
    {w : Point d → ℝ} (h : SliceApBound s A w) :
    Zygmund.Endpoint.Specification.SliceApBound s A w := by
  filter_upwards [h] with t ht
  exact Zygmund.Endpoint.apBound_iff_characteristic.mpr
    ((rectangularCharacteristic_eq_library _ _).ge.trans ht)

/-- The ordered slice pieces remain sparse when measured with the slice density. -/
public theorem selectedSliceSparse : SelectedSliceSparse := by
  intro n hn d hd s A hs D w hw hslice F G hF hFD hsel
  have ⟨hGF, hinc, hsp, hslices⟩ := isSliceSelection_of_chosen D hd hF hFD hsel
  exact Zygmund.SingletonSlices.selectedSliceSparse n hn d hd s A hs
    (fun i => (D i).toProofGrid.toCubeGrid)
    (fun i => ⟨(D i).pairwise_disjoint, (D i).covers, (D i).nested⟩)
    w hw.2 hw.1 (sliceApBound_to_library hslice) F G hFD
    ⟨hGF, Zygmund.DyadicFamilies.incomparable_iff_rectangleIco.mpr hinc, hsp, hslices⟩

open Zygmund
open Zygmund.SingletonSlices
  (exists_measure_setShadow_le_of_moments setShadow_eq_biUnion
  weightedMeasure_setShadow_eq_lintegral measure_le_of_haloIco measurableSet_setShadow_of_finite
  sliceFamilyIco_finite lintegral_setOverlap_rpow_eq lintegral_rpow_le_of_eLpNorm_le
  measurable_setOverlap_of_finite setShadow_finset)

/-- Slice moments for the selected family give the endpoint after integration in the
last coordinate. -/
public theorem selectedSliceEndpoint : SelectedSliceEndpoint := by
  refine ⟨selectedSliceSparse, ?_⟩
  intro n hn N s A B β hs hB hβ
  have hs0 : 0 < s := by linarith
  -- The slice strong maximal constant, uniform over the block dimensions.
  obtain ⟨C₁, hC₁⟩ := _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N
    (fun (d : Fin (n + 1) → ℕ) (C : ℝ) => ∀ v : Point (fun i : Fin n => d i.castSucc) → ℝ,
      (∀ x, 0 < v x) → LocallyIntegrable v volume → Endpoint.Specification.ApBound s A v → Endpoint.Specification.StrongMaximalBound s C v)
    (by
      intro d C C' hCC' h v hv0 hv hAp D' E' hE'
      exact (h v hv0 hv hAp D' E' hE').trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCC') le_rfl))
    (fun d hd => _root_.Zygmund.DyadicFamilies.Slicing.exists_strongMaximalBound_of_weightedFullGridMaximal
      _root_.Zygmund.DyadicFamilies.Maximal.weightedFullGridMaximal (fun i : Fin n => d i.castSucc)
      (fun i => hd i.castSucc)
      s A hs)
  obtain ⟨C_mom, -, hC_mom⟩ := exists_measure_setShadow_le_of_moments hB hβ
  set K : ℝ := 2 ^ s * max C₁ 0 with hK
  have hK0 : 0 ≤ K := mul_nonneg (Real.rpow_nonneg zero_le_two _) (le_max_right _ _)
  refine ⟨max (K * C_mom) 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro d hd hN D w hw hslice E hED hmom
  let D' := fun i => (D i).toProofGrid.toCubeGrid
  have hD : ∀ i, _root_.Zygmund.RectangleGeometry.IcoGrid (D' i) :=
    fun i => ⟨(D i).pairwise_disjoint, (D i).covers, (D i).nested⟩
  obtain ⟨hr, hsr, hμr⟩ :=
    Endpoint.positiveRepresentative_slice_data hw.2 hw.1 (sliceApBound_to_library hslice)
  set w' := Weighted.positiveRepresentative w with hw'
  set μ := Weighted.weightedMeasure w with hμ
  have hwm : AEStronglyMeasurable w volume := hw.1.aestronglyMeasurable
  have hμac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  intro f hf lam hlam
  set g : Point d → ℝ := fun x => |f x| / lam with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (abs_nonneg _) hlam.le
  have hgm : AEMeasurable g μ :=
    (continuous_abs.measurable.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).div_const
      lam
  refine le_trans ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  refine Endpoint.measure_levelSet_le_of_finite μ (_root_.Zygmund.RectangleGeometry.rectangleIco)
    ((Endpoint.gridRectangles_countable D').mono hED) f lam _ ?_
  intro F hF hFsub
  have hFE : F ⊆ E := fun R hR => (hFsub hR).1
  rw [← setShadow_eq_biUnion _root_.Zygmund.RectangleGeometry.rectangleIco F]
  -- The testing condition `μ(I) ≤ ∫_I g dμ` on `F`.
  have htest : ∀ R ∈ F, μ (_root_.Zygmund.RectangleGeometry.rectangleIco R) ≤ ∫⁻ y in _root_.Zygmund.RectangleGeometry.rectangleIco R, ENNReal.ofReal (g y) ∂μ := by
    intro R hR
    have h1 := Endpoint.one_lt_div_of_lt_div hlam (hFsub hR).2
    rw [← Endpoint.lintegral_ofReal_abs_div μ _ f hlam] at h1
    obtain ⟨-, h3⟩ := Endpoint.ne_top_and_le_of_one_lt_div h1
    refine h3.trans_eq (lintegral_congr fun y => ?_)
    rw [hg, abs_div, abs_of_pos hlam]
  -- Select a half-sparse subfamily in decreasing order of last side.
  obtain ⟨G, hchosen, hGsel⟩ := greedySliceSelection n hn d hd D F hF (hFE.trans hED)
  have hmomG := hmom F hFE hF G hchosen
  obtain ⟨hGF, hinc, -, hslices⟩ := hGsel
  have hGfin : G.Finite := hF.subset hGF
  have hGD : G ⊆ _root_.Zygmund.RectangleGeometry.gridRectangles D' := hGF.trans (hFE.trans hED)
  -- Comparison of the shadows of the original and selected families: `μ(sh F) ≤ 2^s C₁ μ(sh G)`.
  have hsel_sh : μ (_root_.Zygmund.DyadicFamilies.FixedFamily.setShadow _root_.Zygmund.RectangleGeometry.rectangleIco F) ≤ ENNReal.ofReal K * μ (_root_.Zygmund.DyadicFamilies.FixedFamily.setShadow _root_.Zygmund.RectangleGeometry.rectangleIco G) := by
    rw [← hμr, weightedMeasure_setShadow_eq_lintegral hr.2.aestronglyMeasurable hF,
      weightedMeasure_setShadow_eq_lintegral hr.2.aestronglyMeasurable hGfin,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hsr, Endpoint.ae_locallyIntegrable_slice hr.2] with t hAp hloc
    have hst := hC₁ d hd hN (fun x' => w' (appendLastPoint x' t)) (fun _ => hr.1 _) hloc hAp
    have hmeas := measure_le_of_haloIco hs0 hst (fun i : Fin n => D' i.castSucc)
      (measurableSet_setShadow_of_finite _root_.Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco (sliceFamilyIco_finite hF t))
      (measurableSet_setShadow_of_finite _root_.Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco
        (sliceFamilyIco_finite hGfin t))
      (hslices t).2
    refine hmeas.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg zero_le_two _)
  -- The moments `∫ h_G^q dμ ≤ (B q^β)^q μ(sh G)` for `q ≥ 2`.
  have hmom_q : ∀ q : ℝ, 2 ≤ q → ∫⁻ x, _root_.Zygmund.DyadicFamilies.FixedFamily.setOverlap _root_.Zygmund.RectangleGeometry.rectangleIco G x ^ q ∂μ ≤
      ENNReal.ofReal ((B * q ^ β) ^ q) * μ (_root_.Zygmund.DyadicFamilies.FixedFamily.setShadow _root_.Zygmund.RectangleGeometry.rectangleIco G) := by
    intro q hq
    have hq0 : 0 < q := by linarith
    rw [hμ, lintegral_setOverlap_rpow_eq hD hGD (_root_.Zygmund.DyadicFamilies.incomparable_iff_rectangleIco.mpr hinc) hGfin hwm q,
      weightedMeasure_setShadow_eq_lintegral hwm hGfin,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hmomG] with t ht
    exact lintegral_rpow_le_of_eLpNorm_le
      (measurable_setOverlap_of_finite _root_.Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco
        (sliceFamilyIco_finite hGfin t)).aemeasurable
      hq0 (mul_nonneg hB.le (Real.rpow_nonneg hq0.le β)) (ht q hq)
  -- `μ(sh G) < ∞`.
  have hGsh : μ (_root_.Zygmund.DyadicFamilies.FixedFamily.setShadow _root_.Zygmund.RectangleGeometry.rectangleIco G) ≠ ∞ := by
    obtain ⟨u, rfl⟩ := hGfin.exists_finset_coe
    rw [setShadow_finset]
    refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le u _)
    refine ENNReal.sum_ne_top.2 fun R _ => ?_
    rw [Endpoint.measure_rectangleIco hμac R]
    exact Endpoint.withDensity_rectangle_ne_top hw.1 R
  -- The selected-family argument and comparison of the shadows of the original and selected families.
  have hG_bound := hC_mom μ _root_.Zygmund.RectangleGeometry.rectangleIco _root_.Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco G hGfin hGsh hmom_q g hgm hg0
    (fun R hR => htest R (hGF hR))
  have hfinal : μ (_root_.Zygmund.DyadicFamilies.FixedFamily.setShadow _root_.Zygmund.RectangleGeometry.rectangleIco F) ≤
      ENNReal.ofReal (K * C_mom) * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz β (g x)) ∂μ :=
    calc μ (_root_.Zygmund.DyadicFamilies.FixedFamily.setShadow _root_.Zygmund.RectangleGeometry.rectangleIco F)
        ≤ ENNReal.ofReal K * μ (_root_.Zygmund.DyadicFamilies.FixedFamily.setShadow _root_.Zygmund.RectangleGeometry.rectangleIco G) := hsel_sh
      _ ≤ ENNReal.ofReal K *
            (ENNReal.ofReal C_mom * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz β (g x)) ∂μ) :=
          mul_le_mul' le_rfl hG_bound
      _ = ENNReal.ofReal (K * C_mom) * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz β (g x)) ∂μ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK0]
  exact hfinal

end Zygmund.Proofs
