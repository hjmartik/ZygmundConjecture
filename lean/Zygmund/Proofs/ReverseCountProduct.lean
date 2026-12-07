module

import Zygmund.Proofs.GridConversions
public import Zygmund.Proofs.ReverseCountCoordinate
public import Zygmund.Statements.MainStatements
import Zygmund.DyadicGeometry.Flatten
import Zygmund.DyadicGeometry.GridFamilies
import Zygmund.DyadicFamilies.EstimateImplications
import Zygmund.Endpoint.SparseOverlap
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # The product test in the counting principle for geometric maximal operators -/

open BoxIntegral MeasureTheory
open scoped BigOperators Classical ENNReal

namespace Zygmund.Statements
open _root_.Zygmund.Specification
open _root_.Zygmund.Specification.LabelCounts Zygmund.Dyadic.Geometry

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- Product of coordinate sets in the Euclidean coordinates of the statement. -/
private def cubeProduct (A : ∀ i, Set (Fin (d i) → ℝ)) : Set (Point d) :=
  {x | ∀ i, (fun j => x (finSigmaFinEquiv (n := d) ⟨i, j⟩)) ∈ A i}

private theorem cubeProduct_eq_preimage (A : ∀ i, Set (Fin (d i) → ℝ)) :
    cubeProduct A = (flattenCoordinates d).symm ⁻¹' Set.pi Set.univ A := by
  ext x
  simp only [cubeProduct, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
  have h (i : Fin m) (j : Fin (d i)) :=
    flattenCoordinates_apply d ((flattenCoordinates d).symm x) i j
  simpa only [MeasurableEquiv.apply_symm_apply, ← funext_iff] using
    (forall_congr' fun i => iff_of_eq (congrArg (fun y => y ∈ A i)
      (funext fun j => h i j)))

private theorem measurableSet_cubeProduct (A : ∀ i, Set (Fin (d i) → ℝ))
    (hA : ∀ i, MeasurableSet (A i)) : MeasurableSet (cubeProduct A) := by
  rw [cubeProduct_eq_preimage]
  exact (MeasurableSet.pi Set.countable_univ fun i _ => hA i).preimage
    (flattenCoordinates d).symm.measurable

private theorem volume_cubeProduct (A : ∀ i, Set (Fin (d i) → ℝ)) :
    volume (cubeProduct A) = ∏ i, volume (A i) := by
  rw [cubeProduct_eq_preimage, ((volume_preserving_flattenCoordinates d).symm _).measure_preimage_equiv,
    volume_pi_pi]

private theorem cubeIco_eq_pi {n : ℕ} (Q : Box (Fin n)) :
    cubeIco Q = Set.pi Set.univ (fun j => Set.Ico (Q.lower j) (Q.upper j)) := by
  ext x
  simp only [cubeIco, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ico]

private theorem measurableSet_cubeIco {n : ℕ} (Q : Box (Fin n)) : MeasurableSet (cubeIco Q) := by
  rw [cubeIco_eq_pi]
  exact MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico

/-- Dyadic scale maximal functions are measurable because the grid is countable. -/
public theorem measurable_dyadicScaleMaximal
    (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ)) (f : Point d → ℝ) :
    Measurable (setAverageMaximal volume rectangleIco (dyadicScaleRectangles D Γ) f) := by
  let D' (i : Fin m) : Zygmund.DyadicFamilies.HalfOpenGrid (d i) := (D i).toProofGrid
  have hcount : (dyadicScaleRectangles D Γ).Countable := by
    apply (countable_gridRectangles (fun i => (D' i).toCubeGrid)).mono
    rintro R ⟨k, _, hk⟩ i
    exact ⟨k i, hk i⟩
  apply Zygmund.Endpoint.measurable_setAverageMaximal volume hcount
  intro R _
  change MeasurableSet (cubeProduct (fun i => cubeIco (R i)))
  exact measurableSet_cubeProduct _ fun i => measurableSet_cubeIco (R i)

private theorem volume_cubeIco_pos {n : ℕ} (Q : Box (Fin n)) : 0 < volume (cubeIco Q) := by
  rw [cubeIco_eq_pi, volume_pi_pi]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  rw [Real.volume_Ico]
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Q.lower_lt_upper j))).ne'

private theorem volume_cubeIco_lt_top {n : ℕ} (Q : Box (Fin n)) : volume (cubeIco Q) < ⊤ := by
  rw [cubeIco_eq_pi, volume_pi_pi]
  exact ENNReal.prod_lt_top fun j _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top

private def coordinateLayer {n : ℕ} (U : ℕ → Set (Fin n → ℝ)) (k j : ℕ) :
    Set (Fin n → ℝ) :=
  U (k - j) \ if j = 0 then ∅ else U (k - j + 1)

private theorem layer_disjoint {n : ℕ} {U : ℕ → Set (Fin n → ℝ)} {k a b : ℕ}
    (hU : ∀ t, U (t + 1) ⊆ U t) (hb : b ≤ k) (hab : a < b) :
    Disjoint (coordinateLayer U k a) (coordinateLayer U k b) := by
  have hanti : Antitone U := antitone_nat_of_succ_le hU
  apply Set.disjoint_left.mpr
  intro x hxa hxb
  apply hxb.2
  simp only [ite_eq_right (by omega : b ≠ 0)]
  exact hanti (by omega : k - b + 1 ≤ k - a) hxa.1

private theorem half_le_volume_layer {n : ℕ} (U : ℕ → Set (Fin n → ℝ))
    (hMeas : ∀ t, MeasurableSet (U t)) (hFin : ∀ t, volume (U t) < ⊤)
    (hU : ∀ t, U (t + 1) ⊆ U t)
    (hHalf : ∀ t, volume.real (U (t + 1)) = (1 / 2 : ℝ) * volume.real (U t))
    (k j : ℕ) (hj : j ≤ k) :
    (2 : ℝ≥0∞) ^ j * (2 : ℝ≥0∞)⁻¹ * volume (U k) ≤
      volume (coordinateLayer U k j) := by
  have hmass (a : ℕ) (ha : a ≤ k) : volume.real (U (k - a)) =
      (2 : ℝ) ^ a * volume.real (U k) := by
    induction a with
    | zero => simp
    | succ a ih =>
      have hidx : k - (a + 1) + 1 = k - a := by omega
      have hh := hHalf (k - (a + 1))
      rw [hidx, ih (by omega)] at hh
      rw [pow_succ', mul_assoc]
      linarith
  have hfinL : volume (coordinateLayer U k j) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt (hFin _)
  have hreal : (2 : ℝ) ^ j * (2 : ℝ)⁻¹ * volume.real (U k) ≤
      volume.real (coordinateLayer U k j) := by
    by_cases h : j = 0
    · subst j
      simp only [coordinateLayer, ite_true, Set.sdiff_empty, tsub_zero, pow_zero, one_mul]
      linarith [measureReal_nonneg (μ := volume) (s := U k)]
    · simp only [coordinateLayer, ite_eq_right h]
      rw [measureReal_sdiff (hU (k - j)) (hMeas _) (hFin _).ne,
        hHalf, hmass j hj]
      ring_nf
      exact le_rfl
  convert ENNReal.ofReal_le_ofReal hreal using 1
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num), Measure.real, ENNReal.ofReal_toReal (hFin k).ne]
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  · exact (ENNReal.ofReal_toReal hfinL.ne).symm

private theorem measure_inter_term {n : ℕ} (R : Box (Fin n)) (A : Set (Fin n → ℝ)) (j : ℕ)
    (h : volume.real (cubeIco R ∩ A) = (1 / 2 : ℝ) ^ j * volume.real (cubeIco R)) :
    volume (cubeIco R ∩ A) = ((2 : ℝ≥0∞) ^ j)⁻¹ * volume (cubeIco R) := by
  have hfin : volume (cubeIco R ∩ A) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt (volume_cubeIco_lt_top R)
  have h' := congrArg ENNReal.ofReal h
  rw [Measure.real, ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num), Measure.real,
    ENNReal.ofReal_toReal (volume_cubeIco_lt_top R).ne] at h'
  simpa [ENNReal.inv_pow, ENNReal.ofReal_div_of_pos] using h'

/-- Each distinct compressed label vector gives a disjoint layer for the product
indicator. Its volume and the maximal function there are the two bounds used
in the integral of the `p`-th power. -/
public theorem dyadicProductTest (hd : ∀ i, 0 < d i)
    (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ)) (T : ℕ)
    (H : Finset (Rectangle d)) (r : ∀ i, Box (Fin (d i)) → Fin (T + 1))
    (hH : H.Nonempty) (hr : AdmissiblePairwiseLabels (dyadicScaleRectangles D Γ) T H r)
    (hc : ∀ i, ∃ n : Fin (T + 1), (coordCubes H i).image (r i) = Finset.Iic n) :
    ∃ base : ∀ i, Set (Fin (d i) → ℝ),
      let E : Set (Point d) := {x | ∀ i, (fun j => x (finSigmaFinEquiv (n := d) ⟨i, j⟩)) ∈ base i}
      (∀ i, MeasurableSet (base i)) ∧ MeasurableSet E ∧ 0 < volume E ∧ volume E < ⊤ ∧
      ∃ F : (Fin m → Fin (T + 1)) → Set (Point d),
        ((labelImage r H : Finset _) : Set _).PairwiseDisjoint F ∧
        ∀ u ∈ labelImage r H, MeasurableSet (F u) ∧
          (2 : ℝ≥0∞) ^ (∑ i, (u i).val) * volume E / (2 : ℝ≥0∞) ^ m ≤ volume (F u) ∧
          ∀ x ∈ F u, ((2 : ℝ≥0∞) ^ (∑ i, (u i).val))⁻¹ ≤
            setAverageMaximal volume rectangleIco (dyadicScaleRectangles D Γ)
              (E.indicator (fun _ => (1 : ℝ))) x := by
  choose n hn using hc
  have hscale (I : Rectangle d) (hI : I ∈ H) : ∃ k ∈ Γ, ∀ i, I i ∈ (D i).cubes (k i) :=
    hr.1 hI
  let scale (I : Rectangle d) : Fin m → ℤ :=
    if hI : I ∈ H then Classical.choose (hscale I hI) else fun _ => 0
  have hscaleMember (I : Rectangle d) (hI : I ∈ H) :
      scale I ∈ Γ ∧ ∀ i, I i ∈ (D i).cubes (scale I i) := by
    simpa only [scale, dite_eq_left hI] using Classical.choose_spec (hscale I hI)
  have hcoord (I : Rectangle d) (hI : I ∈ H) (i : Fin m) :
      I i ∈ coordCubes H i := Finset.mem_image_of_mem _ hI
  have hle (i : Fin m) (I : Rectangle d) (hI : I ∈ H) : (r i (I i)).val ≤ (n i).val := by
    have : r i (I i) ∈ Finset.Iic (n i) := hn i ▸ Finset.mem_image_of_mem _ (hcoord I hI i)
    exact Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp this)
  have hon (i : Fin m) (j : ℕ) (hj : j ≤ (n i).val) :
      ∃ I ∈ H, (r i (I i)).val = j := by
    let a : Fin (T + 1) := ⟨j, hj.trans_lt (n i).isLt⟩
    have ha : a ∈ (coordCubes H i).image (r i) := by rw [hn i, Finset.mem_Iic]; exact hj
    obtain ⟨Q, hQ, hQa⟩ := Finset.mem_image.mp ha
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨I, hI, congrArg Fin.val hQa⟩
  have hord (i : Fin m) (I : Rectangle d) (hI : I ∈ H) (J : Rectangle d) (hJ : J ∈ H)
      (hij : (r i (I i)).val < (r i (J i)).val) : scale I i < scale J i := by
    by_contra! hs
    obtain ⟨x, hxI, hxJ⟩ := hr.2.1 I hI J hJ
    have hsub := cubeIco_subset_of_scale_le (D i) ((hscaleMember J hJ).2 i) ((hscaleMember I hI).2 i) hs
      (hxJ i) (hxI i)
    exact (not_le_of_gt hij) (hr.2.2 i (J i) (hcoord J hJ i) (I i) (hcoord I hI i) hsub)
  have hU (i : Fin m) :=
    existsReverseCountCoordinate (hd i) (D i) H hH (n i).val
      (fun I => (r i (I i)).val) (fun I => scale I i) (fun I => I i)
      (hle i) (hon i) (hord i) (fun I hI => (hscaleMember I hI).2 i)
  choose U hUmeas hUnest hUhalf hUlocal using hU
  let B (i : Fin m) := U i (n i).val
  let E := cubeProduct B
  let L (i : Fin m) (u : Fin m → Fin (T + 1)) := coordinateLayer (U i) (n i).val (u i).val
  let F (u : Fin m → Fin (T + 1)) := cubeProduct (fun i => L i u)
  have hBem (i : Fin m) : MeasurableSet (B i) := (hUmeas i _).1
  have hEm : MeasurableSet E := measurableSet_cubeProduct _ hBem
  have hule (u : Fin m → Fin (T + 1)) (hu : u ∈ labelImage r H) (i : Fin m) :
      (u i).val ≤ (n i).val := by
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hu
    exact hle i I hI
  refine ⟨B, hBem, hEm, ?_, ?_, F, ?_, ?_⟩
  · change 0 < volume E
    rw [volume_cubeProduct]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hUmeas i _).2.1.ne')
  · change volume E < ⊤
    rw [volume_cubeProduct]
    exact ENNReal.prod_lt_top fun i _ => (hUmeas i _).2.2
  · intro u hu v hv huv
    have hneq : ∃ i, u i ≠ v i := by simpa [funext_iff] using huv
    obtain ⟨i, hi⟩ := hneq
    have hdis : Disjoint (L i u) (L i v) := by
      rcases lt_or_gt_of_ne hi with h | h
      · exact layer_disjoint (hUnest i) (hule v hv i) h
      · exact (layer_disjoint (hUnest i) (hule u hu i) h).symm
    exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp hdis (hx i) (hy i)
  · intro u hu
    have hLm (i : Fin m) : MeasurableSet (L i u) := by
      apply MeasurableSet.diff (hUmeas i _).1
      split_ifs <;> simp [(hUmeas i _).1]
    refine ⟨measurableSet_cubeProduct _ hLm, ?_, ?_⟩
    · change (2 : ℝ≥0∞) ^ (∑ i, (u i).val) * volume E / (2 : ℝ≥0∞) ^ m ≤ volume (F u)
      rw [volume_cubeProduct, volume_cubeProduct]
      calc
        _ = ∏ i, (2 : ℝ≥0∞) ^ (u i).val * (2 : ℝ≥0∞)⁻¹ * volume (B i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            ← Finset.prod_pow_eq_pow_sum, Finset.card_univ, Fintype.card_fin, div_eq_mul_inv, ENNReal.inv_pow]
          ac_rfl
        _ ≤ _ := Finset.prod_le_prod fun i _ => half_le_volume_layer (U i)
          (fun j => (hUmeas i j).1) (fun j => (hUmeas i j).2.2)
          (hUnest i) (hUhalf i) _ _ (hule u hu i)
    · intro x hx
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hu
      have hlocal (i : Fin m) := hUlocal i I hI _ (hx i).1
      choose R hR hxR hRmass using hlocal
      have hRE : R ∈ dyadicScaleRectangles D Γ := ⟨scale I, (hscaleMember I hI).1, hR⟩
      have hxRR : x ∈ rectangleIco R := hxR
      change _ ≤ setAverageMaximal volume rectangleIco (dyadicScaleRectangles D Γ)
        (E.indicator fun _ => (1 : ℝ)) x
      apply le_trans _ (le_iSup_of_le R (le_iSup_of_le hRE (le_iSup_of_le hxRR le_rfl)))
      have hpi : rectangleIco R = cubeProduct (fun i => cubeIco (R i)) := rfl
      have hpiB : rectangleIco R ∩ E = cubeProduct (fun i => cubeIco (R i) ∩ B i) := by
        ext y
        simp only [hpi, Set.mem_inter_iff, cubeProduct, E, Set.mem_ofPred_eq]
        exact forall_and.symm
      have hlin : (fun y => ENNReal.ofReal |E.indicator (fun _ => (1 : ℝ)) y|) =
          E.indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext y
        by_cases hy : y ∈ E <;> simp [hy]
      rw [setAverage, hlin, lintegral_indicator_const hEm, Measure.restrict_apply hEm,
        Set.inter_comm, hpiB, hpi, volume_cubeProduct, volume_cubeProduct]
      simp_rw [fun i => measure_inter_term (R i) (B i) _ (hRmass i)]
      rw [one_mul, Finset.prod_mul_distrib, ← ENNReal.prod_inv_distrib
        (f := fun i => (2 : ℝ≥0∞) ^ (r i (I i)).val)
        (fun _ _ _ _ _ => Or.inl (pow_ne_zero _ (by norm_num))), Finset.prod_pow_eq_pow_sum]
      have hpos : 0 < ∏ i, volume (cubeIco (R i)) :=
        pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (volume_cubeIco_pos (R i)).ne')
      have hfin : (∏ i, volume (cubeIco (R i))) < ⊤ :=
        ENNReal.prod_lt_top fun i _ => volume_cubeIco_lt_top (R i)
      rw [ENNReal.mul_div_cancel_right hpos.ne' hfin.ne]
      exact le_rfl

end

end Zygmund.Statements
