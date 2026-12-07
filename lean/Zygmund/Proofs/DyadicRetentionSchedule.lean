module

import Zygmund.Proofs.GridConversions
public import Zygmund.Proofs.ReverseCountRetention
import Zygmund.SparseOverlap.Sharpness.SpatialPartitions
import Zygmund.Measures.Reflection
import Mathlib.Tactic.FieldSimp

/-! # The children retained in each cube of a partition -/

open BoxIntegral MeasureTheory
open scoped Classical ENNReal BigOperators

namespace Zygmund.Statements
open _root_.Zygmund.Specification
open Zygmund.RectangleGeometry (CubeGrid)
open Zygmund.Dyadic.Geometry (level box_volume_pos)
open Zygmund.Dyadic.Sharpness (boxUnion refine_grid_partition exists_retained_partition level_box_volume)
open Zygmund.DyadicFamilies.HalfOpen.Measures (reflectBox reflectGrid mem_reflectBox_iff box_eq_of_lower_upper)

noncomputable section

private theorem retainedChildren {d : ℕ} (hd : 0 < d) (D : CubeGrid d)
    {k : ℤ} {P A : Finset (Box (Fin d))} (hP : ∀ Q ∈ P, Q ∈ D.cubesAtGeneration k)
    (hA : A ⊆ P.biUnion (fun Q => (level Q 1).boxes))
    (hdis : Set.PairwiseDisjoint (↑A : Set (Box (Fin d))) (fun R => (R : Set (Fin d → ℝ))))
    (Q : Box (Fin d)) (hQ : Q ∈ D.cubesAtGeneration k)
    (hmass : volume.real (boxUnion A ∩ (Q : Set (Fin d → ℝ))) =
      (1 / 2 : ℝ) * volume.real (Q : Set (Fin d → ℝ))) :
    ∃ C : Finset (Box (Fin d)), C ⊆ (level Q 1).boxes ∧ C.card = 2 ^ (d - 1) ∧
      boxUnion A ∩ (Q : Set (Fin d → ℝ)) = boxUnion C := by
  let C := A.filter (fun R => R ∈ (level Q 1).boxes)
  have hClevel (R : Box (Fin d)) (hR : R ∈ C) : R ∈ level Q 1 := (Finset.mem_filter.mp hR).2
  have hcover : boxUnion A ∩ (Q : Set (Fin d → ℝ)) = boxUnion C := by
    ext x
    simp only [boxUnion, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨R, hR, hxR⟩, hxQ⟩
      obtain ⟨P', hP', hRP⟩ := Finset.mem_biUnion.mp (hA hR)
      have hxP : x ∈ (P' : Set (Fin d → ℝ)) := (level P' 1).le_of_mem hRP hxR
      have heq : P' = Q := by
        by_contra hn
        exact Set.disjoint_left.mp (D.disjoint k (hP P' hP') hQ hn) hxP hxQ
      exact ⟨R, Finset.mem_filter.mpr ⟨hR, heq ▸ hRP⟩, hxR⟩
    · rintro ⟨R, hR, hxR⟩
      exact ⟨⟨R, (Finset.mem_filter.mp hR).1, hxR⟩, (level Q 1).le_of_mem (hClevel R hR) hxR⟩
  have hvol : volume.real (boxUnion C) =
      (C.card : ℝ) * (volume.real (Q : Set (Fin d → ℝ)) / (2 : ℝ) ^ d) := by
    have hcdis : Set.PairwiseDisjoint (↑C : Set (Box (Fin d))) (fun R => (R : Set (Fin d → ℝ))) := by
      intro R hR S hS hne
      exact hdis (Finset.mem_filter.mp hR).1 (Finset.mem_filter.mp hS).1 hne
    calc
      _ = ∑ R ∈ C, volume.real (R : Set (Fin d → ℝ)) :=
        measureReal_biUnion_finset hcdis (fun R _ => R.measurableSet_coe)
          (fun R _ => (R.measure_coe_lt_top volume).ne)
      _ = ∑ _R ∈ C, volume.real (Q : Set (Fin d → ℝ)) / (2 : ℝ) ^ d :=
        Finset.sum_congr rfl (fun R hR => by simpa only [one_mul] using level_box_volume (hClevel R hR))
      _ = _ := by simp
  let v := volume.real (Q : Set (Fin d → ℝ))
  have hv : 0 < v := box_volume_pos Q
  have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ']
  have hscale : v / (2 : ℝ) ^ d ≠ 0 := (div_pos hv (by positivity)).ne'
  have hcard : (C.card : ℝ) = (2 : ℝ) ^ (d - 1) := by
    apply mul_right_cancel₀ hscale
    calc
      (C.card : ℝ) * (v / (2 : ℝ) ^ d) = (1 / 2 : ℝ) * v := hvol.symm.trans (hcover ▸ hmass)
      _ = _ := by rw [hpow]; field_simp
  exact ⟨C, hClevel, by exact_mod_cast hcard, hcover⟩

private theorem exists_stepWithChildren {d : ℕ} (hd : 0 < d) (D : CubeGrid d)
    (g h : ℤ) (hgh : g < h) (P : Finset (Box (Fin d))) (hP : ∀ Q ∈ P, Q ∈ D.cubesAtGeneration g) :
    ∃ A : Finset (Box (Fin d)), (∀ Q ∈ A, Q ∈ D.cubesAtGeneration h) ∧
      boxUnion A ⊆ boxUnion P ∧
      volume.real (boxUnion A) = (1 / 2 : ℝ) * volume.real (boxUnion P) ∧
      (∀ k < h, ∀ Q ∈ D.cubesAtGeneration k,
        volume.real ((Q : Set (Fin d → ℝ)) ∩ boxUnion A) =
          (1 / 2 : ℝ) * volume.real ((Q : Set (Fin d → ℝ)) ∩ boxUnion P)) ∧
      ∀ Q ∈ D.cubesAtGeneration (h - 1), (Q : Set (Fin d → ℝ)) ⊆ boxUnion P →
        ∃ C : Finset (Box (Fin d)), C ⊆ (level Q 1).boxes ∧ C.card = 2 ^ (d - 1) ∧
          boxUnion A ∩ (Q : Set (Fin d → ℝ)) = boxUnion C := by
  let R := P.biUnion (fun Q => (level Q (h - 1 - g).toNat).boxes)
  have href := refine_grid_partition D g (h - 1) (by omega) P hP
  change (∀ Q ∈ R, Q ∈ D.cubesAtGeneration (h - 1)) ∧ boxUnion R = boxUnion P ∧ _ at href
  obtain ⟨A, hAlevel, hA, hAdis, hsub, _, _, hvol, hlocal⟩ :=
    exists_retained_partition hd D (h - 1) R href.1 1
  norm_num [href.2.1, zpow_neg, ← div_eq_inv_mul] at hvol
  have hg' : h - 1 + ((1 : ℕ) : ℤ) = h := by omega
  refine ⟨A, hg' ▸ hA, hsub.trans href.2.1.subset, by simpa using hvol, ?_, ?_⟩
  · intro k hk Q hQ
    simpa [href.2.1, zpow_neg, one_div] using hlocal k (by omega) Q hQ
  · intro Q hQ hQR
    apply retainedChildren hd D href.1 hAlevel hAdis Q hQ
    have heq := hlocal (h - 1) le_rfl Q hQ
    rw [href.2.1, Set.inter_eq_left.mpr hQR] at heq
    rw [Set.inter_comm]
    simpa [zpow_neg, one_div] using heq

private theorem exists_stagesWithChildren {d : ℕ} (hd : 0 < d) (D : CubeGrid d)
    (g : ℕ → ℤ) (hg : ∀ t, g t < g (t + 1)) (Q : Box (Fin d))
    (hQ : Q ∈ D.cubesAtGeneration (g 0)) :
    ∃ P : ℕ → Finset (Box (Fin d)), P 0 = {Q} ∧
      (∀ t R, R ∈ P t → R ∈ D.cubesAtGeneration (g t)) ∧
      ∀ t, boxUnion (P (t + 1)) ⊆ boxUnion (P t) ∧
        volume.real (boxUnion (P (t + 1))) = (1 / 2 : ℝ) * volume.real (boxUnion (P t)) ∧
        (∀ k < g (t + 1), ∀ R ∈ D.cubesAtGeneration k,
          volume.real ((R : Set (Fin d → ℝ)) ∩ boxUnion (P (t + 1))) =
            (1 / 2 : ℝ) * volume.real ((R : Set (Fin d → ℝ)) ∩ boxUnion (P t))) ∧
        ∀ R ∈ D.cubesAtGeneration (g (t + 1) - 1), (R : Set (Fin d → ℝ)) ⊆ boxUnion (P t) →
          ∃ C : Finset (Box (Fin d)), C ⊆ (level R 1).boxes ∧ C.card = 2 ^ (d - 1) ∧
            boxUnion (P (t + 1)) ∩ (R : Set (Fin d → ℝ)) = boxUnion C := by
  let Stage (t : ℕ) := {P : Finset (Box (Fin d)) // ∀ R ∈ P, R ∈ D.cubesAtGeneration (g t)}
  let initial : Stage 0 := ⟨{Q}, fun R hR => (Finset.mem_singleton.mp hR).symm ▸ hQ⟩
  let step (t : ℕ) (P : Stage t) : Stage (t + 1) :=
    let next := exists_stepWithChildren hd D (g t) (g (t + 1)) (hg t) P.1 P.2
    ⟨Classical.choose next, (Classical.choose_spec next).1⟩
  let S : ∀ t, Stage t := Nat.rec initial step
  exact ⟨fun t => (S t).1, rfl, fun t => (S t).2,
    fun t => (Classical.choose_spec (exists_stepWithChildren hd D (g t)
      (g (t + 1)) (hg t) (S t).1 (S t).2)).2⟩

private def reflectedHalfOpenGrid {d : ℕ} (D : HalfOpenGrid d) : CubeGrid d :=
  let G := D.toProofGrid
  reflectGrid G.toCubeGrid ⟨G.pairwise_disjoint, G.covers, G.nested⟩

private theorem reflect_involutive {d : ℕ} : Function.Involutive (reflectBox (n := d)) := by
  intro Q
  apply box_eq_of_lower_upper <;> ext i <;> simp [reflectBox]

private theorem preimage_neg_box {d : ℕ} (Q : Box (Fin d)) :
    Neg.neg ⁻¹' (reflectBox Q : Set (Fin d → ℝ)) = cubeIco Q := by
  ext x
  exact (mem_reflectBox_iff Q (-x)).trans (by rw [neg_neg]; rfl)

private theorem measure_preimage_neg {d : ℕ} {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    volume (Neg.neg ⁻¹' A) = volume A := by
  have hneg := Measure.measurePreserving_neg (volume : Measure (Fin d → ℝ))
  rw [← Measure.map_apply measurable_neg hA, hneg.map_eq]

/-- A retention schedule on the half-open grid, with the chosen children at
each step as well as the global and local half-volume identities. -/
public theorem existsHalfOpenRetentionWithChildren {d : ℕ} (hd : 0 < d) (D : HalfOpenGrid d)
    (g : ℕ → ℤ) (hg : ∀ t, g t < g (t + 1)) (Q : Box (Fin d)) (hQ : Q ∈ D.cubes (-(g 0))) :
    ∃ U : ℕ → Set (Fin d → ℝ), U 0 = cubeIco Q ∧
      (∀ t, MeasurableSet (U t) ∧ 0 < volume (U t) ∧ volume (U t) < ⊤) ∧
      (∀ t x, x ∈ U t → ∃ R ∈ D.cubes (-(g t)), x ∈ cubeIco R ∧ cubeIco R ⊆ U t) ∧
      ∀ t, U (t + 1) ⊆ U t ∧ volume.real (U (t + 1)) = (1 / 2 : ℝ) * volume.real (U t) ∧
        (∀ k < g (t + 1), ∀ R ∈ D.cubes (-k),
          volume.real (cubeIco R ∩ U (t + 1)) = (1 / 2 : ℝ) * volume.real (cubeIco R ∩ U t)) ∧
        ∀ R ∈ D.cubes (1 - g (t + 1)), cubeIco R ⊆ U t →
          ∃ C : Finset (Box (Fin d)), (↑C : Set _) ⊆ gridChildren D R ∧ C.card = 2 ^ (d - 1) ∧
            U (t + 1) ∩ cubeIco R = ⋃ P ∈ (C : Set _), cubeIco P := by
  let D' := reflectedHalfOpenGrid D
  have hQ' : reflectBox Q ∈ D'.cubesAtGeneration (g 0) := ⟨Q, hQ, rfl⟩
  obtain ⟨P, hP0, hPgrid, hPstep⟩ := exists_stagesWithChildren hd D' g hg (reflectBox Q) hQ'
  let U (t : ℕ) : Set (Fin d → ℝ) := Neg.neg ⁻¹' boxUnion (P t)
  have hm (t : ℕ) := Zygmund.Dyadic.Sharpness.measurableSet_boxUnion (P t)
  have hv (t : ℕ) : volume (U t) = volume (boxUnion (P t)) := measure_preimage_neg (hm t)
  have hreal (t : ℕ) : volume.real (U t) = volume.real (boxUnion (P t)) :=
    congrArg ENNReal.toReal (hv t)
  have h0 : U 0 = cubeIco Q := by
    simp only [U, hP0, boxUnion, Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    exact preimage_neg_box Q
  have hfin (t : ℕ) : volume (U t) < ⊤ := by
    rw [hv]
    exact Zygmund.Dyadic.Sharpness.volume_boxUnion_lt_top (P t)
  have hpos (t : ℕ) : 0 < volume.real (U t) := by
    induction t with
    | zero =>
      rw [hreal, hP0]
      change 0 < volume.real (⋃ R ∈ ({reflectBox Q} : Finset _), (R : Set (Fin d → ℝ)))
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
      exact box_volume_pos (reflectBox Q)
    | succ t ih =>
      rw [hreal, (hPstep t).2.1, ← hreal]
      positivity
  refine ⟨U, h0, fun t => ⟨(hm t).preimage measurable_neg,
    (ENNReal.toReal_pos_iff.mp (hpos t)).1, hfin t⟩, ?_, ?_⟩
  · intro t x hx
    have hx' : -x ∈ boxUnion (P t) := hx
    obtain ⟨R, hR, hxR⟩ : ∃ R ∈ P t, -x ∈ (R : Set (Fin d → ℝ)) := by
      simpa only [boxUnion, Set.mem_iUnion, exists_prop] using hx'
    obtain ⟨W, hW, rfl⟩ : R ∈ reflectBox '' D.cubes (-(g t)) := hPgrid t R hR
    refine ⟨W, hW, ?_, ?_⟩
    · rwa [← preimage_neg_box W]
    · intro y hy
      rw [← preimage_neg_box W] at hy
      exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hR, hy⟩⟩
  · intro t
    refine ⟨Set.preimage_mono (hPstep t).1, by rw [hreal, (hPstep t).2.1, ← hreal], ?_, ?_⟩
    · intro k hk R hR
      have hR' : reflectBox R ∈ D'.cubesAtGeneration k := ⟨R, hR, rfl⟩
      have hvol (s : ℕ) : volume.real (cubeIco R ∩ U s) =
          volume.real ((reflectBox R : Set (Fin d → ℝ)) ∩ boxUnion (P s)) := by
        rw [← preimage_neg_box R]
        exact congrArg ENNReal.toReal (measure_preimage_neg ((reflectBox R).measurableSet_coe.inter (hm s)))
      rw [hvol, hvol]
      exact (hPstep t).2.2.1 k hk _ hR'
    · intro R hR hRU
      have hR' : reflectBox R ∈ D'.cubesAtGeneration (g (t + 1) - 1) := by
        refine ⟨R, ?_, rfl⟩
        change R ∈ D.cubes (-(g (t + 1) - 1))
        rwa [neg_sub]
      have hsub : (reflectBox R : Set (Fin d → ℝ)) ⊆ boxUnion (P t) := by
        intro x hx
        have h := hRU ((mem_reflectBox_iff R x).mp hx)
        change -(-x) ∈ boxUnion (P t) at h
        simpa only [neg_neg] using h
      obtain ⟨C, hC, hcard, heq⟩ := (hPstep t).2.2.2 _ hR' hsub
      refine ⟨C.image reflectBox, ?_, ?_, ?_⟩
      · intro S hS
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hS
        have hgrid := D'.mem_cubes_of_mem_level hR' (hC hB)
        have hgrid' : B ∈ reflectBox '' D.cubes (-(g (t + 1))) := by
          have hs : g (t + 1) - 1 + ((1 : ℕ) : ℤ) = g (t + 1) := by omega
          rwa [hs] at hgrid
        obtain ⟨W, hW, hWB⟩ := hgrid'
        have hBW : reflectBox B = W := by rw [← hWB, reflect_involutive W]
        refine ⟨1 - g (t + 1), hR, ?_, ?_⟩
        · rw [hBW, show 1 - g (t + 1) - 1 = -(g (t + 1)) by omega]
          exact hW
        · rw [← preimage_neg_box (reflectBox B), ← preimage_neg_box R, reflect_involutive B]
          exact Set.preimage_mono ((level (reflectBox R) 1).le_of_mem (hC hB))
      · rwa [Finset.card_image_of_injective _ reflect_involutive.injective]
      · rw [← preimage_neg_box R]
        change (Neg.neg ⁻¹' (boxUnion (P (t + 1)) ∩ (reflectBox R : Set (Fin d → ℝ)))) = _
        rw [heq]
        ext x
        simp only [Set.mem_preimage, boxUnion, Set.mem_iUnion, Finset.mem_coe, exists_prop]
        constructor
        · rintro ⟨B, hB, hxB⟩
          refine ⟨reflectBox B, Finset.mem_image_of_mem _ hB, ?_⟩
          rw [← preimage_neg_box (reflectBox B), reflect_involutive B]
          exact hxB
        · rintro ⟨S, hS, hxS⟩
          obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hS
          rw [← preimage_neg_box (reflectBox B), reflect_involutive B] at hxS
          exact ⟨B, hB, hxS⟩

end

end Zygmund.Statements
