module

import Zygmund.Proofs.GridConversions
public import Zygmund.Definitions.Dyadic
import Zygmund.SparseOverlap.Sharpness.SpatialPartitions
import Zygmund.Measures.Reflection
import Zygmund.Endpoint.SliceInjectivity

/-! # Successive half-retention in a dyadic grid

The prescribed generations are those at which the retained sets are unions
of cubes. At each step first partition at the preceding generation, then keep
half the children of each cube in that partition.
-/

open BoxIntegral MeasureTheory
open scoped Classical ENNReal

namespace Zygmund.Statements
open _root_.Zygmund.Specification
open Zygmund.RectangleGeometry (CubeGrid)
open Zygmund.Dyadic.Sharpness (boxUnion refine_grid_partition exists_retained_partition)
open Zygmund.DyadicFamilies.HalfOpen.Measures (reflectBox reflectGrid mem_reflectBox_iff)

noncomputable section

private theorem exists_halfRetentionStep {n : ℕ} (hn : 0 < n)
    (D : CubeGrid n) (g h : ℤ) (hgh : g < h)
    (P : Finset (Box (Fin n))) (hP : ∀ Q ∈ P, Q ∈ D.cubesAtGeneration g) :
    ∃ A : Finset (Box (Fin n)),
      (∀ Q ∈ A, Q ∈ D.cubesAtGeneration h) ∧
      boxUnion A ⊆ boxUnion P ∧
      volume.real (boxUnion A) = (1 / 2 : ℝ) * volume.real (boxUnion P) ∧
      ∀ k < h, ∀ Q ∈ D.cubesAtGeneration k,
        volume.real ((Q : Set (Fin n → ℝ)) ∩ boxUnion A) =
          (1 / 2 : ℝ) * volume.real ((Q : Set (Fin n → ℝ)) ∩ boxUnion P) := by
  let R := P.biUnion (fun Q => (Zygmund.Dyadic.Geometry.level Q (h - 1 - g).toNat).boxes)
  have href := refine_grid_partition D g (h - 1) (by omega) P hP
  change (∀ Q ∈ R, Q ∈ D.cubesAtGeneration (h - 1)) ∧ boxUnion R = boxUnion P ∧ _ at href
  obtain ⟨A, _, hA, _, hsub, _, _, hvol, hlocal⟩ :=
    exists_retained_partition hn D (h - 1) R href.1 1
  norm_num [href.2.1, zpow_neg, ← div_eq_inv_mul] at hvol
  have hg' : h - 1 + ((1 : ℕ) : ℤ) = h := by omega
  exact ⟨A, hg' ▸ hA, hsub.trans href.2.1.subset, by simpa using hvol,
    fun k hkh Q hQ => by
      simpa [href.2.1, zpow_neg, one_div] using hlocal k (by omega) Q hQ⟩

private theorem exists_halfRetentionStages {n : ℕ} (hn : 0 < n) (D : CubeGrid n)
    (g : ℕ → ℤ) (hg : ∀ t, g t < g (t + 1)) (Q : Box (Fin n))
    (hQ : Q ∈ D.cubesAtGeneration (g 0)) :
    ∃ P : ℕ → Finset (Box (Fin n)),
      P 0 = {Q} ∧
      (∀ t R, R ∈ P t → R ∈ D.cubesAtGeneration (g t)) ∧
      ∀ t, boxUnion (P (t + 1)) ⊆ boxUnion (P t) ∧
        volume.real (boxUnion (P (t + 1))) = (1 / 2 : ℝ) * volume.real (boxUnion (P t)) ∧
        ∀ k < g (t + 1), ∀ R ∈ D.cubesAtGeneration k,
          volume.real ((R : Set (Fin n → ℝ)) ∩ boxUnion (P (t + 1))) =
            (1 / 2 : ℝ) * volume.real ((R : Set (Fin n → ℝ)) ∩ boxUnion (P t)) := by
  let Stage (t : ℕ) := {P : Finset (Box (Fin n)) // ∀ R ∈ P, R ∈ D.cubesAtGeneration (g t)}
  let initial : Stage 0 := ⟨{Q}, fun R hR => (Finset.mem_singleton.mp hR).symm ▸ hQ⟩
  let step (t : ℕ) (P : Stage t) : Stage (t + 1) :=
    let next := exists_halfRetentionStep hn D (g t) (g (t + 1)) (hg t) P.1 P.2
    ⟨Classical.choose next, (Classical.choose_spec next).1⟩
  let S : ∀ t, Stage t := Nat.rec initial step
  exact ⟨fun t => (S t).1, rfl, fun t => (S t).2,
    fun t => (Classical.choose_spec (exists_halfRetentionStep hn D (g t)
      (g (t + 1)) (hg t) (S t).1 (S t).2)).2⟩

private def reflectedGrid {n : ℕ} (D : HalfOpenGrid n) : CubeGrid n :=
  let G := D.toProofGrid
  reflectGrid G.toCubeGrid ⟨G.pairwise_disjoint, G.covers, G.nested⟩

/-- Intersecting cubes are nested in order of their sides. -/
public theorem cubeIco_subset_of_scale_le {n : ℕ} (D : HalfOpenGrid n)
    {k l : ℤ} {Q P : Box (Fin n)} {x : Fin n → ℝ}
    (hQ : Q ∈ D.cubes k) (hP : P ∈ D.cubes l) (hkl : k ≤ l)
    (hxQ : x ∈ cubeIco Q) (hxP : x ∈ cubeIco P) :
    cubeIco Q ⊆ cubeIco P := by
  let G := D.toProofGrid
  exact Zygmund.Endpoint.cubeIco_subset_of_mem_cubes_of_scale_le
    (D := G.toCubeGrid) ⟨G.pairwise_disjoint, G.covers, G.nested⟩ hQ hP hkl hxQ hxP

private theorem preimage_neg_box {n : ℕ} (Q : Box (Fin n)) :
    Neg.neg ⁻¹' (reflectBox Q : Set (Fin n → ℝ)) = cubeIco Q := by
  ext x
  exact (mem_reflectBox_iff Q (-x)).trans (by rw [neg_neg]; rfl)

private theorem volume_preimage_neg {n : ℕ} {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    volume (Neg.neg ⁻¹' A) = volume A := by
  have hneg := Measure.measurePreserving_neg (volume : Measure (Fin n → ℝ))
  rw [← Measure.map_apply measurable_neg hA, hneg.map_eq]

/-- At stage `t` the retained set is a union of cubes of generation `g t`.
Each step halves its volume and its intersection with each cube at a
generation strictly below `g (t + 1)`. -/
public theorem existsHalfOpenRetention {n : ℕ} (hn : 0 < n) (D : HalfOpenGrid n)
    (g : ℕ → ℤ) (hg : ∀ t, g t < g (t + 1)) (Q : Box (Fin n))
    (hQ : Q ∈ D.cubes (-(g 0))) :
    ∃ U : ℕ → Set (Fin n → ℝ),
      U 0 = cubeIco Q ∧
      (∀ t, MeasurableSet (U t) ∧ 0 < volume (U t) ∧ volume (U t) < ⊤) ∧
      (∀ t x, x ∈ U t → ∃ R ∈ D.cubes (-(g t)), x ∈ cubeIco R ∧ cubeIco R ⊆ U t) ∧
      ∀ t, U (t + 1) ⊆ U t ∧ volume.real (U (t + 1)) = (1 / 2 : ℝ) * volume.real (U t) ∧
        ∀ k < g (t + 1), ∀ R ∈ D.cubes (-k),
          volume.real (cubeIco R ∩ U (t + 1)) = (1 / 2 : ℝ) * volume.real (cubeIco R ∩ U t) := by
  let D' := reflectedGrid D
  have hQ' : reflectBox Q ∈ D'.cubesAtGeneration (g 0) := ⟨Q, hQ, rfl⟩
  obtain ⟨P, hP0, hPgrid, hPstep⟩ := exists_halfRetentionStages hn D' g hg (reflectBox Q) hQ'
  let U (t : ℕ) : Set (Fin n → ℝ) := Neg.neg ⁻¹' boxUnion (P t)
  have hm (t : ℕ) := Zygmund.Dyadic.Sharpness.measurableSet_boxUnion (P t)
  have hv (t : ℕ) : volume (U t) = volume (boxUnion (P t)) := volume_preimage_neg (hm t)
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
      change 0 < volume.real (⋃ R ∈ ({reflectBox Q} : Finset _), (R : Set (Fin n → ℝ)))
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
      exact Zygmund.Dyadic.Geometry.box_volume_pos (reflectBox Q)
    | succ t ih =>
      rw [hreal, (hPstep t).2.1, ← hreal]
      positivity
  refine ⟨U, h0, fun t => ⟨(hm t).preimage measurable_neg,
    (ENNReal.toReal_pos_iff.mp (hpos t)).1, hfin t⟩, ?_, ?_⟩
  · intro t x hx
    have hx' : -x ∈ boxUnion (P t) := hx
    obtain ⟨R, hR, hxR⟩ : ∃ R ∈ P t, -x ∈ (R : Set (Fin n → ℝ)) := by
      simpa only [boxUnion, Set.mem_iUnion, exists_prop] using hx'
    obtain ⟨W, hW, rfl⟩ : R ∈ reflectBox '' D.cubes (-(g t)) := hPgrid t R hR
    refine ⟨W, hW, ?_, ?_⟩
    · rw [← preimage_neg_box W]
      exact hxR
    · intro y hy
      rw [← preimage_neg_box W] at hy
      exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hR, hy⟩⟩
  · intro t
    refine ⟨Set.preimage_mono (hPstep t).1, by rw [hreal, (hPstep t).2.1, ← hreal], ?_⟩
    intro k hk R hR
    have hR' : reflectBox R ∈ D'.cubesAtGeneration k := ⟨R, hR, rfl⟩
    have hvol (s : ℕ) : volume.real (cubeIco R ∩ U s) =
        volume.real ((reflectBox R : Set (Fin n → ℝ)) ∩ boxUnion (P s)) := by
      rw [← preimage_neg_box R]
      exact congrArg ENNReal.toReal (volume_preimage_neg ((reflectBox R).measurableSet_coe.inter (hm s)))
    rw [hvol, hvol]
    exact (hPstep t).2.2 k hk _ hR'

end

end Zygmund.Statements
