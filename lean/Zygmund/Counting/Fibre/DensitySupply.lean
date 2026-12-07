module

public import Zygmund.Counting.Density.StoppingForest
public import Zygmund.Counting.Comparable.Domination
public import Zygmund.Counting.SignedCounts.Intersection
import Zygmund.Counting.FiniteFamilies.LocalOverlap
import Zygmund.Weights.StrongMaximalInduction

/-! Apply the stopping construction to the actual sections of the test set.
The fibre measures give positive finite mass to the projected cubes almost everywhere. -/

open BoxIntegral MeasureTheory
open scoped Classical ENNReal

namespace Zygmund.HalfOpen.Fibre

open Density
open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles cubeIco_eq_pi)
open Zygmund.DyadicFamilies.LabelCounting
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

variable {m : ℕ} {d : Fin m → ℕ}

/-- Construct the stopping forest on the `i`th fibre through `x`, using the
coordinate cubes of the selected family. -/
public theorem rectangleStoppingForest {D : ∀ i, HalfOpenGrid (d i)}
    {G : Finset (Rectangle d)} (hG : (G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D)
    (w : Point d → ℝ) (E : Set (Point d)) (x : Point d) (i : Fin m) :
    StoppingForest ((G.image fun P => P i).image cubeIco)
      (setDensity (fibreMeasure w i x) (fibreSet E i x)) := by
  apply halfOpenStoppingForest (D i)
  intro P hP
  obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hP
  exact hG hJ i

private theorem densityMeasure_cubeIco_mass {k : ℕ} {ν : Measure (Fin k → ℝ)}
    (hν : IsDensityMeasure ν) (P : Box (Fin k)) : 0 < ν (cubeIco P) ∧ ν (cubeIco P) ≠ ⊤ := by
  have hac : ν ≪ volume := by
    obtain ⟨v, -, -, rfl⟩ := hν
    exact withDensity_absolutelyContinuous _ _
  have hae : cubeIco P =ᵐ[(volume : Measure (Fin k → ℝ))] (P : Set (Fin k → ℝ)) := by
    rw [cubeIco_eq_pi, Box.coe_eq_pi, volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm
  rw [measure_congr (hae.filter_mono hac.ae_le)]
  exact ⟨hν.box_pos P, hν.box_ne_top P⟩

/-- Almost every weighted point has a stopping forest on each coordinate fibre,
with positive finite measure on each projected cube. -/
public theorem rectangleStoppingForests {w : Point d → ℝ} (hw : IsWeight w)
    (E : Set (Point d)) {D : ∀ i, HalfOpenGrid (d i)}
    {G : Finset (Rectangle d)} (hG : (G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D) :
    ∀ᵐ x ∂weightedMeasure w, FibreStoppingForests w E G x := by
  obtain ⟨v, hv, hvpos, hvw⟩ := hw.exists_measurable_pos_ae_eq
  have hweight : IsWeight v := ⟨hvpos, (locallyIntegrable_iff).2 fun S hS =>
    (hw.2.integrableOn_isCompact hS).congr (ae_restrict_of_ae hvw.symm)⟩
  have hFibre : ∀ i : Fin m, ∀ᵐ x ∂volume, IsDensityMeasure (fibreMeasure w i x) := by
    intro i
    filter_upwards [ae_isDensityMeasure_fibreMeasure hv hweight i, ae_fibreMeasure_eq hvw i]
      with x hν heq
    exact heq ▸ hν
  have ha : weightedMeasure w ≪ volume := withDensity_absolutelyContinuous _ _
  filter_upwards [(ae_all_iff.2 hFibre).filter_mono ha.ae_le] with x hν i
  refine ⟨rectangleStoppingForest hG w E x i, ?_⟩
  intro P hP
  obtain ⟨Q, _, rfl⟩ := Finset.mem_image.1 hP
  exact densityMeasure_cubeIco_mass (hν i) Q

/-- The stopping labels are nondecreasing with the coordinate cubes. -/
public theorem rectangleLabel_mono {n : ℕ} {e : Fin (n + 1) → ℕ}
    (w : Point e → ℝ) (E : Set (Point e)) (G : Finset (Rectangle e))
    (i : Fin (n + 1)) (x : Point e) {P Q : Box (Fin (e i))}
    (hPQ : cubeIco P ⊆ cubeIco Q) :
    rectangleLabel w E G i P x ≤ rectangleLabel w E G i Q x := by
  apply Finset.card_le_card
  intro S hS
  obtain ⟨hstop, hsub, hxS⟩ := Finset.mem_filter.1 hS
  exact Finset.mem_filter.2 ⟨hstop, lt_of_lt_of_le hsub hPQ, hxS⟩

/-- On a subfamily through a common point the coordinate stopping counts
give an admissible labelling precisely when each count is at most `T`. -/
public theorem stoppingLabels_admissible_iff {n : ℕ} {e : Fin (n + 1) → ℕ}
    (w : Point e → ℝ) (E : Set (Point e)) (G H : Finset (Rectangle e)) (x : Point e)
    {A : Set (Rectangle e)} (hHA : (H : Set (Rectangle e)) ⊆ A)
    (hxH : ∀ I ∈ H, x ∈ rectangleIco I) (T : ℕ) :
    (∃ r, AdmissiblePairwiseLabels A T H r ∧
      ∀ I ∈ H, ∀ i, (r i (I i) : ℕ) = rectangleLabel w E G i (I i) x) ↔
      ∀ I ∈ H, ∀ i, rectangleLabel w E G i (I i) x ≤ T := by
  constructor
  · rintro ⟨r, _, hr⟩ I hI i
    rw [← hr I hI i]
    exact Nat.le_of_lt_succ (r i (I i)).isLt
  · intro hbound
    let r (i : Fin (n + 1)) (P : Box (Fin (e i))) : Fin (T + 1) :=
      if h : rectangleLabel w E G i P x ≤ T then ⟨_, Nat.lt_succ_of_le h⟩ else 0
    have hr (i : Fin (n + 1)) (P : Box (Fin (e i))) (hP : P ∈ coordCubes H i) :
        (r i P : ℕ) = rectangleLabel w E G i P x := by
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hP
      simp [r, hbound I hI i]
    refine ⟨r, ⟨hHA, fun I hI J hJ => ⟨x, hxH I hI, hxH J hJ⟩, ?_⟩, ?_⟩
    · intro i P hP Q hQ hPQ
      exact Fin.le_def.2 (by rw [hr i P hP, hr i Q hQ]; exact rectangleLabel_mono w E G i x hPQ)
    · intro I hI i
      exact hr i (I i) (Finset.mem_image_of_mem _ hI)

end Zygmund.HalfOpen.Fibre
