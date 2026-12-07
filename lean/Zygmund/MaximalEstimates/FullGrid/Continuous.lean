module

public import Zygmund.MaximalEstimates.FullGrid.ByFactors
public import Zygmund.Continuous.SliceTransport
public import Zygmund.MaximalEstimates.GraphFamilies.FullProductAndSlices
import Zygmund.Continuous.Zygmund

open MeasureTheory
open scoped ENNReal

namespace Zygmund.HalfOpen.FullGrid

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles)
open Zygmund.DyadicFamilies.Continuous
open Zygmund.DyadicFamilies.HalfOpen.GraphFamilies (allOpenProducts)
open Zygmund.Endpoint.Specification (setAverageMaximal)

variable {m : ℕ} {d : Fin m → ℕ}

/-- The finite shifted-grid cover transfers the full dyadic `L²` bound to
all open rectangles under rectangular doubling. -/
public theorem continuousFullGridL2_of_dyadic (d : Fin m → ℕ) (Dc C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ],
      FamilyDoubling μ Dc (allOpenProducts d) →
      (∀ D : ∀ i, HalfOpenGrid (d i),
        _root_.Zygmund.DyadicFamilies.FixedFamily.StrongBound μ rectangleIco (halfOpenGridRectangles D) 2 C) →
      _root_.Zygmund.DyadicFamilies.FixedFamily.StrongBound μ openRectangle (allOpenProducts d) 2 B := by
  obtain ⟨K, hK, hdom⟩ := exists_continuousDomination_constant d Dc
  let S : Set (Fin m → ℝ) := {s | ∀ i, 0 < s i}
  let G (τ : ∀ i, Fin (d i) → Fin 3) := fun i =>
    _root_.Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridOfIcoGrid (Endpoint.shiftedGrid (τ i))
      (Endpoint.icoGrid_shiftedGrid (τ i))
  let B := K * Fintype.card (∀ i, Fin (d i) → Fin 3) * max C 1
  refine ⟨max B 1, lt_max_of_lt_right zero_lt_one, fun μ _ hD hgrid f hf => ?_⟩
  let M (τ : ∀ i, Fin (d i) → Fin 3) := setAverageMaximal μ rectangleIco (halfOpenGridRectangles (G τ)) f
  let J := setAverageMaximal μ openRectangle (allOpenProducts d) f
  have hsub (τ : ∀ i, Fin (d i) → Fin 3) :
      roundedFamily τ S ⊆ halfOpenGridRectangles (G τ) := by
    rw [_root_.Zygmund.DyadicFamilies.EstimateImplications.halfOpenGridRectangles_eq_gridRectangles]
    have hG : (fun i => (G τ i).toCubeGrid) = fun i => Endpoint.shiftedGrid (τ i) := by
      funext i
      exact _root_.Zygmund.DyadicFamilies.EstimateImplications.toCubeGrid_halfOpenGridOfIcoGrid _ _
    rw [hG, ← shiftedRectangles_eq_gridRectangles]
    exact roundedFamily_subset_shiftedRectangles τ S
  have hpt (x : Point d) : J x ≤ (∑ τ, fun y => ENNReal.ofReal K * M τ y) x := by
    refine (hdom S (fun _ hs => hs) μ hD f x).trans ?_
    rw [Finset.sum_apply, ← Finset.mul_sum]
    apply mul_le_mul_right
    refine iSup_le fun τ => (Endpoint.setAverageMaximal_mono_family μ rectangleIco (hsub τ) f x).trans ?_
    exact Finset.single_le_sum (f := fun τ => M τ x) (fun _ _ => zero_le) (Finset.mem_univ τ)
  have hnorm (τ : ∀ i, Fin (d i) → Fin 3) :
      eLpNorm (fun y => ENNReal.ofReal K * M τ y) (ENNReal.ofReal 2) μ ≤
        ENNReal.ofReal K * (ENNReal.ofReal (max C 1) * eLpNorm f (ENNReal.ofReal 2) μ) := by
    refine (eLpNorm_const_mul_le_ennreal ENNReal.ofReal_ne_top _ two_pos).trans ?_
    exact mul_le_mul' le_rfl ((hgrid (G τ) f hf).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C 1)) le_rfl))
  calc
    _ ≤ eLpNorm (∑ τ, fun y => ENNReal.ofReal K * M τ y) (ENNReal.ofReal 2) μ :=
      eLpNorm_le_eLpNorm_of_le (aestronglyMeasurable_setAverageMaximal_openRectangle μ _ f)
        hpt two_pos
    _ ≤ ∑ τ, eLpNorm (fun y => ENNReal.ofReal K * M τ y) (ENNReal.ofReal 2) μ :=
      eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ _τ : ∀ i, Fin (d i) → Fin 3,
        ENNReal.ofReal K * (ENNReal.ofReal (max C 1) * eLpNorm f (ENNReal.ofReal 2) μ) :=
      Finset.sum_le_sum fun τ _ => hnorm τ
    _ = ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal 2) μ := by
      have hK0 : 0 ≤ K := zero_le_one.trans hK
      dsimp only [B]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.ofReal_mul (mul_nonneg hK0 (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul hK0, ENNReal.ofReal_natCast]
      ac_rfl
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left B 1)) le_rfl

/-- Under the slice weight condition and rectangular doubling, the
independent-factor proof bounds the maximal function over all open rectangles. -/
public theorem continuousFullGridL2ByIndependentFactor {n : ℕ} (hn : 1 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) {s A : ℝ} (hs : 1 < s) (Dc : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ j (w : Point d → ℝ), IsWeight w → SliceApBoundAt j s A w →
      FamilyDoubling (weightedMeasure w) Dc (allOpenProducts d) →
      _root_.Zygmund.DyadicFamilies.FixedFamily.StrongBound (weightedMeasure w) openRectangle (allOpenProducts d) 2 B := by
  obtain ⟨C, _, hgrid⟩ := fullGridL2ByIndependentFactorUniformIco hn (∑ i, d i) (A := A) hs
  obtain ⟨B, hB, htransfer⟩ := continuousFullGridL2_of_dyadic d Dc C
  refine ⟨B, hB, fun j w hw hslice hD => ?_⟩
  let _ : IsLocallyFiniteMeasure (weightedMeasure w) := isLocallyFiniteMeasure_weightedMeasure hw.2
  exact htransfer (weightedMeasure w) hD fun D =>
    hgrid d hd rfl j D w hw (sliceCoordinateWeight_of_sliceApBoundAt hslice)

end Zygmund.HalfOpen.FullGrid
