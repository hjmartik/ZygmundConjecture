module

public import Zygmund.Counting.Shadow.Weights
public import Zygmund.DyadicFamilies.EstimateImplications
import Zygmund.Endpoint.BoundaryConvention
import Zygmund.Counting.FiniteFamilies.Density
import Zygmund.FixedFamily.Forward

/-! Boundary transport for the weighted estimate on a rectangular shadow. The
half-open rectangles and their coordinate sections have the same weighted
masses as their right-closed counterparts. -/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.HalfOpen.RectangularShadow

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies Zygmund.DyadicFamilies.LabelCounting

variable {m : ℕ} {d : Fin m → ℕ}

/-- The density comparison for each coordinate of a half-open subrectangle. -/
def densityGoodSetIco (w : Point d → ℝ) (Q : Rectangle d)
    (F : Set (Point d)) (𝒥 : Set (Rectangle d)) : Set (Point d) :=
  {x | x ∈ F ∧ ∃ J ∈ 𝒥, x ∈ rectangleIco J ∧ ∀ i,
    fibreMeasure w i x (fibreSet F i x ∩ cubeIco (J i)) /
      fibreMeasure w i x (cubeIco (J i)) ≤
    4 * (fibreMeasure w i x (fibreSet F i x ∩ cubeIco (Q i)) /
      fibreMeasure w i x (cubeIco (Q i)))}

private theorem ae_cube_boundaries {n : ℕ} (P : BoxIntegral.Box (Fin n)) :
    cubeIco P =ᵐ[(volume : Measure (Fin n → ℝ))] (P : Set (Fin n → ℝ)) := by
  rw [cubeIco_eq_pi, BoxIntegral.Box.coe_eq_pi, volume_pi]
  exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm

private theorem fibre_average_Ico_congr (w : Point d → ℝ) (i : Fin m) (x : Point d)
    (P : BoxIntegral.Box (Fin (d i))) {F F' : Set (Point d)}
    (hF : fibreSet F i x =ᵐ[volume] fibreSet F' i x) :
    fibreMeasure w i x (fibreSet F i x ∩ cubeIco P) /
      fibreMeasure w i x (cubeIco P) =
    _root_.Zygmund.DyadicFamilies.LabelCounting.cubeAverage (fibreMeasure w i x) (fibreSet F' i x) P := by
  have habs : fibreMeasure w i x ≪ (volume : Measure (Fin (d i) → ℝ)) :=
    withDensity_absolutelyContinuous _ _
  have hP := (ae_cube_boundaries P).filter_mono habs.ae_le
  have hFF := hF.filter_mono habs.ae_le
  have hInter : (fibreSet F i x ∩ cubeIco P) =ᵐ[fibreMeasure w i x]
      (fibreSet F' i x ∩ (P : Set (Fin (d i) → ℝ))) := by
    filter_upwards [hP, hFF] with y hyP hyF
    simp only [Set.mem_inter_iff, hyP, hyF]
  rw [_root_.Zygmund.DyadicFamilies.LabelCounting.cubeAverage, measure_congr hInter, measure_congr hP]

private theorem ae_fibre_truncated_to_top (Q : Rectangle d) {F : Set (Point d)}
    (hFQ : F ⊆ rectangleIco Q) :
    ∀ᵐ x ∂(volume : Measure (Point d)), ∀ i,
      fibreSet F i x =ᵐ[volume] fibreSet (F ∩ rectangle Q) i x := by
  rw [ae_all_iff]
  intro i
  let A := (rectangleIco Q) \ (rectangle Q)
  have hA : volume A = 0 := (ae_eq_set.1
    (Zygmund.Endpoint.rectangleIco_ae_eq_rectangle Measure.AbsolutelyContinuous.rfl Q)).1
  have hAm : MeasurableSet A := (Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco Q).diff
    (measurableSet_rectangle Q)
  have hν : ∀ᵐ x ∂(volume : Measure (Point d)), volume (fibreSet A i x) = 0 := by
    refine ae_iff.2 ?_
    simpa only [ne_eq, fibreSet] using nullFibres d A hAm hA i
  filter_upwards [hν] with x hx
  rw [ae_eq_set]
  refine ⟨measure_mono_null ?_ hx, measure_mono_null ?_ measure_empty⟩
  · rintro y ⟨hyF, hyN⟩
    exact ⟨hFQ hyF, fun h => hyN ⟨hyF, h⟩⟩
  · rintro y ⟨⟨hyF, _⟩, hn⟩
    exact (hn hyF).elim

private theorem densityShadow_halfOpen_of_fibreComparison
    (hm : 1 ≤ m) (hd : ∀ i, 0 < d i) (w : Point d → ℝ) (hw : IsWeight w)
    (D : ∀ i, HalfOpenGrid (d i)) (Q : Rectangle d) (hQ : Q ∈ halfOpenGridRectangles D)
    (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hFibre : TopFibreComparison w Q B δ)
    (F : Set (Point d)) (hF : NullMeasurableSet F volume) (hFQ : F ⊆ rectangleIco Q)
    (𝒥 : Set (Rectangle d))
    (h𝒥 : ∀ J ∈ 𝒥, J ∈ halfOpenGridRectangles D ∧ ∀ i, J i ≤ Q i) :
    weightedMeasure w (densityGoodSetIco w Q F 𝒥) ≤
      ENNReal.ofReal (4 * (m : ℝ) * B) *
        (volume (FixedFamily.setShadow rectangleIco 𝒥) /
          volume (rectangleIco Q)) ^ (δ / m) * weightedMeasure w F := by
  let H := fun i => (D i).toCubeGrid
  have hJ : ∀ J ∈ 𝒥, J ∈ gridRectangles H ∧ rectangle J ⊆ rectangle Q := by
    intro J hJ
    refine ⟨(h𝒥 J hJ).1, ?_⟩
    intro x hx
    exact fun i => BoxIntegral.Box.coe_subset_coe.2 ((h𝒥 J hJ).2 i) (hx i)
  have hc := (gridRectangles_countable H).mono (fun J h => (hJ J h).1)
  have hQae := Zygmund.Endpoint.rectangleIco_ae_eq_rectangle
    (Measure.AbsolutelyContinuous.rfl (μ := (volume : Measure (Point d)))) Q
  have hJae : ∀ᵐ x ∂(volume : Measure (Point d)), ∀ J ∈ 𝒥,
      (x ∈ rectangleIco J ↔ x ∈ rectangle J) := by
    let _ : Countable 𝒥 := hc.to_subtype
    have h : ∀ᵐ x ∂(volume : Measure (Point d)), ∀ J : 𝒥,
        (x ∈ rectangleIco J.1 ↔ x ∈ rectangle J.1) := by
      rw [ae_all_iff]
      intro J
      exact Zygmund.Endpoint.rectangleIco_ae_eq_rectangle
        (Measure.AbsolutelyContinuous.rfl (μ := (volume : Measure (Point d)))) J.1
    filter_upwards [h] with x hx J hJ
    exact hx ⟨J, hJ⟩
  let F' := F ∩ rectangle Q
  have hFFvol : F =ᵐ[(volume : Measure (Point d))] F' := by
    filter_upwards [hQae] with x h
    change (x ∈ F ↔ x ∈ F ∧ x ∈ rectangle Q)
    exact ⟨fun hx => ⟨hx, h.mp (hFQ hx)⟩, And.left⟩
  have habs : weightedMeasure w ≪ volume := withDensity_absolutelyContinuous _ _
  have hFF := hFFvol.filter_mono habs.ae_le
  have hGood : densityGoodSetIco w Q F 𝒥 =ᵐ[weightedMeasure w] densityGoodSet w Q F' 𝒥 := by
    refine Filter.EventuallyEqSet.filter_mono
      (?_ : densityGoodSetIco w Q F 𝒥 =ᵐ[volume] densityGoodSet w Q F' 𝒥) habs.ae_le
    filter_upwards [hFFvol, hJae, ae_fibre_truncated_to_top Q hFQ] with x hxF hxJ hfib
    change (x ∈ F ∧ ∃ J ∈ 𝒥, x ∈ rectangleIco J ∧ _) ↔
      (x ∈ F' ∧ ∃ J ∈ 𝒥, x ∈ rectangle J ∧ _)
    simp only [fibre_average_Ico_congr w _ x _ (hfib _)]
    constructor
    · rintro ⟨hx, J, hj, hxj, hb⟩
      exact ⟨hxF.mp hx, J, hj, (hxJ J hj).mp hxj, hb⟩
    · rintro ⟨hx, J, hj, hxj, hb⟩
      exact ⟨hxF.mpr hx, J, hj, (hxJ J hj).mpr hxj, hb⟩
  have hsh : FixedFamily.setShadow rectangleIco 𝒥 =ᵐ[(volume : Measure (Point d))] shadow 𝒥 := by
    filter_upwards [hJae] with x hx
    simp only [FixedFamily.setShadow, shadow, Set.mem_iUnion]
    exact ⟨fun ⟨J, h⟩ => ⟨J, (hx J.1 J.2).mp h⟩, fun ⟨J, h⟩ => ⟨J, (hx J.1 J.2).mpr h⟩⟩
  rw [measure_congr hGood, measure_congr hsh, measure_congr hQae, measure_congr hFF]
  exact densityShadow d hm hd w hw H Q hQ B δ hB hδ hδ1 hFibre
    F' (hF.inter (measurableSet_rectangle Q).nullMeasurableSet) Set.inter_subset_right 𝒥 hJ

/-- The shadow estimate for half-open dyadic grids and a bounded rectangular
`A_s` characteristic. -/
theorem densityShadow_halfOpen (d : Fin m → ℕ) (hm : 1 ≤ m) (hd : ∀ i, 0 < d i)
    {s A : ℝ} (hs : 1 < s) :
    ∃ B δ : ℝ, 1 ≤ B ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (Q : Rectangle d), Q ∈ halfOpenGridRectangles D →
      ∀ (F : Set (Point d)), NullMeasurableSet F volume → F ⊆ rectangleIco Q →
      ∀ (𝒥 : Set (Rectangle d)),
        (∀ J ∈ 𝒥, J ∈ halfOpenGridRectangles D ∧ ∀ i, J i ≤ Q i) →
        weightedMeasure w (densityGoodSetIco w Q F 𝒥) ≤
          ENNReal.ofReal (4 * (m : ℝ) * B) *
            (volume (FixedFamily.setShadow rectangleIco 𝒥) /
              volume (rectangleIco Q)) ^ (δ / m) * weightedMeasure w F := by
  obtain ⟨B, δ, hB, hδ, hδ1, hFibre⟩ := exists_topFibreComparison_of_rectangularAp d (A := A) hs
  refine ⟨B, δ, hB, hδ, hδ1, ?_⟩
  intro w hw hchar D Q hQ
  exact densityShadow_halfOpen_of_fibreComparison hm hd w hw D Q hQ B δ hB hδ hδ1
    (hFibre w hw hchar (fun i => (D i).toCubeGrid) Q hQ)

/-- For Lebesgue measure the half-open shadow estimate has fibre constants
`B = δ = 1`. -/
theorem densityShadow_halfOpen_volume
    (hm : 1 ≤ m) (hd : ∀ i, 0 < d i)
    (D : ∀ i, HalfOpenGrid (d i)) (Q : Rectangle d) (hQ : Q ∈ halfOpenGridRectangles D)
    (F : Set (Point d)) (hF : NullMeasurableSet F volume) (hFQ : F ⊆ rectangleIco Q)
    (𝒥 : Set (Rectangle d))
    (h𝒥 : ∀ J ∈ 𝒥, J ∈ halfOpenGridRectangles D ∧ ∀ i, J i ≤ Q i) :
    volume (densityGoodSetIco (fun _ => 1) Q F 𝒥) ≤
      ENNReal.ofReal (4 * (m : ℝ)) *
        (volume (FixedFamily.setShadow rectangleIco 𝒥) /
          volume (rectangleIco Q)) ^ (1 / (m : ℝ)) * volume F := by
  simpa only [weightedMeasure_one, mul_one] using
    densityShadow_halfOpen_of_fibreComparison hm hd (fun _ => 1) isWeight_one D Q hQ
      1 1 le_rfl zero_lt_one le_rfl (topFibreComparison_one Q) F hF hFQ 𝒥 h𝒥

end Zygmund.HalfOpen.RectangularShadow
