module

public import Zygmund.Counting.Shadow.Finite
import Zygmund.Counting.FiniteFamilies.Density

open MeasureTheory
open scoped ENNReal
open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies.LabelCounting

namespace Zygmund.HalfOpen.RectangularShadow

variable {m : ℕ} {d : Fin m → ℕ}

private theorem densityGoodSet_measure_eq_iSup_finite (w : Point d → ℝ)
    (Q : Rectangle d) (F : Set (Point d)) (𝒥 : Set (Rectangle d)) (h𝒥 : 𝒥.Countable) :
    weightedMeasure w (densityGoodSet w Q F 𝒥) =
      ⨆ (s : Finset (Rectangle d)) (_ : (s : Set (Rectangle d)) ⊆ 𝒥),
        weightedMeasure w (densityGoodSet w Q F s) := by
  classical
  refine le_antisymm ?_ ?_
  · rcases 𝒥.eq_empty_or_nonempty with rfl | hne
    · have hempty : densityGoodSet w Q F ∅ = ∅ := by
        ext x
        simp [densityGoodSet]
      rw [hempty, measure_empty]
      exact bot_le
    · have : Countable 𝒥 := h𝒥.to_subtype
      have : Nonempty 𝒥 := hne.to_subtype
      obtain ⟨g, hg⟩ := exists_surjective_nat 𝒥
      let f : ℕ → Rectangle d := fun n => (g n).1
      let s : ℕ → Finset (Rectangle d) := fun n => (Finset.range n).image f
      have hs_sub : ∀ n, (s n : Set (Rectangle d)) ⊆ 𝒥 := by
        intro n J hJ
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hJ) with ⟨k, -, rfl⟩
        exact (g k).2
      have hs_mono : Monotone s := fun a b hab =>
        Finset.image_subset_image (Finset.range_mono hab)
      have hA_mono : Monotone fun n => densityGoodSet w Q F (s n) := by
        intro a b hab x ⟨hxF, J, hJ, hxJ, havg⟩
        exact ⟨hxF, J, hs_mono hab hJ, hxJ, havg⟩
      have hunion : densityGoodSet w Q F 𝒥 = ⋃ n, densityGoodSet w Q F (s n) := by
        ext x
        constructor
        · rintro ⟨hxF, J, hJ, hxJ, havg⟩
          obtain ⟨k, hk⟩ := hg ⟨J, hJ⟩
          refine Set.mem_iUnion.2 ⟨k + 1, hxF, J, ?_, hxJ, havg⟩
          exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k),
            congrArg Subtype.val hk⟩
        · intro hx
          obtain ⟨n, hxF, J, hJ, hxJ, havg⟩ := Set.mem_iUnion.1 hx
          exact ⟨hxF, J, hs_sub n hJ, hxJ, havg⟩
      rw [hunion, hA_mono.measure_iUnion]
      exact iSup_le fun n => le_iSup₂_of_le (s n) (hs_sub n) le_rfl
  · refine iSup₂_le fun s hs => measure_mono ?_
    rintro x ⟨hxF, J, hJs, hxJ, havg⟩
    exact ⟨hxF, J, hs hJs, hxJ, havg⟩

private theorem densityShadow_measurable
    (hm : 1 ≤ m) (hd : ∀ i, 0 < d i)
    (w : Point d → ℝ) (hw : Measurable w)
    (D : ∀ i, CubeGrid (d i)) (Q : Rectangle d) (hQ : Q ∈ gridRectangles D)
    (B δ : ℝ) (hB : 1 ≤ B) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hUC : TopFibreComparison w Q B δ)
    (F : Set (Point d)) (hF : MeasurableSet F) (hFQ : F ⊆ rectangle Q)
    (𝒥 : Set (Rectangle d)) (h𝒥 : ∀ J ∈ 𝒥, J ∈ gridRectangles D ∧ rectangle J ⊆ rectangle Q) :
    weightedMeasure w (densityGoodSet w Q F 𝒥) ≤
      ENNReal.ofReal (4 * (m : ℝ) * B) *
        (volume (shadow 𝒥) / volume (rectangle Q)) ^ (δ / m) * weightedMeasure w F := by
  have hshQ : shadow 𝒥 ⊆ rectangle Q :=
    Set.iUnion_subset fun J : 𝒥 => (h𝒥 J.1 J.2).2
  have hshfin := measure_ne_top_of_subset hshQ (volume_rectangle_ne_top Q)
  have hQ0 := volume_rectangle_ne_zero Q
  set R := volume (shadow 𝒥) / volume (rectangle Q)
  have hRfin := ENNReal.div_ne_top hshfin hQ0
  set ρ := R.toReal with hρ
  have hvol : volume (shadow 𝒥) = ENNReal.ofReal ρ * volume (rectangle Q) := by
    rw [hρ, ENNReal.ofReal_toReal hRfin, ENNReal.div_mul_cancel hQ0 (volume_rectangle_ne_top Q)]
  have hcoeff : ENNReal.ofReal (4 * (m : ℝ) * B * ρ ^ (δ / m)) =
      ENNReal.ofReal (4 * (m : ℝ) * B) * R ^ (δ / m) := by
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (by positivity), ENNReal.ofReal_toReal hRfin]
  have hcount := (gridRectangles_countable D).mono fun J hJ => (h𝒥 J hJ).1
  rw [densityGoodSet_measure_eq_iSup_finite w Q F 𝒥 hcount, ← hcoeff]
  refine iSup₂_le fun s hs => finiteDensityShadow d hm hd w hw D Q hQ B δ hB hδ hδ1 hUC
    F hF hFQ s (fun J hJ => h𝒥 J (hs hJ)) ρ ENNReal.toReal_nonneg ?_
  rw [← hvol]
  exact measure_mono (Set.iUnion₂_subset fun J hJ => Set.subset_iUnion (fun R : 𝒥 => rectangle R.1)
    ⟨J, hs hJ⟩)

private theorem ae_fibreSet_eq_of_subset {F G : Set (Point d)} (hGF : G ⊆ F)
    (hFG : F =ᵐ[volume] G) (i : Fin m) :
    ∀ᵐ x ∂(volume : Measure (Point d)), fibreSet F i x =ᵐ[volume] fibreSet G i x := by
  set N := toMeasurable volume (F \ G)
  have hN0 : volume N = 0 := by rw [measure_toMeasurable]; exact (ae_eq_set.1 hFG).1
  have hgood : ∀ᵐ x ∂(volume : Measure (Point d)), volume (fibreSet N i x) = 0 := by
    refine ae_iff.2 ?_
    simpa only [ne_eq, fibreSet] using nullFibres d N (measurableSet_toMeasurable _ _) hN0 i
  filter_upwards [hgood] with x hx
  rw [ae_eq_set]
  refine ⟨measure_mono_null ?_ hx, measure_mono_null ?_ measure_empty⟩
  · rintro y ⟨hyF, hyG⟩
    exact subset_toMeasurable _ _ ⟨hyF, hyG⟩
  · rintro y ⟨hyG, hyF⟩
    exact (hyF (hGF hyG)).elim

/-- The fibre-density estimate on an arbitrary dyadic rectangular shadow. -/
public theorem densityShadow (d : Fin m → ℕ) : DensityShadow d := by
  intro hm hd w hw D Q hQ B δ hB hδ hδ1 hUC F hF hFQ 𝒥 h𝒥
  obtain ⟨v, hv, -, hwv⟩ := hw.exists_measurable_pos_ae_eq
  obtain ⟨G, hGF, hG, hGeq⟩ := hF.exists_measurable_subset_ae_eq
  have hFG : F =ᵐ[volume] G := hGeq.symm
  have hν : ∀ i, ∀ᵐ x ∂(volume : Measure (Point d)), fibreMeasure w i x = fibreMeasure v i x :=
    fun i => ae_fibreMeasure_eq hwv.symm i
  have hUCv : TopFibreComparison v Q B δ := by
    intro i
    filter_upwards [hUC i, ae_restrict_of_ae (hν i)] with x hx heq
    simpa only [← heq] using hx
  have hGood : densityGoodSet w Q F 𝒥 =ᵐ[volume] densityGoodSet v Q G 𝒥 := by
    have hAvg : ∀ᵐ x ∂(volume : Measure (Point d)), ∀ i (P : BoxIntegral.Box (Fin (d i))),
        cubeAverage (fibreMeasure w i x) (fibreSet F i x) P =
          cubeAverage (fibreMeasure v i x) (fibreSet G i x) P := by
      rw [ae_all_iff]
      intro i
      filter_upwards [hν i, ae_fibreSet_eq_of_subset hGF hFG i] with x hxν hxF P
      unfold _root_.Zygmund.DyadicFamilies.LabelCounting.cubeAverage
      rw [hxν]
      have hset : (fibreSet F i x ∩ (P : Set (Fin (d i) → ℝ))) =ᵐ[fibreMeasure v i x]
          (fibreSet G i x ∩ (P : Set (Fin (d i) → ℝ))) := by
        have habs : fibreMeasure v i x ≪ (volume : Measure (Fin (d i) → ℝ)) :=
          withDensity_absolutelyContinuous _ _
        have h := hxF.filter_mono (Measure.ae_le_iff_absolutelyContinuous.2 habs)
        filter_upwards [h] with y hy
        simp only [Set.mem_inter_iff, hy]
      rw [measure_congr hset]
    filter_upwards [hFG, hAvg] with x hxFG hxAvg
    simp only [densityGoodSet, Set.mem_ofPred_eq, hxFG, hxAvg]
  have hμ := weightedMeasure_congr_ae hwv.symm
  have habs : weightedMeasure v ≪ (volume : Measure (Point d)) :=
    withDensity_absolutelyContinuous _ _
  have aeWeighted := Measure.ae_le_iff_absolutelyContinuous.2 habs
  rw [hμ, measure_congr (hGood.filter_mono aeWeighted), measure_congr (hFG.filter_mono aeWeighted)]
  exact densityShadow_measurable hm hd v hv D Q hQ B δ hB hδ hδ1 hUCv G hG
    (hGF.trans hFQ) 𝒥 h𝒥

end Zygmund.HalfOpen.RectangularShadow
