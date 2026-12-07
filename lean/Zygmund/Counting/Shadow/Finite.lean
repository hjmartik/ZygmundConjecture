module

public import Zygmund.Counting.Shadow.Cover
import Zygmund.Counting.FiniteFamilies.Density

open MeasureTheory
open scoped ENNReal Classical
open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies.LabelCounting
open Zygmund.Endpoint

namespace Zygmund.HalfOpen.RectangularShadow

variable {m : ℕ} {d : Fin m → ℕ}

@[expose] public def FiniteDensityShadow (d : Fin m → ℕ) : Prop :=
  1 ≤ m → (∀ i, 0 < d i) → ∀ (w : Point d → ℝ), Measurable w →
  ∀ (D : ∀ i, CubeGrid (d i)) (Q : Rectangle d), Q ∈ gridRectangles D →
  ∀ (B δ : ℝ), 1 ≤ B → 0 < δ → δ ≤ 1 → TopFibreComparison w Q B δ →
  ∀ (F : Set (Point d)), MeasurableSet F → F ⊆ rectangle Q →
  ∀ 𝒥 : Finset (Rectangle d), (∀ J ∈ 𝒥, J ∈ gridRectangles D ∧ rectangle J ⊆ rectangle Q) →
  ∀ ρ : ℝ, 0 ≤ ρ → volume (⋃ J ∈ 𝒥, rectangle J) ≤ ENNReal.ofReal ρ * volume (rectangle Q) →
    weightedMeasure w (densityGoodSet w Q F 𝒥) ≤
      ENNReal.ofReal (4 * (m : ℝ) * B * ρ ^ (δ / m)) * weightedMeasure w F

private theorem finiteDensityShadow_one (d : Fin 1 → ℕ) : FiniteDensityShadow d := by
  intro _ _ w _ D Q _ B δ hB hδ _ hUC F hF hFQ 𝒥 h𝒥 ρ hρ hvol
  classical
  set e := oneFactorEquiv d with he
  set ν := fibreMeasure w 0 (0 : Point d) with hνdef
  have hfib : ∀ x : Point d, fibreMeasure w 0 x = ν := fun x => by
    simp only [hνdef, fibreMeasure, updateBlock_one_factor]
  have hfibSet : ∀ x : Point d, fibreSet F 0 x = e ⁻¹' F := fun x => by
    ext y; simp only [fibreSet, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [he, oneFactorEquiv_apply x]
  have hνe : ν = volume.withDensity fun y => ENNReal.ofReal (w (e y)) := by
    simp only [hνdef, fibreMeasure]
    congr 1
    funext y
    rw [he, oneFactorEquiv_apply 0]
  have hmp := measurePreserving_oneFactorEquiv (d := d)
  have hμν : ∀ S : Set (Point d), MeasurableSet S →
      weightedMeasure w S = ν (e ⁻¹' S) := by
    intro S hS
    rw [weightedMeasure, withDensity_apply _ hS, hνe, withDensity_apply _ (hS.preimage e.measurable)]
    exact (hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun x => ENNReal.ofReal (w x)) S).symm
  have : NeZero (volume (rectangle Q)) := ⟨volume_rectangle_ne_zero Q⟩
  obtain ⟨x, hx⟩ := (hUC 0).exists
  dsimp only at hx
  rw [hfib x] at hx
  set G := 𝒥.filter fun J =>
    cubeAverage ν (e ⁻¹' F) (J 0) ≤ 4 * cubeAverage ν (e ⁻¹' F) (Q 0) with hG
  have hgood : densityGoodSet w Q F 𝒥 = F ∩ ⋃ J ∈ G, rectangle J := by
    ext x
    constructor
    · rintro ⟨hxF, J, hJ, hxJ, havg⟩
      have h0 := havg 0
      rw [hfib x, hfibSet x] at h0
      exact ⟨hxF, Set.mem_iUnion₂.2 ⟨J, Finset.mem_filter.2 ⟨hJ, h0⟩, hxJ⟩⟩
    · rintro ⟨hxF, hu⟩
      obtain ⟨J, hJ, hxJ⟩ := Set.mem_iUnion₂.1 hu
      obtain ⟨hJ, h0⟩ := Finset.mem_filter.1 hJ
      refine ⟨hxF, J, hJ, hxJ, fun i => ?_⟩
      rw [Subsingleton.elim i 0, hfib x, hfibSet x]
      exact h0
  have hUm : MeasurableSet (⋃ J ∈ G, rectangle J) :=
    Finset.measurableSet_biUnion _ fun J _ => measurableSet_rectangle J
  rw [hgood, hμν _ (hF.inter hUm), hμν F hF, Set.preimage_inter, Set.preimage_iUnion₂]
  simp only [he, preimage_rectangle_oneFactorEquiv]
  rw [← he]
  have hFQ0 : e ⁻¹' F ⊆ (Q 0 : Set (Fin (d 0) → ℝ)) := by
    rw [he, ← preimage_rectangle_oneFactorEquiv]
    exact Set.preimage_mono hFQ
  set U := ⋃ J ∈ G, (J 0 : Set (Fin (d 0) → ℝ)) with hU
  have hUQ : U ⊆ (Q 0 : Set (Fin (d 0) → ℝ)) :=
    Set.iUnion₂_subset fun J hJ =>
      Zygmund.Weighted.rectangle_subset_rectangle_iff.1
        (h𝒥 J (Finset.mem_filter.1 hJ).1).2 0
  have hUmeas : MeasurableSet U :=
    Finset.measurableSet_biUnion _ fun J _ => measurableSet_box_coe (J 0)
  have hvolU : volume U ≤ ENNReal.ofReal ρ * volume (Q 0 : Set (Fin (d 0) → ℝ)) := by
    have h1 : U = e ⁻¹' ⋃ J ∈ G, rectangle J := by
      rw [hU, Set.preimage_iUnion₂]
      simp only [he, preimage_rectangle_oneFactorEquiv]
    have h2 : (Q 0 : Set (Fin (d 0) → ℝ)) = e ⁻¹' rectangle Q :=
      (preimage_rectangle_oneFactorEquiv Q).symm
    rw [h1, h2, hmp.measure_preimage hUm.nullMeasurableSet,
      hmp.measure_preimage (measurableSet_rectangle Q).nullMeasurableSet]
    exact (measure_mono (Set.biUnion_subset_biUnion_left fun J hJ =>
      (Finset.mem_filter.1 hJ).1)).trans hvol
  have hone := measure_qualifyingCubeCover_of_upper ν (D 0) (Q 0) (e ⁻¹' F)
    hFQ0 hx.2.1 (G.image fun J => J 0)
    (fun J0 hJ0 => by
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hJ0
      have hJ𝒥 := (Finset.mem_filter.1 hJ).1
      exact ⟨(h𝒥 J hJ𝒥).1 0, Zygmund.Weighted.rectangle_subset_rectangle_iff.1
        (h𝒥 J hJ𝒥).2 0⟩)
    (fun J0 hJ0 => by
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hJ0
      exact (Finset.mem_filter.1 hJ).2)
    hB hδ hρ (by rw [Finset.set_biUnion_finset_image]) hvolU
    (hx.2.2 U hUmeas hUQ)
  rw [Finset.set_biUnion_finset_image] at hone
  simpa using hone

section LastCoordinate

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

private theorem ae_lastFibre_of_ae_restrict {Q : Rectangle d}
    {w : Point d → ℝ} {P : Measure (Fin (d (Fin.last n)) → ℝ) → Prop}
    (h : ∀ᵐ x ∂(volume.restrict (rectangle Q)), P (fibreMeasure w (Fin.last n) x)) :
    ∀ᵐ x' ∂(volume.restrict (rectangle (initialProjection Q))), P (lastFibre w x') := by
  have h1 := measurePreserving_appendLastPoint.quasiMeasurePreserving.ae
    ((ae_restrict_iff' (measurableSet_rectangle Q)).1 h)
  have h2 := Measure.ae_ae_of_ae_prod h1
  refine (ae_restrict_iff' (measurableSet_rectangle _)).2 ?_
  filter_upwards [h2] with x' hx' hxQ
  have hQl := measurableSet_box_coe (Q (Fin.last n))
  have : NeZero (volume (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))) :=
    ⟨volume_box_ne_zero _⟩
  have hP : ∀ᵐ t ∂(volume.restrict (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))),
      P (lastFibre w x') := by
    refine (ae_restrict_iff' hQl).2 ?_
    filter_upwards [hx'] with t ht htQ
    have hp := ht ((appendLastPoint_mem_rectangle_iff Q x' t).2 ⟨hxQ, htQ⟩)
    rwa [fibreMeasure_last_appendLastPoint] at hp
  exact hP.exists.choose_spec

private theorem topFibreComparison_slice {Q : Rectangle d}
    {w : Point d → ℝ} {B δ : ℝ} (h : TopFibreComparison w Q B δ) :
    ∀ᵐ t ∂(volume.restrict (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))),
      TopFibreComparison (fun z => w (appendLastPoint z t)) (initialProjection Q) B δ := by
  unfold TopFibreComparison
  rw [ae_all_iff]
  intro j
  refine (ae_restrict_iff' (measurableSet_box_coe _)).2 ?_
  filter_upwards [ae_slice_of_ae ((ae_restrict_iff' (measurableSet_rectangle Q)).1
    (h j.castSucc))] with t ht htQ
  refine (ae_restrict_iff' (measurableSet_rectangle _)).2 ?_
  filter_upwards [ht] with x' hx' hxQ
  have hx := hx' ((appendLastPoint_mem_rectangle_iff Q x' t).2 ⟨hxQ, htQ⟩)
  dsimp only at hx ⊢
  simpa only [initialProjection, fibreMeasure_castSucc_appendLastPoint] using hx

private theorem weightedMeasure_densityGoodSet_le_of_last_subset
    {w : Point d → ℝ} (hw : Measurable w) (D : ∀ i, CubeGrid (d i))
    {Q : Rectangle d} {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ)
    (hUC : TopFibreComparison w Q B δ)
    {F : Set (Point d)} (hF : MeasurableSet F) (hFQ : F ⊆ rectangle Q)
    (𝒥 : Finset (Rectangle d))
    (h𝒥 : ∀ J ∈ 𝒥, J ∈ gridRectangles D ∧ rectangle J ⊆ rectangle Q)
    {S : Set (Fin (d (Fin.last n)) → ℝ)} (hS : MeasurableSet S)
    (hSQ : S ⊆ (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)))
    (hJS : ∀ J ∈ 𝒥, (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ S)
    {r : ℝ} (hr : 0 ≤ r)
    (hSvol : volume S ≤ ENNReal.ofReal r * volume (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))) :
    weightedMeasure w (densityGoodSet w Q F 𝒥) ≤
      ENNReal.ofReal (4 * B * r ^ δ) * weightedMeasure w F := by
  classical
  have hGm := measurableSet_densityGoodSet hw Q hF 𝒥.countable_toSet
  rw [weightedMeasure_eq_lintegral_lastFibre hw hGm, weightedMeasure_eq_lintegral_lastFibre hw hF,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  let Ql : Set (Fin (d (Fin.last n)) → ℝ) := Q (Fin.last n)
  let P : Measure (Fin (d (Fin.last n)) → ℝ) → Prop := fun ν =>
    0 < ν Ql ∧ ν Ql ≠ ⊤ ∧
      ∀ H : Set (Fin (d (Fin.last n)) → ℝ), MeasurableSet H → H ⊆ Ql →
        ν H ≤ ENNReal.ofReal B * (volume H / volume Ql) ^ δ * ν Ql
  have hUCl := (ae_restrict_iff' (measurableSet_rectangle _)).1
    (ae_lastFibre_of_ae_restrict (P := P) (hUC (Fin.last n)))
  filter_upwards [hUCl] with x' hx'
  by_cases hxQ : x' ∈ rectangle (initialProjection Q)
  · have hUCx := hx' hxQ
    set ν := lastFibre w x' with hνdef
    set Fx := {s | appendLastPoint x' s ∈ F} with hFxdef
    have hFxQ : Fx ⊆ (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) := fun s hs =>
      ((appendLastPoint_mem_rectangle_iff Q x' s).1 (hFQ hs)).2
    set G := 𝒥.filter (fun J => x' ∈ rectangle (initialProjection J) ∧
      cubeAverage ν Fx (J (Fin.last n)) ≤ 4 * cubeAverage ν Fx (Q (Fin.last n))) with hG
    set U := ⋃ J ∈ G, (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) with hU
    have hsub : {s | appendLastPoint x' s ∈ densityGoodSet w Q F 𝒥} ⊆ Fx ∩ U := by
      intro s hs
      obtain ⟨hsF, J, hJ, hsJ, havg⟩ := hs
      have hl := havg (Fin.last n)
      rw [fibreMeasure_last_appendLastPoint, fibreSet_last_appendLastPoint] at hl
      rw [appendLastPoint_mem_rectangle_iff] at hsJ
      exact ⟨hsF, Set.mem_iUnion₂.2 ⟨J, Finset.mem_filter.2 ⟨hJ, hsJ.1, hl⟩, hsJ.2⟩⟩
    have hUS : U ⊆ S := Set.iUnion₂_subset fun J hJ => hJS J (Finset.mem_filter.1 hJ).1
    have hone := measure_qualifyingCubeCover_of_upper ν (D (Fin.last n)) (Q (Fin.last n)) Fx
      hFxQ hUCx.2.1 (G.image fun J => J (Fin.last n))
      (fun P hP => by
        obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hP
        have hJ𝒥 := (Finset.mem_filter.1 hJ).1
        exact ⟨(h𝒥 J hJ𝒥).1 (Fin.last n),
          Zygmund.Weighted.rectangle_subset_rectangle_iff.1
            (h𝒥 J hJ𝒥).2 (Fin.last n)⟩)
      (fun P hP => by
        obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hP
        exact (Finset.mem_filter.1 hJ).2.2)
      hB hδ hr (by rw [Finset.set_biUnion_finset_image]; exact hUS) hSvol
      (hUCx.2.2 S hS hSQ)
    rw [Finset.set_biUnion_finset_image] at hone
    exact (measure_mono hsub).trans hone
  · have hempty : {s | appendLastPoint x' s ∈ densityGoodSet w Q F 𝒥} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      exact fun s hs => hxQ ((appendLastPoint_mem_rectangle_iff Q x' s).1 (hFQ hs.1)).1
    rw [hempty, measure_empty]
    exact bot_le

private theorem weightedMeasure_densityGoodSet_le_of_slices
    (ih : FiniteDensityShadow fun i : Fin n => d i.castSucc) (hn : 1 ≤ n)
    (hd : ∀ i, 0 < d i) {w : Point d → ℝ} (hw : Measurable w)
    (D : ∀ i, CubeGrid (d i)) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {Q : Rectangle d} (hQ : Q ∈ gridRectangles D) (hUC : TopFibreComparison w Q B δ)
    {F : Set (Point d)} (hF : MeasurableSet F) (hFQ : F ⊆ rectangle Q)
    (𝒥 : Finset (Rectangle d))
    (h𝒥 : ∀ J ∈ 𝒥, J ∈ gridRectangles D ∧ rectangle J ⊆ rectangle Q)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hslice : ∀ t : Fin (d (Fin.last n)) → ℝ,
      volume (⋃ J ∈ 𝒥.filter (fun J => t ∈ (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))),
        rectangle (initialProjection J)) ≤ ENNReal.ofReal lam *
          volume (rectangle (initialProjection Q))) :
    weightedMeasure w (densityGoodSet w Q F 𝒥) ≤
      ENNReal.ofReal (4 * (n : ℝ) * B * lam ^ (δ / n)) * weightedMeasure w F := by
  classical
  have hGm := measurableSet_densityGoodSet hw Q hF 𝒥.countable_toSet
  rw [weightedMeasure, measure_withDensity_slice hw.aestronglyMeasurable hGm,
    measure_withDensity_slice hw.aestronglyMeasurable hF,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  have hUCs := (ae_restrict_iff' (measurableSet_box_coe _)).1 (topFibreComparison_slice hUC)
  filter_upwards [hUCs] with t ht
  by_cases htQ : t ∈ (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))
  · set wt := fun z => w (appendLastPoint z t) with hwt
    set Ft := {z | appendLastPoint z t ∈ F} with hFt
    set 𝒥t := (𝒥.filter fun J =>
        t ∈ (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ))).image
      initialProjection with h𝒥t
    have hFtQ : Ft ⊆ rectangle (initialProjection Q) := fun z hz =>
      ((appendLastPoint_mem_rectangle_iff Q z t).1 (hFQ hz)).1
    have h𝒥t' : ∀ J' ∈ 𝒥t, J' ∈ gridRectangles (fun j : Fin n => D j.castSucc) ∧
        rectangle J' ⊆ rectangle (initialProjection Q) := by
      intro J' hJ'
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hJ'
      have hJ𝒥 := (Finset.mem_filter.1 hJ).1
      exact ⟨fun j => (h𝒥 J hJ𝒥).1 j.castSucc,
        Zygmund.Weighted.rectangle_subset_rectangle_iff.2 fun j =>
          Zygmund.Weighted.rectangle_subset_rectangle_iff.1 (h𝒥 J hJ𝒥).2 j.castSucc⟩
    have hvolt : volume (⋃ J' ∈ 𝒥t, rectangle J') ≤
        ENNReal.ofReal lam * volume (rectangle (initialProjection Q)) := by
      rw [h𝒥t, Finset.set_biUnion_finset_image]
      exact hslice t
    have hmain := ih hn (fun j => hd j.castSucc) wt
      (hw.comp (Endpoint.measurable_appendLastPoint_left t))
      (fun j => D j.castSucc) (initialProjection Q) (fun j => hQ j.castSucc)
      B δ hB hδ hδ1 (ht htQ) Ft (hF.preimage (Endpoint.measurable_appendLastPoint_left t))
      hFtQ 𝒥t h𝒥t' lam hlam hvolt
    have hsub : {x' | appendLastPoint x' t ∈ densityGoodSet w Q F 𝒥} ⊆
        densityGoodSet wt (initialProjection Q) Ft 𝒥t := by
      intro x' hx
      obtain ⟨hxF, J, hJ, hxJ, havg⟩ := hx
      rw [appendLastPoint_mem_rectangle_iff] at hxJ
      refine ⟨hxF, initialProjection J,
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hJ, hxJ.2⟩), hxJ.1, fun j => ?_⟩
      have h := havg j.castSucc
      rw [fibreMeasure_castSucc_appendLastPoint, fibreSet_castSucc_appendLastPoint] at h
      exact h
    change weightedMeasure wt _ ≤ ENNReal.ofReal _ * weightedMeasure wt _
    exact (measure_mono hsub).trans hmain
  · have hempty : {x' | appendLastPoint x' t ∈ densityGoodSet w Q F 𝒥} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      exact fun x' hx => htQ ((appendLastPoint_mem_rectangle_iff Q x' t).1 (hFQ hx.1)).2
    rw [hempty, measure_empty]
    exact bot_le

private theorem finiteDensityShadow_succ (ih : FiniteDensityShadow fun i : Fin n => d i.castSucc)
    (hn : 1 ≤ n) : FiniteDensityShadow d := by
  intro _ hd w hw D Q hQ B δ hB hδ hδ1 hUC F hF hFQ 𝒥 h𝒥 ρ hρ hvol
  classical
  rcases hρ.eq_or_lt with h0 | hpos
  · have hempty : densityGoodSet w Q F 𝒥 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro x ⟨-, J, hJ, -, -⟩
      have h1 : volume (rectangle J) ≤ 0 :=
        calc volume (rectangle J) ≤ volume (⋃ J ∈ 𝒥, rectangle J) :=
              measure_mono (Set.subset_iUnion₂ (s := fun J (_ : J ∈ 𝒥) => rectangle J) J hJ)
          _ ≤ ENNReal.ofReal ρ * volume (rectangle Q) := hvol
          _ = 0 := by rw [← h0, ENNReal.ofReal_zero, zero_mul]
      exact volume_rectangle_ne_zero J (le_antisymm h1 (by simp))
    rw [hempty, measure_empty]
    exact bot_le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set lam := ρ ^ ((n : ℝ) / ((n : ℝ) + 1)) with hlamdef
  have hlam : 0 < lam := Real.rpow_pos_of_pos hpos _
  set U := ⋃ J ∈ 𝒥, rectangle J with hU
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun J _ => measurableSet_rectangle J
  set S := largeSlices U Q lam with hS
  have hSm := measurableSet_largeSlices hUm Q lam
  have hSQ : S ⊆ (Q (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) := fun t ht => ht.1
  have hSvol := volume_largeSlices_le hUm Q hlam hvol
  set 𝒥₁ := 𝒥.filter (fun J => (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ S)
  set 𝒥₂ := 𝒥.filter (fun J => ¬ (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ S)
  have hsplit : densityGoodSet w Q F 𝒥 ⊆ densityGoodSet w Q F 𝒥₁ ∪ densityGoodSet w Q F 𝒥₂ := by
    rintro x ⟨hxF, J, hJ, hxJ, havg⟩
    by_cases hJS : (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊆ S
    · exact Or.inl ⟨hxF, J, Finset.mem_filter.2 ⟨hJ, hJS⟩, hxJ, havg⟩
    · exact Or.inr ⟨hxF, J, Finset.mem_filter.2 ⟨hJ, hJS⟩, hxJ, havg⟩
  have h1 := weightedMeasure_densityGoodSet_le_of_last_subset hw D hB hδ hUC hF hFQ 𝒥₁
    (fun J hJ => h𝒥 J (Finset.mem_filter.1 hJ).1) hSm hSQ
    (fun J hJ => (Finset.mem_filter.1 hJ).2) (div_nonneg hpos.le hlam.le) hSvol
  have h2 := weightedMeasure_densityGoodSet_le_of_slices ih hn hd hw D hB hδ hδ1 hQ hUC hF hFQ 𝒥₂
    (fun J hJ => h𝒥 J (Finset.mem_filter.1 hJ).1) hlam.le
    (volume_biUnion_filter_le_of_not_subset_largeSlices 𝒥₂
      (fun J hJ => h𝒥 J (Finset.mem_filter.1 hJ).1)
      (fun J hJ => Set.subset_iUnion₂ (s := fun J (_ : J ∈ 𝒥) => rectangle J) J
        (Finset.mem_filter.1 hJ).1)
      (fun J hJ => (Finset.mem_filter.1 hJ).2))
  have hE1 : (ρ / lam) ^ δ = ρ ^ (δ / ((n + 1 : ℕ) : ℝ)) := by
    have hdiv : ρ / lam = ρ ^ (1 - (n : ℝ) / ((n : ℝ) + 1)) := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
    rw [hdiv, ← Real.rpow_mul hpos.le]
    congr 1
    push_cast
    field_simp
    ring
  have hE2 : lam ^ (δ / n) = ρ ^ (δ / ((n + 1 : ℕ) : ℝ)) := by
    rw [hlamdef, ← Real.rpow_mul hpos.le]
    congr 1
    push_cast
    field_simp
  rw [hE1] at h1
  rw [hE2] at h2
  calc weightedMeasure w (densityGoodSet w Q F 𝒥)
      ≤ weightedMeasure w (densityGoodSet w Q F 𝒥₁ ∪ densityGoodSet w Q F 𝒥₂) :=
        measure_mono hsplit
    _ ≤ weightedMeasure w (densityGoodSet w Q F 𝒥₁) +
          weightedMeasure w (densityGoodSet w Q F 𝒥₂) := measure_union_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        push_cast
        ring

end LastCoordinate

/-- Finite rectangular shadow estimate from the fibre densities on a rectangular shadow. -/
public theorem finiteDensityShadow : ∀ {m : ℕ} (d : Fin m → ℕ), FiniteDensityShadow d
  | 0, _ => fun h => absurd h (by norm_num)
  | 1, d => finiteDensityShadow_one d
  | n + 2, d => finiteDensityShadow_succ (finiteDensityShadow _) (by omega)

end Zygmund.HalfOpen.RectangularShadow
