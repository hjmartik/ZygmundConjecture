module

public import Zygmund.DependentSides.Soria.Dyadic.CornerRectangles

namespace Zygmund.HalfOpen.Soria

/-- Multiplying the one-dimensional densities and summing four next-step strips
gives the density and the mutual-overlap estimate for the unshifted layers. -/
public theorem tableLayerInteractions : TableInteractions := by
  classical
  obtain ⟨hGen, -, hDens⟩ := soriaTableAndRetainedDensity
  have hmeas_ret : ∀ b N (i : Fin 4) k, MeasurableSet (tableRetained b N i k) := by
    intro b N i k
    induction k with
    | zero => exact measurableSet_Ico
    | succ _ _ =>
      exact MeasurableSet.biUnion (Set.to_countable _) fun _ _ =>
        Zygmund.DyadicFamilies.Soria.measurableSet_leftCell _ _
  have hret_anti : ∀ {b N : ℕ}, 1 ≤ b → 2 ≤ N → ∀ (i : Fin 4) {k l : ℕ},
      k ≤ l → l ≤ N ^ 2 → tableRetained b N i l ⊆ tableRetained b N i k := by
    intro b N hb hN i k l hkl hl
    revert hl
    induction l, hkl using Nat.le_induction with
    | base => exact fun _ => subset_rfl
    | succ l hkl ih =>
      intro hl
      have hbF : b ≤ tableGroupFirst b N i (l + 1) :=
        ((hGen b N hb hN i).2.1 (l + 1) (Nat.succ_pos l) hl).1
      have hstep : tableRetained b N i (l + 1) ⊆ tableRetained b N i l := by
        refine Set.iUnion₂_subset fun q hq => ?_
        have h := Zygmund.DyadicFamilies.Soria.leftCell_child_subset
          (tableGroupFirst b N i (l + 1) - b) b q
        rw [Nat.sub_add_cancel hbF] at h
        exact h.trans hq
      exact hstep.trans (ih (by omega))
  have hrect : ∀ (n : Fin 4 → ℕ) (q : Fin 4 → ℤ),
      Zygmund.RectangleGeometry.rectangleIco
          (Zygmund.DyadicFamilies.Soria.cellRect n q) =
        Zygmund.DyadicFamilies.Soria.scalarProd fun i =>
          Zygmund.DyadicFamilies.Soria.leftCell (n i) (q i) := by
    intro n q
    ext x
    simp only [Zygmund.RectangleGeometry.rectangleIco,
      Zygmund.DyadicFamilies.Soria.scalarProd, Set.mem_ofPred_eq]
    refine forall_congr' fun i => ?_
    rw [Fin.forall_fin_one]
    simp only [Zygmund.DyadicFamilies.Soria.cellRect, Zygmund.DyadicFamilies.Soria.cellBox,
      Zygmund.DyadicFamilies.Soria.two_zpow_neg_mul, Zygmund.DyadicFamilies.Soria.leftCell,
      Set.mem_Ico]
  have hmem_rect : ∀ {n : Fin 4 → ℕ} {q : Fin 4 → ℤ}
      {x : Zygmund.RectangleGeometry.Point Zygmund.DyadicFamilies.Soria.scalarDims},
      x ∈ Zygmund.RectangleGeometry.rectangleIco
          (Zygmund.DyadicFamilies.Soria.cellRect n q) ↔
        ∀ i, ⌊(2 : ℝ) ^ (n i) * x (finSigmaFinEquiv ⟨i, 0⟩)⌋ = q i := by
    intro n q x
    rw [hrect]
    exact forall_congr' fun i => Zygmund.DyadicFamilies.Soria.mem_leftCell_iff
  have hvol_rect : ∀ (n : Fin 4 → ℕ) (q : Fin 4 → ℤ),
      MeasureTheory.volume
          (Zygmund.RectangleGeometry.rectangleIco
            (Zygmund.DyadicFamilies.Soria.cellRect n q)) =
        ∏ i, MeasureTheory.volume (Zygmund.DyadicFamilies.Soria.leftCell (n i) (q i)) := by
    intro n q
    rw [hrect, Zygmund.DyadicFamilies.Soria.volume_scalarProd fun i =>
      Zygmund.DyadicFamilies.Soria.measurableSet_leftCell _ _]
  have hlayer : ∀ {b N : ℕ} {z : Zygmund.DyadicFamilies.Soria.ScaleIndex N}
      {I : Zygmund.RectangleGeometry.Rectangle Zygmund.DyadicFamilies.Soria.scalarDims},
      I ∈ tableLayer b N z →
      ∃ q : Fin 4 → ℤ,
        I = Zygmund.DyadicFamilies.Soria.cellRect
            (fun i => (tableGeneration b N z i).toNat) q ∧
        ∀ i, (Zygmund.DyadicFamilies.Soria.leftCell (tableGeneration b N z i).toNat (q i) ∩
          tableRetained b N i (N ^ 2)).Nonempty := by
    intro b N z I hI
    unfold tableLayer at hI
    rw [Finset.mem_filter, Finset.mem_image] at hI
    obtain ⟨⟨q, -, rfl⟩, x, hxI, hxE⟩ := hI
    rw [hrect] at hxI
    exact ⟨q, rfl, fun i => ⟨x (finSigmaFinEquiv ⟨i, 0⟩), hxI i, hxE i⟩⟩
  intro b N hb hN
  refine ⟨?_, ?_⟩
  · -- Exact density on a layer: factor `E_N ∩ I` across the four coordinates.
    intro z I hI
    obtain ⟨q, rfl, hmeet⟩ := hlayer hI
    let n : Fin 4 → ℕ := fun i => (tableGeneration b N z i).toNat
    have hfac : ∀ i,
        MeasureTheory.volume (tableRetained b N i (N ^ 2) ∩
            Zygmund.DyadicFamilies.Soria.leftCell (n i) (q i)) =
          (2⁻¹ : ENNReal) ^ (b * (N ^ 2 - Zygmund.DyadicFamilies.Soria.soriaGroup N z i)) *
            MeasureTheory.volume (Zygmund.DyadicFamilies.Soria.leftCell (n i) (q i)) := by
      intro i
      rw [Set.inter_comm]
      exact ((hDens b N hb hN i).2 z (q i) (hmeet i)).2 (N ^ 2)
        (Zygmund.DyadicFamilies.Soria.soriaGroup_mem_Icc z i).2 le_rfl
    rw [tableProduct, hrect, Zygmund.DyadicFamilies.Soria.scalarProd_inter,
      Zygmund.DyadicFamilies.Soria.volume_scalarProd fun i =>
        (hmeas_ret b N i (N ^ 2)).inter (Zygmund.DyadicFamilies.Soria.measurableSet_leftCell _ _),
      Finset.prod_congr rfl fun i _ => hfac i,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← hvol_rect, hrect]
  · -- Mutual overlap: points of `I` in another layer enter the next retained step in some coordinate.
    intro I hI
    obtain ⟨z, -, hIz⟩ := Finset.mem_biUnion.1 hI
    obtain ⟨q, rfl, hmeet⟩ := hlayer hIz
    let n : Fin 4 → ℕ := fun i => (tableGeneration b N z i).toNat
    let strip : Fin 4 →
        Set (Zygmund.RectangleGeometry.Point Zygmund.DyadicFamilies.Soria.scalarDims) :=
      fun i =>
        Zygmund.DyadicFamilies.Soria.scalarProd fun j =>
          Zygmund.DyadicFamilies.Soria.leftCell (n j) (q j) ∩
            if j = i then tableRetained b N i (Zygmund.DyadicFamilies.Soria.soriaGroup N z i + 1)
            else Set.univ
    have hsub :
        Zygmund.RectangleGeometry.rectangleIco
            (Zygmund.DyadicFamilies.Soria.cellRect n q) ∩
          Zygmund.DyadicFamilies.FixedFamily.setShadow
            Zygmund.RectangleGeometry.rectangleIco
            ((tableFamily b N :
              Set (Zygmund.RectangleGeometry.Rectangle Zygmund.DyadicFamilies.Soria.scalarDims)) \
              {Zygmund.DyadicFamilies.Soria.cellRect n q}) ⊆
        ⋃ i ∈ Finset.univ.filter
            (fun i => Zygmund.DyadicFamilies.Soria.soriaGroup N z i < N ^ 2), strip i := by
      rintro x ⟨hxI, hxS⟩
      obtain ⟨⟨J, hJ, hJI⟩, hxJ⟩ := Set.mem_iUnion.1 hxS
      obtain ⟨z', -, hJz'⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hJ)
      obtain ⟨q', rfl, hmeet'⟩ := hlayer hJz'
      have hzz : z ≠ z' := by
        rintro rfl
        apply hJI
        have hqeq : q' = q := funext fun i =>
          (hmem_rect.1 hxJ i).symm.trans (hmem_rect.1 hxI i)
        simp [hqeq, n]
      obtain ⟨i, hi⟩ := Zygmund.DyadicFamilies.Soria.exists_soriaGroup_lt hzz
      have hk' : Zygmund.DyadicFamilies.Soria.soriaGroup N z' i ≤ N ^ 2 :=
        (Zygmund.DyadicFamilies.Soria.soriaGroup_mem_Icc z' i).2
      have hxI' := hxI
      have hxJ' := hxJ
      rw [hrect] at hxI' hxJ'
      refine Set.mem_biUnion (x := i)
        (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)) ?_
      intro j
      refine ⟨hxI' j, ?_⟩
      split_ifs with hj
      · subst hj
        have hJsub :
            Zygmund.DyadicFamilies.Soria.leftCell (tableGeneration b N z' j).toNat (q' j) ⊆
              tableRetained b N j (Zygmund.DyadicFamilies.Soria.soriaGroup N z' j) :=
          ((hDens b N hb hN j).2 z' (q' j) (hmeet' j)).1
        exact hret_anti hb hN j hi hk' (hJsub (hxJ' j))
      · trivial
    have hstrip : ∀ i, Zygmund.DyadicFamilies.Soria.soriaGroup N z i < N ^ 2 →
        MeasureTheory.volume (strip i) =
          (2⁻¹ : ENNReal) ^ b *
            MeasureTheory.volume
              (Zygmund.RectangleGeometry.rectangleIco
                (Zygmund.DyadicFamilies.Soria.cellRect n q)) := by
      intro i hi
      have hmeas : ∀ j, MeasurableSet
          (Zygmund.DyadicFamilies.Soria.leftCell (n j) (q j) ∩
            if j = i then tableRetained b N i (Zygmund.DyadicFamilies.Soria.soriaGroup N z i + 1)
            else Set.univ) :=
        fun j => (Zygmund.DyadicFamilies.Soria.measurableSet_leftCell _ _).inter (by
          split_ifs
          · exact hmeas_ret b N i _
          · exact MeasurableSet.univ)
      have hfac : ∀ j,
          MeasureTheory.volume
              (Zygmund.DyadicFamilies.Soria.leftCell (n j) (q j) ∩
                if j = i then
                  tableRetained b N i (Zygmund.DyadicFamilies.Soria.soriaGroup N z i + 1)
                else Set.univ) =
            (if j = i then (2⁻¹ : ENNReal) ^ b else 1) *
              MeasureTheory.volume (Zygmund.DyadicFamilies.Soria.leftCell (n j) (q j)) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [ite_true]
          have hd := ((hDens b N hb hN j).2 z (q j) (hmeet j)).2
            (Zygmund.DyadicFamilies.Soria.soriaGroup N z j + 1) (Nat.le_succ _) hi
          simpa [n, Nat.add_sub_cancel_left] using hd
        · simp only [hj, ite_false, Set.inter_univ, one_mul]
      rw [Zygmund.DyadicFamilies.Soria.volume_scalarProd hmeas, hvol_rect,
        Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib]
      simp only [Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    calc
      MeasureTheory.volume
          (Zygmund.RectangleGeometry.rectangleIco
              (Zygmund.DyadicFamilies.Soria.cellRect n q) ∩
            Zygmund.DyadicFamilies.FixedFamily.setShadow
              Zygmund.RectangleGeometry.rectangleIco
              ((tableFamily b N :
                Set (Zygmund.RectangleGeometry.Rectangle Zygmund.DyadicFamilies.Soria.scalarDims)) \
                {Zygmund.DyadicFamilies.Soria.cellRect n q}))
        ≤ MeasureTheory.volume
            (⋃ i ∈ Finset.univ.filter
              (fun i => Zygmund.DyadicFamilies.Soria.soriaGroup N z i < N ^ 2), strip i) :=
          MeasureTheory.measure_mono hsub
      _ ≤ ∑ i ∈ Finset.univ.filter
              (fun i => Zygmund.DyadicFamilies.Soria.soriaGroup N z i < N ^ 2),
            MeasureTheory.volume (strip i) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ i ∈ Finset.univ.filter
              (fun i => Zygmund.DyadicFamilies.Soria.soriaGroup N z i < N ^ 2),
            (2⁻¹ : ENNReal) ^ b *
              MeasureTheory.volume
                (Zygmund.RectangleGeometry.rectangleIco
                  (Zygmund.DyadicFamilies.Soria.cellRect n q)) :=
          Finset.sum_congr rfl fun i hi => hstrip i (Finset.mem_filter.1 hi).2
      _ ≤ ∑ _i : Fin 4,
            (2⁻¹ : ENNReal) ^ b *
              MeasureTheory.volume
                (Zygmund.RectangleGeometry.rectangleIco
                  (Zygmund.DyadicFamilies.Soria.cellRect n q)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 4 * (2⁻¹ : ENNReal) ^ b *
            MeasureTheory.volume
              (Zygmund.RectangleGeometry.rectangleIco
                (Zygmund.DyadicFamilies.Soria.cellRect n q)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
          norm_num

end Zygmund.HalfOpen.Soria
