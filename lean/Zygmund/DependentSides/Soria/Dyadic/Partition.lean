module

public import Zygmund.DependentSides.Soria.Dyadic.CornerRectangles

namespace Zygmund.HalfOpen.Soria

/-- Each retained point lies in exactly one rectangle of each prescribed scale tuple. -/
public theorem tableRetainedPartition : TablePartition := by
  classical
  intro b N hb hN
  dsimp only
  set E := tableProduct b N
  set G := tableFamily b N
  let n : Zygmund.DyadicFamilies.Soria.ScaleIndex N → Fin 4 → ℕ :=
    fun z i => (tableGeneration b N z i).toNat
  obtain ⟨hGen, -, hDens⟩ := soriaTableAndRetainedDensity
  have hn_cast : ∀ z i, (n z i : ℤ) = tableGeneration b N z i := fun z i =>
    Int.toNat_of_nonneg ((Int.natCast_nonneg b).trans ((hGen b N hb hN i).1 z).1)
  have hmeas_ret : ∀ (i : Fin 4) (k : ℕ), MeasurableSet (tableRetained b N i k) := by
    intro i k
    induction k with
    | zero => exact measurableSet_Ico
    | succ k _ =>
      exact MeasurableSet.biUnion (Set.to_countable _) fun _ _ =>
        Zygmund.DyadicFamilies.Soria.measurableSet_leftCell _ _
  have hret_sub : ∀ i k, k ≤ N ^ 2 → tableRetained b N i k ⊆ Set.Ico 0 1 := by
    intro i k hk
    induction k with
    | zero => exact subset_rfl
    | succ k ih =>
      have hbF : b ≤ tableGroupFirst b N i (k + 1) :=
        ((hGen b N hb hN i).2.1 (k + 1) (Nat.succ_pos k) hk).1
      refine (Set.iUnion₂_subset fun q hq => ?_).trans (ih (Nat.le_of_succ_le hk))
      have h := Zygmund.DyadicFamilies.Soria.leftCell_child_subset
        (tableGroupFirst b N i (k + 1) - b) b q
      rw [Nat.sub_add_cancel hbF] at h
      exact h.trans hq
  have hE_sub : E ⊆ Zygmund.DyadicFamilies.Soria.unitCubeIco :=
    Zygmund.DyadicFamilies.Soria.scalarProd_mono fun i => hret_sub i (N ^ 2) le_rfl
  have hrect_cell : ∀ (m : Fin 4 → ℕ) (q : Fin 4 → ℤ),
      Zygmund.RectangleGeometry.rectangleIco (Zygmund.DyadicFamilies.Soria.cellRect m q) =
        Zygmund.DyadicFamilies.Soria.scalarProd fun i =>
          Zygmund.DyadicFamilies.Soria.leftCell (m i) (q i) := by
    intro m q
    ext x
    simp only [Zygmund.RectangleGeometry.rectangleIco, Zygmund.DyadicFamilies.Soria.scalarProd,
      Zygmund.DyadicFamilies.Soria.leftCell, Set.mem_ofPred_eq]
    refine forall_congr' fun i => ?_
    rw [Fin.forall_fin_one]
    simp only [Zygmund.DyadicFamilies.Soria.cellRect, Zygmund.DyadicFamilies.Soria.cellBox,
      Zygmund.DyadicFamilies.Soria.two_zpow_neg_mul, Set.mem_Ico]
  have hmem_cell : ∀ {m : Fin 4 → ℕ} {q : Fin 4 → ℤ}
      {x : Zygmund.RectangleGeometry.Point Zygmund.DyadicFamilies.Soria.scalarDims},
      x ∈ Zygmund.RectangleGeometry.rectangleIco (Zygmund.DyadicFamilies.Soria.cellRect m q) ↔
        ∀ i, ⌊(2 : ℝ) ^ (m i) * x (finSigmaFinEquiv ⟨i, 0⟩)⌋ = q i := by
    intro m q x
    rw [hrect_cell]
    exact forall_congr' fun i => Zygmund.DyadicFamilies.Soria.mem_leftCell_iff
  have hmem_layer : ∀ {z : Zygmund.DyadicFamilies.Soria.ScaleIndex N}
      {I : Zygmund.RectangleGeometry.Rectangle Zygmund.DyadicFamilies.Soria.scalarDims},
      I ∈ tableLayer b N z ↔
        (∃ q : Fin 4 → ℤ, (∀ i, 0 ≤ q i ∧ q i < 2 ^ n z i) ∧
          Zygmund.DyadicFamilies.Soria.cellRect (n z) q = I) ∧
        (Zygmund.RectangleGeometry.rectangleIco I ∩ E).Nonempty := by
    intro z I
    unfold tableLayer
    simp only [Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Ico]
    rfl
  have hmem_fam : ∀ {I : Zygmund.RectangleGeometry.Rectangle Zygmund.DyadicFamilies.Soria.scalarDims},
      I ∈ G ↔ ∃ z : Zygmund.DyadicFamilies.Soria.ScaleIndex N, I ∈ tableLayer b N z := by
    intro I
    show I ∈ tableFamily b N ↔ _
    unfold tableFamily
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  have hLayer_inUnitCube : ∀ z I, I ∈ tableLayer b N z →
      Zygmund.DyadicFamilies.Soria.InUnitCube I := by
    intro z I hI
    obtain ⟨⟨q, hq, rfl⟩, -⟩ := hmem_layer.1 hI
    exact Zygmund.DyadicFamilies.Soria.inUnitCube_cellRect (fun i => (hq i).1) fun i => (hq i).2
  have hscales : ∀ z : Zygmund.DyadicFamilies.Soria.ScaleIndex N,
      (fun i => -tableGeneration b N z i) ∈ Zygmund.DyadicFamilies.Soria.soriaScales := by
    intro z
    refine ⟨(-tableGeneration b N z 0, -tableGeneration b N z 1), ?_⟩
    funext i
    fin_cases i
    · rfl
    · rfl
    · unfold tableGeneration; dsimp; ring
    · unfold tableGeneration; dsimp; ring
  -- For `x ∈ E` and each scale tuple `z`, the floor indices lie in `[0, 2^{nᵢ(z)})`.
  have hfloor_bounds : ∀ {x : Zygmund.RectangleGeometry.Point Zygmund.DyadicFamilies.Soria.scalarDims},
      x ∈ E → ∀ z i,
        0 ≤ ⌊(2 : ℝ) ^ (n z i) * x (finSigmaFinEquiv ⟨i, 0⟩)⌋ ∧
        ⌊(2 : ℝ) ^ (n z i) * x (finSigmaFinEquiv ⟨i, 0⟩)⌋ < 2 ^ n z i := by
    intro x hx z i
    have hx01 := hE_sub hx i
    refine ⟨Int.floor_nonneg.2
      (mul_nonneg (Zygmund.DyadicFamilies.Soria.two_pow_pos' _).le hx01.1), ?_⟩
    rw [Int.floor_lt]
    push_cast
    exact mul_lt_of_lt_one_right (Zygmund.DyadicFamilies.Soria.two_pow_pos' _) hx01.2
  have hcover : ∀ z x, x ∈ E →
      ∃! I : Zygmund.RectangleGeometry.Rectangle Zygmund.DyadicFamilies.Soria.scalarDims,
        I ∈ tableLayer b N z ∧ x ∈ Zygmund.RectangleGeometry.rectangleIco I := by
    intro z x hx
    let q : Fin 4 → ℤ := fun i => ⌊(2 : ℝ) ^ (n z i) * x (finSigmaFinEquiv ⟨i, 0⟩)⌋
    have hxI : x ∈ Zygmund.RectangleGeometry.rectangleIco
        (Zygmund.DyadicFamilies.Soria.cellRect (n z) q) :=
      hmem_cell.2 fun _ => rfl
    refine ⟨Zygmund.DyadicFamilies.Soria.cellRect (n z) q,
      ⟨hmem_layer.2 ⟨⟨q, hfloor_bounds hx z, rfl⟩, ⟨x, hxI, hx⟩⟩, hxI⟩, ?_⟩
    rintro J ⟨hJ, hxJ⟩
    obtain ⟨⟨q', -, rfl⟩, -⟩ := hmem_layer.1 hJ
    have hq' := hmem_cell.1 hxJ
    congr 1
    exact funext fun i => (hq' i).symm
  -- Measure of each coordinate retained set by induction on the `N²` steps.
  have hvol_coord : ∀ i,
      MeasureTheory.volume (tableRetained b N i (N ^ 2)) = (2⁻¹ : ENNReal) ^ (b * N ^ 2) := by
    intro i
    suffices ∀ k ≤ N ^ 2,
        MeasureTheory.volume (tableRetained b N i k) = (2⁻¹ : ENNReal) ^ (b * k) from
      this (N ^ 2) le_rfl
    intro k hk
    induction k with
    | zero =>
      simp [tableRetained, Real.volume_Ico]
    | succ k ih =>
      rw [(hDens b N hb hN i).1 k (by omega), ih (Nat.le_of_succ_le hk), ← pow_add]
      congr 1
      ring
  refine ⟨?_, ?_, ?_, ?_, hcover, ?_, ?_⟩
  · -- Measurability of `E_N`.
    exact Zygmund.DyadicFamilies.Soria.measurableSet_scalarProd fun i => hmeas_ret i (N ^ 2)
  · -- Inclusion `E_N ∪ sh(𝒢_N) ⊆ [0, 1)⁴`.
    refine Set.union_subset hE_sub
      (Zygmund.DyadicFamilies.Soria.setShadow_rectangleIco_subset_unitCubeIco fun I hI => ?_)
    obtain ⟨z, hz⟩ := hmem_fam.1 (Finset.mem_coe.1 hI)
    exact hLayer_inUnitCube z I hz
  · -- Membership `𝒢_N ⊆ ℰ`.
    intro I hI
    obtain ⟨z, hz⟩ := hmem_fam.1 (Finset.mem_coe.1 hI)
    obtain ⟨⟨q, -, rfl⟩, -⟩ := hmem_layer.1 hz
    refine ⟨fun i => -tableGeneration b N z i, hscales z, fun i => ?_⟩
    have h := Zygmund.DyadicFamilies.Soria.cellBox_mem_shiftedCubes (n z i) (q i)
    rwa [hn_cast z i] at h
  · -- Layer characterization as all dyadic rectangles at scale `z` in `[0, 1)⁴` meeting `E_N`.
    intro z I
    constructor
    · intro hI
      obtain ⟨⟨q, hq, rfl⟩, hne⟩ := hmem_layer.1 hI
      refine ⟨fun i => ?_,
        Zygmund.DyadicFamilies.Soria.rectangleIco_subset_unitCubeIco
          (Zygmund.DyadicFamilies.Soria.inUnitCube_cellRect
            (fun i => (hq i).1) fun i => (hq i).2),
        hne⟩
      have h := Zygmund.DyadicFamilies.Soria.cellBox_mem_shiftedCubes (n z i) (q i)
      rwa [hn_cast z i] at h
    · rintro ⟨hshift, -, hne⟩
      obtain ⟨y, hyI, hyE⟩ := hne
      have hbox : ∀ i, ∃ q : ℤ, I i = Zygmund.DyadicFamilies.Soria.cellBox (n z i) q := by
        intro i
        obtain ⟨zz, hzz⟩ := hshift i
        have hl : (I i).lower = (Zygmund.DyadicFamilies.Soria.cellBox (n z i) (zz 0)).lower :=
          funext fun j => by
            rw [Subsingleton.elim j 0, (hzz 0).1, ← hn_cast z i]
            simp [Zygmund.DyadicFamilies.Soria.cellBox]
        have hu : (I i).upper = (Zygmund.DyadicFamilies.Soria.cellBox (n z i) (zz 0)).upper :=
          funext fun j => by
            rw [Subsingleton.elim j 0, (hzz 0).2, (hzz 0).1, ← hn_cast z i]
            simp [Zygmund.DyadicFamilies.Soria.cellBox, mul_add]
        exact ⟨zz 0, BoxIntegral.Box.ext fun w => by
          rw [BoxIntegral.Box.mem_def, BoxIntegral.Box.mem_def, hl, hu]⟩
      choose q hq using hbox
      have hIq : I = Zygmund.DyadicFamilies.Soria.cellRect (n z) q := funext hq
      subst hIq
      have hfloor := hmem_cell.1 hyI
      refine hmem_layer.2 ⟨⟨q, fun i => ?_, rfl⟩, ⟨y, hyI, hyE⟩⟩
      rw [← hfloor i]
      exact hfloor_bounds hyE z i
  · -- Pointwise overlap `h_{𝒢_N}(x) = N³` on `E_N`.
    intro x hx
    let rectOf : Zygmund.DyadicFamilies.Soria.ScaleIndex N →
        Zygmund.RectangleGeometry.Rectangle Zygmund.DyadicFamilies.Soria.scalarDims := fun z =>
      Zygmund.DyadicFamilies.Soria.cellRect (n z) fun i =>
        ⌊(2 : ℝ) ^ (n z i) * x (finSigmaFinEquiv ⟨i, 0⟩)⌋
    have hoverlap_card :
        Zygmund.DyadicFamilies.FixedFamily.setOverlap Zygmund.RectangleGeometry.rectangleIco
            (G : Set (Zygmund.RectangleGeometry.Rectangle Zygmund.DyadicFamilies.Soria.scalarDims))
            x =
          ((G.filter fun I => x ∈ Zygmund.RectangleGeometry.rectangleIco I).card : ENNReal) := by
      unfold Zygmund.DyadicFamilies.FixedFamily.setOverlap
      rw [Finset.tsum_subtype' G
        (fun I => (Zygmund.RectangleGeometry.rectangleIco I).indicator (fun _ => (1 : ENNReal)) x)]
      simp only [Set.indicator_apply, Finset.sum_boole]
    have hfilter :
        G.filter (fun I => x ∈ Zygmund.RectangleGeometry.rectangleIco I) =
          Finset.univ.image rectOf := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hI, hxI⟩
        obtain ⟨z, hz⟩ := hmem_fam.1 hI
        obtain ⟨⟨q, -, rfl⟩, -⟩ := hmem_layer.1 hz
        refine ⟨z, ?_⟩
        have hq := hmem_cell.1 hxI
        dsimp only [rectOf]
        congr 1
        exact funext hq
      · rintro ⟨z, rfl⟩
        have hxI : x ∈ Zygmund.RectangleGeometry.rectangleIco (rectOf z) :=
          hmem_cell.2 fun _ => rfl
        exact ⟨hmem_fam.2 ⟨z,
          hmem_layer.2 ⟨⟨_, hfloor_bounds hx z, rfl⟩, ⟨x, hxI, hx⟩⟩⟩, hxI⟩
    have hinj : Function.Injective rectOf := by
      intro z z' h
      have hn_eq : ∀ i, (tableGeneration b N z i).toNat = (tableGeneration b N z' i).toNat :=
        fun i => congrFun (Zygmund.DyadicFamilies.Soria.cellRect_inj h).1 i
      refine Zygmund.DyadicFamilies.Soria.gen_injective hN hb fun i => ?_
      rw [((hGen b N hb hN i).1 z).2.2, ((hGen b N hb hN i).1 z').2.2, hn_eq i]
    have hcard : Fintype.card (Zygmund.DyadicFamilies.Soria.ScaleIndex N) = N ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring
    rw [hoverlap_card, hfilter, Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard,
      Nat.cast_pow]
  · -- Exact measure `|E_N| = 2^{-4bN²}`.
    rw [show E = tableProduct b N from rfl, tableProduct,
      Zygmund.DyadicFamilies.Soria.volume_scalarProd fun i => hmeas_ret i (N ^ 2)]
    simp only [hvol_coord]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 1
    ring

end Zygmund.HalfOpen.Soria
