module

public import Zygmund.Relabelling.ProductMap

/-! # Relabelling the dyadic scales

Paired rectangles have the same normalized averages under the relabelling map.
The map also identifies their overlap counts. -/

open BoxIntegral MeasureTheory
open scoped ENNReal Classical

@[expose] public section

noncomputable section

namespace Zygmund.DyadicFamilies.Relabelling

open Zygmund.RectangleGeometry Zygmund.Dyadic.Geometry

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## Factors of rectangles -/

/-- The point whose blocks are the upper corners of the factors of `R`, with the `i`th block
replaced by `z`. -/
private theorem update_mem_rectangle (R : Rectangle d) (i : Fin m) {z : Fin (d i) → ℝ}
    (hz : z ∈ R i) :
    flattenCoordinates d (Function.update (fun j => (R j).upper) i z) ∈ rectangle R := by
  rw [mem_rectangle_iff, MeasurableEquiv.symm_apply_apply]
  intro j
  by_cases hji : j = i
  · subst hji
    simpa using hz
  · simp [Function.update_of_ne hji]

/-- Inclusion of rectangles gives inclusion of every factor. -/
theorem factor_le_of_rectangle_subset {I R : Rectangle d}
    (h : rectangle I ⊆ rectangle R) (i : Fin m) : I i ≤ R i := by
  intro z hz
  have := (mem_rectangle_iff R _).mp (h (update_mem_rectangle I i hz)) i
  simpa using this

/-- Rectangles with a factor in which they are disjoint are disjoint. -/
theorem disjoint_rectangle_of_factor {I R : Rectangle d} (i : Fin m)
    (h : Disjoint (I i : Set (Fin (d i) → ℝ)) (R i)) : Disjoint (rectangle I) (rectangle R) :=
  Set.disjoint_left.mpr fun y hyI hyR =>
    Set.disjoint_left.mp h ((mem_rectangle_iff I y).mp hyI i) ((mem_rectangle_iff R y).mp hyR i)

/-! ## Paired rectangles -/

/-- `J` is paired with `I` at the exponent tuple `k`: `I` has factors of sides `2^{kᵢ}`,
`kᵢ ≤ cᵢ`, and each factor `Jⁱ ⊆ Q'ⁱ` has side `2^{κᵢ(kᵢ)}` and is paired with `Iⁱ` in the
one-coordinate construction with root `Qⁱ`. -/
def PairedWith (D : ∀ i, CubeGrid (d i)) (κ : Fin m → ℤ → ℤ) (c : Fin m → ℤ)
    (Q Q' J I : Rectangle d) (k : Fin m → ℤ) : Prop :=
  (∀ i, k i ≤ c i) ∧ (∀ i, I i ∈ (D i).cubes (k i)) ∧ (∀ i, J i ∈ (D i).cubes (κ i (k i))) ∧
    (∀ i, J i ≤ Q' i) ∧
    ∀ i, pairedCube (D i) (κ i) (c i) (Q i) (c i - k i).toNat (J i).upper = I i

section Pairing

variable (D : ∀ i, CubeGrid (d i)) {κ : Fin m → ℤ → ℤ} {c : Fin m → ℤ} {Q Q' : Rectangle d}

/-- A rectangle is paired with at most one rectangle, at one exponent tuple. -/
theorem PairedWith.unique (hd : ∀ i, 0 < d i) (hκ : ∀ i, StrictMono (κ i))
    {J I I' : Rectangle d} {k k' : Fin m → ℤ}
    (h : PairedWith D κ c Q Q' J I k) (h' : PairedWith D κ c Q Q' J I' k') : I = I' ∧ k = k' := by
  have hk : k = k' := funext fun i =>
    (hκ i).injective ((D i).exponent_eq_of_mem (hd i) (h.2.2.1 i) (h'.2.2.1 i))
  subst hk
  exact ⟨funext fun i => (h.2.2.2.2 i).symm.trans (h'.2.2.2.2 i), rfl⟩

/-- The rectangle whose factors are the cubes of sides `2^{κᵢ(kᵢ)}` containing the blocks
of `y`. -/
def cubesAround (κ : Fin m → ℤ → ℤ) (k : Fin m → ℤ) (y : Point d) : Rectangle d :=
  fun i => cubeAt (D i) (κ i (k i)) ((flattenCoordinates d).symm y i)

theorem mem_cubesAround (κ : Fin m → ℤ → ℤ) (k : Fin m → ℤ) (y : Point d) :
    y ∈ rectangle (cubesAround D κ k y) :=
  (mem_rectangle_iff _ y).mpr fun i => mem_cubeAt (D i) _ _

/-- A rectangle paired at `k` and containing `y` is the rectangle of cubes around `y`. -/
theorem PairedWith.eq_cubesAround {J I : Rectangle d} {k : Fin m → ℤ}
    (h : PairedWith D κ c Q Q' J I k) {y : Point d} (hy : y ∈ rectangle J) :
    cubesAround D κ k y = J :=
  funext fun i => cubeAt_eq (D i) (h.2.2.1 i) ((mem_rectangle_iff J y).mp hy i)

/-- The product relabelling map sends `y` into `I`, of exponents `k ≤ c` with `c - k ≤ N`,
exactly when every block of `y` is paired with the corresponding factor of `I`. -/
theorem relabelProduct_mem_iff (hQ : ∀ i, Q i ∈ (D i).cubes (c i)) {N : Fin m → ℕ}
    {I : Rectangle d} {k : Fin m → ℤ} (hkc : ∀ i, k i ≤ c i)
    (hkN : ∀ i, (c i - k i).toNat ≤ N i) (hI : ∀ i, I i ∈ (D i).cubes (k i)) (y : Point d) :
    relabelProduct D κ c Q N y ∈ rectangle I ↔
      ∀ i, pairedCube (D i) (κ i) (c i) (Q i) (c i - k i).toNat
        ((flattenCoordinates d).symm y i) = I i := by
  rw [mem_rectangle_iff]
  refine forall_congr' fun i => ?_
  rw [relabelProduct, flattenCoordinates_symm_productMap]
  exact relabelMap_mem_iff (D i) (hQ i) (hkc i) (hkN i) (hI i) _

/-- Points of a paired rectangle are sent into the rectangle it is paired with. -/
theorem PairedWith.mapsTo (hκ : ∀ i, StrictMono (κ i)) (hQ : ∀ i, Q i ∈ (D i).cubes (c i))
    {N : Fin m → ℕ} {J I : Rectangle d} {k : Fin m → ℤ} (h : PairedWith D κ c Q Q' J I k)
    (hkN : ∀ i, (c i - k i).toNat ≤ N i) {y : Point d} (hy : y ∈ rectangle J) :
    relabelProduct D κ c Q N y ∈ rectangle I := by
  rw [relabelProduct_mem_iff D hQ h.1 hkN h.2.1]
  intro i
  have hki := h.1 i
  have hJ : J i ∈ (D i).cubes (κ i (c i - (((c i - k i).toNat : ℕ) : ℤ))) := by
    rw [show c i - (((c i - k i).toNat : ℕ) : ℤ) = k i by omega]
    exact h.2.2.1 i
  rw [← h.2.2.2.2 i]
  apply pairedCube_congr (D i) (hκ i).monotone
  rw [cubeAt_eq (D i) hJ (J i).upper_mem]
  exact (mem_rectangle_iff J y).mp hy i

/-- Conversely, if `y ∈ Q'` is sent into `I`, the rectangle of cubes around `y` at the
relabelled exponents is paired with `I`. -/
theorem pairedWith_cubesAround (hκ : ∀ i, StrictMono (κ i))
    (hQ : ∀ i, Q i ∈ (D i).cubes (c i)) (hQ' : ∀ i, Q' i ∈ (D i).cubes (κ i (c i)))
    {N : Fin m → ℕ} {I : Rectangle d} {k : Fin m → ℤ} (hkc : ∀ i, k i ≤ c i)
    (hkN : ∀ i, (c i - k i).toNat ≤ N i) (hI : ∀ i, I i ∈ (D i).cubes (k i))
    {y : Point d} (hyQ' : y ∈ rectangle Q') (hy : relabelProduct D κ c Q N y ∈ rectangle I) :
    PairedWith D κ c Q Q' (cubesAround D κ k y) I k := by
  rw [relabelProduct_mem_iff D hQ hkc hkN hI] at hy
  refine ⟨hkc, hI, fun i => cubeAt_mem (D i) _ _, fun i => ?_, fun i => ?_⟩
  · exact (D i).le_of_mem_of_mem (cubeAt_mem (D i) _ _) (hQ' i) ((hκ i).monotone (hkc i))
      (mem_cubeAt (D i) _ _) ((mem_rectangle_iff Q' y).mp hyQ' i)
  · rw [← hy i]
    have hki := hkc i
    apply pairedCube_congr (D i) (hκ i).monotone
    rw [show c i - (((c i - k i).toNat : ℕ) : ℤ) = k i by omega]
    exact Box.upper_mem _

end Pairing

/-! ## Averages and overlap counts -/

/-- If `π` sends `μ` on `A` to `μ(A) / μ(B)` times `μ` on `B`, then the normalized average of
`g ∘ π` over `A` equals the normalized average of `g` over `B`. -/
theorem setLIntegral_div_eq_of_map {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {π : X → X} (hπ : Measurable π) {A B : Set X} (hA0 : μ A ≠ 0) (hAt : μ A ≠ ∞)
    (hmap : Measure.map π (μ.restrict A) = (μ A / μ B) • μ.restrict B) {g : X → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ y in A, g (π y) ∂μ) / μ A = (∫⁻ x in B, g x ∂μ) / μ B := by
  rw [← lintegral_map hg hπ, hmap, lintegral_smul_measure, smul_eq_mul, div_eq_mul_inv,
    div_eq_mul_inv (∫⁻ x in B, g x ∂μ), div_eq_mul_inv (μ A)]
  calc μ A * (μ B)⁻¹ * (∫⁻ x in B, g x ∂μ) * (μ A)⁻¹
      = (μ A * (μ A)⁻¹) * ((∫⁻ x in B, g x ∂μ) * (μ B)⁻¹) := by ring
    _ = (∫⁻ x in B, g x ∂μ) * (μ B)⁻¹ := by rw [ENNReal.mul_inv_cancel hA0 hAt, one_mul]

/-- The overlap at `x` counts the members of the family containing `x`. -/
theorem overlap_eq_tsum_mem (G : Set (Rectangle d)) (x : Point d) :
    overlap G x = ∑' _R : ({R : G | x ∈ rectangle R.1} : Set G), (1 : ℝ≥0∞) := by
  rw [overlap, tsum_subtype ({R : G | x ∈ rectangle R.1} : Set G) fun _ => (1 : ℝ≥0∞)]
  congr 1

/-! ## Relabelling and sparse overlap -/

/-- Generation relabelling preserves sparse overlap. -/
theorem relabelling : RelabellingStatement := by
  intro m d hd D Γ κ hκ Q Q' c hQ hQ' F hF hFΓ hFQ
  -- exponent tuples of the members of `𝓕`
  have hexp : ∀ I ∈ F, ∃ k ∈ Γ, (∀ i, I i ∈ (D i).cubes (k i)) ∧ ∀ i, k i ≤ c i := by
    intro I hI
    obtain ⟨k, hk, hIk⟩ := hFΓ hI
    exact ⟨k, hk, hIk, fun i => (D i).exponent_le_of_le (hd i) (hIk i) (hQ i)
      (factor_le_of_rectangle_subset (hFQ I hI) i)⟩
  choose! ex hexΓ hexmem hexc using hexp
  -- bottom depths
  set N : Fin m → ℕ := fun i => hF.toFinset.sup fun I => (c i - ex I i).toNat with hNdef
  have hN : ∀ I ∈ F, ∀ i, (c i - ex I i).toNat ≤ N i := fun I hI i =>
    Finset.le_sup (f := fun I => (c i - ex I i).toNat) (hF.mem_toFinset.mpr hI)
  set π := relabelProduct D κ c Q N with hπdef
  have hπ : Measurable π := measurable_relabelProduct D hκ c Q N
  set F' : Set (Rectangle d) := {J | ∃ I ∈ F, PairedWith D κ c Q Q' J I (ex I)} with hF'def
  -- the average identity under relabelling for paired rectangles
  have havg : ∀ J ∈ F', ∀ I ∈ F, PairedWith D κ c Q Q' J I (ex I) →
      ∀ g : Point d → ℝ≥0∞, Measurable g →
        (∫⁻ y in rectangle J, g (π y)) / volume (rectangle J) =
          (∫⁻ x in rectangle I, g x) / volume (rectangle I) := by
    intro J _ I hI hP g hg
    exact setLIntegral_div_eq_of_map hπ (volume_rectangle_ne_zero J)
      (volume_rectangle_ne_top J)
      (map_relabelProduct_restrict hd D hκ hQ hQ' hP.1 (hN I hI) hP.2.2.1 hP.2.2.2.1
        hP.2.2.2.2) hg
  refine ⟨F', π, ?_, ?_, ?_, hπ, ?_, ?_, ?_, ?_, ?_⟩
  · -- finiteness: finitely many cubes of each relabelled side in `Q'`
    refine (hF.biUnion fun I _ => Set.Finite.pi fun i =>
      (D i).finite_descendants ((hκ i).monotone (hexc I ‹_› i)) (hQ' i)).subset ?_
    rintro J ⟨I, hI, hP⟩
    exact Set.mem_biUnion hI fun i _ => ⟨hP.2.2.1 i, hP.2.2.2.1 i⟩
  · -- the relabelled exponent tuples
    rintro J ⟨I, hI, hP⟩
    exact ⟨relabelTuple κ (ex I), ⟨ex I, hexΓ I hI, rfl⟩, hP.2.2.1⟩
  · -- subrectangles of `Q'`
    rintro J ⟨I, _, hP⟩ y hy
    exact (mem_rectangle_iff Q' y).mpr fun i => hP.2.2.2.1 i ((mem_rectangle_iff J y).mp hy i)
  · -- `π` maps into `Q`
    intro y _
    refine (mem_rectangle_iff Q _).mpr fun i => ?_
    rw [hπdef, relabelProduct, flattenCoordinates_symm_productMap]
    exact pairedCube_le_root (D i) (κ i) (c i) (Q i) (N i) _
      (relabelMap_mem_pairedCube (D i) (κ i) (c i) (Q i) (N i) _)
  · -- `⟨g ∘ π⟩_{Q'} = ⟨g⟩_Q`: the roots are paired at depth zero
    intro g hg
    exact setLIntegral_div_eq_of_map hπ (volume_rectangle_ne_zero Q')
      (volume_rectangle_ne_top Q')
      (map_relabelProduct_restrict hd D hκ hQ hQ' (k := c) (J := Q') (I := Q)
        (fun i => le_rfl) (fun i => by simp) hQ' (fun i => le_rfl)
        (fun i => by simp [pairedCube])) hg
  · -- the maximal identity
    intro g hg y hy
    have hg' : Measurable fun x => ENNReal.ofReal |g x| :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hg)
    unfold maximal
    apply le_antisymm
    · refine iSup₂_le fun J hJ => iSup_le fun hyJ => ?_
      obtain ⟨I, hI, hP⟩ := hJ
      refine le_iSup₂_of_le I hI (le_iSup_of_le (PairedWith.mapsTo D hκ hQ hP (hN I hI) hyJ) ?_)
      exact (havg J ⟨I, hI, hP⟩ I hI hP _ hg').le
    · refine iSup₂_le fun I hI => iSup_le fun hyI => ?_
      have hP := pairedWith_cubesAround D hκ hQ hQ' (hexc I hI) (hN I hI) (hexmem I hI) hy hyI
      refine le_iSup₂_of_le _ ⟨I, hI, hP⟩ (le_iSup_of_le (mem_cubesAround D κ _ y) ?_)
      exact (havg _ ⟨I, hI, hP⟩ I hI hP _ hg').ge
  · -- the overlap identity: a bijection between the members containing `y` and `π y`
    intro y hy
    rw [overlap_eq_tsum_mem, overlap_eq_tsum_mem]
    let e : ({I : F | π y ∈ rectangle I.1} : Set F) → ({J : F' | y ∈ rectangle J.1} : Set F') :=
      fun I => ⟨⟨cubesAround D κ (ex I.1.1) y, I.1.1, I.1.2,
        pairedWith_cubesAround D hκ hQ hQ' (hexc _ I.1.2) (hN _ I.1.2) (hexmem _ I.1.2) hy I.2⟩,
        mem_cubesAround D κ _ y⟩
    have hbij : Function.Bijective e := by
      constructor
      · intro I I' hII'
        have hJ : cubesAround D κ (ex I.1.1) y = cubesAround D κ (ex I'.1.1) y :=
          congrArg (fun J : ({J : F' | y ∈ rectangle J.1} : Set F') => J.1.1) hII'
        have hP := pairedWith_cubesAround D hκ hQ hQ' (hexc _ I.1.2) (hN _ I.1.2)
          (hexmem _ I.1.2) hy I.2
        have hP' := pairedWith_cubesAround D hκ hQ hQ' (hexc _ I'.1.2) (hN _ I'.1.2)
          (hexmem _ I'.1.2) hy I'.2
        rw [hJ] at hP
        exact Subtype.ext (Subtype.ext (PairedWith.unique D hd hκ hP hP').1)
      · rintro ⟨⟨J, I, hI, hP⟩, hyJ⟩
        have hyI : π y ∈ rectangle I := PairedWith.mapsTo D hκ hQ hP (hN I hI) hyJ
        refine ⟨⟨⟨I, hI⟩, hyI⟩, ?_⟩
        exact Subtype.ext (Subtype.ext (PairedWith.eq_cubesAround D hP hyJ))
    exact ((Equiv.ofBijective e hbij).tsum_eq fun _ => (1 : ℝ≥0∞)).symm
  · -- sparse witnesses `E_J = J ∩ π⁻¹(T_I)`, with `T_I ⊆ E_I` measurable of full measure
    rintro eta ⟨E, hE, hdisj⟩
    choose! T hTsub hTmeas hTae using fun I (hI : I ∈ F) =>
      (hE I hI).1.exists_measurable_subset_ae_eq
    have hpar : ∀ J ∈ F', ∃ I ∈ F, PairedWith D κ c Q Q' J I (ex I) := fun J hJ => hJ
    choose! par hparF hparP using hpar
    refine ⟨fun J => rectangle J ∩ π ⁻¹' T (par J), fun J hJ => ⟨?_, Set.inter_subset_left, ?_⟩,
      ?_⟩
    · exact ((measurableSet_rectangle J).inter
        (hπ (hTmeas _ (hparF J hJ)))).nullMeasurableSet
    · have hI := hparF J hJ
      have hP := hparP J hJ
      have hmap := map_relabelProduct_restrict hd D hκ hQ hQ' hP.1 (hN _ hI) hP.2.2.1
        hP.2.2.2.1 hP.2.2.2.2
      have hvol : volume (rectangle J ∩ π ⁻¹' T (par J)) =
          volume (rectangle J) / volume (rectangle (par J)) * volume (E (par J)) := by
        rw [Set.inter_comm, ← Measure.restrict_apply (hπ (hTmeas _ hI)),
          ← Measure.map_apply hπ (hTmeas _ hI), hmap, smul_apply, smul_eq_mul,
          Measure.restrict_apply (hTmeas _ hI),
          Set.inter_eq_left.mpr ((hTsub _ hI).trans (hE _ hI).2.1), measure_congr (hTae _ hI)]
      rw [hvol]
      calc ENNReal.ofReal eta * volume (rectangle J)
          = volume (rectangle J) / volume (rectangle (par J)) *
              (ENNReal.ofReal eta * volume (rectangle (par J))) := by
            rw [mul_left_comm, ENNReal.div_mul_cancel (volume_rectangle_ne_zero _)
              (volume_rectangle_ne_top _)]
        _ ≤ volume (rectangle J) / volume (rectangle (par J)) * volume (E (par J)) :=
            by gcongr; exact (hE _ hI).2.2
    · intro J hJ J' hJ' hne
      by_cases hII : par J = par J'
      · -- the same `I`: distinct rectangles with the same exponents are disjoint
        have hP := hparP J hJ
        have hP' := hparP J' hJ'
        rw [← hII] at hP'
        obtain ⟨i, hi⟩ : ∃ i, J i ≠ J' i := Function.ne_iff.mp hne
        exact (disjoint_rectangle_of_factor i ((D i).pairwise_disjoint _ (hP.2.2.1 i)
          (hP'.2.2.1 i) hi)).mono Set.inter_subset_left Set.inter_subset_left
      · -- different `I`: preimages of disjoint sets
        have hd' := (hdisj (hparF J hJ) (hparF J' hJ') hII).mono (hTsub _ (hparF J hJ))
          (hTsub _ (hparF J' hJ'))
        exact (hd'.preimage π).mono Set.inter_subset_right Set.inter_subset_right

end Zygmund.DyadicFamilies.Relabelling
