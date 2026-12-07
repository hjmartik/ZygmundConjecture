module

public import Zygmund.Slicing.Statements
public import Zygmund.Endpoint.SliceInjectivity

/-!
# Weak incomparability of slices

The proof of the weak incomparability of slices. Let `𝓔 ⊂ 𝒟` be weakly incomparable with signs
`({1, …, m-1}, {m})` and let `𝓖 ⊂ 𝓔` be incomparable. Fix `t` in the last factor. For
`I, J ∈ 𝓖` with `t ∈ I^m ∩ J^m` the last factors are nested, since they are cubes of one
grid with a common point.

* Injectivity: if `I' = J'`, nesting of the last factors gives `I ⊂ J` or `J ⊂ I`, and
  incomparability gives `I = J`.
* Weak incomparability: if `I^i ⊊ J^i` for every `i < m`, the signed condition excludes
  `J^m ⊊ I^m`; nesting then gives `I^m ⊂ J^m`, hence `I ⊂ J`, so `I = J`, which contradicts
  `I^1 ⊊ J^1`.
* the slice overlap identity follows from injectivity by reindexing the overlap sum.

Here `I' = initialProjection I` and the slice `𝓖_t` is `sliceFamily G t`.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Slicing

open Zygmund.RectangleGeometry Zygmund.Endpoint Zygmund.Endpoint.Specification

section Slices

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- Two grid rectangles whose last factors contain the same point `t` have nested last
factors. -/
theorem last_le_or_le_of_mem {D : ∀ i, CubeGrid (d i)} {I J : Rectangle d}
    (hI : I ∈ gridRectangles D) (hJ : J ∈ gridRectangles D)
    {t : Fin (d (Fin.last n)) → ℝ} (htI : t ∈ I (Fin.last n)) (htJ : t ∈ J (Fin.last n)) :
    I (Fin.last n) ≤ J (Fin.last n) ∨ J (Fin.last n) ≤ I (Fin.last n) := by
  obtain ⟨a, ha⟩ := hI (Fin.last n)
  obtain ⟨b, hb⟩ := hJ (Fin.last n)
  rcases (D (Fin.last n)).nested a b _ _ ha hb with h | h | h
  · exact absurd ((Box.mem_coe _).2 htJ) (Set.disjoint_left.1 h ((Box.mem_coe _).2 htI))
  · exact Or.inl (Box.coe_subset_coe.1 h)
  · exact Or.inr (Box.coe_subset_coe.1 h)

/-- A rectangle is contained in another when its first `n` factors are contained in theirs
and its last factor in the last factor. -/
theorem rectangle_subset_of_initial_of_last {I J : Rectangle d}
    (hinit : ∀ i : Fin n, I i.castSucc ≤ J i.castSucc) (hlast : I (Fin.last n) ≤ J (Fin.last n)) :
    rectangle I ⊆ rectangle J := by
  rw [rectangle_subset_rectangle_iff]
  intro i
  induction i using Fin.lastCases with
  | last => exact hlast
  | cast i => exact hinit i

/-- Injectivity in the weak incomparability of slices: for an incomparable family of grid rectangles, the
projection `I ↦ I'` is injective on the members whose last factor contains `t`. -/
theorem injOn_initialProjection {D : ∀ i, CubeGrid (d i)} {G : Set (Rectangle d)}
    (hGD : G ⊆ gridRectangles D) (hinc : Incomparable G) (t : Fin (d (Fin.last n)) → ℝ) :
    InjOn initialProjection {R | R ∈ G ∧ t ∈ R (Fin.last n)} := by
  rintro I ⟨hI, htI⟩ J ⟨hJ, htJ⟩ hIJ
  have hinit : ∀ i : Fin n, I i.castSucc = J i.castSucc := fun i => congrFun hIJ i
  rcases last_le_or_le_of_mem (hGD hI) (hGD hJ) htI htJ with h | h
  · exact hinc I hI J hJ
      (rectangle_subset_of_initial_of_last (fun i => (hinit i).le) h)
  · exact (hinc J hJ I hI
      (rectangle_subset_of_initial_of_last (fun i => (hinit i).symm.le) h)).symm

/-- Membership of the last index in the sign group `{m}ᶜᶜ = {m}`. -/
theorem mem_compl_compl_last_iff (i : Fin (n + 1)) :
    i ∈ ({Fin.last n}ᶜ : Set (Fin (n + 1)))ᶜ ↔ i = Fin.last n := by
  simp

/-- Weak incomparability in the weak incomparability of slices: the slices of an incomparable subfamily
of a family weakly incomparable with signs `({1, …, m-1}, {m})` are weakly incomparable. -/
theorem weaklyIncomparable_sliceFamily (hn : 1 ≤ n) {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hED : E ⊆ gridRectangles D)
    (hE : SignedWeaklyIncomparable ({Fin.last n}ᶜ) E) {G : Set (Rectangle d)} (hGE : G ⊆ E)
    (hinc : Incomparable G) (t : Fin (d (Fin.last n)) → ℝ) :
    WeaklyIncomparable (sliceFamily G t) := by
  rintro _ ⟨I, ⟨hI, htI⟩, rfl⟩ _ ⟨J, ⟨hJ, htJ⟩, rfl⟩ hall
  -- `I^i ⊊ J^i` for every `i < m`.
  have hfree : ∀ i : Fin n, (I i.castSucc : Set (Fin (d i.castSucc) → ℝ)) ⊂ J i.castSucc :=
    fun i => hall i
  -- The signed condition excludes `J^m ⊊ I^m`.
  have hnot : ¬ (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊂ I (Fin.last n) := by
    intro hlast
    refine hE.2.2 I (hGE hI) J (hGE hJ) ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hi' : i ≠ Fin.last n := hi
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hi'
      exact hfree k
    · rw [mem_compl_compl_last_iff] at hi
      subst hi
      exact hlast
  -- Nesting of the last factors then gives `I^m ⊂ J^m`.
  have hlast : I (Fin.last n) ≤ J (Fin.last n) := by
    rcases last_le_or_le_of_mem (hED (hGE hI)) (hED (hGE hJ)) htI htJ with h | h
    · exact h
    · by_cases heq : (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) = I (Fin.last n)
      · exact Box.coe_subset_coe.1 heq.symm.subset
      · exact absurd (ssubset_of_subset_of_ne (Box.coe_subset_coe.2 h) heq) hnot
  have hIJ : I = J := hinc I hI J hJ
    (rectangle_subset_of_initial_of_last (fun i => Box.coe_subset_coe.1 (hfree i).subset) hlast)
  subst hIJ
  exact ssubset_irrefl _ (hfree ⟨0, hn⟩)

/-- **Weak incomparability of slices** (the weak incomparability of slices, the slice overlap identity). -/
theorem sliceWeakIncomparability : SliceWeakIncomparability := by
  intro n hn d _hd D E hED hE G hGE hinc t
  have hinj := injOn_initialProjection (hGE.trans hED) hinc t
  refine ⟨weaklyIncomparable_sliceFamily (by omega) hED hE hGE hinc t, ?_,
    fun x' => overlap_appendLastPoint_of_injOn hinj x'⟩
  rintro _ ⟨R, ⟨hR, htR⟩, rfl⟩
  exact ⟨R, ⟨hR, htR, rfl⟩, fun S ⟨hS, htS, hSR⟩ => hinj ⟨hS, htS⟩ ⟨hR, htR⟩ hSR⟩

end Slices

/-! ## Exchanging the two sign groups -/

/-- Exchanging the two sign groups leaves signed weak incomparability unchanged: the
condition with signs `(Pᶜ, P)` is the condition with signs `(P, Pᶜ)` for the reversed pair. -/
theorem SignedWeaklyIncomparable.compl {m : ℕ} {d : Fin m → ℕ} {P : Set (Fin m)}
    {G : Set (Rectangle d)} (h : SignedWeaklyIncomparable P G) :
    SignedWeaklyIncomparable Pᶜ G := by
  refine ⟨h.2.1, by rw [compl_compl]; exact h.1, fun R hR S hS hRS => ?_⟩
  refine h.2.2 S hS R hR ⟨fun i hi => hRS.2 i (by rwa [compl_compl]), fun i hi => hRS.1 i hi⟩

/-- Signed weak incomparability with a singleton group `{j}`, in either position, gives the
signs `({j}ᶜ, {j})`. -/
theorem signedWeaklyIncomparable_compl_singleton {m : ℕ} {d : Fin m → ℕ} {j : Fin m}
    {G : Set (Rectangle d)}
    (h : SignedWeaklyIncomparable {j} G ∨ SignedWeaklyIncomparable ({j}ᶜ) G) :
    SignedWeaklyIncomparable ({j}ᶜ) G :=
  h.elim SignedWeaklyIncomparable.compl id

/-! ## The point `(x', t)` with `t` in a distinguished block -/

section InsertBlock

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- The block `j` of `insertBlock j x' t` is `t`. -/
theorem insertBlock_self (j : Fin (n + 1)) (x' : Point (fun i : Fin n => d (j.succAbove i)))
    (t : Fin (d j) → ℝ) (l : Fin (d j)) :
    insertBlock j x' t (finSigmaFinEquiv (n := d) ⟨j, l⟩) = t l := by
  simp only [insertBlock]
  rw [Equiv.symm_apply_apply]
  exact congrFun (Fin.insertNth_apply_same _ _ _) l

/-- The block `j.succAbove i` of `insertBlock j x' t` is the block `i` of `x'`. -/
theorem insertBlock_succAbove (j : Fin (n + 1))
    (x' : Point (fun i : Fin n => d (j.succAbove i))) (t : Fin (d j) → ℝ) (i : Fin n)
    (l : Fin (d (j.succAbove i))) :
    insertBlock j x' t (finSigmaFinEquiv (n := d) ⟨j.succAbove i, l⟩) =
      x' (finSigmaFinEquiv (n := fun i : Fin n => d (j.succAbove i)) ⟨i, l⟩) := by
  simp only [insertBlock]
  rw [Equiv.symm_apply_apply]
  exact congrFun (Fin.insertNth_apply_succAbove (α := fun i => Fin (d i) → ℝ) j t
    (fun i l => x' (finSigmaFinEquiv (n := fun i : Fin n => d (j.succAbove i)) ⟨i, l⟩)) i) l

/-- For the last block, `insertBlock (last n) x₁ t = appendLastPoint x₂ t` whenever the points
`x₁, x₂` of the first `n` blocks have the same coordinates; their dimension vectors
`d ∘ (last n).succAbove` and `d ∘ castSucc` agree. -/
theorem insertBlock_last_eq_appendLastPoint
    (x₁ : Point (fun i : Fin n => d ((Fin.last n).succAbove i)))
    (x₂ : Point (fun i : Fin n => d i.castSucc)) (t : Fin (d (Fin.last n)) → ℝ)
    (hx : ∀ i (l : Fin (d ((Fin.last n).succAbove i))),
      x₁ (finSigmaFinEquiv ⟨i, l⟩) =
        x₂ (finSigmaFinEquiv ⟨i, Fin.cast (congrArg d (Fin.succAbove_last_apply i)) l⟩)) :
    insertBlock (Fin.last n) x₁ t = appendLastPoint x₂ t := by
  funext k
  obtain ⟨⟨K, l⟩, rfl⟩ := (finSigmaFinEquiv (n := d)).surjective k
  rcases Fin.eq_self_or_eq_succAbove (Fin.last n) K with rfl | ⟨i, rfl⟩
  · rw [insertBlock_self, appendLastPoint_last]
  · rw [insertBlock_succAbove, hx]
    have hσ : (⟨(Fin.last n).succAbove i, l⟩ : Σ k, Fin (d k)) =
        ⟨i.castSucc, Fin.cast (congrArg d (Fin.succAbove_last_apply i)) l⟩ :=
      Sigma.ext (Fin.succAbove_last_apply i)
        ((Fin.heq_ext_iff (congrArg d (Fin.succAbove_last_apply i))).2 rfl)
    rw [hσ, appendLastPoint_castSucc]

/-- The rectangular characteristic is unchanged when the dimension vector is replaced by an
equal one and the weight is transported along the identification of coordinates. -/
theorem rectangularCharacteristic_congr_dims {d₁ d₂ : Fin n → ℕ} (h : d₁ = d₂) (s : ℝ)
    {v₁ : Point d₁ → ℝ} {v₂ : Point d₂ → ℝ}
    (hv : ∀ (x₁ : Point d₁) (x₂ : Point d₂),
      (∀ i (l : Fin (d₁ i)), x₁ (finSigmaFinEquiv ⟨i, l⟩) =
        x₂ (finSigmaFinEquiv ⟨i, Fin.cast (congrFun h i) l⟩)) → v₁ x₁ = v₂ x₂) :
    Weighted.rectangularCharacteristic s v₁ = Weighted.rectangularCharacteristic s v₂ := by
  subst h
  have hv' : v₁ = v₂ := funext fun x => hv x x fun _ _ => rfl
  rw [hv']

/-- The dimension vectors of the slices in the last block. -/
theorem dims_succAbove_last :
    (fun i : Fin n => d ((Fin.last n).succAbove i)) = fun i : Fin n => d i.castSucc :=
  funext fun i => congrArg d (Fin.succAbove_last_apply i)

/-- In the last block, the slice weights `w(·, t)` of `insertBlock` and of `appendLastPoint`
have the same rectangular characteristic. -/
theorem rectangularCharacteristic_slice_last (s : ℝ) (w : Point d → ℝ)
    (t : Fin (d (Fin.last n)) → ℝ) :
    Weighted.rectangularCharacteristic s (fun x' => w (insertBlock (Fin.last n) x' t)) =
      Weighted.rectangularCharacteristic s
        (fun x' : Point (fun i : Fin n => d i.castSucc) => w (appendLastPoint x' t)) :=
  rectangularCharacteristic_congr_dims dims_succAbove_last s fun x₁ x₂ hx =>
    congrArg w (insertBlock_last_eq_appendLastPoint x₁ x₂ t hx)

end InsertBlock

/-! ## Permuting the coordinate blocks

For a permutation `σ` of the blocks, the space `ℝ^{d ∘ σ}` lists the blocks of `ℝ^d` in the
order `σ 1, …, σ m`. The map `x ↦ (x_{σ 1}, …, x_{σ m})` preserves Lebesgue measure, carries
the rectangle `R` to the rectangle with factors `R^{σ 1}, …, R^{σ m}`, the grids `𝒟^i` to the
grids `𝒟^{σ i}`, and the sign groups `(P, Pᶜ)` to `(σ⁻¹ P, σ⁻¹ Pᶜ)`. -/

section Permutation

variable {m : ℕ} {d : Fin m → ℕ} (σ : Equiv.Perm (Fin m))

/-- The scalar coordinates of `ℝ^{d ∘ σ}` against those of `ℝ^d`: the coordinate `(i, l)` of
the permuted space is the coordinate `(σ i, l)`. -/
def permIndex : Fin (∑ i, d (σ i)) ≃ Fin (∑ i, d i) :=
  (finSigmaFinEquiv (n := fun i => d (σ i))).symm.trans
    ((Equiv.sigmaCongrLeft (β := fun k => Fin (d k)) σ).trans (finSigmaFinEquiv (n := d)))

theorem permIndex_finSigmaFinEquiv (i : Fin m) (l : Fin (d (σ i))) :
    permIndex σ (finSigmaFinEquiv (n := fun i => d (σ i)) ⟨i, l⟩) =
      finSigmaFinEquiv (n := d) ⟨σ i, l⟩ := by
  simp [permIndex, Equiv.sigmaCongrLeft_apply]

/-- The block permutation `x ↦ (x_{σ 1}, …, x_{σ m})`, a measurable equivalence
`ℝ^d → ℝ^{d ∘ σ}`. -/
def permPoint : Point d ≃ᵐ Point (fun i => d (σ i)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (∑ i, d i) => ℝ) (permIndex σ)).symm

theorem permPoint_apply (x : Point d) (a : Fin (∑ i, d (σ i))) :
    permPoint σ x a = x (permIndex σ a) := rfl

theorem permPoint_finSigmaFinEquiv (x : Point d) (i : Fin m) (l : Fin (d (σ i))) :
    permPoint σ x (finSigmaFinEquiv (n := fun i => d (σ i)) ⟨i, l⟩) =
      x (finSigmaFinEquiv (n := d) ⟨σ i, l⟩) := by
  rw [permPoint_apply, permIndex_finSigmaFinEquiv]

theorem permPoint_symm_apply (y : Point (fun i => d (σ i))) (b : Fin (∑ i, d i)) :
    (permPoint σ).symm y b = y ((permIndex σ).symm b) := by
  conv_rhs => rw [← (permPoint σ).apply_symm_apply y]
  rw [permPoint_apply, Equiv.apply_symm_apply]

theorem continuous_permPoint_symm : Continuous (permPoint (d := d) σ).symm := by
  have h : ⇑(permPoint (d := d) σ).symm = fun y b => y ((permIndex σ).symm b) :=
    funext fun y => funext fun b => permPoint_symm_apply σ y b
  rw [h]
  exact continuous_pi fun b => continuous_apply _

/-- The block permutation preserves Lebesgue measure. -/
theorem measurePreserving_permPoint :
    MeasurePreserving (permPoint (d := d) σ) volume volume :=
  MeasurePreserving.symm _
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (∑ i, d i) => ℝ) (permIndex σ))

/-- The rectangle with factors `R^{σ 1}, …, R^{σ m}`. -/
def permRect (R : Rectangle d) : Rectangle (fun i => d (σ i)) := fun i => R (σ i)

theorem permPoint_mem_rectangle_iff {R : Rectangle d} {x : Point d} :
    permPoint σ x ∈ rectangle (permRect σ R) ↔ x ∈ rectangle R := by
  simp only [rectangle, Set.mem_ofPred_eq, permPoint_finSigmaFinEquiv, permRect]
  exact (σ.surjective.forall (p := fun k => ∀ l : Fin (d k),
    (R k).lower l < x (finSigmaFinEquiv (n := d) ⟨k, l⟩) ∧
      x (finSigmaFinEquiv (n := d) ⟨k, l⟩) ≤ (R k).upper l)).symm

theorem preimage_permPoint_rectangle (R : Rectangle d) :
    permPoint σ ⁻¹' rectangle (permRect σ R) = rectangle R :=
  Set.ext fun _ => permPoint_mem_rectangle_iff σ

/-- The grids `𝒟^{σ 1}, …, 𝒟^{σ m}`. -/
def permGrid (D : ∀ i, CubeGrid (d i)) : ∀ i, CubeGrid (d (σ i)) := fun i => D (σ i)

theorem permRect_mem_gridRectangles {D : ∀ i, CubeGrid (d i)} {R : Rectangle d}
    (hR : R ∈ gridRectangles D) : permRect σ R ∈ gridRectangles (permGrid σ D) :=
  fun i => hR (σ i)

/-- Permuting the blocks carries signs `(P, Pᶜ)` to `(σ⁻¹ P, σ⁻¹ Pᶜ)`. -/
theorem SignedWeaklyIncomparable.perm {P : Set (Fin m)} {E : Set (Rectangle d)}
    (h : SignedWeaklyIncomparable P E) :
    SignedWeaklyIncomparable (σ ⁻¹' P) (permRect σ '' E) := by
  obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩, h3⟩ := h
  refine ⟨⟨σ.symm k, by simpa using hk⟩, ⟨σ.symm k', by simpa using hk'⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩ _ ⟨S, hS, rfl⟩ ⟨h1, h2⟩
  refine h3 R hR S hS ⟨fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨i, rfl⟩ := σ.surjective k
    exact h1 i hk
  · obtain ⟨i, rfl⟩ := σ.surjective k
    exact h2 i hk

end Permutation

/-! ## Transport of the endpoint estimate along a block permutation -/

section PermutationTransport

variable {n : ℕ} {d : Fin (n + 1) → ℕ} (σ : Equiv.Perm (Fin (n + 1)))

/-- Rectangles are Borel sets. -/
theorem measurableSet_rectangle' {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) :
    MeasurableSet (rectangle R) := by
  rw [rectangle_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

/-- Local integrability is preserved by the block permutation, with the image measure. -/
theorem locallyIntegrable_comp_permPoint_symm {μ : Measure (Point d)} {f : Point d → ℝ}
    (hf : LocallyIntegrable f μ) :
    LocallyIntegrable (f ∘ (permPoint σ).symm) (μ.map (permPoint σ)) := by
  intro y
  obtain ⟨U, hU, hint⟩ := hf ((permPoint σ).symm y)
  refine ⟨(permPoint σ).symm ⁻¹' U,
    (continuous_permPoint_symm σ).continuousAt.preimage_mem_nhds hU, ?_⟩
  rw [integrableOn_map_equiv]
  have h1 : (f ∘ (permPoint σ).symm) ∘ permPoint σ = f :=
    funext fun x => by simp
  have h2 : permPoint σ ⁻¹' ((permPoint σ).symm ⁻¹' U) = U := by
    ext x
    simp
  rw [h1, h2]
  exact hint

/-- `ϱ(x_{σ⁻¹}) dx` is the image of `ϱ dx` under the block permutation. -/
theorem weightedMeasure_comp_permPoint_symm (w : Point d → ℝ) :
    Weighted.weightedMeasure (w ∘ (permPoint σ).symm) =
      (Weighted.weightedMeasure w).map (permPoint σ) := by
  ext S hS
  rw [MeasurableEquiv.map_apply, Weighted.weightedMeasure, Weighted.weightedMeasure,
    withDensity_apply _ hS, withDensity_apply _ ((permPoint σ).measurable hS)]
  calc ∫⁻ a in S, ENNReal.ofReal ((w ∘ (permPoint σ).symm) a)
      = ∫⁻ a in permPoint σ ⁻¹' S,
          ENNReal.ofReal (w ((permPoint σ).symm (permPoint σ a))) :=
        ((measurePreserving_permPoint σ).setLIntegral_comp_preimage_emb
          (permPoint σ).measurableEmbedding
          (fun y => ENNReal.ofReal (w ((permPoint σ).symm y))) S).symm
    _ = ∫⁻ a in permPoint σ ⁻¹' S, ENNReal.ofReal (w a) := by
        simp only [MeasurableEquiv.symm_apply_apply]

/-- Weights are carried to weights by the block permutation. -/
theorem isWeight_comp_permPoint_symm {w : Point d → ℝ} (hw : Weighted.IsWeight w) :
    Weighted.IsWeight (w ∘ (permPoint σ).symm) := by
  refine ⟨fun x => hw.1 _, ?_⟩
  have h := locallyIntegrable_comp_permPoint_symm σ (μ := volume) hw.2
  rwa [(measurePreserving_permPoint σ).map_eq] at h

/-- Integrals over a permuted rectangle for the image measure. -/
theorem setLIntegral_map_permPoint (μ : Measure (Point d)) (R : Rectangle d)
    (F : Point (fun i => d (σ i)) → ℝ≥0∞) :
    ∫⁻ y in rectangle (permRect σ R), F y ∂(μ.map (permPoint σ)) =
      ∫⁻ x in rectangle R, F (permPoint σ x) ∂μ := by
  rw [← lintegral_indicator (measurableSet_rectangle' _), lintegral_map_equiv,
    ← lintegral_indicator (measurableSet_rectangle' _)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ rectangle R
  · rw [indicator_of_mem hx, indicator_of_mem ((permPoint_mem_rectangle_iff σ).2 hx)]
  · rw [indicator_of_notMem hx,
      indicator_of_notMem (fun h => hx ((permPoint_mem_rectangle_iff σ).1 h))]

/-- The maximal function `M_{𝓔,μ}` is carried to the maximal function of the permuted family
and the image measure. -/
theorem setAverageMaximal_map_permPoint (μ : Measure (Point d)) (E : Set (Rectangle d))
    (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal (μ.map (permPoint σ)) rectangle (permRect σ '' E)
        (f ∘ (permPoint σ).symm) (permPoint σ x) =
      setAverageMaximal μ rectangle E f x := by
  unfold setAverageMaximal
  rw [iSup_image]
  refine iSup_congr fun R => iSup_congr fun _ => ?_
  rw [setLIntegral_map_permPoint, MeasurableEquiv.map_apply, preimage_permPoint_rectangle]
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  exact iSup_congr_Prop (permPoint_mem_rectangle_iff σ) fun _ => rfl

/-- The endpoint estimate for the permuted family and weight gives the endpoint estimate for
the original family and weight, with the same constant. -/
theorem logEndpointBound_of_perm {w : Point d → ℝ} {E : Set (Rectangle d)} {C : ℝ}
    (h : LogEndpointBound (n := n) (d := fun i => d (σ i))
      (Weighted.weightedMeasure (w ∘ (permPoint σ).symm)) rectangle (permRect σ '' E) C) :
    LogEndpointBound (n := n) (d := d) (Weighted.weightedMeasure w) rectangle E C := by
  intro f hf lam hlam
  rw [weightedMeasure_comp_permPoint_symm] at h
  have h' := h (f ∘ (permPoint σ).symm) (locallyIntegrable_comp_permPoint_symm σ hf) lam hlam
  rw [MeasurableEquiv.map_apply, lintegral_map_equiv] at h'
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] at h'
  have hset : permPoint σ ⁻¹' {y | ENNReal.ofReal lam <
      setAverageMaximal ((Weighted.weightedMeasure w).map (permPoint σ)) rectangle
        (permRect σ '' E) (f ∘ (permPoint σ).symm) y} =
      {x | ENNReal.ofReal lam < setAverageMaximal (Weighted.weightedMeasure w) rectangle E f x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, setAverageMaximal_map_permPoint]
  rw [← hset]
  exact h'

/-- A permutation moving the last block to `j` and keeping the order of the other blocks. -/
theorem exists_perm_last (j : Fin (n + 1)) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), σ (Fin.last n) = j ∧
      ∀ i, σ ((Fin.last n).succAbove i) = j.succAbove i :=
  ⟨(finSuccEquiv' (Fin.last n)).trans (finSuccEquiv' j).symm, by simp, fun i => by
    rw [Equiv.trans_apply, finSuccEquiv'_succAbove]
    exact (Equiv.symm_apply_eq _).2 (finSuccEquiv'_succAbove j i).symm⟩

/-- After the permutation, `(x', t)` with `t` in block `σ m` becomes `(x', t)` with `t` in the
last block. -/
theorem insertBlock_last_eq_permPoint
    (hσ : ∀ i, σ ((Fin.last n).succAbove i) = (σ (Fin.last n)).succAbove i)
    (x₁ : Point (fun i : Fin n => d (σ ((Fin.last n).succAbove i))))
    (x₂ : Point (fun i : Fin n => d ((σ (Fin.last n)).succAbove i)))
    (t : Fin (d (σ (Fin.last n))) → ℝ)
    (hx : ∀ i (l : Fin (d (σ ((Fin.last n).succAbove i)))),
      x₁ (finSigmaFinEquiv ⟨i, l⟩) =
        x₂ (finSigmaFinEquiv ⟨i, Fin.cast (congrArg d (hσ i)) l⟩)) :
    insertBlock (d := fun i => d (σ i)) (Fin.last n) x₁ t =
      permPoint σ (insertBlock (σ (Fin.last n)) x₂ t) := by
  funext k
  obtain ⟨⟨K, l⟩, rfl⟩ := (finSigmaFinEquiv (n := fun i => d (σ i))).surjective k
  rw [permPoint_finSigmaFinEquiv]
  rcases Fin.eq_self_or_eq_succAbove (Fin.last n) K with rfl | ⟨i, rfl⟩
  · rw [insertBlock_self, insertBlock_self]
  · rw [insertBlock_succAbove, hx]
    have hs : (⟨σ ((Fin.last n).succAbove i), l⟩ : Σ k, Fin (d k)) =
        ⟨(σ (Fin.last n)).succAbove i, Fin.cast (congrArg d (hσ i)) l⟩ :=
      Sigma.ext (hσ i) ((Fin.heq_ext_iff (congrArg d (hσ i))).2 rfl)
    rw [hs, insertBlock_succAbove]

/-- The slice hypothesis in the block `σ m` becomes the slice hypothesis in the last block
after the permutation. -/
theorem sliceCoordinateWeight_perm
    (hσ : ∀ i, σ ((Fin.last n).succAbove i) = (σ (Fin.last n)).succAbove i) {s A : ℝ}
    {w : Point d → ℝ} (h : SliceCoordinateWeight (σ (Fin.last n)) s A w) :
    SliceCoordinateWeight (d := fun i => d (σ i)) (Fin.last n) s A
      (w ∘ (permPoint σ).symm) := by
  filter_upwards [h] with t ht
  have hdims : (fun i : Fin n => d (σ ((Fin.last n).succAbove i))) =
      fun i => d ((σ (Fin.last n)).succAbove i) :=
    funext fun i => congrArg d (hσ i)
  rw [rectangularCharacteristic_congr_dims hdims s
    (v₂ := fun x' => w (insertBlock (σ (Fin.last n)) x' t)) fun x₁ x₂ hx => ?_]
  · exact ht
  · simp only [Function.comp_apply]
    rw [insertBlock_last_eq_permPoint σ hσ x₁ x₂ t hx, MeasurableEquiv.symm_apply_apply]

end PermutationTransport

end Zygmund.DyadicFamilies.Slicing
