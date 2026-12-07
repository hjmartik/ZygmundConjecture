module

public import Zygmund.Relabelling.Lebesgue
public import Zygmund.Relabelling.Transfer
public import Zygmund.Relabelling.BestConstants
public import Zygmund.FixedFamily.HalfOpen.RectangleFamilies

/-!
# Measurable relabelling and finite-family reduction (the identities under generation relabelling)

This module states the identities under generation relabelling with restricted-domain Lebesgue
measurability on the source root `Q`, pointwise average, maximal, and overlap
identities on the target root `Q'`, and preservation of `η`-sparseness. It also
records the paired-rectangle average and preimage decomposition
(the average identity under relabelling), the restricted-domain measurability and pushforward
measure helpers, the finite-family root partition of `ℝ^d`, and the finite-family
sparse overlap transfer used by the countable extension in subsequent modules.
-/

open BoxIntegral MeasureTheory
open scoped ENNReal Classical

namespace Zygmund.DyadicFamilies.HalfOpen.Relabelling.Finite

open Zygmund.RectangleGeometry Zygmund.Dyadic.Geometry
open Zygmund.DyadicFamilies.Relabelling

noncomputable section

/-- **The identities under generation relabelling** (averages and overlap under a change of side lengths).
For strictly increasing coordinate relabellings `κ_i : ℤ → ℤ`, roots `Q, Q'` with
side lengths `2^{c_i}` and `2^{κ_i(c_i)}`, and a finite family `F ⊆ 𝒟_Γ` of
subrectangles of `Q`, there exist a finite family `F' ⊆ 𝒟_{κ(Γ)}` of subrectangles
of `Q'` and a measurable map `π` carrying `Q'` into `Q` such that:
- `⟨g ∘ π⟩_{Q'} = ⟨g⟩_Q` for every nonnegative function `g` measurable on `Q`;
- `M_{F'}(g ∘ π) = (M_F g) ∘ π` pointwise on `Q'` for every real function `g`
  measurable on `Q`;
- `h_{F'} = h_F ∘ π` pointwise on `Q'`;
- `F'` is `η`-sparse whenever `F` is `η`-sparse. -/
@[expose] public def MeasurableRelabellingStatement : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ (D : ∀ i, CubeGrid (d i))
    (Γ : Set (Fin m → ℤ)) (κ : Fin m → ℤ → ℤ), (∀ i, StrictMono (κ i)) →
    ∀ (Q Q' : Rectangle d) (c : Fin m → ℤ),
      (∀ i, Q i ∈ (D i).cubes (c i)) → (∀ i, Q' i ∈ (D i).cubes (κ i (c i))) →
    ∀ F : Set (Rectangle d), F.Finite → F ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ →
      (∀ I ∈ F, rectangle I ⊆ rectangle Q) →
    ∃ (F' : Set (Rectangle d)) (π : Point d → Point d),
      F'.Finite ∧ F' ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ) ∧
      (∀ J ∈ F', rectangle J ⊆ rectangle Q') ∧
      Measurable π ∧ Set.MapsTo π (rectangle Q') (rectangle Q) ∧
      (∀ g : Point d → ℝ≥0∞, AEMeasurable g (volume.restrict (rectangle Q)) →
        (∫⁻ y in rectangle Q', g (π y)) / volume (rectangle Q') =
          (∫⁻ x in rectangle Q, g x) / volume (rectangle Q)) ∧
      (∀ g : Point d → ℝ, AEMeasurable g (volume.restrict (rectangle Q)) →
        ∀ y ∈ rectangle Q', maximal F' (g ∘ π) y = maximal F g (π y)) ∧
      (∀ y ∈ rectangle Q', overlap F' y = overlap F (π y)) ∧
      (∀ eta : ℝ, Sparse eta F → Sparse eta F')

/-- Borel measurability on the restricted domain `S` implies almost-everywhere
measurability with respect to Lebesgue measure restricted to `S`. -/
public theorem aemeasurable_restrict_of_measurable_restrict {α : Type*}
    [MeasurableSpace α] [Nonempty α] {m : ℕ} {d : Fin m → ℕ}
    {S : Set (Point d)} (hS : MeasurableSet S) {g : Point d → α}
    (hg : Measurable (S.domRestrict g)) :
    AEMeasurable g (volume.restrict S) := by
  let a₀ : α := Classical.arbitrary α
  have hg' : Measurable (fun x : Point d => if _hx : x ∈ S then g x else a₀) :=
    Measurable.dite hg measurable_const hS
  refine ⟨fun x => if _hx : x ∈ S then g x else a₀, hg', ?_⟩
  filter_upwards [ae_restrict_mem hS] with x hx
  simp [hx]

/-- A measurable map `π` carrying `Q'` into `Q` restricts to a measurable map
between the subtype domains `rectangle Q'` and `rectangle Q`. -/
public theorem measurable_mapsTo_restrict {m : ℕ} {d : Fin m → ℕ}
    {Q Q' : Rectangle d} {π : Point d → Point d} (hπ : Measurable π)
    (hmaps : Set.MapsTo π (rectangle Q') (rectangle Q)) :
    Measurable (fun y : ↥(rectangle Q') => (⟨π y.1, hmaps y.2⟩ : ↥(rectangle Q))) := by
  exact (hπ.comp measurable_subtype_coe).subtype_mk

/-- Integral scaling form of the normalized average identity on `(Q', Q)`. -/
public theorem lintegral_comp_eq_of_average_eq {m : ℕ} {d : Fin m → ℕ}
    {Q Q' : Rectangle d} {π : Point d → Point d}
    (havg : ∀ g : Point d → ℝ≥0∞, AEMeasurable g (volume.restrict (rectangle Q)) →
      (∫⁻ y in rectangle Q', g (π y)) / volume (rectangle Q') =
        (∫⁻ x in rectangle Q, g x) / volume (rectangle Q))
    {g : Point d → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (rectangle Q))) :
    ∫⁻ y in rectangle Q', g (π y) =
      volume (rectangle Q') / volume (rectangle Q) * ∫⁻ x in rectangle Q, g x := by
  exact lintegral_eq_of_div_eq (volume_rectangle_ne_zero Q') (volume_rectangle_ne_top Q')
    (havg g hg)

/-- The normalized average identity on `(Q', Q)` identifies the pushforward of
Lebesgue measure restricted to `Q'` with `|Q'| / |Q|` times Lebesgue measure
restricted to `Q`. -/
public theorem map_restrict_eq_of_average_eq {m : ℕ} {d : Fin m → ℕ}
    {Q Q' : Rectangle d} {π : Point d → Point d} (hπ : Measurable π)
    (havg : ∀ g : Point d → ℝ≥0∞, AEMeasurable g (volume.restrict (rectangle Q)) →
      (∫⁻ y in rectangle Q', g (π y)) / volume (rectangle Q') =
        (∫⁻ x in rectangle Q, g x) / volume (rectangle Q)) :
    Measure.map π (volume.restrict (rectangle Q')) =
      (volume (rectangle Q') / volume (rectangle Q)) • volume.restrict (rectangle Q) := by
  ext S hS
  have h := lintegral_comp_eq_of_average_eq havg (g := S.indicator 1)
    (measurable_const.indicator hS).aemeasurable
  rw [lintegral_indicator_one hS] at h
  have hpull : (fun y : Point d => (π ⁻¹' S).indicator (1 : Point d → ℝ≥0∞) y) =
      fun y => S.indicator 1 (π y) := by
    funext y
    by_cases hy : π y ∈ S <;> simp [Set.indicator, hy]
  rw [Measure.map_apply hπ hS, smul_apply, smul_eq_mul, ← h,
    ← lintegral_indicator_one (hπ hS), hpull]

/-- Pointwise equality of overlaps on `Q'` identifies the target shadow with
the `Q'`-restricted preimage of the source shadow: `sh(F') = Q' ∩ π⁻¹(sh(F))`. -/
public theorem shadow_preimage_eq_of_overlap_eq {m : ℕ} {d : Fin m → ℕ}
    {Q' : Rectangle d} {F F' : Set (Rectangle d)} {π : Point d → Point d}
    (hF'Q' : ∀ J ∈ F', rectangle J ⊆ rectangle Q')
    (hovl : ∀ y ∈ rectangle Q', overlap F' y = overlap F (π y)) :
    shadow F' = rectangle Q' ∩ π ⁻¹' shadow F := by
  ext y
  constructor
  · intro hy
    have hyQ' : y ∈ rectangle Q' := by
      obtain ⟨J, hyJ⟩ := Set.mem_iUnion.mp hy
      exact hF'Q' J.1 J.2 hyJ
    refine ⟨hyQ', ?_⟩
    rw [Set.mem_preimage, mem_shadow_iff_overlap_ne_zero, ← hovl y hyQ',
      ← mem_shadow_iff_overlap_ne_zero]
    exact hy
  · rintro ⟨hyQ', hyF⟩
    rw [mem_shadow_iff_overlap_ne_zero, hovl y hyQ', ← mem_shadow_iff_overlap_ne_zero]
    exact hyF

/-- **The identities under generation relabelling with paired-rectangle decomposition**
(the average identity under relabelling). In addition to the conclusions of
`MeasurableRelabellingStatement`, each `J ∈ F'` is assigned its paired source
rectangle `parent J ∈ F` so that `Q' ∩ π⁻¹(I)` is the pairwise disjoint union of
the rectangles `J ∈ F'` paired with `I`, and `⟨g ∘ π⟩_J = ⟨g⟩_{parent J}` for
every nonnegative function `g` Lebesgue-measurable on `Q`. -/
public theorem measurableRelabelling_paired {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (Γ : Set (Fin m → ℤ)) (κ : Fin m → ℤ → ℤ)
    (hκ : ∀ i, StrictMono (κ i)) (Q Q' : Rectangle d) (c : Fin m → ℤ)
    (hQ : ∀ i, Q i ∈ (D i).cubes (c i)) (hQ' : ∀ i, Q' i ∈ (D i).cubes (κ i (c i)))
    (F : Set (Rectangle d)) (hF : F.Finite) (hFΓ : F ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ)
    (hFQ : ∀ I ∈ F, rectangle I ⊆ rectangle Q) :
    ∃ (F' : Set (Rectangle d)) (π : Point d → Point d) (parent : Rectangle d → Rectangle d),
      F'.Finite ∧ F' ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ) ∧
      (∀ J ∈ F', rectangle J ⊆ rectangle Q') ∧
      Measurable π ∧ Set.MapsTo π (rectangle Q') (rectangle Q) ∧
      (∀ J ∈ F', parent J ∈ F) ∧
      (∀ I ∈ F,
        rectangle Q' ∩ π ⁻¹' rectangle I =
          ⋃ J ∈ {J | J ∈ F' ∧ parent J = I}, rectangle J) ∧
      (∀ I ∈ F, {J | J ∈ F' ∧ parent J = I}.PairwiseDisjoint rectangle) ∧
      (∀ J ∈ F', ∀ g : Point d → ℝ≥0∞, AEMeasurable g (volume.restrict (rectangle Q)) →
        (∫⁻ y in rectangle J, g (π y)) / volume (rectangle J) =
          (∫⁻ x in rectangle (parent J), g x) / volume (rectangle (parent J))) ∧
      (∀ g : Point d → ℝ≥0∞, AEMeasurable g (volume.restrict (rectangle Q)) →
        (∫⁻ y in rectangle Q', g (π y)) / volume (rectangle Q') =
          (∫⁻ x in rectangle Q, g x) / volume (rectangle Q)) ∧
      (∀ g : Point d → ℝ, AEMeasurable g (volume.restrict (rectangle Q)) →
        ∀ y ∈ rectangle Q', maximal F' (g ∘ π) y = maximal F g (π y)) ∧
      (∀ y ∈ rectangle Q', overlap F' y = overlap F (π y)) ∧
      (∀ eta : ℝ, Sparse eta F → Sparse eta F') := by
  have hexp : ∀ I ∈ F, ∃ k ∈ Γ, (∀ i, I i ∈ (D i).cubes (k i)) ∧ ∀ i, k i ≤ c i := by
    intro I hI
    obtain ⟨k, hk, hIk⟩ := hFΓ hI
    exact ⟨k, hk, hIk, fun i => (D i).exponent_le_of_le (hd i) (hIk i) (hQ i)
      (factor_le_of_rectangle_subset (hFQ I hI) i)⟩
  choose! ex hexΓ hexmem hexc using hexp
  set N : Fin m → ℕ := fun i => hF.toFinset.sup fun I => (c i - ex I i).toNat with hNdef
  have hN : ∀ I ∈ F, ∀ i, (c i - ex I i).toNat ≤ N i := fun I hI i =>
    Finset.le_sup (f := fun I => (c i - ex I i).toNat) (hF.mem_toFinset.mpr hI)
  set π := relabelProduct D κ c Q N with hπdef
  have hπ : Measurable π := measurable_relabelProduct D hκ c Q N
  set F' : Set (Rectangle d) := {J | ∃ I ∈ F, PairedWith D κ c Q Q' J I (ex I)} with hF'def
  have hpar : ∀ J ∈ F', ∃ I ∈ F, PairedWith D κ c Q Q' J I (ex I) := fun J hJ => hJ
  choose! parent hparF hparP using hpar
  have hF'Q' : ∀ J ∈ F', rectangle J ⊆ rectangle Q' := by
    rintro J ⟨I, _, hP⟩ y hy
    exact (mem_rectangle_iff Q' y).mpr fun i => hP.2.2.2.1 i ((mem_rectangle_iff J y).mp hy i)
  have hmapQ : Measure.map π (volume.restrict (rectangle Q')) =
      (volume (rectangle Q') / volume (rectangle Q)) • volume.restrict (rectangle Q) :=
    map_relabelProduct_restrict hd D hκ hQ hQ' (k := c) (J := Q') (I := Q)
      (fun _ => le_rfl) (fun _ => by simp) hQ' (fun _ => le_rfl)
      (fun _ => by simp [pairedCube])
  have hac_of_map : ∀ {A B : Set (Point d)} {r : ℝ≥0∞},
      Measure.map π (volume.restrict A) = r • volume.restrict B →
      Measure.map π (volume.restrict A) ≪ volume.restrict B := by
    intro A B r hmap
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    rw [hmap, smul_apply, smul_eq_mul, hs, mul_zero]
  have havg_pair : ∀ J ∈ F', ∀ g : Point d → ℝ≥0∞,
      AEMeasurable g (volume.restrict (rectangle Q)) →
      (∫⁻ y in rectangle J, g (π y)) / volume (rectangle J) =
        (∫⁻ x in rectangle (parent J), g x) / volume (rectangle (parent J)) := by
    intro J hJ g hg
    have hI := hparF J hJ
    have hP := hparP J hJ
    have hmap := map_relabelProduct_restrict hd D hκ hQ hQ' hP.1 (hN _ hI) hP.2.2.1
      hP.2.2.2.1 hP.2.2.2.2
    have hmk : g =ᵐ[volume.restrict (rectangle (parent J))] hg.mk g :=
      hg.ae_eq_mk.filter_mono (ae_mono (Measure.restrict_mono_set volume (hFQ _ hI)))
    have hpre := ae_of_ae_map hπ.aemeasurable ((hac_of_map hmap).ae_eq hmk)
    rw [lintegral_congr_ae hpre, lintegral_congr_ae hmk]
    exact setLIntegral_div_eq_of_map hπ (volume_rectangle_ne_zero J) (volume_rectangle_ne_top J)
      hmap hg.measurable_mk
  refine ⟨F', π, parent, ?_, ?_, hF'Q', hπ, ?_, hparF, ?_, ?_, havg_pair, ?_, ?_, ?_, ?_⟩
  · -- finiteness of `F'`
    refine (hF.biUnion fun I _ => Set.Finite.pi fun i =>
      (D i).finite_descendants ((hκ i).monotone (hexc I ‹_› i)) (hQ' i)).subset ?_
    rintro J ⟨I, hI, hP⟩
    exact Set.mem_biUnion hI fun i _ => ⟨hP.2.2.1 i, hP.2.2.2.1 i⟩
  · -- `F' ⊆ 𝒟_{κ(Γ)}`
    rintro J ⟨I, hI, hP⟩
    exact ⟨relabelTuple κ (ex I), ⟨ex I, hexΓ I hI, rfl⟩, hP.2.2.1⟩
  · -- `π` maps `Q'` into `Q`
    intro y _
    refine (mem_rectangle_iff Q _).mpr fun i => ?_
    rw [hπdef, relabelProduct, flattenCoordinates_symm_productMap]
    exact pairedCube_le_root (D i) (κ i) (c i) (Q i) (N i) _
      (relabelMap_mem_pairedCube (D i) (κ i) (c i) (Q i) (N i) _)
  · -- preimage decomposition `Q' ∩ π⁻¹(I) = ⋃_{J paired with I} J`
    intro I hI
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hyQ', hyI⟩
      have hP := pairedWith_cubesAround D hκ hQ hQ' (hexc I hI) (hN I hI) (hexmem I hI) hyQ' hyI
      have hJF' : cubesAround D κ (ex I) y ∈ F' := ⟨I, hI, hP⟩
      have hpar_eq : parent (cubesAround D κ (ex I) y) = I :=
        (PairedWith.unique D hd hκ (hparP _ hJF') hP).1
      exact ⟨cubesAround D κ (ex I) y, ⟨hJF', hpar_eq⟩, mem_cubesAround D κ _ y⟩
    · rintro ⟨J, ⟨hJF', hpar_eq⟩, hyJ⟩
      refine ⟨hF'Q' J hJF' hyJ, ?_⟩
      have hP := hparP J hJF'
      have hI' := hparF J hJF'
      rw [← hpar_eq]
      exact PairedWith.mapsTo D hκ hQ hP (hN _ hI') hyJ
  · -- pairwise disjointness of rectangles paired with `I`
    intro I _ J₁ hJ₁ J₂ hJ₂ hne
    have hP₁ := hparP J₁ hJ₁.1
    have hP₂ := hparP J₂ hJ₂.1
    rw [hJ₁.2] at hP₁
    rw [hJ₂.2] at hP₂
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact disjoint_rectangle_of_factor i
      ((D i).pairwise_disjoint _ (hP₁.2.2.1 i) (hP₂.2.2.1 i) hi)
  · -- root average identity `⟨g ∘ π⟩_{Q'} = ⟨g⟩_Q`
    intro g hg
    have hpre := ae_of_ae_map hπ.aemeasurable ((hac_of_map hmapQ).ae_eq hg.ae_eq_mk)
    rw [lintegral_congr_ae hpre, lintegral_congr_ae hg.ae_eq_mk]
    exact setLIntegral_div_eq_of_map hπ (volume_rectangle_ne_zero Q') (volume_rectangle_ne_top Q')
      hmapQ hg.measurable_mk
  · -- pointwise maximal identity on `Q'`
    intro g hg y hy
    have hpre := ae_of_ae_map hπ.aemeasurable ((hac_of_map hmapQ).ae_eq hg.ae_eq_mk)
    have hcongr : ∀ {H : Set (Rectangle d)} {R : Rectangle d}
        (_hHR : ∀ K ∈ H, rectangle K ⊆ rectangle R) {u v : Point d → ℝ}
        (_huv : u =ᵐ[volume.restrict (rectangle R)] v) (z : Point d),
        maximal H u z = maximal H v z := by
      intro H R hHR u v huv z
      unfold maximal
      refine iSup_congr fun K => iSup_congr fun hK => iSup_congr fun _ => ?_
      congr 1
      apply lintegral_congr_ae
      filter_upwards [huv.filter_mono (ae_mono (Measure.restrict_mono_set volume (hHR K hK)))]
        with w hw
      rw [hw]
    refine (hcongr hF'Q' hpre y).trans ?_
    refine Eq.trans ?_ (hcongr hFQ hg.ae_eq_mk (π y)).symm
    have hg' : AEMeasurable (fun x => ENNReal.ofReal |hg.mk g x|) (volume.restrict (rectangle Q)) :=
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hg.measurable_mk)).aemeasurable
    unfold maximal
    apply le_antisymm
    · refine iSup₂_le fun J hJ => iSup_le fun hyJ => ?_
      have hI := hparF J hJ
      have hP := hparP J hJ
      refine le_iSup₂_of_le (parent J) hI
        (le_iSup_of_le (PairedWith.mapsTo D hκ hQ hP (hN _ hI) hyJ) ?_)
      exact (havg_pair J hJ _ hg').le
    · refine iSup₂_le fun I hI => iSup_le fun hyI => ?_
      have hP := pairedWith_cubesAround D hκ hQ hQ' (hexc I hI) (hN I hI) (hexmem I hI) hy hyI
      have hJF' : cubesAround D κ (ex I) y ∈ F' := ⟨I, hI, hP⟩
      have hpar_eq : parent (cubesAround D κ (ex I) y) = I :=
        (PairedWith.unique D hd hκ (hparP _ hJF') hP).1
      refine le_iSup₂_of_le (cubesAround D κ (ex I) y) hJF'
        (le_iSup_of_le (mem_cubesAround D κ _ y) ?_)
      have havg' := havg_pair _ hJF' _ hg'
      rw [hpar_eq] at havg'
      exact havg'.ge
  · -- pointwise overlap identity on `Q'`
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
  · -- preservation of `η`-sparseness
    rintro eta ⟨E, hE, hdisj⟩
    choose! T hTsub hTmeas hTae using fun I (hI : I ∈ F) =>
      (hE I hI).1.exists_measurable_subset_ae_eq
    refine ⟨fun J => rectangle J ∩ π ⁻¹' T (parent J), fun J hJ => ⟨?_, Set.inter_subset_left, ?_⟩,
      ?_⟩
    · exact ((measurableSet_rectangle J).inter
        (hπ (hTmeas _ (hparF J hJ)))).nullMeasurableSet
    · have hI := hparF J hJ
      have hP := hparP J hJ
      have hmap := map_relabelProduct_restrict hd D hκ hQ hQ' hP.1 (hN _ hI) hP.2.2.1
        hP.2.2.2.1 hP.2.2.2.2
      have hvol : volume (rectangle J ∩ π ⁻¹' T (parent J)) =
          volume (rectangle J) / volume (rectangle (parent J)) * volume (E (parent J)) := by
        rw [Set.inter_comm, ← Measure.restrict_apply (hπ (hTmeas _ hI)),
          ← Measure.map_apply hπ (hTmeas _ hI), hmap, smul_apply, smul_eq_mul,
          Measure.restrict_apply (hTmeas _ hI),
          Set.inter_eq_left.mpr ((hTsub _ hI).trans (hE _ hI).2.1), measure_congr (hTae _ hI)]
      rw [hvol]
      calc ENNReal.ofReal eta * volume (rectangle J)
          = volume (rectangle J) / volume (rectangle (parent J)) *
              (ENNReal.ofReal eta * volume (rectangle (parent J))) := by
            rw [mul_left_comm, ENNReal.div_mul_cancel (volume_rectangle_ne_zero _)
              (volume_rectangle_ne_top _)]
        _ ≤ volume (rectangle J) / volume (rectangle (parent J)) * volume (E (parent J)) :=
            by gcongr; exact (hE _ hI).2.2
    · intro J hJ J' hJ' hne
      by_cases hII : parent J = parent J'
      · have hP := hparP J hJ
        have hP' := hparP J' hJ'
        rw [← hII] at hP'
        obtain ⟨i, hi⟩ : ∃ i, J i ≠ J' i := Function.ne_iff.mp hne
        exact (disjoint_rectangle_of_factor i ((D i).pairwise_disjoint _ (hP.2.2.1 i)
          (hP'.2.2.1 i) hi)).mono Set.inter_subset_left Set.inter_subset_left
      · have hd' := (hdisj (hparF J hJ) (hparF J' hJ') hII).mono (hTsub _ (hparF J hJ))
          (hTsub _ (hparF J' hJ'))
        exact (hd'.preimage π).mono Set.inter_subset_right Set.inter_subset_right

/-- **The identities under generation relabelling** with restricted-domain measurability on `Q` and
pointwise average, maximal, overlap, and sparseness assertions on `Q'`. -/
public theorem measurableRelabelling : MeasurableRelabellingStatement := by
  intro m d hd D Γ κ hκ Q Q' c hQ hQ' F hF hFΓ hFQ
  obtain ⟨F', π, _, hF'fin, hF'Γ, hF'Q', hπ, hmaps, _, _, _, _, havg, hmax, hovl, hsp⟩ :=
    measurableRelabelling_paired hd D Γ κ hκ Q Q' c hQ hQ' F hF hFΓ hFQ
  exact ⟨F', π, hF'fin, hF'Γ, hF'Q', hπ, hmaps, havg, hmax, hovl, hsp⟩

/-- **Finite-family root partition** (opening step of the transfer under generation relabelling).
Any finite family `F ⊆ 𝒟_Γ` is partitioned among finitely many pairwise disjoint
grid roots `Q ∈ Rs` of common exponents `c`, with `F_Q = {I ∈ F : I ⊆ Q}`
nonempty and agreeing with `F` on `Q` for `maximal`, `overlap`, and `shadow`. -/
public theorem finite_root_partition {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)}
    {F : Set (Rectangle d)} (hF : F.Finite) (hFΓ : F ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) :
    ∃ (c : Fin m → ℤ) (Rs : Finset (Rectangle d)),
      (∀ Q ∈ Rs, ∀ i, Q i ∈ (D i).cubes (c i)) ∧
      (Rs : Set (Rectangle d)).PairwiseDisjoint rectangle ∧
      (∀ I ∈ F, ∃ Q ∈ Rs, rectangle I ⊆ rectangle Q) ∧
      (∀ Q ∈ Rs,
        let FQ : Set (Rectangle d) := {I | I ∈ F ∧ rectangle I ⊆ rectangle Q}
        FQ.Nonempty ∧ FQ.Finite ∧ FQ ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ ∧
          (∀ I ∈ FQ, rectangle I ⊆ rectangle Q) ∧
          (∀ (f : Point d → ℝ) (x : Point d), x ∈ rectangle Q →
            maximal F f x = maximal FQ f x) ∧
          (∀ x : Point d, x ∈ rectangle Q → overlap F x = overlap FQ x) ∧
          shadow F ∩ rectangle Q = shadow FQ) := by
  have hexp : ∀ I ∈ F, ∃ k : Fin m → ℤ, ∀ i, I i ∈ (D i).cubes (k i) := fun I hI => by
    obtain ⟨k, -, hk⟩ := hFΓ hI
    exact ⟨k, hk⟩
  choose! ex hex using hexp
  set c : Fin m → ℤ := fun i => ∑ I ∈ hF.toFinset, |ex I i| with hcdef
  have hc : ∀ I ∈ F, ∀ i, ex I i ≤ c i := fun I hI i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun I => |ex I i|)
      (fun _ _ => abs_nonneg _) (hF.mem_toFinset.mpr hI))
  have hFc : ∀ R ∈ F, ∃ k : Fin m → ℤ, (∀ i, R i ∈ (D i).cubes (k i)) ∧ ∀ i, k i ≤ c i :=
    fun R hR => ⟨ex R, hex R hR, hc R hR⟩
  set root : Rectangle d → Rectangle d := fun I => rootAt D c (upperPoint I) with hrootdef
  have hroot : ∀ I ∈ F, rectangle I ⊆ rectangle (root I) := fun I hI =>
    rectangle_subset_rootAt D (hc I hI) (hex I hI) (upperPoint_mem I)
  set Rs := hF.toFinset.image root with hRs
  have hRsQ : ∀ Q ∈ Rs, ∀ i, Q i ∈ (D i).cubes (c i) := by
    intro Q hQ i
    obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hQ
    exact rootAt_mem D c _ i
  refine ⟨c, Rs, hRsQ, ?_, ?_, ?_⟩
  · intro Q hQ Q' hQ' hne
    obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨I', -, rfl⟩ := Finset.mem_image.mp hQ'
    exact disjoint_rootAt D hne
  · intro I hI
    exact ⟨root I, Finset.mem_image_of_mem root (hF.mem_toFinset.mpr hI), hroot I hI⟩
  · intro Q hQ
    dsimp only
    obtain ⟨I₀, hI₀, rfl⟩ := Finset.mem_image.mp hQ
    have hI₀F : I₀ ∈ F := hF.mem_toFinset.mp hI₀
    have hQmem : ∀ i, (root I₀) i ∈ (D i).cubes (c i) := fun i => rootAt_mem D c _ i
    refine ⟨⟨I₀, hI₀F, hroot I₀ hI₀F⟩,
      hF.subset fun I hI => hI.1,
      fun I hI => hFΓ hI.1,
      fun I hI => hI.2,
      fun f x hx => maximal_eq_on_root D hQmem hFc f hx,
      fun x hx => overlap_eq_on_root D hQmem hFc hx,
      ?_⟩
    ext x
    constructor
    · rintro ⟨hxF, hxQ⟩
      rw [mem_shadow_iff_overlap_ne_zero, overlap_eq_on_root D hQmem hFc hxQ,
        ← mem_shadow_iff_overlap_ne_zero] at hxF
      exact hxF
    · intro hx
      obtain ⟨R, hxR⟩ := Set.mem_iUnion.mp hx
      exact ⟨Set.mem_iUnion.mpr ⟨⟨R.1, R.2.1⟩, hxR⟩, R.2.2 hxR⟩

/-- **Finite-family sparse overlap transfer** (the transfer under generation relabelling on
finite subfamilies). For arbitrary `ω : ℝ≥0∞ → ℝ≥0∞`, the sparse overlap bound
with constant `C` passes from finite `η`-sparse subfamilies of `𝒟_{κ(Γ)}` to
finite `η`-sparse subfamilies of `𝒟_Γ` with the same constant. -/
public theorem sparse_finite_transfer {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {Γ : Set (Fin m → ℤ)} {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) {eta : ℝ} {ω : ℝ≥0∞ → ℝ≥0∞} {C : ℝ}
    (hT : SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) eta ω C) :
    SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C := by
  exact sparse_transfer hd D hκ hT

end

end Zygmund.DyadicFamilies.HalfOpen.Relabelling.Finite
