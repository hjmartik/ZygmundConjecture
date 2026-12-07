module

import Zygmund.Proofs.GridConversions
public import Zygmund.Specification.ProjectionConsequences
import Zygmund.MartingaleProjection.HalfOpen.Cross
import Zygmund.MartingaleProjection.HalfOpen.GeneralDifferences
import Zygmund.MartingaleProjection.HalfOpen.MaximalIco
import Zygmund.MartingaleProjection.HalfOpen.ProjectedEstimates
import Zygmund.MaximalEstimates.Dyadic.ProjectedEstimates
import Zygmund.Relabelling.PairedChildren

/-! # Half-open averages and the finite projection -/

open BoxIntegral MeasureTheory
open scoped BigOperators Classical ENNReal

namespace Zygmund.Proofs

open Zygmund.Specification
open Zygmund.Specification.Martingale

section
variable {m n : ℕ} {d : Fin m → ℕ}

private theorem isIcoGrid (D : HalfOpenGrid n) :
    Zygmund.RectangleGeometry.IcoGrid D.toProofGrid.toCubeGrid :=
  ⟨D.pairwise_disjoint, D.covers, D.nested⟩

private theorem cubeSubset_iff {Q R : Box (Fin n)} : cubeIco Q ⊆ cubeIco R ↔ Q ≤ R :=
  Zygmund.DyadicFamilies.cubeIco_subset_iff.trans Box.coe_subset_coe

private theorem productSubset_iff {R S : Rectangle d} :
    productRectangle R ⊆ productRectangle S ↔ ∀ i, cubeIco (R i) ⊆ cubeIco (S i) := by
  constructor
  · intro h i x hx
    let a : ProductPoint d := fun j => (R j).lower
    have ha (j : Fin m) : a j ∈ cubeIco (R j) :=
      fun k => ⟨le_rfl, (R j).lower_lt_upper k⟩
    have hupdate : Function.update a i x ∈ productRectangle R := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa only [Function.update_self] using hx
      · simpa only [Function.update_of_ne hj] using ha j
    simpa only [Function.update_self] using h hupdate i
  · exact fun h _ hx i => h i (hx i)

private theorem fold_map {α β γ : Type} (L : List α) (p : α → β)
    (step : β → γ → γ) (init : γ) :
    L.foldr (fun i => step (p i)) init =
      (L.flatMap fun i => [p i]).foldr step init := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.foldr_cons, List.flatMap_cons, List.singleton_append, ih]

private theorem partialAverage_eq (A : Finset (Fin m)) (R : Rectangle d) :
    partialAverage A (fun i => R i) = Zygmund.HalfOpen.Projection.partialAverageIco A R := by
  funext f
  exact fold_map ((Finset.univ : Finset A).sort (· ≤ ·)) Subtype.val
    (fun i => coordinateAverage i (R i)) f

private theorem fullAverage_eq : @fullAverage m d = @Zygmund.HalfOpen.Projection.fullAverageIco m d := by
  funext R f
  exact fold_map ((Finset.univ : Finset (Finset.univ : Finset (Fin m))).sort (· ≤ ·)) Subtype.val
    (fun i => coordinateAverage i (R i)) f

private theorem fullDifference_eq : @fullDifference m d =
    @Zygmund.HalfOpen.Projection.fullDifferenceIco m d := by
  funext R f
  let A : Finset (Fin m) := Finset.univ
  exact fold_map ((Finset.univ : Finset A).sort (· ≤ ·)) Subtype.val
    (fun i => coordinateDifference i (R i)) f

private theorem bottom_eq (D : HalfOpenGrid n) (I : Box (Fin n)) (k : ℤ) :
    bottomCubes D I k = Zygmund.Dyadic.Specification.bottomCubes D.toProofGrid.toCubeGrid I k := by
  ext Q
  exact (Zygmund.HalfOpen.Projection.mem_bottomCubes_iff_Ico (D := D.toProofGrid.toCubeGrid) (I := I) (Q := Q) (k := k)).symm

private theorem interior_eq (D : HalfOpenGrid n) (I : Box (Fin n)) (k : ℤ) :
    interiorCubes D I k = Zygmund.Dyadic.Specification.interiorCubes D.toProofGrid.toCubeGrid I k := by
  ext Q
  exact (Zygmund.HalfOpen.Projection.mem_interiorCubes_iff_Ico (D := D.toProofGrid.toCubeGrid) (I := I) (Q := Q) (k := k)).symm

private theorem finite_eq (D : HalfOpenGrid n) (I : Box (Fin n)) (k : ℤ) :
    finiteCubes D I k = Zygmund.Dyadic.Specification.finiteCubes D.toProofGrid.toCubeGrid I k := by
  ext Q
  exact (Zygmund.HalfOpen.Projection.mem_finiteCubes_iff_Ico (D := D.toProofGrid.toCubeGrid) (I := I) (Q := Q) (k := k)).symm

private theorem rectangles_eq (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ) :
    finiteRectangles D I k =
      Zygmund.Dyadic.Specification.finiteRectangles (fun i => (D i).toProofGrid.toCubeGrid) I k := by
  ext R
  change (∀ i, R i ∈ finiteCubes (D i) (I i) k) ↔ _
  simp_rw [finite_eq]
  rfl

private theorem setting (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ)
    (f : ProductPoint d → ℝ) (hI : IsFiniteTop D I k) (hf : FiniteTestFunction D I k f) :
    Zygmund.HalfOpen.Projection.FiniteSettingIco (fun i => (D i).toProofGrid.toCubeGrid) I k f :=
  ⟨hI, hf.1, hf.2.1, fun J hJ => hf.2.2 J (fun i => (bottom_eq (D i) (I i) k).symm ▸ hJ i)⟩

private theorem projection_eq (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ) (G : Set (Rectangle d)) :
    projection D I k G = Zygmund.HalfOpen.Projection.projectionIco
      (fun i => (D i).toProofGrid.toCubeGrid) I k G := by
  have hrem : removedRectangles D I k G =
      Zygmund.Dyadic.Specification.removedRectangles (fun i => (D i).toProofGrid.toCubeGrid) I k G := by
    ext L
    change ((∀ i, L i ∈ interiorCubes (D i) (I i) k) ∧ ∃ R ∈ G, ∀ i, cubeIco (L i) ⊆ cubeIco (R i)) ↔
      ((∀ i, L i ∈ Zygmund.Dyadic.Specification.interiorCubes ((D i).toProofGrid.toCubeGrid) (I i) k) ∧
        ∃ R ∈ G, ∀ i, (L i : Set (Fin (d i) → ℝ)) ⊆ R i)
    rw [show (∀ i, L i ∈ interiorCubes (D i) (I i) k) ↔ _ from
      forall_congr' fun i => Set.ext_iff.mp (interior_eq (D i) (I i) k) _]
    exact and_congr_right fun _ => exists_congr fun R => and_congr_right fun _ =>
      forall_congr' fun _ => Zygmund.DyadicFamilies.cubeIco_subset_iff
  unfold projection Zygmund.HalfOpen.Projection.projectionIco
  rw [hrem, fullDifference_eq]

private theorem partition_eq (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ) (G : Set (Rectangle d))
    (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j)) :
    crossPartition D I k G j K = Zygmund.Dyadic.Specification.crossPartition
      (fun i => (D i).toProofGrid.toCubeGrid) I k G j K := by
  have hcand : crossCandidates D I k G j K = Zygmund.Dyadic.Specification.crossCandidates
      (fun i => (D i).toProofGrid.toCubeGrid) I k G j K := by
    ext P
    exact (Zygmund.HalfOpen.Projection.mem_crossCandidates_iff_Ico (fun i => (D i).toProofGrid.toCubeGrid) I k G j K P).symm
  unfold crossPartition Zygmund.Dyadic.Specification.crossPartition
  rw [hcand]

private theorem averaging_eq (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ) (G : Set (Rectangle d)) :
    averagingRectangles D I k G = Zygmund.Dyadic.Specification.averagingRectangles
      (fun i => (D i).toProofGrid.toCubeGrid) I k G := by
  ext R
  change (R ∈ finiteRectangles D I k ∧ ∃ j, R j ∈ crossPartition D I k G j (fun i => R i)) ↔ _
  simp_rw [rectangles_eq, partition_eq]
  rfl

private theorem crossAverage_eq (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ) (G : Set (Rectangle d))
    (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j)) :
    crossAverage D I k G j K = Zygmund.HalfOpen.Projection.crossAverageIco
      (fun i => (D i).toProofGrid.toCubeGrid) I k G j K := by
  unfold crossAverage Zygmund.HalfOpen.Projection.crossAverageIco
  rw [partition_eq]
  rfl

private theorem signed_eq (G : Set (Rectangle d)) (f : ProductPoint d → ℝ)
    (hf : ∀ R ∈ G, IntegrableOn f (productRectangle R) volume) :
    signedFamilyMaximal G f = Zygmund.HalfOpen.Projection.familySignedMaximalIco G f := by
  funext x
  unfold signedFamilyMaximal Zygmund.HalfOpen.Projection.familySignedMaximalIco
  refine iSup_congr fun R => iSup_congr fun hR => iSup_congr fun hx => ?_
  have hx' : x ∈ Zygmund.HalfOpen.Projection.productRectangleIco R := hx
  rw [Zygmund.HalfOpen.Projection.fullAverageIco_eq_rectangle_integral R f (hf R hR),
    Set.indicator_of_mem hx']
  rfl

private theorem step_bounded (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ)
    (f : ProductPoint d → ℝ) (hI : IsFiniteTop D I k)
    (hsupp : ∀ x ∉ productRectangle I, f x = 0) (hconst : ConstantOnBottomRectangles D I k f) :
    Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  let D' := fun i => Zygmund.DyadicFamilies.HalfOpen.Measures.reflectGrid ((D i).toProofGrid.toCubeGrid) (isIcoGrid (D i))
  let I' := Zygmund.DyadicFamilies.HalfOpen.Measures.reflectRect I
  let g := fun x => f (-x)
  have hs : ∀ x ∉ Zygmund.Dyadic.Specification.productRectangle I', g x = 0 := by
    intro x hx
    apply hsupp
    intro hf
    apply hx
    intro i
    exact (Zygmund.DyadicFamilies.HalfOpen.Measures.mem_reflectBox_iff (I i) (x i)).mpr (hf i)
  choose l hl hcut using hI
  have hl' (i : Fin m) : I' i ∈ (D' i).cubes (l i) := ⟨I i, hl i, rfl⟩
  have hc : Zygmund.Dyadic.Specification.ConstantOnBottomRectangles D' I' k g := by
    intro J hJ x hx y hy
    let R := Zygmund.DyadicFamilies.HalfOpen.Measures.reflectRect J
    apply hconst R
    · intro i
      rw [bottom_eq]
      obtain ⟨Q, hQ, hQR⟩ := (hJ i).1
      have heq : R i = Q := by
        change Zygmund.DyadicFamilies.HalfOpen.Measures.reflectBox (J i) = Q
        rw [← hQR, Zygmund.HalfOpen.Projection.reflectBox_involutive]
      rw [← bottom_eq]
      refine ⟨heq.symm ▸ hQ, ?_⟩
      intro y hy
      have hy' : -y ∈ J i := by
        rw [← hQR]
        apply (Zygmund.DyadicFamilies.HalfOpen.Measures.mem_reflectBox_iff Q (-y)).mpr
        change y ∈ Zygmund.RectangleGeometry.cubeIco (R i) at hy
        simpa only [neg_neg, heq] using hy
      have h := Box.coe_subset_coe.mpr (hJ i).2 hy'
      have h' := (Zygmund.DyadicFamilies.HalfOpen.Measures.mem_reflectBox_iff (I i) (-y)).mp h
      change y ∈ Zygmund.RectangleGeometry.cubeIco (I i)
      simpa only [neg_neg] using h'
    · intro i
      have h := (Zygmund.DyadicFamilies.HalfOpen.Measures.mem_reflectBox_iff (R i) (x i))
      apply h.mp
      change x i ∈ Zygmund.DyadicFamilies.HalfOpen.Measures.reflectBox
        (Zygmund.DyadicFamilies.HalfOpen.Measures.reflectBox (J i))
      rw [Zygmund.HalfOpen.Projection.reflectBox_involutive]
      exact hx i
    · intro i
      have h := (Zygmund.DyadicFamilies.HalfOpen.Measures.mem_reflectBox_iff (R i) (y i))
      apply h.mp
      change y i ∈ Zygmund.DyadicFamilies.HalfOpen.Measures.reflectBox
        (Zygmund.DyadicFamilies.HalfOpen.Measures.reflectBox (J i))
      rw [Zygmund.HalfOpen.Projection.reflectBox_involutive]
      exact hy i
  let N := fun i => (l i + k).toNat
  have hleaf := (Zygmund.Dyadic.Geometry.constantOnBottomRectangles_iff D' hl' hcut g).mp hc
  let u := Zygmund.Dyadic.Geometry.finiteInput I' N g hleaf
  have hu := Zygmund.Dyadic.Geometry.finiteInput_eq I' N g hleaf hs
  have hfun : f = fun x => u.1 (-x) := by
    funext x
    change f x = u.1 (-x)
    rw [hu]
    simp only [g, neg_neg]
  rw [hfun]
  obtain ⟨C, _, hC⟩ := u.2.2
  exact ⟨u.2.1.comp measurable_neg, C, fun x => hC (-x)⟩

private theorem step_integrableOn (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ)
    (f : ProductPoint d → ℝ) (hI : IsFiniteTop D I k)
    (hsupp : ∀ x ∉ productRectangle I, f x = 0) (hconst : ConstantOnBottomRectangles D I k f)
    (R : Rectangle d) : IntegrableOn f (productRectangle R) volume := by
  obtain ⟨hm, C, hC⟩ := step_bounded D I k f hI hsupp hconst
  have hvol : volume (productRectangle R) < ⊤ := by
    change volume (Zygmund.HalfOpen.Projection.productRectangleIco R) < ⊤
    rw [measure_congr (Zygmund.HalfOpen.Projection.productRectangleIco_ae_eq R)]
    exact Zygmund.Dyadic.Geometry.productRectangle_volume_lt_top R
  let : IsFiniteMeasure (volume.restrict (productRectangle R)) := isFiniteMeasure_restrict.mpr hvol.ne
  exact Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private theorem combined_eq (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ) :
    combinedSquareFunction D I k = Zygmund.HalfOpen.Projection.combinedSquareFunctionIco
      (fun i => (D i).toProofGrid.toCubeGrid) I k := by
  have hindices (A : Finset (Fin m)) :
      partialInterior D I k A = Zygmund.Dyadic.Specification.partialInterior
        (fun i => (D i).toProofGrid.toCubeGrid) I k A := by
    ext K
    change (∀ i : A, K i ∈ interiorCubes (D i) (I i) k) ↔ _
    simp_rw [interior_eq]
    rfl
  unfold combinedSquareFunction Zygmund.HalfOpen.Projection.combinedSquareFunctionIco
  funext g x
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold partialSquareFunction Zygmund.HalfOpen.Projection.partialSquareFunctionIco
  rw [hindices]
  rfl

end

/-- The finite interior sum contains every difference that can be nonzero. -/
public theorem projectionFullSum : ProjectionFullSum := by
  intro m _ d _ D I k hI G hG f hf x
  rw [projection_eq, fullDifference_eq]
  have heq : {L ∈ halfOpenGridRectangles D | ∃ R ∈ G, productRectangle L ⊆ productRectangle R} =
      {L ∈ Zygmund.RectangleGeometry.gridRectangles (fun i => (D i).toProofGrid.toCubeGrid) |
        ∃ R ∈ G, ∀ i, cubeIco (L i) ⊆ cubeIco (R i)} := by
    ext L
    simp only [Set.mem_ofPred_eq, productSubset_iff]
    rfl
  rw [heq]
  exact Zygmund.HalfOpen.Projection.projectionIco_eq_sub_fullGridSum
    _ (fun i => isIcoGrid (D i)) I k f (setting D I k f hI hf) G (rectangles_eq D I k ▸ hG) x

/-- Support, constancy, average preservation and cancellation of the finite projection. -/
public theorem projectionProperties : ProjectionProperties := by
  intro m hm d hd D I k hI G hG f hf
  dsimp only
  rw [projection_eq, fullDifference_eq]
  have hs := setting D I k f hI hf
  have hG' := rectangles_eq D I k ▸ hG
  obtain ⟨hsupp, hconst⟩ := Zygmund.HalfOpen.Projection.projectionIco_step_closure
    hd _ (fun i => isIcoGrid (D i)) I k f hs G hG'
  obtain ⟨havg, hdiff⟩ := Zygmund.HalfOpen.Projection.projectionPropertiesIco
    hm hd _ (fun i => isIcoGrid (D i)) I k f hs G hG'
  refine ⟨hsupp, fun J hJ => hconst J (fun i => bottom_eq _ _ _ ▸ hJ i), ?_, ?_, ?_⟩
  · exact fun i => funext (havg i)
  · exact fun L hL ⟨R, hR, hLR⟩ => hdiff L hL ⟨R, hR, productSubset_iff.mp hLR⟩
  · rintro L _ hLI ⟨i, l, hl, hcut⟩
    exact Zygmund.HalfOpen.Projection.fullDifferenceIco_eq_zero_below_cutoff
      _ (fun j => isIcoGrid (D j)) I k f hs L (productSubset_iff.mp hLI) i l hl hcut

/-- A complementary-coordinate difference of the projection is the omitted-coordinate
partition average of the corresponding difference of the input. -/
public theorem projectionDifferences : ProjectionDifferences := by
  intro m hm d hd D I k hI G hG f hf j K hK
  rw [projection_eq, crossAverage_eq]
  exact Zygmund.HalfOpen.Projection.crossProjectionIco hm hd
    _ (fun i => isIcoGrid (D i)) I k f (setting D I k f hI hf) G (rectangles_eq D I k ▸ hG)
    j K (fun i => finite_eq _ _ _ ▸ hK i)

/-- The maximal candidates partition the omitted top cube. -/
public theorem crossPartitionCovers : CrossPartitionCovers := by
  intro m _ d hd D I k hI G hG j K _
  dsimp only
  rw [partition_eq]
  obtain ⟨_, hsub, hdj, hcover⟩ := Zygmund.HalfOpen.Projection.crossPartitionIco
    hd (fun i => (D i).toProofGrid.toCubeGrid) (fun i => isIcoGrid (D i)) I k hI G (rectangles_eq D I k ▸ hG) j K
  refine ⟨hdj, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    obtain ⟨P, hP, hyP⟩ := Set.mem_iUnion₂.mp hy
    exact (Zygmund.HalfOpen.Projection.mem_finiteCubes_iff_Ico.mp (hsub hP)).2 hyP
  · intro y hy
    obtain ⟨P, hP, hyP⟩ := hcover y hy
    exact Set.mem_iUnion₂.mpr ⟨P, hP, hyP⟩

/-- The averaging rectangles are obtained by adjoining a partition cube to the selected factors. -/
public theorem averagingRectanglesDescription : AveragingRectanglesDescription := by
  intro m _ d hd D I k hI G hG R
  constructor
  · rintro ⟨hR, j, hj⟩
    exact ⟨j, fun i => R i, fun i => hR i, fun _ => rfl, hj⟩
  · rintro ⟨j, K, hK, heq, hj⟩
    have hRj : R j ∈ finiteCubes (D j) (I j) k := by
      have hpart := Zygmund.HalfOpen.Projection.crossPartitionIco
        hd (fun i => (D i).toProofGrid.toCubeGrid) (fun i => isIcoGrid (D i)) I k hI G (rectangles_eq D I k ▸ hG) j K
      exact (finite_eq _ _ _).symm ▸ hpart.2.1 (partition_eq _ _ _ _ _ _ ▸ hj)
    refine ⟨fun i => ?_, j, ?_⟩
    · by_cases h : i = j
      · subst i
        exact hRj
      · let a : (Finset.univ.erase j : Finset (Fin m)) := ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩⟩
        exact (heq a).symm ▸ hK a
    · rwa [funext heq]

/-- An interior averaging rectangle is contained in a member of the original family. -/
public theorem averagingRectangleContainment : AveragingRectangleContainment := by
  intro m hm d hd D I k hI G hG R hR hInt
  obtain ⟨S, hS, hRS⟩ := Zygmund.DyadicFamilies.Maximal.averagingContainment m hm d hd
    (fun i => (D i).toProofGrid.toCubeGrid) I k hI G (rectangles_eq D I k ▸ hG) R
    (averaging_eq D I k G ▸ hR) (fun i => interior_eq _ _ _ ▸ hInt i)
  exact ⟨S, hS, productSubset_iff.mpr fun i => cubeSubset_iff.mpr (Box.coe_subset_coe.mp (hRS i))⟩

/-- A containment of an averaging rectangle in a family member has an equal factor. -/
public theorem averagingFamilyGeometry : AveragingFamilyGeometry := by
  intro m _ d _ D I k _ G _ R hR S hS hRS
  exact Zygmund.DyadicFamilies.Maximal.averaging_exclusion
    (fun i => (D i).toProofGrid.toCubeGrid) I k G R (averaging_eq D I k G ▸ hR) S hS
    (fun i => Box.coe_subset_coe.mpr (cubeSubset_iff.mp (productSubset_iff.mp hRS i)))

/-- The alternating average formula and the two preservation statements. -/
public theorem representationOfAverages : RepresentationOfAverages := by
  intro m hm d hd D I k hI G hG f hf
  dsimp only
  rw [averaging_eq, projection_eq, fullAverage_eq]
  have h := Zygmund.HalfOpen.Projection.enlargedSignedRepresentationAndPreservationIco
  have hs := setting D I k f hI hf
  have hG' := rectangles_eq D I k ▸ hG
  refine ⟨?_, ?_, h.2.2 hm hd _ (fun i => isIcoGrid (D i)) I k f hs G hG'⟩
  · intro R hR x hx
    unfold properCoordinateSum
    simp_rw [partialAverage_eq]
    exact h.1 hm hd _ (fun i => isIcoGrid (D i)) I k f hs G hG' R hR x hx
  · intro R hR hAvoid
    exact h.2.1 hm hd _ (fun i => isIcoGrid (D i)) I k f hs G hG' R
      (rectangles_eq D I k ▸ hR) (fun S hS hRS => hAvoid ⟨S, hS, hRS⟩)

/-- The alternating formula extends to every rectangle contained in a selected
member and to each rectangle with a factor at the bottom scale. -/
public theorem projectionPartialAverages : ProjectionPartialAverages := by
  intro m hm d hd D I k hI G hG f hf R hR hcase x hx
  have hInsertSubset : insert R G ⊆ finiteRectangles D I k := Set.insert_subset hR hG
  have hrem : removedRectangles D I k (insert R G) = removedRectangles D I k G := by
    apply Set.Subset.antisymm
    swap
    · intro L h
      obtain ⟨hL, S, hS, hLS⟩ := h
      exact ⟨hL, S, Set.mem_insert_of_mem _ hS, hLS⟩
    intro L h
    obtain ⟨hL, S, hS, hLS⟩ := h
    rcases Set.mem_insert_iff.mp hS with rfl | hS
    · rcases hcase with ⟨T, hT, hRT⟩ | ⟨i, hi⟩
      · exact ⟨hL, T, hT, fun i => (hLS i).trans (productSubset_iff.mp hRT i)⟩
      · obtain ⟨⟨l, hl, hQl⟩, _⟩ := hL i
        have hlt : l ≤ -k := (D i).toProofGrid.toCubeGrid.exponent_le_of_le
          (hd i) hQl hi.1 (cubeSubset_iff.mp (hLS i))
        exact (not_lt_of_ge hlt hl).elim
    · exact ⟨hL, S, hS, hLS⟩
  have hproj : projection D I k (insert R G) f = projection D I k G f := by
    unfold projection
    rw [hrem]
  have hformula := (representationOfAverages m hm d hd D I k hI (insert R G)
    hInsertSubset f hf).1 R (Or.inl (Set.mem_insert _ _)) x hx
  rwa [hproj] at hformula

/-- Each cross average is the full average on the rectangle from its partition,
and the positive denominator dominates it. -/
public theorem crossAverageDenominator : CrossAverageDenominator := by
  intro m hm d hd D I k hI G hG f hf
  dsimp only
  rw [averaging_eq]
  let D' := fun i => (D i).toProofGrid.toCubeGrid
  have hD' := fun i => isIcoGrid (D i)
  have hs := setting D I k f hI hf
  have hG' := rectangles_eq D I k ▸ hG
  refine ⟨Zygmund.HalfOpen.Projection.averagingFamilyMaximalIco_pos
    hm hd D' hD' I k f hs G hG', ?_⟩
  intro j K hK x hx
  let A : Finset (Fin m) := Finset.univ.erase j
  let Q := Zygmund.Dyadic.Geometry.completePartialRectangle I A K
  have hQ (i : A) : Q i = K i :=
    Zygmund.Dyadic.Geometry.completePartialRectangle_selected I A K i
  have hQj : Q j = I j :=
    Zygmund.Dyadic.Geometry.completePartialRectangle_unselected I A K (Finset.notMem_erase j _)
  have hxQ : x ∈ Zygmund.HalfOpen.Projection.productRectangleIco Q := by
    intro i
    specialize hx i
    by_cases hi : i ∈ A
    · have hQi : Q i = K ⟨i, hi⟩ := hQ ⟨i, hi⟩
      rw [hQi]
      rwa [dite_eq_left hi] at hx
    · have hQi : Q i = I i :=
        Zygmund.Dyadic.Geometry.completePartialRectangle_unselected I A K hi
      rw [hQi]
      rwa [dite_eq_right hi] at hx
  have hpart := Zygmund.HalfOpen.Projection.crossPartitionIco hd D' hD' I k hI G hG' j K
  obtain ⟨P, hP, hxP⟩ := hpart.2.2.2 (x j) (hQj ▸ hxQ j)
  have hK' : K ∈ Zygmund.HalfOpen.Projection.partialFiniteRectangles D' I k A :=
    fun i => finite_eq _ _ _ ▸ hK i
  have heq : partialAverage A K = Zygmund.HalfOpen.Projection.partialAverageIco A Q := by
    rw [← partialAverage_eq, show (fun i : A => Q i) = K from funext hQ]
  rw [heq, crossAverage_eq]
  obtain ⟨hR, hxR, hcross⟩ := Zygmund.HalfOpen.Projection.crossRectangleAverageIco
    hd D' hD' I k f hs G hG' j K hK' P hP x hxQ hxP
  let R := Function.update Q j P
  have hRj : R j = P := Function.update_self j P Q
  have hRK (i : A) : R i = K i := by
    rw [show R i = Q i from Function.update_of_ne (Finset.mem_erase.mp i.2).1 _ _]
    exact hQ i
  refine ⟨⟨R, hR, hRK, ?_, hxR, ?_⟩, ?_⟩
  · rw [hRj, partition_eq]
    exact hP
  · rw [fullAverage_eq]
    exact hcross
  · exact Zygmund.HalfOpen.Projection.crossAverageIco_le_averagingMaximal
      hd D' hD' I k f hs G hG' j K hK' x hxQ

private theorem rectangleFinite {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) :
    IsFiniteMeasure (volume.restrict (productRectangle R)) := by
  apply isFiniteMeasure_restrict.mpr
  change volume (Zygmund.HalfOpen.Projection.productRectangleIco R) ≠ ⊤
  rw [measure_congr (Zygmund.HalfOpen.Projection.productRectangleIco_ae_eq R)]
  exact (Zygmund.Dyadic.Geometry.productRectangle_volume_lt_top R).ne

/-- An average of a full difference is supported by strict descent in every factor. -/
public theorem averageOfDifference : AverageOfDifference := by
  intro m _ d hd D R I hR hI f hf
  have hcompact : IsCompact (Set.univ.pi fun i => Set.Icc (I i).lower (I i).upper) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : productRectangle I ⊆ Set.univ.pi fun i => Set.Icc (I i).lower (I i).upper := by
    intro x hx
    exact Set.mem_univ_pi.mpr fun i => ⟨fun j => (hx i j).1, fun j => (hx i j).2.le⟩
  have hi := (hf.integrableOn_isCompact hcompact).mono_set hsub
  rw [fullAverage_eq, fullDifference_eq]
  exact Filter.EventuallyEq.of_eq (Zygmund.HalfOpen.Projection.fullAverageIco_difference_of_integrableOn
    (fun i => (D i).toProofGrid) R I hR hI hd f hi)

/-- Rectangular differences are self-adjoint projections and annihilate distinct differences. -/
public theorem orthogonalDifferences : OrthogonalDifferences := by
  intro m _ d hd D I J hI hJ f g hf hg
  rw [fullDifference_eq]
  let _ := rectangleFinite I
  let _ := rectangleFinite J
  have hfI : IntegrableOn f (productRectangle I) volume :=
    memLp_one_iff_integrable.mp ((hf.restrict _).mono_exponent (by norm_num))
  have hfJ : IntegrableOn f (productRectangle J) volume :=
    memLp_one_iff_integrable.mp ((hf.restrict _).mono_exponent (by norm_num))
  have hcomp := Zygmund.HalfOpen.Projection.fullDifferenceIco_comp_of_integrableOn
    (fun i => (D i).toProofGrid) I
  refine ⟨?_, fun hIJ => ?_, (Zygmund.HalfOpen.Projection.fullDifferenceIco_L2_selfAdjoint I f g hf hg).2⟩
  · exact Filter.EventuallyEq.of_eq (by simpa using hcomp I hI hI hd f hfI)
  · have h := hcomp J hI hJ hd f hfJ
    rw [ite_eq_right hIJ] at h
    exact Filter.EventuallyEq.of_eq h

/-- Weak incomparability supplies the side condition for general preservation. -/
public theorem projectionPreservesAverages : ProjectionPreservesAverages := by
  intro m hm d hd D I k hI G hG f hf hGweak R hR
  symm
  exact (representationOfAverages m hm d hd D I k hI G hG f hf).2.1 R (hG hR)
    (fun ⟨S, hS, hRS⟩ => hGweak R hR S hS hRS)

/-- The signed maximal estimate over the original family after projection. -/
public theorem projectedMaximalEstimate : ProjectedMaximalEstimate := by
  intro m N hm
  obtain ⟨C, hC, h⟩ := Zygmund.HalfOpen.Projection.projectedMaximalIco m N hm
  refine ⟨C, hC, ?_⟩
  intro d hd hN D I k hI G hG f hf p hp hp₀
  have hs := (projectionProperties m hm d hd D I k hI G hG f hf)
  rw [signed_eq G _ (fun R _ => step_integrableOn D I k _ hI hs.1 hs.2.1 R), projection_eq]
  exact h d hd hN _ (fun i => isIcoGrid (D i)) I k f (setting D I k f hI hf)
    G (rectangles_eq D I k ▸ hG) p hp hp₀

/-- The reduction from the signed maximal function to the combined square function. -/
public theorem maximalSquareFunctionReduction : MaximalSquareFunctionReduction := by
  intro m N hm
  obtain ⟨C, hC, h⟩ := Zygmund.HalfOpen.Projection.maximalToSquareIco m N hm
  refine ⟨C, hC, ?_⟩
  intro d hd hN D I k hI G hG f hf p hp hp₀
  dsimp only
  have hs := (projectionProperties m hm d hd D I k hI G hG f hf)
  rw [signed_eq _ _ (fun R _ => step_integrableOn D I k _ hI hs.1 hs.2.1 R),
    averaging_eq, combined_eq, projection_eq]
  exact h d hd hN _ (fun i => isIcoGrid (D i)) I k f (setting D I k f hI hf)
    G (rectangles_eq D I k ▸ hG) p hp hp₀

/-- The combined square function estimate with the positive averaging-family denominator. -/
public theorem projectedSquareFunctionEstimate : ProjectedSquareFunctionEstimate := by
  intro m N hm
  refine ⟨(m : ℝ) * (2 : ℝ) ^ (N + (m - 1)), by positivity, ?_⟩
  intro d hd hN D I k hI G hG f hf p hp hp₀
  dsimp only
  rw [averaging_eq, combined_eq, projection_eq]
  exact (Zygmund.HalfOpen.Projection.projectedSquareIco m N hm d hd hN _
    (fun i => isIcoGrid (D i)) I k f (setting D I k f hI hf) G
    (rectangles_eq D I k ▸ hG) p hp hp₀).2

/-- The product maximal estimate from the ordered composition of the coordinate operators. -/
public theorem ordinaryProductMaximalEstimate : OrdinaryProductMaximalEstimate := by
  intro m _ d hd D p hp f hf
  have hcoord : coordinateMaximal D =
      Zygmund.HalfOpen.Projection.coordinateGridMaximalIco (fun i => (D i).toProofGrid) := by
    funext i F x
    unfold coordinateMaximal Zygmund.HalfOpen.Projection.coordinateGridMaximalIco
    apply le_antisymm
    · refine iSup_le fun l => iSup_le fun Q => iSup_le fun hQ => iSup_le fun hx => ?_
      have hQ' : Q ∈ (D i).toProofGrid.toCubeGrid.cubesAtGeneration (-l) := by
        change Q ∈ (D i).cubes (-(-l))
        simpa only [neg_neg] using hQ
      refine le_iSup_of_le ⟨Q, -l, hQ'⟩ ?_
      have hx' : x i ∈ Zygmund.RectangleGeometry.cubeIco Q := hx
      rw [Set.indicator_of_mem hx', div_eq_mul_inv, mul_comm]
      rfl
    · refine iSup_le fun ⟨Q, l, hQ⟩ => ?_
      by_cases hx : x i ∈ Zygmund.RectangleGeometry.cubeIco Q
      · rw [Set.indicator_of_mem hx, mul_comm, ← div_eq_mul_inv]
        have hQ' : Q ∈ (D i).cubes (-l) := hQ
        exact le_iSup_of_le (-l) (le_iSup_of_le Q (le_iSup_of_le hQ' (le_iSup_of_le hx le_rfl)))
      · rw [Set.indicator_of_notMem hx]
        exact bot_le
  dsimp only
  rw [hcoord]
  exact Zygmund.HalfOpen.Projection.ordinaryProductMaximalIco
    (fun i => (D i).toProofGrid) hd f p hp hf

section Reflection

open Zygmund.DyadicFamilies.HalfOpen.Measures (reflectGrid reflectRect mem_reflectBox_iff)

variable {m : ℕ} {d : Fin m → ℕ}

private theorem neg_preserving : MeasurePreserving (Neg.neg : ProductPoint d → ProductPoint d)
    volume volume :=
  volume_preserving_pi (f := fun _ => Neg.neg) fun _ => Measure.measurePreserving_neg volume

private theorem norm_neg {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (g : ProductPoint d → E) (p : ℝ≥0∞) :
    eLpNorm (fun x => g (-x)) p volume = eLpNorm g p volume := by
  by_cases hg : AEStronglyMeasurable g volume
  · exact eLpNorm_comp_measurePreserving hg neg_preserving
  · have hneg : ¬ AEStronglyMeasurable (fun x => g (-x)) volume := by
      intro h
      apply hg
      have heq : ((fun x : ProductPoint d => g (-x)) ∘ Neg.neg) = g :=
        funext fun x => congrArg g (neg_neg x)
      exact heq ▸ h.comp_measurePreserving neg_preserving
    rw [eLpNorm_of_not_aestronglyMeasurable hneg, eLpNorm_of_not_aestronglyMeasurable hg]

private theorem reflected_productMaximal (G : Set (Rectangle d)) (f : ProductPoint d → ℝ) :
    Martingale.productMaximal G f = fun x =>
      Zygmund.Dyadic.Specification.productMaximal (reflectRect '' G) (fun y => f (-y)) (-x) := by
  have hmem (R : Rectangle d) (x : ProductPoint d) :
      x ∈ Martingale.productRectangle R ↔ -x ∈ Zygmund.Dyadic.Specification.productRectangle (reflectRect R) := by
    change (∀ i, x i ∈ cubeIco (R i)) ↔ ∀ i, (-x) i ∈ (reflectRect R i : Set (Fin (d i) → ℝ))
    refine forall_congr' fun i => ?_
    change x i ∈ Zygmund.RectangleGeometry.cubeIco (R i) ↔
      -x i ∈ Zygmund.DyadicFamilies.HalfOpen.Measures.reflectBox (R i)
    rw [mem_reflectBox_iff, neg_neg]
  have hbox (R : Rectangle d) :
      Neg.neg ⁻¹' Zygmund.Dyadic.Specification.productRectangle (reflectRect R) =
        Martingale.productRectangle R := Set.ext fun x => (hmem R x).symm
  have hemb : MeasurableEmbedding (Neg.neg : ProductPoint d → ProductPoint d) :=
    (MeasurableEquiv.neg (ProductPoint d)).measurableEmbedding
  have hav (R : Rectangle d) : (∫⁻ y in Martingale.productRectangle R, ENNReal.ofReal |f y|) /
      volume (Martingale.productRectangle R) =
      (∫⁻ y in Zygmund.Dyadic.Specification.productRectangle (reflectRect R), ENNReal.ofReal |f (-y)|) /
        volume (Zygmund.Dyadic.Specification.productRectangle (reflectRect R)) := by
    have hint := neg_preserving.setLIntegral_comp_preimage_emb hemb
      (fun y => ENNReal.ofReal |f (-y)|) (Zygmund.Dyadic.Specification.productRectangle (reflectRect R))
    have hvol : volume (Martingale.productRectangle R) =
        volume (Zygmund.Dyadic.Specification.productRectangle (reflectRect R)) := by
      rw [← hbox, ← hemb.map_apply, neg_preserving.map_eq]
    rw [hvol]
    congr 1
    simpa only [hbox, neg_neg] using hint
  funext x
  unfold Martingale.productMaximal Zygmund.Dyadic.Specification.productMaximal
  apply le_antisymm
  · refine iSup_le fun R => iSup_le fun hR => iSup_le fun hx => ?_
    rw [hav]
    exact le_iSup_of_le (reflectRect R) (le_iSup_of_le ⟨R, hR, rfl⟩
      (le_iSup_of_le ((hmem R x).mp hx) le_rfl))
  · refine iSup_le fun R => iSup_le fun hR => iSup_le fun hx => ?_
    obtain ⟨R, hR, rfl⟩ := hR
    rw [← hav]
    exact le_iSup_of_le R (le_iSup_of_le hR (le_iSup_of_le ((hmem R x).mpr hx) le_rfl))

end Reflection

/-- The finite weakly incomparable estimate, obtained from the finite projection
argument on the reflected grid. -/
public theorem finiteMaximalEstimate : FiniteMaximalEstimate := by
  intro m N hm
  obtain ⟨C, hC, h⟩ := Zygmund.DyadicFamilies.Maximal.finiteMaximal m N hm
  refine ⟨C, hC, ?_⟩
  intro d hd hN D I k hI G hG f hf hweak p hp
  let D' := fun i => (D i).toProofGrid.toCubeGrid
  let hD' := fun i => isIcoGrid (D i)
  obtain ⟨hf', hG', _, _, _⟩ := Zygmund.HalfOpen.Projection.finiteProjectionReflection
    D' hD' I k f (setting D I k f hI hf) G (rectangles_eq D I k ▸ hG)
  have hweak' := Zygmund.DyadicFamilies.HalfOpen.Measures.weaklyIncomparable_reflectRect_image hweak
  rw [reflected_productMaximal, norm_neg]
  exact (h d hd hN _ _ k _ hf' _ hG' hweak' p hp).trans_eq (by rw [norm_neg])

end Zygmund.Proofs
