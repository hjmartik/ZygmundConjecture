module

public import Zygmund.MartingaleProjection.HalfOpen.Family
public import Zygmund.MartingaleProjection.HalfOpen.FiniteGrids
public import Zygmund.MartingaleProjection.HalfOpen.ProjectedEstimates
import Zygmund.MartingaleEstimates.ProjectionDifferences
import Zygmund.MaximalEstimates.Dyadic.ProjectedEstimates

/-! # The cross-coordinate partition and averages on the half-open grid

The maximal eligible cubes partition the top cube in the omitted coordinate.
Reflection carries that partition and its averages to the right-closed grid,
where the orthogonality and telescoping argument identifies the differences of
the projected function.
-/

open BoxIntegral MeasureTheory Set
open scoped BigOperators Classical ENNReal

namespace Zygmund.HalfOpen.Projection

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification Zygmund.Dyadic.Geometry
  Zygmund.DyadicFamilies Zygmund.DyadicFamilies.Maximal Zygmund.DyadicFamilies.HalfOpen.Measures

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The half-open cross average is the sum of the coordinate averages on the
maximal partition cubes, with all other coordinates held fixed. -/
@[expose] public def crossAverageIco (D : ∀ i, CubeGrid (d i))
    (I : Rectangle d) (k : ℤ) (G : Set (Rectangle d)) (j : Fin m)
    (K : PartialRectangle d (Finset.univ.erase j))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ :=
  ∑' P : crossPartition D I k G j K,
    cubeAverageIco P.1 (fun y => g (Function.update x j y)) (x j)

private theorem neg_update (x : ProductPoint d) (j : Fin m) (y : Fin (d j) → ℝ) :
    -(Function.update x j y) = Function.update (-x) j (-y) := by
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

/-- The cross-coordinate average is conjugated by reflection. -/
public theorem crossAverageIco_reflect (D : ∀ i, CubeGrid (d i))
    (hD : ∀ i, IcoGrid (D i)) (I : Rectangle d) (k : ℤ) (G : Set (Rectangle d))
    (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) :
    crossAverageIco D I k G j K g x =
      crossAverage (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k
        (reflectRect '' G) j (fun i => reflectBox (K i)) (fun y => g (-y)) (-x) := by
  let S := crossPartition D I k G j K
  let T := crossPartition (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k
    (reflectRect '' G) j (fun i => reflectBox (K i))
  have hmem (P : Box (Fin (d j))) : reflectBox P ∈ T ↔ P ∈ S :=
    mem_crossPartition_reflect_iff D hD I k G j K P
  let e : S ≃ T :=
    { toFun := fun P => ⟨reflectBox P.1, (hmem _).2 P.2⟩
      invFun := fun P => ⟨reflectBox P.1, (hmem _).1 (by simpa only [reflectBox_involutive] using P.2)⟩
      left_inv := fun P => Subtype.ext (reflectBox_involutive P.1)
      right_inv := fun P => Subtype.ext (reflectBox_involutive P.1) }
  unfold crossAverageIco crossAverage
  calc
    _ = ∑' P : S, coordinateAverage j (reflectBox P.1) (fun y => g (-y)) (-x) := by
      apply tsum_congr
      intro P
      rw [cubeAverageIco_reflect]
      unfold coordinateAverage
      congr 1
      funext w
      change g (Function.update x j (-w)) = g (-(Function.update (-x) j w))
      rw [neg_update, neg_neg]
    _ = _ := e.tsum_eq (fun P => coordinateAverage j P.1 (fun y => g (-y)) (-x))

/-- The differences of the projected function for all finite-grid indices, including the smallest cubes. -/
public theorem crossProjectionIco
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (hD : ∀ i, IcoGrid (D i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ)
    (hf : FiniteSettingIco D I k f) (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k)
    (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j))
    (hK : K ∈ partialFiniteRectangles D I k (Finset.univ.erase j)) :
    partialDifferenceIco (Finset.univ.erase j) K (projectionIco D I k G f) =
      crossAverageIco D I k G j K (partialDifferenceIco (Finset.univ.erase j) K f) := by
  let D' := fun i => reflectGrid (D i) (hD i)
  let I' := reflectRect I
  let K' : PartialRectangle d (Finset.univ.erase j) := fun i => reflectBox (K i)
  obtain ⟨hf', hG', hproj, _, _⟩ := finiteProjectionReflection D hD I k f hf G hG
  have hK' (i : (Finset.univ.erase j : Finset (Fin m))) :
      K' i ∈ finiteCubes (D' i) (I' i) k :=
    (mem_reflect_finiteCubes_iff (D i) (hD i) (I i) (K i) k).2 (hK i)
  have hcross := projection_differences m hm d hd D' I' k hf'.top _ hf'.support hf'.pos
    hf'.const _ hG' j K' hK'
  have hdif : (fun y => partialDifferenceIco (Finset.univ.erase j) K f (-y)) =
      partialDifference (Finset.univ.erase j) K' (fun y => f (-y)) := by
    funext y
    simpa only [neg_neg] using partialDifferenceIco_reflect (Finset.univ.erase j) K f (-y)
  funext x
  rw [partialDifferenceIco_reflect, hproj, crossAverageIco_reflect D hD, hdif]
  exact congrFun hcross (-x)

private theorem crossPartition_geometry (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ)
    (htop : ∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l)
    (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k)
    (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j)) :
    let S := crossPartition D I k G j K
    S.Finite ∧ S ⊆ finiteCubes (D j) (I j) k ∧
      (∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint (P : Set (Fin (d j) → ℝ)) Q) ∧
      (∀ y ∈ (I j : Set (Fin (d j) → ℝ)), ∃ P ∈ S, y ∈ P) := by
  choose l hl hcut using htop
  let N := fun i => (l i + k).toNat
  have hF := _root_.Zygmund.Dyadic.Projection.finite_of_subset_finiteRectangles D hd hl hcut hG
  let Gf := hF.toFinset
  let E := _root_.Zygmund.Dyadic.Projection.eligibleProjections j Gf
    (completePartialRectangle I (Finset.univ.erase j) K)
  have hdG (R : Rectangle d) (hR : R ∈ Gf) (i : Fin m) :
      R i ∈ descendants (I i) (N i) := by
    have h := hG (hF.mem_toFinset.mp hR) i
    rwa [finiteCubes_eq_descendants (D i) (hd i) (hl i) (hcut i), Finset.mem_coe] at h
  have he : E ⊆ descendants (I j) (N j) :=
    _root_.Zygmund.Dyadic.Projection.eligibleProjections_subset_descendants I N j Gf _ hdG
  have hS : crossPartition D I k G j K = (partitionCubes (I j) (N j) E : Set _) := by
    rw [← hF.coe_toFinset]
    exact _root_.Zygmund.Dyadic.Projection.crossPartition_eq_partitionCubes D hl hcut Gf j K
  dsimp only
  rw [hS]
  refine ⟨Finset.finite_toSet _, ?_, fun P hP Q hQ hne => partitionCubes_disjoint he hP hQ hne, ?_⟩
  · rw [finiteCubes_eq_descendants (D j) (hd j) (hl j) (hcut j)]
    exact partitionCubes_subset_descendants he
  · exact maximalPartition_isPartition (I j) (N j) E he

/-- The maximal cubes form a finite disjoint partition of the top half-open cube. -/
public theorem crossPartitionIco (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (hD : ∀ i, IcoGrid (D i)) (I : Rectangle d) (k : ℤ)
    (htop : ∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l)
    (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k)
    (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j)) :
    let S := crossPartition D I k G j K
    S.Finite ∧ S ⊆ finiteCubes (D j) (I j) k ∧
      (∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint (cubeIco P) (cubeIco Q)) ∧
      (∀ y ∈ cubeIco (I j), ∃ P ∈ S, y ∈ cubeIco P) := by
  let D' := fun i => reflectGrid (D i) (hD i)
  let I' := reflectRect I
  let G' := reflectRect '' G
  let K' : PartialRectangle d (Finset.univ.erase j) := fun i => reflectBox (K i)
  have htop' : ∀ i, ∃ l : ℤ, I' i ∈ (D' i).cubes l ∧ -k ≤ l := by
    intro i
    obtain ⟨l, hl, hcut⟩ := htop i
    exact ⟨l, ⟨I i, hl, rfl⟩, hcut⟩
  have hG' : G' ⊆ finiteRectangles D' I' k := by
    rintro _ ⟨R, hR, rfl⟩ i
    exact (mem_reflect_finiteCubes_iff (D i) (hD i) (I i) (R i) k).2 (hG hR i)
  have hr := crossPartition_geometry hd D' I' k htop' G' hG' j K'
  have h := crossPartition_geometry hd D I k htop G hG j K
  have hmem := mem_crossPartition_reflect_iff D hD I k G j K
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro P hP Q hQ hne
    have hne' : reflectBox P ≠ reflectBox Q :=
      fun he => hne ((Function.Involutive.injective (reflectBox_involutive (n := d j))) he)
    have hd' := hr.2.2.1 _ ((hmem P).2 hP) _ ((hmem Q).2 hQ) hne'
    refine Set.disjoint_left.2 fun y hyP hyQ => ?_
    have hyP' : -y ∈ (reflectBox P : Set (Fin (d j) → ℝ)) := by
      simpa only [Box.mem_coe, mem_reflectBox_iff, neg_neg] using hyP
    have hyQ' : -y ∈ (reflectBox Q : Set (Fin (d j) → ℝ)) := by
      simpa only [Box.mem_coe, mem_reflectBox_iff, neg_neg] using hyQ
    exact Set.disjoint_left.1 hd' hyP' hyQ'
  · intro y hy
    have hy' : -y ∈ (I' j : Set (Fin (d j) → ℝ)) := by
      simpa only [I', reflectRect, Box.mem_coe, mem_reflectBox_iff, neg_neg] using hy
    obtain ⟨P', hP', hyP'⟩ := hr.2.2.2 (-y) hy'
    refine ⟨reflectBox P', (hmem _).1 (by simpa only [reflectBox_involutive] using hP'), ?_⟩
    have hy' : -y ∈ reflectBox (reflectBox P') := by simpa only [reflectBox_involutive] using hyP'
    simpa only [mem_reflectBox_iff, neg_neg] using hy'

/-- Candidate cubes come from family members containing the selected factors,
together with every cube at the bottom scale. -/
public theorem mem_crossCandidates_iff_Ico (D : ∀ i, CubeGrid (d i))
    (I : Rectangle d) (k : ℤ) (G : Set (Rectangle d)) (j : Fin m)
    (K : PartialRectangle d (Finset.univ.erase j)) (P : Box (Fin (d j))) :
    P ∈ crossCandidates D I k G j K ↔
      (∃ R ∈ G, P = R j ∧ ∀ i : (Finset.univ.erase j : Finset (Fin m)),
        cubeIco (K i) ⊆ cubeIco (R i)) ∨
      (P ∈ (D j).cubes (-k) ∧ cubeIco P ⊆ cubeIco (I j)) := by
  simp only [crossCandidates, Set.mem_union, Set.mem_ofPred_eq, mem_bottomCubes_iff_Ico,
    Box.coe_subset_coe, cubeIco_subset_iff]

/-- Both projected differences vanish when a selected cube is at the
bottom scale. -/
public theorem crossDifferencesIco_zero_of_bottom
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (hD : ∀ i, IcoGrid (D i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ)
    (hf : FiniteSettingIco D I k f) (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k)
    (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j))
    (hK : K ∈ partialFiniteRectangles D I k (Finset.univ.erase j))
    (i : (Finset.univ.erase j : Finset (Fin m))) (hi : K i ∈ bottomCubes (D i) (I i) k) :
    partialDifferenceIco (Finset.univ.erase j) K f = 0 ∧
      partialDifferenceIco (Finset.univ.erase j) K (projectionIco D I k G f) = 0 := by
  let D' := fun l => reflectGrid (D l) (hD l)
  let I' := reflectRect I
  let f' : ProductPoint d → ℝ := fun y => f (-y)
  let A : Finset (Fin m) := Finset.univ.erase j
  let K' : PartialRectangle d A := fun l => reflectBox (K l)
  obtain ⟨hf', _, _, _, _⟩ := finiteProjectionReflection D hD I k f hf G hG
  choose l hl hcut using hf'.top
  let N := fun l' => (l l' + k).toNat
  have hfl : ProductLeafConstant I' N f' :=
    (constantOnBottomRectangles_iff D' hl hcut f').mp hf'.const
  let u := finiteInput I' N f' hfl
  have hu : u.1 = f' := finiteInput_eq I' N f' hfl hf'.support
  let Q := completePartialRectangle I' A K'
  have hbottom : K' i ∈ bottomCubes (D' i) (I' i) k :=
    ⟨⟨K i, hi.1, rfl⟩, ((mem_reflect_finiteCubes_iff (D i) (hD i) (I i) (K i) k).2 (hK i)).2⟩
  rw [bottomCubes_eq_leaves (D' i) (hl i) (hcut i), Finset.mem_coe, mem_leaves] at hbottom
  have hQi : Q i ∈ level (I' i) (N i) := by
    simpa only [Q, completePartialRectangle_selected] using hbottom
  have hz := _root_.Zygmund.Dyadic.Projection.productDifferenceMap_eq_zero_of_leaf I' N u
    (show ProductLeafConstant I' N u.1 from hu.symm ▸ hfl)
    (show ∀ y ∉ productRectangle I', u.1 y = 0 from hu.symm ▸ hf'.support)
    A Q i i.2 hQi
  have hrestrict : (fun l' : A => Q l') = K' :=
    funext (completePartialRectangle_selected I' A K')
  have hzero : partialDifference A K' f' = 0 := by
    rw [← hu, ← hrestrict, partialDifference_eq_productDifferenceMap, hz]
    rfl
  have hzero' : partialDifferenceIco A K f = 0 := by
    funext x
    rw [partialDifferenceIco_reflect, hzero]
    rfl
  refine ⟨hzero', ?_⟩
  rw [crossProjectionIco hm hd D hD I k f hf G hG j K hK, hzero']
  funext x
  simp [crossAverageIco, cubeAverageIco]

private theorem crossAverageIco_eq_of_mem (D : ∀ i, CubeGrid (d i))
    (I : Rectangle d) (k : ℤ) (G : Set (Rectangle d)) (j : Fin m)
    (K : PartialRectangle d (Finset.univ.erase j)) (P : Box (Fin (d j)))
    (hP : P ∈ crossPartition D I k G j K)
    (hdis : ∀ Q ∈ crossPartition D I k G j K, P ≠ Q → Disjoint (cubeIco P) (cubeIco Q))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) (hx : x j ∈ cubeIco P) :
    crossAverageIco D I k G j K g x =
      cubeAverageIco P (fun y => g (Function.update x j y)) (x j) := by
  unfold crossAverageIco
  rw [tsum_eq_single (⟨P, hP⟩ : crossPartition D I k G j K)]
  intro Q hQ
  have hne : P ≠ Q.1 := fun h => hQ (Subtype.ext h.symm)
  have hn := Set.disjoint_left.1 (hdis Q.1 Q.2 hne) hx
  simp only [cubeAverageIco, Set.indicator_of_notMem hn]

private theorem coordinateAverage_partialAverageIco
    (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ)
    (hf : FiniteSettingIco D I k f) (R : Rectangle d) (j : Fin m) (x : ProductPoint d) :
    cubeAverageIco (R j) (fun y =>
      partialAverageIco (Finset.univ.erase j) R f (Function.update x j y)) (x j) =
      fullAverageIco R f x := by
  let D' := fun i => reflectGrid (D i) (hD i)
  let I' := reflectRect I
  let R' := reflectRect R
  let f' : ProductPoint d → ℝ := fun y => f (-y)
  let A : Finset (Fin m) := Finset.univ.erase j
  obtain ⟨hf', _, _, _, havg⟩ :=
    finiteProjectionReflection D hD I k f hf ∅ (Set.empty_subset _)
  choose l hl hcut using hf'.top
  let N := fun i => (l i + k).toNat
  have hfl : ProductLeafConstant I' N f' :=
    (constantOnBottomRectangles_iff D' hl hcut f').mp hf'.const
  let u := finiteInput I' N f' hfl
  have hu : u.1 = f' := finiteInput_eq I' N f' hfl hf'.support
  have hleft (y : Fin (d j) → ℝ) :
      partialAverageIco A R f (Function.update x j (-y)) =
        partialAverage A (fun i => R' i) f' (Function.update (-x) j y) := by
    rw [havg, neg_update, neg_neg]
  change cubeAverageIco (R j) (fun y => partialAverageIco A R f (Function.update x j y)) (x j) =
    partialAverageIco Finset.univ R f x
  rw [cubeAverageIco_reflect, havg Finset.univ]
  simp_rw [hleft]
  change coordinateAverage j (R' j) (partialAverage A (fun i => R' i) f') (-x) =
    partialAverage Finset.univ (fun i => R' i) f' (-x)
  rw [← hu, partialAverage_eq_productAverageMap A R' u,
    partialAverage_eq_productAverageMap Finset.univ R' u]
  have hfactor : productAverageMap Finset.univ R' =
      averageMap j (R' j) * productAverageMap A R' := by
    rw [← Finset.insert_erase (Finset.mem_univ j), productAverageMap_insert A j (by simp [A])]
  rw [hfactor, mul_apply_eq_comp, averageMap_apply]

/-- Inserting the partition cube in the omitted coordinate gives a member of
the averaging family, and the two successive averages give its full average. -/
public theorem crossRectangleAverageIco
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ) (hf : FiniteSettingIco D I k f)
    (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k)
    (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j))
    (hK : K ∈ partialFiniteRectangles D I k (Finset.univ.erase j))
    (P : Box (Fin (d j))) (hP : P ∈ crossPartition D I k G j K)
    (x : ProductPoint d)
    (hx : x ∈ productRectangleIco (completePartialRectangle I (Finset.univ.erase j) K))
    (hxP : x j ∈ cubeIco P) :
    let Q := completePartialRectangle I (Finset.univ.erase j) K
    let R := Function.update Q j P
    R ∈ averagingRectangles D I k G ∧ x ∈ productRectangleIco R ∧
      crossAverageIco D I k G j K (partialAverageIco (Finset.univ.erase j) Q f) x =
        fullAverageIco R f x := by
  let A : Finset (Fin m) := Finset.univ.erase j
  let Q := completePartialRectangle I A K
  let R := Function.update Q j P
  have hpart := crossPartitionIco hd D hD I k hf.top G hG j K
  have hRj : R j = P := Function.update_self j P Q
  have hRsel (i : A) : R i = K i := by
    rw [show R i = Q i from Function.update_of_ne (Finset.mem_erase.mp i.2).1 _ _]
    exact completePartialRectangle_selected I A K i
  have hRB : R ∈ averagingRectangles D I k G := by
    refine ⟨?_, j, ?_⟩
    · intro i
      by_cases hij : i = j
      · subst i
        rw [hRj]
        exact hpart.2.1 hP
      · let iA : A := ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩
        rw [show R i = K iA from hRsel iA]
        exact hK iA
    · rw [hRj, show (fun i : A => R i) = K from funext hRsel]
      exact hP
  have hxR : x ∈ productRectangleIco R := by
    intro i
    by_cases hij : i = j
    · subst i
      rw [hRj]
      exact hxP
    · rw [show R i = Q i from Function.update_of_ne hij _ _]
      exact hx i
  have hsame : partialAverageIco A Q f = partialAverageIco A R f := by
    obtain ⟨_, _, _, _, havg⟩ := finiteProjectionReflection D hD I k f hf G hG
    have hQ' : (fun i : A => reflectRect Q i) = (fun i : A => reflectRect R i) := by
      funext i
      change reflectBox (Q i) = reflectBox (R i)
      exact congrArg reflectBox ((completePartialRectangle_selected I A K i).trans (hRsel i).symm)
    funext y
    rw [havg A Q f y, havg A R f y, hQ']
  refine ⟨hRB, hxR, ?_⟩
  change crossAverageIco D I k G j K (partialAverageIco A Q f) x = _
  rw [hsame, crossAverageIco_eq_of_mem D I k G j K P hP (hpart.2.2.1 P hP) _ x hxP]
  conv_lhs => rw [← hRj]
  exact coordinateAverage_partialAverageIco D hD I k f hf R j x

private theorem lintegral_average_eq_fullAverageIco
    (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ)
    (hf : FiniteSettingIco D I k f)
    {R : Rectangle d} (hR : R ∈ finiteRectangles D I k)
    {x : ProductPoint d} (hx : x ∈ productRectangleIco R) :
    (∫⁻ y in productRectangleIco R, ENNReal.ofReal |f y| ∂volume) /
        volume (productRectangleIco R) = ENNReal.ofReal |fullAverageIco R f x| := by
  obtain ⟨hf', _, _, hmem, havg⟩ :=
    finiteProjectionReflection D hD I k f hf ∅ (Set.empty_subset _)
  have hR' : reflectRect R ∈ finiteRectangles
      (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k :=
    fun i => (mem_reflect_finiteCubes_iff (D i) (hD i) (I i) (R i) k).2 (hR i)
  have hpre : Neg.neg ⁻¹' productRectangle (reflectRect R) = productRectangleIco R :=
    Set.ext fun y => (hmem R y).symm
  have hneg : MeasurePreserving (Neg.neg : ProductPoint d → ProductPoint d) volume volume :=
    volume_preserving_pi (f := fun _ => Neg.neg) fun _ => Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : ProductPoint d → ProductPoint d) :=
    (MeasurableEquiv.neg (ProductPoint d)).measurableEmbedding
  have hi : (∫⁻ y in productRectangleIco R, ENNReal.ofReal |f y| ∂volume) =
      ∫⁻ y in productRectangle (reflectRect R), ENNReal.ofReal |f (-y)| ∂volume := by
    simpa only [hpre, neg_neg] using hneg.setLIntegral_comp_preimage_emb hemb
      (fun y => ENNReal.ofReal |f (-y)|) (productRectangle (reflectRect R))
  have hv : volume (productRectangleIco R) = volume (productRectangle (reflectRect R)) := by
    rw [← hpre, ← hemb.map_apply, hneg.map_eq]
  have ha : fullAverageIco R f x = fullAverage (reflectRect R) (fun y => f (-y)) (-x) :=
    havg Finset.univ R f x
  rw [hi, hv, lintegral_average_eq_fullAverage hf' hR' ((hmem R x).mp hx), ← ha]

/-- The cross average is dominated by the ordinary maximal function over the
averaging family at every point of the mixed rectangle. -/
public theorem crossAverageIco_le_averagingMaximal
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ) (hf : FiniteSettingIco D I k f)
    (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k)
    (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j))
    (hK : K ∈ partialFiniteRectangles D I k (Finset.univ.erase j))
    (x : ProductPoint d)
    (hx : x ∈ productRectangleIco (completePartialRectangle I (Finset.univ.erase j) K)) :
    ENNReal.ofReal (crossAverageIco D I k G j K
      (partialAverageIco (Finset.univ.erase j)
        (completePartialRectangle I (Finset.univ.erase j) K) f) x) ≤
      productMaximalIco (averagingRectangles D I k G) f x := by
  have htop : x j ∈ cubeIco (I j) := by
    simpa only [completePartialRectangle_unselected I (Finset.univ.erase j) K
      (Finset.notMem_erase j _)] using hx j
  obtain ⟨P, hP, hxP⟩ := (crossPartitionIco hd D hD I k hf.top G hG j K).2.2.2 (x j) htop
  obtain ⟨hB, hxR, heq⟩ := crossRectangleAverageIco hd D hD I k f hf G hG j K hK P hP x hx hxP
  let R := Function.update (completePartialRectangle I (Finset.univ.erase j) K) j P
  have ha := lintegral_average_eq_fullAverageIco D hD I k f hf hB.1 hxR
  rw [heq]
  unfold productMaximalIco
  refine le_iSup_of_le R (le_iSup_of_le hB (le_iSup_of_le hxR ?_))
  rw [ha]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- Taking the selected factors to be the top factors proves that the
averaging rectangles cover the top half-open rectangle. -/
public theorem averagingRectangles_coverIco
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ) (hf : FiniteSettingIco D I k f)
    (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k)
    (x : ProductPoint d) (hx : x ∈ productRectangleIco I) :
    ∃ R ∈ averagingRectangles D I k G, x ∈ productRectangleIco R := by
  let j : Fin m := ⟨0, by omega⟩
  let A : Finset (Fin m) := Finset.univ.erase j
  let K : PartialRectangle d A := fun i => I i
  have hK : K ∈ partialFiniteRectangles D I k A := by
    intro i
    obtain ⟨l, hl, hcut⟩ := hf.top i
    exact ⟨⟨l, hcut, hl⟩, Set.Subset.rfl⟩
  have hQ : completePartialRectangle I A K = I := by
    funext i
    unfold completePartialRectangle
    split <;> rfl
  have hxQ : x ∈ productRectangleIco (completePartialRectangle I A K) := by rw [hQ]; exact hx
  obtain ⟨P, hP, hxP⟩ := (crossPartitionIco hd D hD I k hf.top G hG j K).2.2.2 (x j) (hx j)
  obtain ⟨hB, hxR, _⟩ := crossRectangleAverageIco hd D hD I k f hf G hG j K hK P hP x hxQ hxP
  exact ⟨_, hB, hxR⟩

/-- The ordinary maximal function on the averaging family is positive
throughout the top half-open rectangle. -/
public theorem averagingFamilyMaximalIco_pos
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ) (hf : FiniteSettingIco D I k f)
    (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k)
    (x : ProductPoint d) (hx : x ∈ productRectangleIco I) :
    0 < productMaximalIco (averagingRectangles D I k G) f x := by
  obtain ⟨R, hR, hxR⟩ := averagingRectangles_coverIco hm hd D hD I k f hf G hG x hx
  have hsub : productRectangleIco R ⊆ productRectangleIco I := fun y hy i =>
    (mem_finiteCubes_iff_Ico.mp (hR.1 i)).2 (hy i)
  have hMeas : Measurable f := by
    let D' := fun i => reflectGrid (D i) (hD i)
    let I' := reflectRect I
    let f' : ProductPoint d → ℝ := fun y => f (-y)
    obtain ⟨hf', _, _, _, _⟩ := finiteProjectionReflection D hD I k f hf G hG
    choose l hl hcut using hf'.top
    let N := fun i => (l i + k).toNat
    have hfl : ProductLeafConstant I' N f' :=
      (constantOnBottomRectangles_iff D' hl hcut f').mp hf'.const
    let u := finiteInput I' N f' hfl
    have hu : u.1 = f' := finiteInput_eq I' N f' hfl hf'.support
    have heq : (fun y => u.1 (-y)) = f := by
      funext y
      rw [hu]
      exact congrArg f (neg_neg y)
    rw [← heq]
    exact u.2.1.comp measurable_neg
  have hV : 0 < volume (productRectangleIco R) := by
    rw [measure_congr (productRectangleIco_ae_eq R)]
    by_contra! h
    have hz := le_antisymm h bot_le
    simpa only [Measure.real, hz, ENNReal.toReal_zero, lt_irrefl] using productRectangle_volume_pos R
  have hVtop : volume (productRectangleIco R) ≠ ⊤ := by
    rw [measure_congr (productRectangleIco_ae_eq R)]
    exact (productRectangle_volume_lt_top R).ne
  have hInt : 0 < ∫⁻ y in productRectangleIco R, ENNReal.ofReal |f y| ∂volume := by
    apply (setLIntegral_pos_iff (continuous_abs.measurable.comp hMeas).ennreal_ofReal).2
    exact hV.trans_le (measure_mono fun y hy => ⟨(ENNReal.ofReal_pos.2
      (abs_pos.2 (hf.pos y (hsub hy)).ne')).ne', hy⟩)
  unfold productMaximalIco
  exact (ENNReal.div_pos_iff.2 ⟨hInt.ne', hVtop⟩).trans_le
    (le_iSup_of_le R (le_iSup_of_le hR (le_iSup_of_le hxR le_rfl)))

end

end Zygmund.HalfOpen.Projection
