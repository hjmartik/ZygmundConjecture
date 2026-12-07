module

public import Zygmund.MartingaleProjection.HalfOpen.Representation

/-!
# The finite half-open grid and the martingale projection

The cutoff is the same in every coordinate. A difference below the cutoff in
any coordinate vanishes, so the full-grid sum in the martingale projection is finite.
The projected function is again supported on the top rectangle and constant
on the smallest cubes.
-/

open BoxIntegral
open scoped BigOperators Classical

namespace Zygmund.HalfOpen.Projection

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
  Zygmund.Dyadic.Geometry Zygmund.DyadicFamilies Zygmund.DyadicFamilies.Maximal
  Zygmund.DyadicFamilies.HalfOpen.Measures

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The smallest cubes in the finite half-open grid. -/
public theorem mem_bottomCubes_iff_Ico {n : ℕ} {D : CubeGrid n} {I Q : Box (Fin n)}
    {k : ℤ} :
    Q ∈ bottomCubes D I k ↔ Q ∈ D.cubes (-k) ∧ cubeIco Q ⊆ cubeIco I := by
  simp only [bottomCubes, Set.mem_ofPred_eq, Box.coe_subset_coe, cubeIco_subset_iff]

/-- The finite half-open grid includes the cutoff generation. -/
public theorem mem_finiteCubes_iff_Ico {n : ℕ} {D : CubeGrid n} {I Q : Box (Fin n)}
    {k : ℤ} :
    Q ∈ finiteCubes D I k ↔ (∃ l : ℤ, -k ≤ l ∧ Q ∈ D.cubes l) ∧
      cubeIco Q ⊆ cubeIco I := by
  simp only [finiteCubes, Set.mem_ofPred_eq, Box.coe_subset_coe, cubeIco_subset_iff]

/-- The interior of the finite half-open grid uses the strict scale cutoff. -/
public theorem mem_interiorCubes_iff_Ico {n : ℕ} {D : CubeGrid n} {I Q : Box (Fin n)}
    {k : ℤ} :
    Q ∈ interiorCubes D I k ↔ (∃ l : ℤ, -k < l ∧ Q ∈ D.cubes l) ∧
      cubeIco Q ⊆ cubeIco I := by
  simp only [interiorCubes, Set.mem_ofPred_eq, Box.coe_subset_coe, cubeIco_subset_iff]

/-- The finite grid in the coordinates belonging to `A`. -/
@[expose] public def partialFiniteRectangles (D : ∀ i, CubeGrid (d i))
    (I : Rectangle d) (k : ℤ) (A : Finset (Fin m)) : Set (PartialRectangle d A) :=
  {R | ∀ i : A, R i ∈ finiteCubes (D i) (I i) k}

/-- Finiteness of the top-rectangle grid at and above the prescribed cutoff. -/
public theorem finiteRectangles_finite_Ico (hd : ∀ i, 0 < d i)
    {D : ∀ i, CubeGrid (d i)} {I : Rectangle d} {k : ℤ}
    {f : ProductPoint d → ℝ} (hf : FiniteSettingIco D I k f) :
    (finiteRectangles D I k).Finite := by
  choose l hI hcut using hf.top
  exact _root_.Zygmund.Dyadic.Projection.finite_of_subset_finiteRectangles D hd hI hcut Set.Subset.rfl

/-- The restrictions of the finite grid to any selected coordinates are finite. -/
public theorem partialFiniteRectangles_finite (hd : ∀ i, 0 < d i)
    {D : ∀ i, CubeGrid (d i)} {I : Rectangle d} {k : ℤ}
    {f : ProductPoint d → ℝ} (hf : FiniteSettingIco D I k f) (A : Finset (Fin m)) :
    (partialFiniteRectangles D I k A).Finite := by
  have heq : partialFiniteRectangles D I k A =
      Set.univ.pi (fun i : A => finiteCubes (D i) (I i) k) := by
    ext R
    simp [partialFiniteRectangles, Set.mem_pi]
  rw [heq]
  apply Set.Finite.pi
  intro i
  obtain ⟨l, hI, hcut⟩ := hf.top i
  rw [finiteCubes_eq_descendants (D i) (hd i) hI hcut]
  exact Finset.finite_toSet _

/-- The removed differences have a finite index set. -/
public theorem removedRectangles_finite_Ico (hd : ∀ i, 0 < d i)
    {D : ∀ i, CubeGrid (d i)} {I : Rectangle d} {k : ℤ}
    {f : ProductPoint d → ℝ} (hf : FiniteSettingIco D I k f) (G : Set (Rectangle d)) :
    (removedRectangles D I k G).Finite := by
  apply (finiteRectangles_finite_Ico hd hf).subset
  rintro L ⟨hL, _⟩ i
  obtain ⟨⟨l, hk, hl⟩, hsub⟩ := hL i
  exact ⟨⟨l, hk.le, hl⟩, hsub⟩

private theorem fullDifference_eq_zero_below_cutoff
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ)
    (hf : FiniteSetting D I k f) (L : Rectangle d)
    (hLI : ∀ i, L i ≤ I i) (i : Fin m) (a : ℤ) (ha : L i ∈ (D i).cubes a)
    (hak : a ≤ -k) :
    fullDifference L f = 0 := by
  choose l hI hcut using hf.top
  let N := fun j => (l j + k).toNat
  have hfl : ProductLeafConstant I N f :=
    (constantOnBottomRectangles_iff D hI hcut f).mp hf.const
  let u := finiteInput I N f hfl
  have hu : u.1 = f := finiteInput_eq I N f hfl hf.support
  have hIgen : I i ∈ (D i).cubesAtGeneration (-(l i)) := by
    simpa only [CubeGrid.cubesAtGeneration, neg_neg] using hI i
  have hLgen : L i ∈ (D i).cubesAtGeneration (-a) := by
    simpa only [CubeGrid.cubesAtGeneration, neg_neg] using ha
  have hgen : -(l i) + (N i : ℤ) = k := by
    have := hcut i
    change -(l i) + ((l i + k).toNat : ℤ) = k
    omega
  obtain ⟨Q, hQ, hLQ⟩ := (D i).exists_ancestor
    (k := -(l i) + (N i : ℤ)) hLgen (by rw [hgen]; omega)
  have hQlev : Q ∈ level (I i) (N i) :=
    (D i).mem_level_of_mem_point hIgen hQ (hLI i (L i).upper_mem) (hLQ (L i).upper_mem)
  have hzero : differenceMap i (L i) u = 0 := by
    apply Subtype.ext
    rw [differenceMap_apply, hu]
    exact coordinateDifference_eq_zero_below_leaf I N f hfl hf.support i Q (L i) hQlev hLQ
  have hfactor : productDifferenceMap Finset.univ L =
      productDifferenceMap (Finset.univ.erase i) L * differenceMap i (L i) :=
    (Finset.noncommProd_erase_mul Finset.univ (Finset.mem_univ i)
      (fun j => differenceMap j (L j))
      (fun j _ j' _ hjj' => differenceMap_commute j j' hjj' (L j) (L j'))).symm
  rw [← hu, fullDifference_eq_productDifferenceMap L u, hfactor, mul_apply_eq_comp,
    hzero, map_zero]
  rfl

private theorem reflectBox_le_iff_Ico_subset {n : ℕ} {Q R : Box (Fin n)} :
    reflectBox Q ≤ reflectBox R ↔ cubeIco Q ⊆ cubeIco R := by
  rw [← Box.coe_subset_coe, coe_reflectBox, coe_reflectBox, Set.neg_subset_neg]

private theorem mem_reflect_bottomCubes {n : ℕ} (D : CubeGrid n) (hD : IcoGrid D)
    {I Q : Box (Fin n)} {k : ℤ} (hQ : Q ∈ bottomCubes D I k) :
    reflectBox Q ∈ bottomCubes (reflectGrid D hD) (reflectBox I) k :=
  ⟨⟨Q, hQ.1, rfl⟩, reflectBox_le_iff_Ico_subset.mpr (mem_bottomCubes_iff_Ico.mp hQ).2⟩

/-- A product difference within the top rectangle is zero when a factor is
at or below the smallest scale. -/
public theorem fullDifferenceIco_eq_zero_below_cutoff
    (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ) (hf : FiniteSettingIco D I k f)
    (L : Rectangle d) (hLI : ∀ i, cubeIco (L i) ⊆ cubeIco (I i))
    (i : Fin m) (a : ℤ) (ha : L i ∈ (D i).cubes a) (hak : a ≤ -k) :
    fullDifferenceIco L f = 0 := by
  obtain ⟨hf', _, _, _, _⟩ :=
    finiteProjectionReflection D hD I k f hf ∅ (Set.empty_subset _)
  have hz := fullDifference_eq_zero_below_cutoff (fun j => reflectGrid (D j) (hD j))
    (reflectRect I) k (fun y => f (-y)) hf' (reflectRect L)
    (fun j => reflectBox_le_iff_Ico_subset.mpr (hLI j)) i a ⟨L i, ha, rfl⟩ hak
  funext x
  rw [fullDifferenceIco_reflect, hz]
  rfl

/-- The full-grid sum in the martingale projection reduces to its finite interior part. -/
public theorem projectionIco_eq_sub_fullGridSum
    (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ) (hf : FiniteSettingIco D I k f)
    (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k) (x : ProductPoint d) :
    projectionIco D I k G f x =
      f x - ∑' L : {L ∈ gridRectangles D | ∃ R ∈ G, ∀ i, cubeIco (L i) ⊆ cubeIco (R i)},
        fullDifferenceIco L.1 f x := by
  let all := {L ∈ gridRectangles D | ∃ R ∈ G, ∀ i, cubeIco (L i) ⊆ cubeIco (R i)}
  let rem := removedRectangles D I k G
  have hsub : rem ⊆ all := by
    rintro L ⟨hL, R, hR, hLR⟩
    refine ⟨fun i => ?_, R, hR,
      fun i => cubeIco_subset_iff.mpr (Box.coe_subset_coe.mp (hLR i))⟩
    obtain ⟨⟨l, _, hl⟩, _⟩ := hL i
    exact ⟨l, hl⟩
  have hzero : ∀ L ∈ all, L ∉ rem → fullDifferenceIco L f x = 0 := by
    rintro L ⟨hL, R, hR, hLR⟩ hnot
    have hLI : ∀ i, cubeIco (L i) ⊆ cubeIco (I i) := fun i =>
      (hLR i).trans (mem_finiteCubes_iff_Ico.mp (hG hR i)).2
    have hn : ¬ ∀ i, L i ∈ interiorCubes (D i) (I i) k := fun h =>
      hnot ⟨h, R, hR, fun i => Box.coe_subset_coe.mpr (cubeIco_subset_iff.mp (hLR i))⟩
    obtain ⟨i, hi⟩ := not_forall.mp hn
    obtain ⟨a, ha⟩ := hL i
    have hak : a ≤ -k := le_of_not_gt fun h =>
      hi (mem_interiorCubes_iff_Ico.mpr ⟨⟨a, h, ha⟩, hLI i⟩)
    simpa only [Pi.zero_apply] using
      congrFun (fullDifferenceIco_eq_zero_below_cutoff D hD I k f hf L hLI i a ha hak) x
  change f x - (∑' L : rem, fullDifferenceIco L.1 f x) =
    f x - ∑' L : all, fullDifferenceIco L.1 f x
  congr 1
  rw [tsum_subtype rem (fun L => fullDifferenceIco L f x),
    tsum_subtype all (fun L => fullDifferenceIco L f x)]
  apply tsum_congr
  intro L
  by_cases hL : L ∈ rem
  · rw [Set.indicator_of_mem hL, Set.indicator_of_mem (hsub hL)]
  · rw [Set.indicator_of_notMem hL]
    by_cases hLa : L ∈ all
    · rw [Set.indicator_of_mem hLa, hzero L hLa hL]
    · rw [Set.indicator_of_notMem hLa]

private theorem projection_step_closure
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ)
    (f : ProductPoint d → ℝ) (hf : FiniteSetting D I k f)
    (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k) :
    ConstantOnBottomRectangles D I k (projection D I k G f) ∧
      ∀ x ∉ productRectangle I, projection D I k G f x = 0 := by
  choose l hI hcut using hf.top
  let N := fun i => (l i + k).toNat
  have hconst := constantOnBottomRectangles_iff D hI hcut f
  have hfl : ProductLeafConstant I N f := hconst.mp hf.const
  let u := finiteInput I N f hfl
  have hu : u.1 = f := finiteInput_eq I N f hfl hf.support
  have hfinite := _root_.Zygmund.Dyadic.Projection.finite_of_subset_finiteRectangles D hd hI hcut hG
  have hproj : projection D I k G f =
      (_root_.Zygmund.Dyadic.Projection.finiteProjectionMap I N hfinite.toFinset u).1 := by
    simpa only [hu, hfinite.coe_toFinset] using
      _root_.Zygmund.Dyadic.Projection.projection_eq_finiteProjectionMap D hd hI hcut hfinite.toFinset u
  have hc := _root_.Zygmund.Dyadic.Projection.finiteProjectionMap_productStep_closure I N hfinite.toFinset u
    (show ProductLeafConstant I N u.1 from hu.symm ▸ hfl)
    (show ∀ x ∉ productRectangle I, u.1 x = 0 from hu.symm ▸ hf.support)
  rw [hproj]
  exact ⟨(constantOnBottomRectangles_iff D hI hcut _).mpr hc.1, hc.2⟩

/-- The projection is supported on the top half-open rectangle and is
constant on each of its smallest cubes. -/
public theorem projectionIco_step_closure
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ) (hf : FiniteSettingIco D I k f)
    (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k) :
    (∀ x ∉ productRectangleIco I, projectionIco D I k G f x = 0) ∧
      ∀ J : Rectangle d, (∀ i, J i ∈ bottomCubes (D i) (I i) k) →
        ∀ x ∈ productRectangleIco J, ∀ y ∈ productRectangleIco J,
          projectionIco D I k G f x = projectionIco D I k G f y := by
  obtain ⟨hf', hG', hproj, hmem, _⟩ := finiteProjectionReflection D hD I k f hf G hG
  obtain ⟨hc, hs⟩ := projection_step_closure hd _ _ k _ hf' _ hG'
  have heq := fun x => congrFun hproj (-x)
  simp only [neg_neg] at heq
  refine ⟨fun x hx => (heq x).trans (hs (-x) (mt (hmem I x).2 hx)), ?_⟩
  intro J hJ x hx y hy
  rw [heq, heq]
  exact hc (reflectRect J) (fun i => mem_reflect_bottomCubes (D i) (hD i) (hJ i))
    (-x) ((hmem J x).mp hx) (-y) ((hmem J y).mp hy)

private theorem apply_coordinate_reflect
    (i : Fin m) (g h : ProductPoint d → ℝ) (hg : ∀ x, g x = h (-x))
    (x : ProductPoint d)
    (op op' : ((Fin (d i) → ℝ) → ℝ) → (Fin (d i) → ℝ) → ℝ)
    (hop : ∀ v y, op v y = op' (fun z => v (-z)) (-y)) :
    op (fun y => g (Function.update x i y)) (x i) =
      op' (fun y => h (Function.update (-x) i y)) ((-x) i) := by
  rw [hop]
  congr 1
  funext y
  rw [hg]
  congr 1
  funext j
  by_cases hij : j = i
  · subst j
    simp
  · simp [hij]

/-- The projection preserves every top-coordinate average and kills the
full differences indexed by grid rectangles contained in a family member. -/
public theorem projectionPropertiesIco
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (hD : ∀ i, IcoGrid (D i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ)
    (hf : FiniteSettingIco D I k f) (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k) :
    let F := projectionIco D I k G f
    (∀ (i : Fin m) (x : ProductPoint d),
      cubeAverageIco (I i) (fun y => F (Function.update x i y)) (x i) =
        cubeAverageIco (I i) (fun y => f (Function.update x i y)) (x i)) ∧
    ∀ L ∈ gridRectangles D, (∃ R ∈ G, ∀ i, cubeIco (L i) ⊆ cubeIco (R i)) →
      fullDifferenceIco L F = 0 := by
  obtain ⟨hf', hG', hproj, _, _⟩ := finiteProjectionReflection D hD I k f hf G hG
  obtain ⟨havg, hdiff⟩ := projectionProperties m hm d hd _ _ k _ hf' _ hG'
  constructor
  · intro i x
    have reflectAverage (g : ProductPoint d → ℝ) :
        cubeAverageIco (I i) (fun y => g (Function.update x i y)) (x i) =
          coordinateAverage i (reflectRect I i) (fun y => g (-y)) (-x) := by
      exact apply_coordinate_reflect i g (fun y => g (-y))
        (fun y => by simp only [neg_neg]) x _ _ (cubeAverageIco_reflect (I i))
    rw [reflectAverage, reflectAverage, hproj]
    exact congrFun (havg i) (-x)
  · rintro L hL ⟨R, hR, hLR⟩
    have hL' := reflectRect_image_subset_gridRectangles hD (Set.Subset.rfl (s := gridRectangles D))
      (show reflectRect L ∈ reflectRect '' gridRectangles D from ⟨L, hL, rfl⟩)
    have hz := hdiff (reflectRect L) hL'
      ⟨reflectRect R, ⟨R, hR, rfl⟩, fun i => reflectBox_le_iff_Ico_subset.mpr (hLR i)⟩
    funext x
    rw [fullDifferenceIco_reflect, hproj, hz]
    rfl

/-- The preserved averages identity. On a rectangle of the family, the average of the projection is
the signed sum of its averages over proper subsets of the coordinates. -/
public theorem lowerCoordinateAveragesIco
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (hD : ∀ i, IcoGrid (D i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ)
    (hf : FiniteSettingIco D I k f) (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k)
    (R : Rectangle d) (hR : R ∈ G) (x : ProductPoint d) (hx : x ∈ productRectangleIco R) :
    let F := projectionIco D I k G f
    fullAverageIco R F x = ∑ A ∈ (Finset.univ : Finset (Fin m)).ssubsets,
      (-1 : ℝ) ^ (m + 1 + A.card) * partialAverageIco A R F x :=
  enlargedSignedRepresentationAndPreservationIco.1 hm hd D hD I k f hf G hG R
    (Or.inl hR) x hx

private theorem mem_reflectGrid_cubes_iff {n : ℕ} (D : CubeGrid n) (hD : IcoGrid D)
    {Q : Box (Fin n)} {l : ℤ} :
    reflectBox Q ∈ (reflectGrid D hD).cubes l ↔ Q ∈ D.cubes l :=
  (Function.Involutive.injective (reflectBox_involutive (n := n))).mem_set_image

private def reflectedCubeEquiv {n : ℕ} {s t : Set (Box (Fin n))}
    (h : ∀ Q, reflectBox Q ∈ t ↔ Q ∈ s) : s ≃ t where
  toFun Q := ⟨reflectBox Q.1, (h _).2 Q.2⟩
  invFun Q := ⟨reflectBox Q.1, (h _).1 (by simpa only [reflectBox_involutive] using Q.2)⟩
  left_inv Q := Subtype.ext (reflectBox_involutive Q.1)
  right_inv Q := Subtype.ext (reflectBox_involutive Q.1)

/-- The one-coordinate telescope on a half-open cube at any scale of the
finite grid, including the smallest scale. -/
public theorem oneCoordinateTelescopeIco {n : ℕ} (hn : 0 < n) (D : CubeGrid n)
    (hD : IcoGrid D) (I P : Box (Fin n)) (k l : ℤ)
    (hI : I ∈ D.cubes l) (hcut : -k ≤ l) (hP : P ∈ finiteCubes D I k)
    (g : (Fin n → ℝ) → ℝ)
    (hg : ∀ Q ∈ bottomCubes D I k, ∀ x ∈ cubeIco Q, ∀ y ∈ cubeIco Q, g x = g y)
    (x : Fin n → ℝ) :
    let topSum := ∑' Q : {Q ∈ bottomCubes D I k | cubeIco Q ⊆ cubeIco P},
      cubeAverageIco Q.1 g x
    (∑' L : {L ∈ interiorCubes D I k | cubeIco L ⊆ cubeIco P},
      cubeDifferenceIco L.1 g x) = topSum - cubeAverageIco P g x ∧
    topSum - cubeAverageIco P g x = (cubeIco P).indicator g x - cubeAverageIco P g x := by
  let D' := reflectGrid D hD
  let I' := reflectBox I
  let P' := reflectBox P
  let N := (l + k).toNat
  let g' := fun y => g (-y)
  have hI' : I' ∈ D'.cubes l := ⟨I, hI, rfl⟩
  have hP' : P' ∈ descendants I' N := by
    rw [← Finset.mem_coe, ← finiteCubes_eq_descendants D' hn hI' hcut]
    obtain ⟨⟨b, hb, hPb⟩, hPI⟩ := mem_finiteCubes_iff_Ico.mp hP
    exact ⟨⟨b, hb, ⟨P, hPb, rfl⟩⟩, reflectBox_le_iff_Ico_subset.mpr hPI⟩
  have hleaf (Q : Box (Fin n)) :
      reflectBox Q ∈ leaves I' N ↔ Q ∈ bottomCubes D I k := by
    rw [← Finset.mem_coe, ← bottomCubes_eq_leaves D' hI' hcut]
    simp only [mem_bottomCubes_iff_Ico, cubeIco_subset_iff (Q := reflectBox Q),
      I', D', reflectBox_le_iff_Ico_subset, mem_reflectGrid_cubes_iff D hD]
  have hinterior (Q : Box (Fin n)) :
      reflectBox Q ∈ interior I' N ↔ Q ∈ interiorCubes D I k := by
    rw [← Finset.mem_coe, ← interiorCubes_eq_interior D' hn hI' hcut]
    simp only [mem_interiorCubes_iff_Ico, cubeIco_subset_iff (Q := reflectBox Q),
      I', D', reflectBox_le_iff_Ico_subset, mem_reflectGrid_cubes_iff D hD]
  have hg' : ∀ Q ∈ leaves I' N, ∀ y ∈ Q, ∀ z ∈ Q, g' y = g' z := by
    intro Q hQ y hy z hz
    rw [← reflectBox_involutive Q] at hQ hy hz
    exact hg (reflectBox Q) ((hleaf _).mp hQ)
      (-y) ((mem_reflectBox_iff _ _).mp hy) (-z) ((mem_reflectBox_iff _ _).mp hz)
  let eBottom : {Q ∈ bottomCubes D I k | cubeIco Q ⊆ cubeIco P} ≃
      ↑((leaves I' N).filter (fun Q => Q ≤ P')) :=
    reflectedCubeEquiv (by
      intro Q
      simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, P', hleaf,
        reflectBox_le_iff_Ico_subset])
  let eInterior : {Q ∈ interiorCubes D I k | cubeIco Q ⊆ cubeIco P} ≃
      ↑((interior I' N).filter (fun Q => Q ≤ P')) :=
    reflectedCubeEquiv (by
      intro Q
      simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, P', hinterior,
        reflectBox_le_iff_Ico_subset])
  have hdiff : (∑' L : {L ∈ interiorCubes D I k | cubeIco L ⊆ cubeIco P},
      cubeDifferenceIco L.1 g x) =
        ∑ L ∈ (interior I' N).filter (fun Q => Q ≤ P'), cubeDifference L g' (-x) := by
    simp_rw [cubeDifferenceIco_reflect]
    exact (eInterior.tsum_eq (fun L => cubeDifference L.1 g' (-x))).trans
      (Finset.tsum_subtype' ((interior I' N).filter (fun Q => Q ≤ P'))
        (fun L => cubeDifference L g' (-x)))
  have havg : (∑' L : {L ∈ bottomCubes D I k | cubeIco L ⊆ cubeIco P},
      cubeAverageIco L.1 g x) =
        ∑ L ∈ (leaves I' N).filter (fun Q => Q ≤ P'), cubeAverage L g' (-x) := by
    simp_rw [cubeAverageIco_reflect]
    exact (eBottom.tsum_eq (fun L => cubeAverage L.1 g' (-x))).trans
      (Finset.tsum_subtype' ((leaves I' N).filter (fun Q => Q ≤ P'))
        (fun L => cubeAverage L g' (-x)))
  have hmem : -x ∈ (P' : Set (Fin n → ℝ)) ↔ x ∈ cubeIco P := by
    rw [Box.mem_coe, mem_reflectBox_iff, neg_neg]
  obtain ⟨htDiff, htAvg⟩ := one_coordinate_telescope n hn I' N P' hP' g' hg'
  dsimp only
  rw [hdiff, havg, cubeAverageIco_reflect]
  constructor
  · simpa only [Pi.sub_apply, Finset.sum_apply] using congrFun htDiff (-x)
  · have h := congrFun htAvg (-x)
    by_cases hx : x ∈ cubeIco P <;>
      simpa [Pi.sub_apply, Finset.sum_apply, Set.indicator, hmem, hx, g'] using h

private theorem fold_coordinate_reflect
    (A : Fin m → (ProductPoint d → ℝ) → ProductPoint d → ℝ)
    (B : Fin m → Module.End ℝ (boundedMeasurableFunctions d))
    (h : ∀ i g (u : boundedMeasurableFunctions d), (∀ x, g x = u.1 (-x)) →
      ∀ x, A i g x = (B i u).1 (-x))
    (g : ProductPoint d → ℝ) (u : boundedMeasurableFunctions d)
    (hu : ∀ x, g x = u.1 (-x)) (L : List (Fin m)) (x : ProductPoint d) :
    (L.foldr A g) x = ((L.foldr (fun i T => B i * T) 1) u).1 (-x) := by
  induction L generalizing x with
  | nil => exact hu x
  | cons i L ih =>
    simp only [List.foldr_cons, mul_apply_eq_comp]
    exact h i _ _ ih x

/-- The local product telescope on the half-open grid. The composition of the
identity minus the average in each coordinate agrees on `R` with the composition
of the interior difference sums, and hence with the sum of full differences. -/
public theorem localProductTelescopeIco
    (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (hD : ∀ i, IcoGrid (D i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ)
    (hf : FiniteSettingIco D I k f) (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k)
    (R : Rectangle d) (hR : R ∈ finiteRectangles D I k) (x : ProductPoint d)
    (hx : x ∈ productRectangleIco R) :
    let F := projectionIco D I k G f
    let coords := (Finset.univ : Finset (Fin m)).sort (· ≤ ·)
    let A := coords.foldr (fun i g y =>
      g y - cubeAverageIco (R i) (fun z => g (Function.update y i z)) (y i)) F
    let B := coords.foldr (fun i g y =>
      ∑' Q : {Q ∈ interiorCubes (D i) (I i) k | cubeIco Q ⊆ cubeIco (R i)},
        cubeDifferenceIco Q.1 (fun z => g (Function.update y i z)) (y i)) F
    A x = B x ∧ B x =
      ∑' L : {L : Rectangle d | ∀ i, L i ∈ interiorCubes (D i) (I i) k ∧
        cubeIco (L i) ⊆ cubeIco (R i)}, fullDifferenceIco L.1 F x := by
  let D' := fun i => reflectGrid (D i) (hD i)
  let I' := reflectRect I
  let R' := reflectRect R
  let F := projectionIco D I k G f
  let F' := projection D' I' k (reflectRect '' G) (fun y => f (-y))
  obtain ⟨hf', hG', hF, hmem, _⟩ := finiteProjectionReflection D hD I k f hf G hG
  obtain ⟨hc, hs⟩ := projection_step_closure hd D' I' k (fun y => f (-y)) hf' _ hG'
  choose l hl hcut using hf'.top
  let N := fun i => (l i + k).toNat
  have hleaf : ProductLeafConstant I' N F' :=
    (constantOnBottomRectangles_iff D' hl hcut F').mp hc
  let u := finiteInput I' N F' hleaf
  have hu : u.1 = F' := finiteInput_eq I' N F' hleaf hs
  have huF : ∀ y, F y = u.1 (-y) := by
    intro y
    simpa only [neg_neg, hu] using congrFun hF (-y)
  have hR' (i : Fin m) : R' i ∈ descendants (I' i) (N i) := by
    rw [← Finset.mem_coe, ← finiteCubes_eq_descendants (D' i) (hd i) (hl i) (hcut i)]
    obtain ⟨⟨b, hb, hRb⟩, hRI⟩ := mem_finiteCubes_iff_Ico.mp (hR i)
    exact ⟨⟨b, hb, ⟨R i, hRb, rfl⟩⟩, reflectBox_le_iff_Ico_subset.mpr hRI⟩
  let coords := (Finset.univ : Finset (Fin m)).sort (· ≤ ·)
  let IA (i : Fin m) := {Q ∈ interiorCubes (D i) (I i) k | cubeIco Q ⊆ cubeIco (R i)}
  let IB (i : Fin m) := (interior (I' i) (N i)).filter (fun Q => Q ≤ R' i)
  have mem_reflectInterior (i : Fin m) (Q : Box (Fin (d i))) :
      reflectBox Q ∈ IB i ↔ Q ∈ IA i := by
    simp only [IB, IA, Finset.mem_filter, Set.mem_ofPred_eq, R', reflectRect,
      reflectBox_le_iff_Ico_subset]
    rw [← Finset.mem_coe, ← interiorCubes_eq_interior (D' i) (hd i) (hl i) (hcut i)]
    simp only [mem_interiorCubes_iff_Ico, cubeIco_subset_iff (Q := reflectBox Q),
      D', reflectRect, reflectBox_le_iff_Ico_subset, mem_reflectGrid_cubes_iff]
  let A := fun (i : Fin m) (g : ProductPoint d → ℝ) (y : ProductPoint d) =>
    g y - cubeAverageIco (R i) (fun z => g (Function.update y i z)) (y i)
  let B := fun (i : Fin m) (g : ProductPoint d → ℝ) (y : ProductPoint d) =>
    ∑' Q : IA i, cubeDifferenceIco Q.1 (fun z => g (Function.update y i z)) (y i)
  let A' (i : Fin m) : Module.End ℝ (boundedMeasurableFunctions d) := 1 - averageMap i (R' i)
  let B' (i : Fin m) : Module.End ℝ (boundedMeasurableFunctions d) := ∑ Q ∈ IB i, differenceMap i Q
  have hA : (coords.foldr A F) x =
      (((coords.foldr (fun i T => A' i * T) 1) u).1 (-x)) := by
    apply fold_coordinate_reflect _ _ _ _ _ huF
    intro i g v hgv y
    simp only [A, A', LinearMap.sub_apply, one_apply_eq_self]
    rw [hgv y]
    congr 1
    exact apply_coordinate_reflect i g v.1 hgv y _ _ (cubeAverageIco_reflect (R i))
  have hB : (coords.foldr B F) x =
      (((coords.foldr (fun i T => B' i * T) 1) u).1 (-x)) := by
    apply fold_coordinate_reflect _ _ _ _ _ huF
    intro i g v hgv y
    let e : IA i ≃ ↑(IB i) := reflectedCubeEquiv (by
      intro Q
      exact mem_reflectInterior i Q)
    let a := fun Q : Box (Fin (d i)) => coordinateDifference i Q v.1 (-y)
    simp only [B, B', LinearMap.sum_apply]
    calc
      _ = ∑' Q : IA i, a (reflectBox Q.1) := by
        apply tsum_congr
        intro Q
        exact apply_coordinate_reflect i g v.1 hgv y _ _ (cubeDifferenceIco_reflect Q.1)
      _ = ∑ Q ∈ IB i, a Q :=
        (e.tsum_eq (fun Q => a Q.1)).trans (Finset.tsum_subtype' (IB i) a)
      _ = _ := by simp [a]
  let all := {L : Rectangle d | ∀ i, L i ∈ interiorCubes (D i) (I i) k ∧
    cubeIco (L i) ⊆ cubeIco (R i)}
  let fin := (_root_.Zygmund.Dyadic.Projection.productInterior I' N).filter (fun L => ∀ i, L i ≤ R' i)
  have hfin (L : Rectangle d) : reflectRect L ∈ fin ↔ L ∈ all := by
    simp only [fin, all, Finset.mem_filter, _root_.Zygmund.Dyadic.Projection.mem_productInterior,
      Set.mem_ofPred_eq, ← forall_and]
    exact forall_congr' (fun i => by
      simpa only [IB, Finset.mem_filter, IA, Set.mem_ofPred_eq, reflectRect] using
        mem_reflectInterior i (L i))
  have hrfl (L : Rectangle d) : reflectRect (reflectRect L) = L :=
    funext (fun i => reflectBox_involutive (L i))
  let e : all ≃ ↑fin :=
    { toFun := fun L => ⟨reflectRect L.1, (hfin _).2 L.2⟩
      invFun := fun L => ⟨reflectRect L.1, (hfin _).1 (by simpa only [hrfl] using L.2)⟩
      left_inv := fun L => Subtype.ext (hrfl L.1)
      right_inv := fun L => Subtype.ext (hrfl L.1) }
  have hsum : (∑' L : all, fullDifferenceIco L.1 F x) =
      ∑ L ∈ fin, (productDifferenceMap Finset.univ L u).1 (-x) := by
    calc
      _ = ∑' L : all, fullDifference (reflectRect L.1) u.1 (-x) := by
        apply tsum_congr
        intro L
        rw [fullDifferenceIco_reflect]
        congr 1
        funext y
        simpa only [neg_neg] using huF (-y)
      _ = ∑ L ∈ fin, fullDifference L u.1 (-x) :=
        (e.tsum_eq (fun L => fullDifference L.1 u.1 (-x))).trans
          (Finset.tsum_subtype' fin (fun L => fullDifference L u.1 (-x)))
      _ = _ := by simp only [fullDifference_eq_productDifferenceMap]
  have hlocal := _root_.Zygmund.Dyadic.Projection.localProductTelescope I' N hd R' hR' u
    (show ProductLeafConstant I' N u.1 from hu.symm ▸ hleaf)
    (show ∀ y ∉ productRectangle I', u.1 y = 0 from hu.symm ▸ hs)
    (-x) ((hmem R x).mp hx)
  change (coords.foldr A F) x = (coords.foldr B F) x ∧
    (coords.foldr B F) x = ∑' L : all, fullDifferenceIco L.1 F x
  rw [hA, hB, hsum]
  exact hlocal

end

end Zygmund.HalfOpen.Projection
