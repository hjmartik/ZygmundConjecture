module

public import Zygmund.MartingaleProjection.HalfOpen.AveragesAndReflection
public import Zygmund.MartingaleProjection.HalfOpen.HalfOpenTransport

namespace Zygmund.HalfOpen.Projection

open BoxIntegral MeasureTheory Set
open scoped BigOperators Classical

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
  Zygmund.DyadicFamilies.Maximal Zygmund.DyadicFamilies.HalfOpen.Measures

/-- Reflecting a box twice gives the original box. -/
public theorem reflectBox_involutive : ∀ {n : ℕ} (Q : Box (Fin n)),
    reflectBox (reflectBox Q) = Q := fun Q =>
  box_eq_of_lower_upper (neg_neg Q.lower) (neg_neg Q.upper)

private theorem reflectBox_injective : ∀ {n : ℕ}, Function.Injective (reflectBox (n := n)) :=
  fun {n} => Function.Involutive.injective (reflectBox_involutive (n := n))

private theorem reflectBox_le_iff : ∀ {n : ℕ} {Q P : Box (Fin n)},
    reflectBox Q ≤ reflectBox P ↔ Q ≤ P := by
  intro n Q P
  rw [Box.le_iff_bounds, Box.le_iff_bounds]
  change (-P.upper ≤ -Q.upper ∧ -Q.lower ≤ -P.lower) ↔
    (P.lower ≤ Q.lower ∧ Q.upper ≤ P.upper)
  simp only [neg_le_neg_iff, and_comm]

private theorem reflectBox_coe_subset_iff : ∀ {n : ℕ} {Q P : Box (Fin n)},
    (reflectBox Q : Set (Fin n → ℝ)) ⊆ reflectBox P ↔ (Q : Set (Fin n → ℝ)) ⊆ P := by
  intro n Q P
  rw [Box.coe_subset_coe, Box.coe_subset_coe, reflectBox_le_iff]

private theorem reflectBox_splitCenterBox : ∀ {n : ℕ} (Q : Box (Fin n)) (s : Set (Fin n)),
    reflectBox (Q.splitCenterBox s) = (reflectBox Q).splitCenterBox sᶜ := by
  classical
  intro n Q s
  refine box_eq_of_lower_upper ?_ ?_ <;> funext j <;>
    by_cases hj : j ∈ s <;>
    simp [reflectBox, Box.splitCenterBox, Set.piecewise, hj] <;> ring

private theorem splitCenter_boxes_reflectBox : ∀ {n : ℕ} (Q : Box (Fin n)),
    (Prepartition.splitCenter (reflectBox Q)).boxes =
      (Prepartition.splitCenter Q).boxes.image reflectBox := by
  classical
  intro n Q
  ext J
  simp only [Finset.mem_image, Prepartition.mem_boxes, Prepartition.mem_splitCenter]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨Q.splitCenterBox sᶜ, ⟨sᶜ, rfl⟩, ?_⟩
    simpa only [compl_compl] using reflectBox_splitCenterBox Q sᶜ
  · rintro ⟨K, ⟨s, rfl⟩, rfl⟩
    exact ⟨sᶜ, (reflectBox_splitCenterBox Q s).symm⟩

private theorem volume_real_reflectBox : ∀ {n : ℕ} (Q : Box (Fin n)),
    volume.real (reflectBox Q : Set (Fin n → ℝ)) = volume.real (cubeIco Q) := by
  intro n Q
  have hmp : MeasurePreserving (Neg.neg : (Fin n → ℝ) → (Fin n → ℝ)) volume volume :=
    Measure.measurePreserving_neg volume
  have hvol : volume (reflectBox Q : Set (Fin n → ℝ)) = volume (cubeIco Q) := by
    calc volume (reflectBox Q : Set (Fin n → ℝ))
        = (Measure.map Neg.neg volume) (reflectBox Q : Set (Fin n → ℝ)) := by rw [hmp.map_eq]
      _ = volume (Neg.neg ⁻¹' (reflectBox Q : Set (Fin n → ℝ))) :=
          (Zygmund.DyadicFamilies.HalfOpen.Measures.measurableEmbedding_neg (n := n)).map_apply _ _
      _ = volume (cubeIco Q) := by
          congr 1
          ext x
          simp [mem_reflectBox_iff]
  simp only [Measure.real, hvol]

private theorem setIntegral_reflectBox : ∀ {n : ℕ} (Q : Box (Fin n)) (u : (Fin n → ℝ) → ℝ),
    ∫ y in (reflectBox Q : Set (Fin n → ℝ)), u (-y) ∂volume =
      ∫ y in cubeIco Q, u y ∂volume := by
  intro n Q u
  have hmp : MeasurePreserving (Neg.neg : (Fin n → ℝ) → (Fin n → ℝ)) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : Neg.neg ⁻¹' (reflectBox Q : Set (Fin n → ℝ)) = cubeIco Q := by
    ext x
    simp [mem_reflectBox_iff]
  have hset := hmp.setIntegral_preimage_emb (measurableEmbedding_neg (n := n))
    (fun y => u (-y)) (reflectBox Q : Set (Fin n → ℝ))
  simpa only [hpre, neg_neg] using hset.symm

/-- Reflection conjugates the one-coordinate averages. -/
public theorem cubeAverageIco_reflect :
    ∀ {n : ℕ} (Q : Box (Fin n)) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ),
    cubeAverageIco Q u x = cubeAverage (reflectBox Q) (fun y => u (-y)) (-x) := by
  intro n Q u x
  unfold cubeAverageIco cubeAverage cubeMean
  have hmem : -x ∈ (reflectBox Q : Set (Fin n → ℝ)) ↔ x ∈ cubeIco Q := by
    rw [Box.mem_coe, mem_reflectBox_iff, neg_neg]
  by_cases hx : x ∈ cubeIco Q
  · simp [Set.indicator, hmem, hx, setIntegral_reflectBox, volume_real_reflectBox]
  · simp [Set.indicator, hmem, hx]

/-- Reflection conjugates the one-coordinate differences. -/
public theorem cubeDifferenceIco_reflect :
    ∀ {n : ℕ} (Q : Box (Fin n)) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ),
    cubeDifferenceIco Q u x = cubeDifference (reflectBox Q) (fun y => u (-y)) (-x) := by
  classical
  intro n Q u x
  unfold cubeDifferenceIco cubeDifference
  simp only [Pi.sub_apply, Finset.sum_apply]
  rw [splitCenter_boxes_reflectBox,
    Finset.sum_image (fun a _ b _ h => reflectBox_injective h),
    cubeAverageIco_reflect]
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  exact cubeAverageIco_reflect J u x

private theorem neg_update {m : ℕ} {d : Fin m → ℕ}
    (x : ProductPoint d) (i : Fin m) (y : Fin (d i) → ℝ) :
    -(Function.update x i y) = Function.update (-x) i (-y) := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- Reflection conjugates the full product martingale difference. -/
public theorem fullDifferenceIco_reflect {m : ℕ} {d : Fin m → ℕ}
    (S : Rectangle d) (g : ProductPoint d → ℝ) (x : ProductPoint d) :
    fullDifferenceIco S g x = fullDifference (reflectRect S) (fun z => g (-z)) (-x) := by
  classical
  let A : Finset (Fin m) := Finset.univ
  have hfold : ∀ (L : List A) (y : ProductPoint d),
      List.foldr (fun (i : Fin m) h p => cubeDifferenceIco (S i) (fun w => h (Function.update p i w)) (p i)) g
          (do let a ← L; pure a.1) y =
        List.foldr (fun (i : A) h => coordinateDifference i.1 (reflectRect S i.1) h)
          (fun z => g (-z)) L (-y) := by
    intro L
    induction L with
    | nil =>
      intro y
      simp
    | cons i tl ih =>
      intro y
      have hdo : (do let a ← i :: tl; pure a.1 : List (Fin m)) =
          i.1 :: (do let a ← tl; pure a.1) := rfl
      rw [hdo]
      simp only [List.foldr_cons, coordinateDifference]
      rw [cubeDifferenceIco_reflect]
      change cubeDifference (reflectBox (S i.1))
          (fun w => List.foldr _ g (do let a ← tl; pure a.1) (Function.update y i.1 (-w)))
          (-(y i.1)) =
        cubeDifference (reflectBox (S i.1))
          (fun w => List.foldr _ (fun z => g (-z)) tl (Function.update (-y) i.1 w))
          ((-y) i.1)
      congr 1
      funext w
      rw [ih (Function.update y i.1 (-w)), neg_update, neg_neg]
  unfold fullDifferenceIco fullDifference partialDifference
  exact hfold _ x

/-- Reflection carries the finite model, its projection, and every coordinate average to the opposite half-open convention. -/
public theorem finiteProjectionReflection :
    FiniteProjectionReflection := by
  open BoxIntegral MeasureTheory Set Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
    Zygmund.DyadicFamilies.Maximal Zygmund.DyadicFamilies.HalfOpen.Measures in
  open scoped BigOperators Classical in
  · classical
    intro m d D hD I k f hF G hG
    have reflectRect_involutive : ∀ S : Rectangle d, reflectRect (reflectRect S) = S :=
      fun S => funext fun i => reflectBox_involutive (S i)
    -- Transport of every partial coordinate average, including the empty product `A = ∅`.
    have hpartial : ∀ (A : Finset (Fin m)) (R : Rectangle d) (g : ProductPoint d → ℝ)
        (x : ProductPoint d),
        partialAverageIco A R g x =
          partialAverage A (fun i => reflectRect R i) (fun y => g (-y)) (-x) := by
      intro A R g x
      have hfold : ∀ (L : List A) (y : ProductPoint d),
          List.foldr
              (fun (i : Fin m) h p => cubeAverageIco (R i) (fun w => h (Function.update p i w)) (p i)) g
              (do let a ← L; pure a.1) y =
            List.foldr (fun (i : A) h => coordinateAverage i.1 (reflectRect R i.1) h)
              (fun z => g (-z)) L (-y) := by
        intro L
        induction L with
        | nil =>
          intro y
          simp
        | cons i tl ih =>
          intro y
          have hdo : (do let a ← i :: tl; pure a.1 : List (Fin m)) =
              i.1 :: (do let a ← tl; pure a.1) := rfl
          rw [hdo]
          simp only [List.foldr_cons, coordinateAverage]
          rw [cubeAverageIco_reflect]
          change cubeAverage (reflectBox (R i.1))
              (fun w => List.foldr _ g (do let a ← tl; pure a.1) (Function.update y i.1 (-w)))
              (-(y i.1)) =
            cubeAverage (reflectBox (R i.1))
              (fun w => List.foldr _ (fun z => g (-z)) tl (Function.update (-y) i.1 w))
              ((-y) i.1)
          congr 1
          funext w
          rw [ih (Function.update y i.1 (-w)), neg_update, neg_neg]
      unfold partialAverageIco partialAverage
      exact hfold _ x
    let D' : ∀ i, CubeGrid (d i) := fun i => reflectGrid (D i) (hD i)
    let I' : Rectangle d := reflectRect I
    let G' : Set (Rectangle d) := reflectRect '' G
    let f' : ProductPoint d → ℝ := fun z => f (-z)
    -- Transport of finite cube and rectangle families.
    have mem_cubes_iff : ∀ (i : Fin m) (l : ℤ) (Q : Box (Fin (d i))),
        reflectBox Q ∈ (D' i).cubes l ↔ Q ∈ (D i).cubes l := by
      intro i l Q
      rw [show (D' i).cubes l = reflectBox '' (D i).cubes l from reflectGrid_cubes _ _ _]
      exact reflectBox_injective.mem_set_image
    have mem_bottomCubes_iff : ∀ (i : Fin m) (Q : Box (Fin (d i))),
        reflectBox Q ∈ bottomCubes (D' i) (I' i) k ↔ Q ∈ bottomCubes (D i) (I i) k := by
      intro i Q
      simp only [bottomCubes, Set.mem_ofPred_eq, I', reflectRect, mem_cubes_iff,
        reflectBox_coe_subset_iff]
    have mem_interiorCubes_iff : ∀ (i : Fin m) (Q : Box (Fin (d i))),
        reflectBox Q ∈ interiorCubes (D' i) (I' i) k ↔ Q ∈ interiorCubes (D i) (I i) k := by
      intro i Q
      simp only [interiorCubes, Set.mem_ofPred_eq, I', reflectRect, mem_cubes_iff,
        reflectBox_coe_subset_iff]
    have mem_finiteCubes_iff : ∀ (i : Fin m) (Q : Box (Fin (d i))),
        reflectBox Q ∈ finiteCubes (D' i) (I' i) k ↔ Q ∈ finiteCubes (D i) (I i) k := by
      intro i Q
      simp only [finiteCubes, Set.mem_ofPred_eq, I', reflectRect, mem_cubes_iff,
        reflectBox_coe_subset_iff]
    have mem_finiteRectangles_iff : ∀ S : Rectangle d,
        reflectRect S ∈ finiteRectangles D' I' k ↔ S ∈ finiteRectangles D I k := by
      intro S
      simp only [finiteRectangles, Set.mem_ofPred_eq, reflectRect, mem_finiteCubes_iff]
    have mem_removedRectangles_iff : ∀ L : Rectangle d,
        reflectRect L ∈ removedRectangles D' I' k G' ↔ L ∈ removedRectangles D I k G := by
      intro L
      simp only [removedRectangles, Set.mem_ofPred_eq, reflectRect, mem_interiorCubes_iff, G']
      refine and_congr Iff.rfl ?_
      constructor
      · rintro ⟨_, ⟨J, hJ, rfl⟩, hsub⟩
        exact ⟨J, hJ, fun i => reflectBox_coe_subset_iff.1 (hsub i)⟩
      · rintro ⟨J, hJ, hsub⟩
        exact ⟨reflectRect J, ⟨J, hJ, rfl⟩, fun i => reflectBox_coe_subset_iff.2 (hsub i)⟩
    -- Membership correspondence for half-open product rectangles.
    have mem_productRectangle_iff : ∀ (S : Rectangle d) (x : ProductPoint d),
        x ∈ productRectangle (reflectRect S) ↔ -x ∈ productRectangleIco S := by
      intro S x
      simp only [productRectangle, productRectangleIco, reflectRect, Set.mem_ofPred_eq,
        Box.mem_coe, mem_reflectBox_iff, Pi.neg_apply]
    have hmem_rect : ∀ (R : Rectangle d) (x : ProductPoint d),
        x ∈ productRectangleIco R ↔ -x ∈ productRectangle (reflectRect R) := by
      intro R x
      simpa only [neg_neg] using (mem_productRectangle_iff R (-x)).symm
    -- Conjugation of the projection via the reflection equivalence on removed rectangles.
    let e : removedRectangles D I k G ≃ removedRectangles D' I' k G' :=
      { toFun := fun L => ⟨reflectRect L.1, (mem_removedRectangles_iff L.1).2 L.2⟩
        invFun := fun L => ⟨reflectRect L.1, by
          rw [← mem_removedRectangles_iff, reflectRect_involutive]
          exact L.2⟩
        left_inv := fun L => Subtype.ext (reflectRect_involutive L.1)
        right_inv := fun L => Subtype.ext (reflectRect_involutive L.1) }
    have hproj : (fun z => projectionIco D I k G f (-z)) = projection D' I' k G' f' := by
      funext z
      unfold projectionIco projection
      dsimp only [f']
      congr 1
      rw [← e.tsum_eq]
      refine tsum_congr fun L => ?_
      change fullDifferenceIco L.1 f (-z) = fullDifference (reflectRect L.1) (fun w => f (-w)) z
      simpa only [neg_neg] using fullDifferenceIco_reflect L.1 f (-z)
    -- Transport of the standing finite setting and family inclusion.
    have hF' : FiniteSetting D' I' k f' :=
      { top := fun i => by
          obtain ⟨l, hIl, hkl⟩ := hF.top i
          exact ⟨l, (mem_cubes_iff i l (I i)).2 hIl, hkl⟩
        support := fun x hx =>
          hF.support (-x) (mt (mem_productRectangle_iff I x).2 hx)
        pos := fun x hx =>
          hF.pos (-x) ((mem_productRectangle_iff I x).1 hx)
        const := fun J hJ x hx y hy => by
          let J₀ : Rectangle d := reflectRect J
          have hJ₀ : ∀ i, J₀ i ∈ bottomCubes (D i) (I i) k := fun i => by
            rw [← mem_bottomCubes_iff i (J₀ i)]
            simpa only [J₀, reflectRect, reflectBox_involutive] using hJ i
          have hx₀ : -x ∈ productRectangleIco J₀ := by
            rw [← mem_productRectangle_iff]
            simpa only [J₀, reflectRect_involutive] using hx
          have hy₀ : -y ∈ productRectangleIco J₀ := by
            rw [← mem_productRectangle_iff]
            simpa only [J₀, reflectRect_involutive] using hy
          exact hF.const J₀ hJ₀ (-x) hx₀ (-y) hy₀ }
    have hG' : G' ⊆ finiteRectangles D' I' k := by
      rintro _ ⟨J, hJ, rfl⟩
      exact (mem_finiteRectangles_iff J).2 (hG hJ)
    exact ⟨hF', hG', hproj, hmem_rect, hpartial⟩

end Zygmund.HalfOpen.Projection
