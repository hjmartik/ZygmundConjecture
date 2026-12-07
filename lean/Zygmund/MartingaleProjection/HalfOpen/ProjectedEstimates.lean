module

public import Zygmund.MartingaleProjection.HalfOpen.AveragingMaximalEstimate
public import Zygmund.MartingaleProjection.HalfOpen.ProductSquare
public import Zygmund.MartingaleProjection.HalfOpen.Reflection
public import Zygmund.MartingaleProjection.HalfOpen.Family
import Zygmund.MaximalEstimates.Dyadic.ProjectedEstimates
import Zygmund.MartingaleEstimates.ProjectedSquare

/-! # Projected estimates on half-open dyadic grids

Reflection preserves Lebesgue measure and carries the half-open averaging and
difference operators to the reflected grid. The estimates follow by transporting
the projected maximal and square-function estimates on that grid.
-/

open BoxIntegral MeasureTheory Set
open scoped Classical BigOperators ENNReal

namespace Zygmund.HalfOpen.Projection

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
  Zygmund.DyadicFamilies.Maximal Zygmund.DyadicFamilies.HalfOpen.Measures

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

private theorem measurePreserving_neg_product :
    MeasurePreserving (Neg.neg : ProductPoint d → ProductPoint d) volume volume :=
  volume_preserving_pi (f := fun _ => Neg.neg) fun _ => Measure.measurePreserving_neg volume

private theorem eLpNorm_neg {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (g : ProductPoint d → E) (p : ℝ≥0∞) :
    eLpNorm (fun y => g (-y)) p volume = eLpNorm g p volume := by
  by_cases hg : AEStronglyMeasurable g volume
  · exact eLpNorm_comp_measurePreserving hg measurePreserving_neg_product
  · have hneg : ¬ AEStronglyMeasurable (fun y => g (-y)) volume := by
      intro h
      apply hg
      have heq : ((fun y : ProductPoint d => g (-y)) ∘ Neg.neg) = g := by
        funext x
        change g (-(-x)) = g x
        rw [neg_neg]
      exact heq ▸ h.comp_measurePreserving measurePreserving_neg_product
    rw [eLpNorm_of_not_aestronglyMeasurable hneg, eLpNorm_of_not_aestronglyMeasurable hg]

private theorem mem_reflectRectangle (R : Rectangle d) (x : ProductPoint d) :
    x ∈ productRectangleIco R ↔ -x ∈ productRectangle (reflectRect R) := by
  simp only [productRectangleIco, productRectangle, reflectRect, Set.mem_ofPred_eq,
    Box.mem_coe, mem_reflectBox_iff, Pi.neg_apply, neg_neg]

private theorem familySignedMaximal_reflect (H : Set (Rectangle d))
    (g g' : ProductPoint d → ℝ)
    (havg : ∀ R x, fullAverageIco R g x = fullAverage (reflectRect R) g' (-x)) :
    familySignedMaximalIco H g =
      fun x => familySignedMaximal (reflectRect '' H) g' (-x) := by
  funext x
  unfold familySignedMaximalIco familySignedMaximal
  apply le_antisymm
  · refine iSup_le fun R => iSup_le fun hR => iSup_le fun hx => ?_
    rw [havg]
    exact le_iSup_of_le (reflectRect R) (le_iSup_of_le ⟨R, hR, rfl⟩
      (le_iSup_of_le ((mem_reflectRectangle R x).mp hx) le_rfl))
  · refine iSup_le fun R' => iSup_le fun hR' => iSup_le fun hx => ?_
    obtain ⟨R, hR, rfl⟩ := hR'
    rw [← havg]
    exact le_iSup_of_le R (le_iSup_of_le hR
      (le_iSup_of_le ((mem_reflectRectangle R x).mpr hx) le_rfl))

/-- The maximal estimate for the projected function on half-open dyadic grids, with a constant depending only on the
number of blocks and total dimension. -/
public theorem projectedMaximalIco (m totalDim : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
        ∀ (D : ∀ i, CubeGrid (d i)), (∀ i, IcoGrid (D i)) →
          ∀ (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ),
            FiniteSettingIco D I k f →
            ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
              ∀ (p : ℝ), 1 < p → p ≤ 3 / 2 →
                eLpNorm (familySignedMaximalIco G (projectionIco D I k G f))
                    (ENNReal.ofReal p) volume ≤
                  ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
                    eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hbound⟩ := projectedMaximal m totalDim hm
  refine ⟨C, hC, ?_⟩
  intro d hd hdim D hD I k f hf G hG p hp hp2
  obtain ⟨hf', hG', hproj, _, havg⟩ := finiteProjectionReflection D hD I k f hf G hG
  let F := projectionIco D I k G f
  let F' := projection (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k
    (reflectRect '' G) (fun y => f (-y))
  have hmax : familySignedMaximalIco G F =
      fun x => familySignedMaximal (reflectRect '' G) F' (-x) := by
    apply familySignedMaximal_reflect
    intro R x
    change partialAverageIco Finset.univ R F x = fullAverage (reflectRect R) F' (-x)
    rw [havg, hproj]
    rfl
  change eLpNorm (familySignedMaximalIco G F) (ENNReal.ofReal p) volume ≤ _
  rw [hmax, eLpNorm_neg]
  exact (hbound d hd hdim _ _ k _ hf' _ hG' p hp hp2).trans_eq (by rw [eLpNorm_neg])

/-- The square function of the interior differences in the selected blocks. -/
@[expose] public def partialSquareFunctionIco (D : ∀ i, CubeGrid (d i))
    (I : Rectangle d) (k : ℤ) (A : Finset (Fin m))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  (∑' K : partialInterior D I k A, ENNReal.ofReal |partialDifferenceIco A K.1 g x| ^ 2) ^
    (1 / 2 : ℝ)

/-- The square function formed by omitting each coordinate once. -/
@[expose] public def combinedSquareFunctionIco (D : ∀ i, CubeGrid (d i))
    (I : Rectangle d) (k : ℤ) (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  (∑ j : Fin m, partialSquareFunctionIco D I k (Finset.univ.erase j) g x ^ 2) ^
    (1 / 2 : ℝ)

private theorem neg_update (x : ProductPoint d) (i : Fin m) (y : Fin (d i) → ℝ) :
    -(Function.update x i y) = Function.update (-x) i (-y) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

/-- The martingale differences in a set of coordinate blocks commute with reflection. -/
public theorem partialDifferenceIco_reflect (A : Finset (Fin m))
    (K : PartialRectangle d A) (g : ProductPoint d → ℝ) (x : ProductPoint d) :
    partialDifferenceIco A K g x =
      partialDifference A (fun i => reflectBox (K i)) (fun y => g (-y)) (-x) := by
  unfold partialDifferenceIco partialDifference
  generalize ((Finset.univ : Finset A).sort (· ≤ ·)) = L
  induction L generalizing x with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldr_cons, coordinateDifference]
    rw [cubeDifferenceIco_reflect]
    congr 1
    funext y
    rw [ih, neg_update, neg_neg]

private theorem reflectBox_mem_interiorCubes {n : ℕ} (D : CubeGrid n) (hD : IcoGrid D)
    (I Q : Box (Fin n)) (k : ℤ) :
    reflectBox Q ∈ interiorCubes (reflectGrid D hD) (reflectBox I) k ↔
      Q ∈ interiorCubes D I k := by
  have hgrid (a : ℤ) : reflectBox Q ∈ (reflectGrid D hD).cubes a ↔ Q ∈ D.cubes a :=
    (Function.Involutive.injective (reflectBox_involutive (n := n))).mem_set_image
  simp only [interiorCubes, Set.mem_ofPred_eq, hgrid, coe_reflectBox,
    Set.neg_subset_neg, Zygmund.DyadicFamilies.cubeIco_subset_iff, Box.coe_subset_coe]

private theorem partialSquareFunctionIco_reflect (D : ∀ i, CubeGrid (d i))
    (hD : ∀ i, IcoGrid (D i)) (I : Rectangle d) (k : ℤ) (A : Finset (Fin m))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) :
    partialSquareFunctionIco D I k A g x =
      partialSquareFunction (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k A
        (fun y => g (-y)) (-x) := by
  let D' := fun i => reflectGrid (D i) (hD i)
  let I' := reflectRect I
  let b : PartialRectangle d A → PartialRectangle d A := fun K i => reflectBox (K i)
  have hb (K : PartialRectangle d A) : b (b K) = K :=
    funext (fun i => reflectBox_involutive (K i))
  have hmem (K : PartialRectangle d A) :
      b K ∈ partialInterior D' I' k A ↔ K ∈ partialInterior D I k A :=
    forall_congr' (fun i => reflectBox_mem_interiorCubes (D i) (hD i) (I i) (K i) k)
  let e : partialInterior D I k A ≃ partialInterior D' I' k A :=
    { toFun := fun K => ⟨b K.1, (hmem _).2 K.2⟩
      invFun := fun K => ⟨b K.1, (hmem _).1 (by simpa only [hb] using K.2)⟩
      left_inv := fun K => Subtype.ext (hb K.1)
      right_inv := fun K => Subtype.ext (hb K.1) }
  unfold partialSquareFunctionIco partialSquareFunction
  congr 1
  simp_rw [partialDifferenceIco_reflect]
  exact e.tsum_eq (fun K => ENNReal.ofReal |partialDifference A K.1 (fun y => g (-y)) (-x)| ^ 2)

/-- Reflection preserves both the interior index sets and the square function. -/
public theorem combinedSquareFunctionIco_reflect (D : ∀ i, CubeGrid (d i))
    (hD : ∀ i, IcoGrid (D i)) (I : Rectangle d) (k : ℤ)
    (g : ProductPoint d → ℝ) (x : ProductPoint d) :
    combinedSquareFunctionIco D I k g x =
      combinedSquareFunction (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k
        (fun y => g (-y)) (-x) := by
  unfold combinedSquareFunctionIco combinedSquareFunction
  simp_rw [partialSquareFunctionIco_reflect D hD]

/-- The reduction to square functions on the half-open grid. -/
public theorem maximalToSquareIco (m totalDim : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
        ∀ (D : ∀ i, CubeGrid (d i)), (∀ i, IcoGrid (D i)) →
          ∀ (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ),
            FiniteSettingIco D I k f →
            ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
              ∀ (p : ℝ), 1 < p → p ≤ 3 / 2 →
                let F := projectionIco D I k G f
                eLpNorm (familySignedMaximalIco (G ∪ averagingRectangles D I k G) F)
                    (ENNReal.ofReal p) volume ≤
                  ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 2)) *
                      eLpNorm f (ENNReal.ofReal p) volume +
                    ENNReal.ofReal C *
                      eLpNorm (combinedSquareFunctionIco D I k F) (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hbound⟩ := maximalToSquare m totalDim hm
  refine ⟨C, hC, ?_⟩
  intro d hd hdim D hD I k f hf G hG p hp hp2
  obtain ⟨hf', hG', hproj, _, havg⟩ := finiteProjectionReflection D hD I k f hf G hG
  let D' := fun i => reflectGrid (D i) (hD i)
  let I' := reflectRect I
  let G' := reflectRect '' G
  let H := G ∪ averagingRectangles D I k G
  let H' := G' ∪ averagingRectangles D' I' k G'
  let F := projectionIco D I k G f
  let F' := projection D' I' k G' (fun y => f (-y))
  have hH : reflectRect '' H = H' := by
    unfold H H'
    rw [Set.image_union, averagingFamilyReflection D hD I k G]
  have hmax : familySignedMaximalIco H F = fun x => familySignedMaximal H' F' (-x) := by
    rw [← hH]
    apply familySignedMaximal_reflect
    intro R x
    change partialAverageIco Finset.univ R F x = fullAverage (reflectRect R) F' (-x)
    rw [havg, hproj]
    rfl
  have hsq : combinedSquareFunctionIco D I k F =
      fun x => combinedSquareFunction D' I' k F' (-x) := by
    funext x
    rw [combinedSquareFunctionIco_reflect D hD, hproj]
  change eLpNorm (familySignedMaximalIco H F) (ENNReal.ofReal p) volume ≤
    _ + ENNReal.ofReal C * eLpNorm (combinedSquareFunctionIco D I k F) (ENNReal.ofReal p) volume
  rw [hmax, hsq, eLpNorm_neg, eLpNorm_neg]
  exact (hbound d hd hdim D' I' k _ hf' G' hG' p hp hp2).trans_eq (by rw [eLpNorm_neg])

private theorem productMaximal_reflect (H : Set (Rectangle d)) (g : ProductPoint d → ℝ) :
    productMaximalIco H g =
      fun x => productMaximal (reflectRect '' H) (fun y => g (-y)) (-x) := by
  have hbox (R : Rectangle d) :
      Neg.neg ⁻¹' productRectangle (reflectRect R) = productRectangleIco R := by
    ext y
    exact (mem_reflectRectangle R y).symm
  have hemb : MeasurableEmbedding (Neg.neg : ProductPoint d → ProductPoint d) :=
    (MeasurableEquiv.neg (ProductPoint d)).measurableEmbedding
  have hquot (R : Rectangle d) :
      (∫⁻ y in productRectangleIco R, ENNReal.ofReal |g y| ∂volume) /
          volume (productRectangleIco R) =
        (∫⁻ y in productRectangle (reflectRect R), ENNReal.ofReal |g (-y)| ∂volume) /
          volume (productRectangle (reflectRect R)) := by
    have hInt := measurePreserving_neg_product.setLIntegral_comp_preimage_emb hemb
      (fun y => ENNReal.ofReal |g (-y)|) (productRectangle (reflectRect R))
    have hVol : volume (productRectangleIco R) = volume (productRectangle (reflectRect R)) := by
      rw [← hbox R, ← hemb.map_apply, measurePreserving_neg_product.map_eq]
    rw [hVol]
    congr 1
    simpa only [hbox R, neg_neg] using hInt
  funext x
  unfold productMaximalIco productMaximal
  apply le_antisymm
  · refine iSup_le fun R => iSup_le fun hR => iSup_le fun hx => ?_
    rw [hquot]
    exact le_iSup_of_le (reflectRect R) (le_iSup_of_le ⟨R, hR, rfl⟩
      (le_iSup_of_le ((mem_reflectRectangle R x).mp hx) le_rfl))
  · refine iSup_le fun R' => iSup_le fun hR' => iSup_le fun hx => ?_
    obtain ⟨R, hR, rfl⟩ := hR'
    rw [← hquot]
    exact le_iSup_of_le R (le_iSup_of_le hR
      (le_iSup_of_le ((mem_reflectRectangle R x).mpr hx) le_rfl))

/-- The square-function estimate for the projected function with the explicit constant of the proof and pointwise positivity
of the averaging-family maximal function on the top half-open rectangle. -/
public theorem projectedSquareIco (m totalDim : ℕ) (hm : 2 ≤ m)
    (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (hdim : (∑ i, d i) = totalDim)
    (D : ∀ i, CubeGrid (d i)) (hD : ∀ i, IcoGrid (D i))
    (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ) (hf : FiniteSettingIco D I k f)
    (G : Set (Rectangle d)) (hG : G ⊆ finiteRectangles D I k)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) :
    let F := projectionIco D I k G f
    let B := averagingRectangles D I k G
    let C : ℝ := (m : ℝ) * (2 : ℝ) ^ (totalDim + (m - 1))
    (∀ x ∈ productRectangleIco I, 0 < productMaximalIco B f x) ∧
    (∫⁻ x in productRectangleIco I,
      combinedSquareFunctionIco D I k F x ^ 2 / productMaximalIco B f x ^ (2 - p)) ≤
      ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
        eLpNorm f (ENNReal.ofReal p) volume ^ p := by
  obtain ⟨hf', hG', hproj, hmem, _⟩ := finiteProjectionReflection D hD I k f hf G hG
  let D' := fun i => reflectGrid (D i) (hD i)
  let I' := reflectRect I
  let G' := reflectRect '' G
  let B := averagingRectangles D I k G
  let B' := averagingRectangles D' I' k G'
  let f' : ProductPoint d → ℝ := fun y => f (-y)
  let F := projectionIco D I k G f
  let F' := projection D' I' k G' f'
  have hB : reflectRect '' B = B' := averagingFamilyReflection D hD I k G
  have hmax : productMaximalIco B f = fun x => productMaximal B' f' (-x) := by
    rw [productMaximal_reflect, hB]
  have hsq : combinedSquareFunctionIco D I k F =
      fun x => combinedSquareFunction D' I' k F' (-x) := by
    funext x
    rw [combinedSquareFunctionIco_reflect D hD, hproj]
  obtain ⟨hpos, hbound⟩ := projected_square_function_estimate_explicit m totalDim hm
    d hd hdim D' I' k hf'.top f' hf'.support hf'.pos hf'.const G' hG' p hp hp2
  constructor
  · intro x hx
    change 0 < productMaximalIco B f x
    rw [hmax]
    exact hpos (-x) ((hmem I x).mp hx)
  · change (∫⁻ x in productRectangleIco I,
      combinedSquareFunctionIco D I k F x ^ 2 / productMaximalIco B f x ^ (2 - p)) ≤ _
    rw [hmax, hsq]
    have hpre : Neg.neg ⁻¹' productRectangle I' = productRectangleIco I := by
      ext x
      exact (hmem I x).symm
    have hemb : MeasurableEmbedding (Neg.neg : ProductPoint d → ProductPoint d) :=
      (MeasurableEquiv.neg (ProductPoint d)).measurableEmbedding
    have hInt := measurePreserving_neg_product.setLIntegral_comp_preimage_emb hemb
      (fun y => combinedSquareFunction D' I' k F' y ^ 2 / productMaximal B' f' y ^ (2 - p))
      (productRectangle I')
    rw [hpre] at hInt
    exact hInt.trans_le (hbound.trans_eq (by rw [show f' = fun y => f (-y) from rfl, eLpNorm_neg]))

end

end Zygmund.HalfOpen.Projection
