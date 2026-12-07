module

public import Zygmund.MaximalEstimates.Dyadic.Statements
public import Zygmund.MartingaleEstimates.ProjectionAverages
public import Zygmund.MartingaleEstimates.ProjectionDifferences
public import Zygmund.MartingaleEstimates.AveragingFamily
public import Zygmund.MartingaleProjection.PreservedAverages
public import Zygmund.MartingaleProjection.Properties
public import Zygmund.DyadicGeometry.LeafDifference
public import Zygmund.DyadicGeometry.GridDescendants

/-!
# The martingale projection and cross-coordinate averaging: the projection and the averaging rectangles

The finite setting `(𝒟, I₀, k, f)` and an arbitrary family `G ⊂ 𝒟₀` are fixed;
`F = F_G` is the projection (the martingale projection) and `ℬ` the averaging rectangles
(the averaging rectangles), `Ĝ = G ∪ ℬ`.

* `lowerCoordinateAverages` (the formula in fewer coordinates): on `R ∈ G`, `E_R F` is a
  signed sum of averages of `F` in fewer coordinates.
* `cross` (the differences of the projected function): `Δ_{K^{A_j}} F = X_{K^{A_j}} Δ_{K^{A_j}} f`.
* `averagingContainment` (the containment of averaging rectangles): every `R ∈ ℬ ∩ 𝒟₀°` lies
  in a member of `G`.
* `averagingGeometry` (the geometry of the enlarged family): `F_Ĝ = F_G`, since the removed difference
  indices agree, and `R ∈ ℬ, I ∈ G, R ⊂ I ⟹ R^i = I^i` for some `i`, by maximality of the
  partition cube `R^j ∈ 𝒫_{R^{A_j}}`.
* `representation` (the formula in fewer coordinates on the enlarged family): the lower-coordinate formula on `Ĝ`, and
  `E_R F = E_R f` for `R ∈ ℬ`, since every removed difference has zero average on `R`.
-/

open BoxIntegral MeasureTheory
open scoped BigOperators Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.Maximal

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
open Zygmund.Dyadic Zygmund.Dyadic.Geometry

noncomputable section

/-- The basic martingale projection identities. The top averages are preserved
because `E_{I₀^i} Δ_L f = 0` for every removed `L` (cancellation in coordinate `i`). For
`L ∈ 𝒟` inside a member of `G`: if `L ∈ 𝒟₀°`, then `L` is a removed index and
orthogonality gives `Δ_L F = Δ_L f - Δ_L f = 0`; otherwise some factor `L^i` lies in a
smallest cube, on which `F` is constant in coordinate `i`, so `Δ_{L^i} F = 0`. -/
theorem projectionProperties : ProjectionProperties := by
  intro m hm d hd D I k f hset G hG
  dsimp only
  choose l hI hcut using hset.top
  let N := fun i => (l i + k).toNat
  have hfl : ProductLeafConstant I N f :=
    (constantOnBottomRectangles_iff D hI hcut f).mp hset.const
  let u := finiteInput I N f hfl
  have hu : u.1 = f := finiteInput_eq I N f hfl hset.support
  have hul : ProductLeafConstant I N u.1 := by rw [hu]; exact hfl
  have hus : ∀ x ∉ productRectangle I, u.1 x = 0 := by rw [hu]; exact hset.support
  have hfinite := Projection.finite_of_subset_finiteRectangles D hd hI hcut hG
  let g := hfinite.toFinset
  have hg : (g : Set (Rectangle d)) = G := hfinite.coe_toFinset
  let P := Projection.finiteProjectionMap I N g u
  have hproj : projection D I k G f = P.1 := by
    simpa only [hu, hg] using Projection.projection_eq_finiteProjectionMap D hd hI hcut g u
  have hPstep := Projection.finiteProjectionMap_productStep_closure I N g u hul hus
  refine ⟨fun i => ?_, fun L hL hLS => ?_⟩
  · -- `E_{I₀^i} F = E_{I₀^i} f`.
    have h := Projection.averageMap_mul_finiteProjectionMap I N g i (hd i)
    have h2 : coordinateAverage i (I i) P.1 = coordinateAverage i (I i) u.1 :=
      congrArg (fun T : Module.End ℝ (boundedMeasurableFunctions d) => (T u).1) h
    rw [hproj, h2, hu]
  · -- `Δ_L F = 0` for `L ⊂ S ∈ G`.
    obtain ⟨S, hSG, hLS⟩ := hLS
    have hLI : ∀ i, (L i : Set (Fin (d i) → ℝ)) ⊆ I i := fun i =>
      (hLS i).trans (hG hSG i).2
    rw [hproj]
    by_cases hint : ∀ i, L i ∈ interiorCubes (D i) (I i) k
    · -- `L ∈ 𝒟₀°` is a removed index.
      have hrem : L ∈ Projection.removedIndices I N g := by
        have h : L ∈ removedRectangles D I k (g : Set (Rectangle d)) := by
          rw [hg]
          exact ⟨hint, S, hSG, hLS⟩
        rw [Projection.removedRectangles_eq_removedIndices D hd hI hcut g] at h
        exact h
      have h0 := Projection.productDifferenceMap_mul_finiteProjectionMap I N hd g L hrem
      have h1 := congrArg (fun T : Module.End ℝ (boundedMeasurableFunctions d) => (T u).1) h0
      rw [fullDifference_eq_productDifferenceMap L P]
      simpa using h1
    · -- Some factor `L^i` lies in a smallest cube `Q`.
      push Not at hint
      obtain ⟨i, hi⟩ := hint
      obtain ⟨a, ha⟩ := hL i
      have hak : a ≤ -k := by
        by_contra h
        push Not at h
        exact hi ⟨⟨a, h, ha⟩, hLI i⟩
      have hIgen : I i ∈ (D i).cubesAtGeneration (-(l i)) := by
        simpa only [Zygmund.RectangleGeometry.CubeGrid.cubesAtGeneration, neg_neg] using hI i
      have hLgen : L i ∈ (D i).cubesAtGeneration (-a) := by
        simpa only [Zygmund.RectangleGeometry.CubeGrid.cubesAtGeneration, neg_neg] using ha
      have hgen : -(l i) + ((N i : ℕ) : ℤ) = k := by
        have := hcut i
        change -(l i) + ((l i + k).toNat : ℤ) = k
        omega
      obtain ⟨Q, hQ, hLQ⟩ := (D i).exists_ancestor (k := -(l i) + ((N i : ℕ) : ℤ)) hLgen
        (by rw [hgen]; omega)
      have hQlev : Q ∈ level (I i) (N i) :=
        (D i).mem_level_of_mem_point hIgen hQ (hLI i (L i).upper_mem) (hLQ (L i).upper_mem)
      have hzero : differenceMap i (L i) P = 0 := by
        apply Subtype.ext
        rw [differenceMap_apply]
        exact coordinateDifference_eq_zero_below_leaf I N P.1 hPstep.1 hPstep.2 i Q (L i)
          hQlev hLQ
      have hcomm : Commute (differenceMap i (L i))
          (productDifferenceMap (Finset.univ.erase i) L) :=
        Finset.noncommProd_commute _ _ _ _ (fun j hj =>
          differenceMap_commute i j (Finset.ne_of_mem_erase hj).symm (L i) (L j))
      have hdecomp : productDifferenceMap Finset.univ L =
          productDifferenceMap (Finset.univ.erase i) L * differenceMap i (L i) := by
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i)]
        rw [productDifferenceMap_insert _ i (Finset.notMem_erase i _)]
        exact hcomm.eq
      rw [fullDifference_eq_productDifferenceMap L P, hdecomp]
      change (productDifferenceMap (Finset.univ.erase i) L (differenceMap i (L i) P)).1 = 0
      rw [hzero, map_zero]
      rfl

/-- **Averages in fewer coordinates** (the formula in fewer coordinates). -/
theorem lowerCoordinateAverages : LowerCoordinateAverages :=
  projection_partial_averages

/-- **Differences of the projected function**. -/
theorem cross : Cross :=
  projection_differences

/-- The containment of averaging rectangles. -/
theorem averagingContainment : AveragingContainment :=
  averaging_rectangle_containment

/-- The containment condition for averaging rectangles: if `R ∈ ℬ` lies in `I ∈ G`
factor by factor, then `R^i = I^i` for some `i`. Choose `j` with `R^j ∈ 𝒫_{R^{A_j}}`; since
`R^{A_j} ⊂ I^{A_j}`, the cube `I^j` is a candidate in `𝒜_{R^{A_j}}`, and `R^j ⊂ I^j`
forces `R^j = I^j` by maximality of `R^j`. -/
theorem averaging_exclusion {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i))
    (I : Rectangle d) (k : ℤ) (G : Set (Rectangle d)) :
    ∀ R ∈ Specification.averagingRectangles D I k G, ∀ S ∈ G,
      (∀ i, (R i : Set (Fin (d i) → ℝ)) ⊆ S i) → ∃ i, R i = S i := by
  intro R hR S hS hRS
  obtain ⟨_, j, hj⟩ := hR
  refine ⟨j, ?_⟩
  have hcand : S j ∈ crossCandidates D I k G j (fun i => R i) :=
    Set.mem_union_left _ ⟨S, hS, rfl, fun i => hRS i⟩
  have hle : R j ≤ S j := Box.coe_subset_coe.mp (hRS j)
  exact le_antisymm hle (hj.2 hcand hle)

/-- **Properties of the averaging rectangles** (the geometry of the enlarged family). -/
theorem averagingGeometry : AveragingGeometry := by
  intro m hm d hd D I k f hset G hG
  refine ⟨?_, averaging_exclusion D I k G⟩
  exact (averaging_family_geometry m hm d hd D I k hset.top f hset.support hset.pos
    hset.const G hG).1

/-- `E_R F_G = E_R f` for `R ∈ ℬ` (preservation of the averages): every removed difference
`Δ_L f`, `L ⊂ I ∈ G`, has zero average on `R`, since otherwise `R^i ⊊ L^i ⊂ I^i` for every
`i`, contrary to the maximality of the partition cube of `R`. -/
theorem averaging_preserved {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ)
    (hset : FiniteSetting D I k f) (G : Set (Rectangle d))
    (hG : G ⊆ finiteRectangles D I k) :
    ∀ R ∈ Specification.averagingRectangles D I k G,
      fullAverage R (projection D I k G f) = fullAverage R f := by
  intro R hR
  choose l hI hcut using hset.top
  let N := fun i => (l i + k).toNat
  have hfl : ProductLeafConstant I N f :=
    (constantOnBottomRectangles_iff D hI hcut f).mp hset.const
  let u := finiteInput I N f hfl
  have hu : u.1 = f := finiteInput_eq I N f hfl hset.support
  have hfinite := Projection.finite_of_subset_finiteRectangles D hd hI hcut hG
  let g := hfinite.toFinset
  have hg : (g : Set (Rectangle d)) = G := hfinite.coe_toFinset
  have hB : Specification.averagingRectangles D I k G =
      (Projection.averagingRectangles I N g : Set (Rectangle d)) := by
    simpa only [hg] using
      Projection.averagingRectangles_eq_finiteAveragingRectangles D hd hI hcut g
  have hR' : R ∈ Projection.averagingRectangles I N g := by
    rw [hB] at hR
    exact hR
  have hproj : projection D I k G f = (Projection.finiteProjectionMap I N g u).1 := by
    simpa only [hu, hg] using Projection.projection_eq_finiteProjectionMap D hd hI hcut g u
  have hpres := Projection.averagingRectangles_preserved I N hd g R hR'
  calc
    fullAverage R (projection D I k G f) =
        (productAverageMap Finset.univ R (Projection.finiteProjectionMap I N g u)).1 := by
      rw [hproj, fullAverage_eq_productAverageMap]
    _ = (productAverageMap Finset.univ R u).1 :=
      congrArg (fun T : Module.End ℝ (boundedMeasurableFunctions d) => (T u).1) hpres
    _ = fullAverage R f := by
      simpa only [hu] using (fullAverage_eq_productAverageMap R u).symm

/-- **Representation of the averages** (the formula in fewer coordinates on the enlarged family): apply
the formula in fewer coordinates to `Ĝ` and use `F_Ĝ = F_G` (the geometry of the enlarged family);
the averages on `ℬ` are preserved (preservation of the averages). -/
theorem representation : Representation := by
  intro m hm d hd D I k f hset G hG
  dsimp only
  refine ⟨?_, fun R hR => averaging_preserved hd D I k f hset G hG R hR⟩
  intro R hR x hx
  have hhat : G ∪ Specification.averagingRectangles D I k G ⊆ finiteRectangles D I k := by
    intro Q hQ
    rcases hQ with hQ | hQ
    · exact hG hQ
    · exact hQ.1
  have hproj := (averagingGeometry m hm d hd D I k f hset G hG).1
  have hpartial := projection_partial_averages m hm d hd D I k hset.top f hset.support
    hset.pos hset.const (G ∪ Specification.averagingRectangles D I k G) hhat R hR x hx
  rw [hproj] at hpartial
  exact hpartial

end

end Zygmund.DyadicFamilies.Maximal
