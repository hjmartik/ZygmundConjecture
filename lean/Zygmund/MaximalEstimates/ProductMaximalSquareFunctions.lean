module

public import Zygmund.Specification.Projection
import Zygmund.MartingaleProjection.HalfOpen.MaximalIco
import Zygmund.MartingaleProjection.HalfOpen.WeightedSquare
import Zygmund.MartingaleProjection.HalfOpen.ProductSquare

namespace Zygmund.Proofs.FamilyEstimates

open MeasureTheory BoxIntegral
open scoped Classical ENNReal

section
variable {m n : ℕ} {d : Fin m → ℕ}

private def toHalfOpenCubeGrid (D : Zygmund.Specification.HalfOpenGrid n) : Zygmund.DyadicFamilies.HalfOpenGrid n :=
  ⟨D.cubes, D.side_length, D.pairwise_disjoint, D.covers, D.nested⟩

private theorem grid_rectangles (D : ∀ i, Zygmund.Specification.HalfOpenGrid (d i)) :
    Zygmund.Specification.halfOpenGridRectangles D = Zygmund.DyadicFamilies.halfOpenGridRectangles (fun i => toHalfOpenCubeGrid (D i)) := rfl

private theorem martingale_rectangle : @Zygmund.Specification.Martingale.productRectangle m d = @Zygmund.HalfOpen.Projection.productRectangleIco m d := rfl
private theorem martingale_avg : @Zygmund.Specification.Martingale.cubeAverage n = @Zygmund.HalfOpen.Projection.cubeAverageIco n := rfl
private theorem martingale_diff : @Zygmund.Specification.Martingale.cubeDifference n = @Zygmund.HalfOpen.Projection.cubeDifferenceIco n := rfl
private theorem fold_coe {α β γ : Type} (L : List α) (p : α → β)
    (step : β → γ → γ) (init : γ) :
    L.foldr (fun i => step (p i)) init =
      (L.flatMap fun i => [p i]).foldr step init := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.foldr_cons, List.flatMap_cons, List.singleton_append, ih]

private theorem partial_avg (A : Finset (Fin m)) (R : Zygmund.Specification.Rectangle d) :
    Zygmund.Specification.Martingale.partialAverage A (fun i => R i) =
      Zygmund.HalfOpen.Projection.partialAverageIco A R := by
  funext f
  exact fold_coe ((Finset.univ : Finset A).sort (· ≤ ·)) Subtype.val
    (fun i => Zygmund.Specification.Martingale.coordinateAverage i (R i)) f

private theorem partial_diff : @Zygmund.Specification.Martingale.partialDifference m d =
    @Zygmund.HalfOpen.Projection.partialDifferenceIco m d := rfl

private theorem full_avg : @Zygmund.Specification.Martingale.fullAverage m d =
    @Zygmund.HalfOpen.Projection.fullAverageIco m d := by
  funext R f
  let A : Finset (Fin m) := Finset.univ
  exact fold_coe ((Finset.univ : Finset A).sort (· ≤ ·)) Subtype.val
    (fun i => Zygmund.Specification.Martingale.coordinateAverage i (R i)) f

private theorem full_diff : @Zygmund.Specification.Martingale.fullDifference m d =
    @Zygmund.HalfOpen.Projection.fullDifferenceIco m d := by
  funext R f
  let A : Finset (Fin m) := Finset.univ
  exact fold_coe ((Finset.univ : Finset A).sort (· ≤ ·)) Subtype.val
    (fun i => Zygmund.Specification.Martingale.coordinateDifference i (R i)) f

private theorem square (D : ∀ i, Zygmund.Specification.HalfOpenGrid (d i)) :
    Zygmund.Specification.Martingale.squareFunction D =
      Zygmund.HalfOpen.Projection.squareFunctionIco (fun i => toHalfOpenCubeGrid (D i)) := by
  unfold Zygmund.Specification.Martingale.squareFunction Zygmund.HalfOpen.Projection.squareFunctionIco
  rw [full_diff]
  rfl

private theorem signed_maximal (D : ∀ i, Zygmund.Specification.HalfOpenGrid (d i)) :
    Zygmund.Specification.Martingale.signedFamilyMaximal (Zygmund.Specification.halfOpenGridRectangles D) =
      Zygmund.HalfOpen.Projection.signedMaximalIco (fun i => toHalfOpenCubeGrid (D i)) := rfl

end

/-- The product maximal square-function estimate on a half-open product grid. -/
public theorem maximalSquareFunctionEstimate :
    Zygmund.Specification.Martingale.MaximalSquareFunctionEstimate := by
  intro m hm d hd D H hH g hg hex p hp hp3
  rw [full_diff] at hex
  rw [signed_maximal, square]
  exact Zygmund.HalfOpen.Projection.squareEstimateIco hm hd (fun i => toHalfOpenCubeGrid (D i)) H
    hH g hg hex p hp hp3

/-- The weighted square-function estimate on all half-open descendants of the top cube. -/
public theorem weightedSquareFunctionEstimate :
    Zygmund.Specification.Martingale.WeightedSquareFunctionEstimate := by
  intro n hn D I hI u v hu hv hvpos p hp hp2
  have hpi : ∀ R : Box (Fin n), Zygmund.Specification.cubeIco R =
      Set.univ.pi fun j => Set.Ico (R.lower j) (R.upper j) := by
    intro R
    ext x
    simp [Zygmund.Specification.cubeIco]
  have hsub : ∀ Q J : Box (Fin n),
      Zygmund.Specification.cubeIco Q ⊆ Zygmund.Specification.cubeIco J ↔ (Q : Set (Fin n → ℝ)) ⊆ J := by
    intro Q J
    rw [hpi, hpi, Box.coe_eq_pi, Box.coe_eq_pi, Set.pi_subset_pi_iff, Set.pi_subset_pi_iff,
      or_iff_left (Set.univ_pi_nonempty_iff.2 fun j =>
        Set.nonempty_Ico.2 (Q.lower_lt_upper j)).ne_empty,
      or_iff_left (Set.univ_pi_nonempty_iff.2 fun j =>
        Set.nonempty_Ioc.2 (Q.lower_lt_upper j)).ne_empty]
    refine forall_congr' fun j => imp_congr_right fun _ => ?_
    rw [Set.Ico_subset_Ico_iff (Q.lower_lt_upper j), Set.Ioc_subset_Ioc_iff (Q.lower_lt_upper j)]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by assumption, by assumption⟩
  have hset : Zygmund.Specification.Martingale.descendants D I =
      Zygmund.DyadicFamilies.Maximal.subcubes (toHalfOpenCubeGrid D).toCubeGrid I := by
    ext Q
    simp only [Zygmund.Specification.Martingale.descendants, Zygmund.DyadicFamilies.Maximal.subcubes,
      Set.mem_ofPred_eq]
    exact and_congr Iff.rfl (hsub Q I)
  rw [hset]
  exact Zygmund.HalfOpen.Projection.weightedSquareEstimateIco hn (toHalfOpenCubeGrid D) I hI
    u v hu hv hvpos p hp hp2

/-- The product square-function estimate on the selected product coordinates. -/
public theorem productWeightedSquareFunctionEstimate :
    Zygmund.Specification.Martingale.ProductWeightedSquareFunctionEstimate := by
  intro m hm d hd D I hI u v hu hv hvpos A hA p hp hp2
  dsimp only
  have hregion : ∀ K : Zygmund.Specification.Martingale.PartialRectangle d A,
      Zygmund.Specification.Martingale.partialRectangleRegion I A K =
        Zygmund.Specification.Martingale.productRectangle
          (Zygmund.Dyadic.Geometry.completePartialRectangle I A K) := by
    intro K
    ext x
    simp only [Zygmund.Specification.Martingale.partialRectangleRegion,
      Zygmund.Specification.Martingale.productRectangle, Set.mem_ofPred_eq]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ A
    · rw [dite_eq_left hi, show Zygmund.Dyadic.Geometry.completePartialRectangle I A K i =
        K ⟨i, hi⟩ from Zygmund.Dyadic.Geometry.completePartialRectangle_selected I A K ⟨i, hi⟩]
    · rw [dite_eq_right hi, Zygmund.Dyadic.Geometry.completePartialRectangle_unselected I A K hi]
  have havg : ∀ K : Zygmund.Specification.Martingale.PartialRectangle d A,
      Zygmund.Specification.Martingale.partialAverage A K =
        Zygmund.HalfOpen.Projection.partialAverageIco A
          (Zygmund.Dyadic.Geometry.completePartialRectangle I A K) := by
    intro K
    have hK : (fun i : A => Zygmund.Dyadic.Geometry.completePartialRectangle I A K i) = K :=
      funext (Zygmund.Dyadic.Geometry.completePartialRectangle_selected I A K)
    rw [← partial_avg, hK]
  have h := Zygmund.HalfOpen.Projection.productSquareEstimateIco m hm d hd
    (fun i => toHalfOpenCubeGrid (D i)) I hI u v hu hv hvpos A hA p hp hp2
  refine le_trans (le_of_eq ?_) h
  refine tsum_congr fun K => ?_
  rw [hregion, havg]
  rfl

end Zygmund.Proofs.FamilyEstimates
