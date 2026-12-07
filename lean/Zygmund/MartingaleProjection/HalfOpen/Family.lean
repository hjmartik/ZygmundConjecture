module

public import Zygmund.MartingaleProjection.HalfOpen.AveragesAndReflection
import Zygmund.MartingaleProjection.HalfOpen.Reflection

open BoxIntegral Set
open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification
  Zygmund.DyadicFamilies.HalfOpen.Measures

namespace Zygmund.HalfOpen.Projection

variable {m : ℕ} {d : Fin m → ℕ}

private theorem reflectBox_injective {n : ℕ} : Function.Injective (reflectBox (n := n)) :=
  Function.Involutive.injective (reflectBox_involutive (n := n))

private theorem reflectBox_le_iff {n : ℕ} {Q P : Box (Fin n)} :
    reflectBox Q ≤ reflectBox P ↔ Q ≤ P := by
  rw [Box.le_iff_bounds, Box.le_iff_bounds]
  change (-P.upper ≤ -Q.upper ∧ -Q.lower ≤ -P.lower) ↔
    (P.lower ≤ Q.lower ∧ Q.upper ≤ P.upper)
  simp only [neg_le_neg_iff, and_comm]

private theorem reflectBox_coe_subset_iff {n : ℕ} {Q P : Box (Fin n)} :
    (reflectBox Q : Set (Fin n → ℝ)) ⊆ reflectBox P ↔ (Q : Set (Fin n → ℝ)) ⊆ P := by
  rw [Box.coe_subset_coe, Box.coe_subset_coe, reflectBox_le_iff]

private theorem mem_reflect_cubes_iff {n : ℕ} (D : CubeGrid n) (hD : IcoGrid D)
    (l : ℤ) (Q : Box (Fin n)) :
    reflectBox Q ∈ (reflectGrid D hD).cubes l ↔ Q ∈ D.cubes l := by
  rw [reflectGrid_cubes]
  exact reflectBox_injective.mem_set_image

/-- Reflection identifies the subcubes at and above the prescribed cutoff. -/
public theorem mem_reflect_finiteCubes_iff {n : ℕ} (D : CubeGrid n) (hD : IcoGrid D)
    (I Q : Box (Fin n)) (k : ℤ) :
    reflectBox Q ∈ finiteCubes (reflectGrid D hD) (reflectBox I) k ↔
      Q ∈ finiteCubes D I k := by
  simp only [finiteCubes, Set.mem_ofPred_eq, mem_reflect_cubes_iff,
    reflectBox_coe_subset_iff]

private theorem mem_crossCandidates_reflect_iff (D : ∀ i, CubeGrid (d i))
    (hD : ∀ i, IcoGrid (D i)) (I : Rectangle d) (k : ℤ) (G : Set (Rectangle d))
    (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j)) (P : Box (Fin (d j))) :
    reflectBox P ∈ crossCandidates (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k
      (reflectRect '' G) j (fun i => reflectBox (K i)) ↔ P ∈ crossCandidates D I k G j K := by
  simp only [crossCandidates, Set.mem_union, Set.mem_ofPred_eq, bottomCubes, reflectRect,
    mem_reflect_cubes_iff, reflectBox_coe_subset_iff]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨_, ⟨R, hR, rfl⟩, hP, hsub⟩
    exact ⟨R, hR, reflectBox_injective hP, fun i => reflectBox_coe_subset_iff.1 (hsub i)⟩
  · rintro ⟨R, hR, rfl, hsub⟩
    exact ⟨reflectRect R, ⟨R, hR, rfl⟩, rfl, fun i => reflectBox_coe_subset_iff.2 (hsub i)⟩

/-- The maximal partition cubes correspond pointwise as box indices under reflection. -/
public theorem mem_crossPartition_reflect_iff (D : ∀ i, CubeGrid (d i))
    (hD : ∀ i, IcoGrid (D i)) (I : Rectangle d) (k : ℤ) (G : Set (Rectangle d))
    (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j)) (P : Box (Fin (d j))) :
    reflectBox P ∈ crossPartition (fun i => reflectGrid (D i) (hD i)) (reflectRect I) k
      (reflectRect '' G) j (fun i => reflectBox (K i)) ↔ P ∈ crossPartition D I k G j K := by
  simp only [crossPartition, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨(mem_crossCandidates_reflect_iff D hD I k G j K P).1 h.1, fun Q hQ hPQ => ?_⟩
    exact reflectBox_le_iff.1 (h.2 ((mem_crossCandidates_reflect_iff D hD I k G j K Q).2 hQ)
      (reflectBox_le_iff.2 hPQ))
  · intro h
    refine ⟨(mem_crossCandidates_reflect_iff D hD I k G j K P).2 h.1, fun Q' hQ' hPQ' => ?_⟩
    have hQ : reflectBox Q' ∈ crossCandidates D I k G j K := by
      rw [← mem_crossCandidates_reflect_iff D hD I k G j K, reflectBox_involutive]
      exact hQ'
    have hPQ : P ≤ reflectBox Q' := by
      rw [← reflectBox_le_iff, reflectBox_involutive]
      exact hPQ'
    simpa only [reflectBox_involutive] using reflectBox_le_iff.2 (h.2 hQ hPQ)

/-- Reflection preserves the maximal-candidate families defining the averaging rectangles. -/
public theorem averagingFamilyReflection : AveragingFamilyReflection := by
  intro m d D hD I k G
  let D' := fun i => reflectGrid (D i) (hD i)
  let I' := reflectRect I
  let G' := reflectRect '' G
  have reflectRect_involutive (R : Rectangle d) : reflectRect (reflectRect R) = R :=
    funext fun i => reflectBox_involutive (R i)
  have mem_averagingRectangles_iff (R : Rectangle d) :
      reflectRect R ∈ averagingRectangles D' I' k G' ↔ R ∈ averagingRectangles D I k G := by
    simp only [averagingRectangles, Set.mem_ofPred_eq, finiteRectangles]
    refine and_congr (forall_congr' fun i => mem_reflect_finiteCubes_iff (D i) (hD i) _ _ k)
      (exists_congr fun j => ?_)
    exact mem_crossPartition_reflect_iff D hD I k G j (fun i => R i) (R j)
  ext R'
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact (mem_averagingRectangles_iff R).2 hR
  · intro hR'
    refine ⟨reflectRect R', ?_, reflectRect_involutive R'⟩
    rw [← mem_averagingRectangles_iff, reflectRect_involutive]
    exact hR'

end Zygmund.HalfOpen.Projection
