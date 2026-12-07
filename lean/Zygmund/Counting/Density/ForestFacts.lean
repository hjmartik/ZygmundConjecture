module

public import Zygmund.Counting.Density.StoppingCubes

namespace Zygmund.HalfOpen.Density

open scoped Classical

/-- Each generation is disjoint. Every member of the original family has a
least stopping parent, whose density is comparable to that of the member. -/
public structure StoppingParentFacts {α : Type*} (A : Finset (Set α))
    (density : Set α → ℝ) : Prop where
  generation_subset : ∀ j, generation A density j ⊆ A
  generation_pairwise_disjoint : ∀ j,
    (↑(generation A density j) : Set (Set α)).Pairwise Disjoint
  parent_mem : ∀ P ∈ A, stoppingParent A density P ∈ stops A density
  subset_parent : ∀ P ∈ A, P ⊆ stoppingParent A density P
  parent_minimal : ∀ P ∈ A, ∀ S ∈ stops A density,
    P ⊆ S → stoppingParent A density P ⊆ S
  density_comparison : ∀ P ∈ A,
    density (stoppingParent A density P) / 2 ≤ density P ∧
      density P ≤ 2 * density (stoppingParent A density P)
  density_le_four_of_parent_eq : ∀ P ∈ A, ∀ R ∈ A,
    stoppingParent A density P = stoppingParent A density R → density R ≤ 4 * density P

/-- The count inside a cube reaches its nth level on the relative generation
n below its stopping parent. Subsequent generations are unions of children. -/
public structure StoppingLevelFacts {α : Type*} (A : Finset (Set α))
    (density : Set α → ℝ) : Prop where
  overlap_level : ∀ P ∈ A, ∀ j,
    stoppingParent A density P ∈ generation A density j → ∀ n : ℕ, 1 ≤ n →
      {y ∈ P | n ≤ stoppingOverlap A density P y} =
        ⋃ V ∈ generationInside A density (j + n) P, V
  generationInside_succ : ∀ P ∈ A, ∀ j,
    stoppingParent A density P ∈ generation A density j → ∀ n : ℕ, 1 ≤ n →
      generationInside A density (j + n + 1) P =
        (generationInside A density (j + n) P).biUnion (stoppingChildren A density)

end Zygmund.HalfOpen.Density
