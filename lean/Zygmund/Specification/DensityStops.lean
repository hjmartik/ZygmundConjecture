module

public import Zygmund.Definitions.Dyadic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real

/-! The finite halving and doubling construction in the proof of the counting principle. The cube argument uses
only nesting and disjointness, so these definitions work with finite families of
sets and preserve the boundary convention when applied to a dyadic grid. -/

open MeasureTheory BoxIntegral
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.Specification.Density

noncomputable section

variable {α : Type*}

/-- Any two members are disjoint or one contains the other. -/
def NestedFamily (A : Finset (Set α)) : Prop :=
  ∀ P ∈ A, ∀ R ∈ A, Disjoint P R ∨ P ⊆ R ∨ R ⊆ P

/-- The members not properly contained in another member of the given family. -/
def maximalMembers (A : Finset (Set α)) : Finset (Set α) :=
  A.filter fun P => ¬ ∃ R ∈ A, P ⊂ R

/-- The stopping children are the maximal proper subcubes where the density is
strictly less than half or strictly greater than twice the parent's density. -/
def stoppingChildren (A : Finset (Set α)) (density : Set α → ℝ) (S : Set α) :
    Finset (Set α) :=
  maximalMembers (A.filter fun V => V ⊂ S ∧
    (density V < density S / 2 ∨ 2 * density S < density V))

/-- Generation zero consists of the maximal cubes of `A`. Each successor is the
union of the stopping children of the preceding generation. -/
def generation (A : Finset (Set α)) (density : Set α → ℝ) : ℕ → Finset (Set α)
  | 0 => maximalMembers A
  | j + 1 => (generation A density j).biUnion (stoppingChildren A density)

/-- All stops in the finite family, over every stopping generation. -/
def stops (A : Finset (Set α)) (density : Set α → ℝ) : Finset (Set α) :=
  A.filter fun S => ∃ j, S ∈ generation A density j

/-- All inclusion-minimal stops containing `P`. This family has exactly one
member for each nonempty cube `P` of a nested family. -/
def stoppingParents (A : Finset (Set α)) (density : Set α → ℝ) (P : Set α) :
    Finset (Set α) :=
  (stops A density).filter fun S => P ⊆ S ∧
    ¬ ∃ V ∈ stops A density, P ⊆ V ∧ V ⊂ S

/-- The smallest stopping cube containing `P`. The default is used only when
the family of minimal containing stops is empty. -/
def stoppingParent (A : Finset (Set α)) (density : Set α → ℝ) (P : Set α) : Set α :=
  if h : (stoppingParents A density P).Nonempty then h.choose else P

/-- The number of stops strictly inside `P` that contain `y`. -/
def stoppingOverlap (A : Finset (Set α)) (density : Set α → ℝ) (P : Set α)
    (y : α) : ℕ :=
  ((stops A density).filter fun S => S ⊂ P ∧ y ∈ S).card

/-- Stops at generation `j` strictly contained in `P`. -/
def generationInside (A : Finset (Set α)) (density : Set α → ℝ) (j : ℕ)
    (P : Set α) : Finset (Set α) :=
  (generation A density j).filter fun V => V ⊂ P

/-- The disjoint generations, smallest parents and overlap counts of the
halving and doubling construction. The last two fields identify and iterate
the generations strictly inside a given cube. -/
structure StoppingForest (A : Finset (Set α)) (density : Set α → ℝ) : Prop where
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
  overlap_add_count : ∀ P ∈ A, ∀ R ∈ A, R ⊆ P → ∀ y ∈ R,
    stoppingOverlap A density P y = stoppingOverlap A density R y +
      ((stops A density).filter fun S => R ⊆ S ∧ S ⊂ P).card
  label_le_iff_parent_subset : ∀ P ∈ A, ∀ R ∈ A, ∀ y ∈ P ∩ R,
    stoppingOverlap A density P y ≤ stoppingOverlap A density R y ↔
      stoppingParent A density P ⊆ stoppingParent A density R
  overlap_level : ∀ P ∈ A, ∀ j,
    stoppingParent A density P ∈ generation A density j → ∀ n : ℕ, 1 ≤ n →
      {y ∈ P | n ≤ stoppingOverlap A density P y} =
        ⋃ V ∈ generationInside A density (j + n) P, V
  generationInside_succ : ∀ P ∈ A, ∀ j,
    stoppingParent A density P ∈ generation A density j → ∀ n : ℕ, 1 ≤ n →
      generationInside A density (j + n + 1) P =
        (generationInside A density (j + n) P).biUnion (stoppingChildren A density)

/-- The density measured inside a cube. All applications give `P` positive
finite mass, so the real quotient is the usual one. -/
def setDensity [MeasurableSpace α] (ν : Measure α) (F P : Set α) : ℝ :=
  ν.real (F ∩ P) / ν.real P

/-- The contraction factor from the two strict density thresholds. -/
def κ : ℝ := 2 * Real.sqrt 2 / 3

-- The assertions use the stopping construction just defined.

/-- The stopping generations are disjoint, the parents are minimal, and the
generation count identifies the successive stops inside each cube. -/
def StoppingForestProperties : Prop :=
  ∀ (k : ℕ) (D : HalfOpenGrid k) (A : Finset (Box (Fin k))) (ν : Measure (Fin k → ℝ))
    [IsLocallyFiniteMeasure ν] (F : Set (Fin k → ℝ)), NullMeasurableSet F ν →
    (∀ P ∈ A, ∃ j, P ∈ D.cubes j) → (∀ P ∈ A, 0 < ν (cubeIco P)) →
    StoppingForest (A.image cubeIco) (setDensity ν F)

/-- The measure of points in at least `n` stops strictly inside a cube. -/
def StoppingOverlapTail : Prop :=
  ∀ (k : ℕ) (D : HalfOpenGrid k) (ν : Measure (Fin k → ℝ)) [IsLocallyFiniteMeasure ν]
    (F : Set (Fin k → ℝ)), NullMeasurableSet F ν →
    ∀ (A : Finset (Box (Fin k))), (∀ P ∈ A, ∃ j, P ∈ D.cubes j) →
    (∀ P ∈ A, 0 < ν (cubeIco P)) →
    ∀ P ∈ A, ∀ n : ℕ, 1 ≤ n →
      ν {y ∈ F ∩ cubeIco P | n ≤
        stoppingOverlap (A.image cubeIco) (setDensity ν F) (cubeIco P) y} ≤
        ENNReal.ofReal (κ ^ (n - 1)) *
          (ν (cubeIco P) * ν (F ∩ cubeIco P)) ^ (1 / 2 : ℝ)

end
end Zygmund.Specification.Density
