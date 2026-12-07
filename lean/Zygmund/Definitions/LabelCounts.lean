module

public import Zygmund.Definitions.Dyadic
public import Mathlib.Data.Finset.Image
public import Mathlib.Order.Antichain

/-!
# Dyadic label counts

A label is an integer from 0 through the budget `T`. For a real nonnegative
budget, the available integers are those from 0 through its natural floor.
Each finite family is viewed as a set, and each label vector is counted once.
-/

open scoped Classical

@[expose] public section

namespace Zygmund.Specification.LabelCounts

variable {m : ℕ} {d : Fin m → ℕ}

noncomputable section

/-- The label vector `r(I) = (r₁(I¹), …, r_m(I^m))`. -/
def labelVector {T : ℕ} (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1))
    (I : Rectangle d) : Fin m → Fin (T + 1) :=
  fun i => r i (I i)

/-- The set of label vectors `V = {r(I) : I ∈ H}`. Several rectangles may give one
vector. -/
def labelImage {T : ℕ} (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1))
    (H : Finset (Rectangle d)) : Finset (Fin m → Fin (T + 1)) :=
  H.image (labelVector r)

/-- A finite set `A ⊆ {0, …, T}^m` is incomparable (an antichain) when no distinct
`u, v ∈ A` satisfy `u ≤ v` coordinatewise. -/
def IsIncomparable {T : ℕ} (A : Finset (Fin m → Fin (T + 1))) : Prop :=
  IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1)))

/-- The ambient width of `V ⊆ {0, …, T}^m`: the largest cardinality of an incomparable
subset `A ⊆ V`. -/
noncomputable def ambientWidth {T : ℕ} (V : Finset (Fin m → Fin (T + 1))) : ℕ :=
  sSup {n | ∃ A : Finset (Fin m → Fin (T + 1)), A ⊆ V ∧ IsIncomparable A ∧ A.card = n}

/-- A finite family `H` of rectangles is pairwise intersecting when every pair of members
intersects in the half-open convention (`rectangleIco`). -/
def PairwiseIntersecting (H : Finset (Rectangle d)) : Prop :=
  ∀ I ∈ H, ∀ J ∈ H, RectanglesIntersect I J

/-- The finite set `ℋⁱ = {Iⁱ : I ∈ H}` of `i`-th coordinate cubes of `H`. -/
noncomputable def coordCubes (H : Finset (Rectangle d)) (i : Fin m) :
    Finset (BoxIntegral.Box (Fin (d i))) :=
  H.image (fun I => I i)

/-- A `T`-labelling on a finite pairwise intersecting subfamily `H ⊆ E`. In each coordinate,
the map `r i` assigns a label in `{0, …, T}` to the cubes of `ℋⁱ`, nondecreasing
under half-open cube inclusion. -/
def AdmissiblePairwiseLabels (E : Set (Rectangle d)) (T : ℕ)
    (H : Finset (Rectangle d))
    (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)) : Prop :=
  (H : Set (Rectangle d)) ⊆ E ∧ PairwiseIntersecting H ∧
    ∀ i, ∀ Q ∈ coordCubes H i, ∀ Q' ∈ coordCubes H i,
      cubeIco Q ⊆ cubeIco Q' → r i Q ≤ r i Q'

/-- The distinct-label count `N_E(T)` over finite pairwise intersecting subfamilies `H ⊆ E`
and admissible `T`-labellings `r`. -/
noncomputable def pairwiseDistinctCount (E : Set (Rectangle d)) (T : ℕ) : ℕ :=
  sSup {n | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
    (labelImage r H).card = n}

/-- The width count `W_E(T)` over finite pairwise intersecting subfamilies `H ⊆ E`
and admissible `T`-labellings `r`. -/
noncomputable def pairwiseWidthCount (E : Set (Rectangle d)) (T : ℕ) : ℕ :=
  sSup {n | ∃ H r, AdmissiblePairwiseLabels E T H r ∧
    ambientWidth (labelImage r H) = n}

end

end Zygmund.Specification.LabelCounts
