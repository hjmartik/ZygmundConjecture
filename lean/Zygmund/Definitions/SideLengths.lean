module

public import Zygmund.Definitions.Dyadic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Side-length patterns and dependent sides

A pattern prescribes strict inequalities on the indicated coordinates. When
coordinates are retained in order, a strictly increasing map records their positions.
-/

open scoped BigOperators

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- The positive real side lengths. -/
abbrev PositiveSide := Set.Ioi (0 : ℝ)

/-- A positive last side length for each tuple of positive free side lengths. -/
abbrev SideLengthMap (n : ℕ) := (Fin n → PositiveSide) → PositiveSide

/-- Each variable has a direction of monotonicity. -/
def SeparatelyMonotone {n : ℕ} (φ : SideLengthMap n) : Prop :=
  ∀ i, CoordinateMonotone φ i ∨ CoordinateAntitone φ i

/-- The side-length tuples with one dependent side. -/
def graphSideLengths {n : ℕ} (φ : SideLengthMap n) : Set (Fin (n + 1) → ℝ) :=
  Set.range fun s : Fin n → PositiveSide => Fin.snoc (fun a => (s a).1) (φ s).1

/-- The rectangles at every position with side lengths `(s, φ s)`. -/
def zygmundRectangles {n : ℕ} (d : Fin (n + 1) → ℕ) (φ : SideLengthMap n) :
    Set (Rectangle d) :=
  scaleRectangles (graphSideLengths φ)

/-- The dependent side length making the rectangle volume one. -/
def volumeOnePhiReal {n : ℕ} (d : Fin (n + 1) → ℕ) : SideLengthMap n :=
  fun s => ⟨(∏ i : Fin n, (s i : ℝ) ^ d i.castSucc) ^ (-(1 : ℝ) / (d (Fin.last n) : ℝ)),
    Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => pow_pos (s i).2 _) _⟩

/-- Every choice of `k + 1` coordinates has an excluded pattern. -/
def HasProjectionExclusions {m : ℕ} {α : Type*} [LT α]
    (V : Set (Fin m → α)) (k : ℕ) : Prop :=
  ∀ A : Finset (Fin m), A.card = k + 1 →
    ∃ P N : Set (Fin m), IsPatternOn (A : Set (Fin m)) P N ∧
      TuplesExclude V P N

/-- The two exclusions for the incomparable count with distinguished coordinates
`i, j`. The set `F` consists of all other coordinates. -/
def HasTwoCoordinateExclusions {m : ℕ} {α : Type*} [LT α]
    (V : Set (Fin m → α)) (i j : Fin m) : Prop :=
  let F : Set (Fin m) := {i, j}ᶜ
  TuplesExclude V F {i} ∧ TuplesExclude V F {j} ∧
    ∀ a ∈ F, ∃ P N : Set (Fin m), IsPatternOn {a}ᶜ P N ∧
      ((i ∈ P ∧ j ∈ N) ∨ (i ∈ N ∧ j ∈ P)) ∧ TuplesExclude V P N

/-- The same pattern, with its sole negative sign at `j`, is excluded on every
increasing choice of `l` coordinates. Reversing the two vectors reverses all signs. -/
def HasCommonExclusion {m l : ℕ} {α : Type*} [LT α] (V : Set (Fin m → α))
    (j : Fin l) : Prop :=
  ∀ e : Fin l ↪o Fin m,
    TuplesExclude V (e '' {j}ᶜ) {e j}

/-- The successive dependent sides satisfy `c₁ = φ(s)` and `cⱼ = χⱼ(cⱼ₋₁, t)`,
where `t` is the last free side. Lean index zero denotes `c₁`. -/
def successiveSide {k r : ℕ} {α : Type*} (hk : 0 < k)
    (φ : (Fin k → α) → α) (χ : Fin r → α → α → α)
    (s : Fin k → α) : (j : ℕ) → j < r → α
  | 0, _ => φ s
  | j + 1, h => χ ⟨j + 1, h⟩ (successiveSide hk φ χ s j (Nat.lt_of_succ_lt h))
      (s ⟨k - 1, Nat.pred_lt hk.ne'⟩)

/-- The free sides followed by the successive dependent sides. -/
def successiveSideLengths {k r : ℕ} {α : Type*} (hk : 0 < k)
    (φ : (Fin k → α) → α) (χ : Fin r → α → α → α) : Set (Fin (k + r) → α) :=
  Set.range fun s => Fin.append s (fun j : Fin r => successiveSide hk φ χ s j j.isLt)

/-- The order `(s₁,…,s_{k-1},c₁,…,cᵣ,t)` for the common excluded pattern. -/
def successiveSideLengthsLastFree {k r : ℕ} {α : Type*} (hk : 0 < k)
    (φ : (Fin k → α) → α) (χ : Fin r → α → α → α) : Set (Fin (k + r) → α) :=
  Set.range fun s : Fin k → α => fun i =>
    if hi : (i : ℕ) < k - 1 then s ⟨i, lt_of_lt_of_le hi (Nat.sub_le _ _)⟩
    else if hj : (i : ℕ) - (k - 1) < r then
      successiveSide hk φ χ s ((i : ℕ) - (k - 1)) hj
    else s ⟨k - 1, Nat.pred_lt hk.ne'⟩

/-- The family obtained by forgetting the positivity proofs on the side lengths. -/
def realSideLengths {m : ℕ} (S : Set (Fin m → PositiveSide)) : Set (Fin m → ℝ) :=
  (fun s i => (s i).1) '' S

/-- A free positive side adjoined in the last coordinate. -/
def adjoinSideLength {m : ℕ} (S : Set (Fin m → ℝ)) : Set (Fin (m + 1) → ℝ) :=
  {s | (fun i : Fin m => s i.castSucc) ∈ S ∧ 0 < s (Fin.last m)}

/-- Real tuples whose last `r` coordinates are linear forms in the first `k` coordinates. -/
def linearSideLengths {k r : ℕ} {α : Type*} [CommRing α] (a : Fin r → Fin k → α) :
    Set (Fin (k + r) → α) :=
  Set.range fun s : Fin k → α => Fin.append s (fun j => ∑ i, a j i * s i)

/-- Positive side lengths whose last `r` coordinates are monomials in the first `k` coordinates. -/
def monomialSideLengths {k r : ℕ} (a : Fin r → Fin k → ℝ) : Set (Fin (k + r) → ℝ) :=
  Set.range fun s : Fin k → PositiveSide =>
    Fin.append (fun i => (s i : ℝ)) (fun j => ∏ i, (s i : ℝ) ^ a j i)

/-- The number of dyadic generations used for rounding a positive side length. -/
def rounding (s : ℝ) : ℤ := ⌈Real.logb 2 s⌉ + 2

/-- The rounded family in a given product grid. -/
def roundedRectangles {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (S : Set (Fin m → ℝ)) : Set (Rectangle d) :=
  dyadicScaleRectangles D ((fun s i => rounding (s i)) '' S)

end

end Zygmund.Specification
