module

public import Zygmund.Specification.Monotone
public import Zygmund.Definitions.LabelCounts
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Data.Fin.VecNotation

/-! # Label counts for dependent sides -/

open MeasureTheory
open scoped BigOperators Classical ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- Every choice of `k + 1` coordinates has an excluded containment pattern. -/
def HasDyadicProjectionExclusions {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) (k : ℕ) : Prop :=
  ∀ A : Finset (Fin m), A.card = k + 1 →
    ∃ P N : Set (Fin m), IsPatternOn (A : Set (Fin m)) P N ∧ ExcludesContainmentPattern E P N

/-- The two exclusions in a dyadic family for the incomparable count with
distinguished coordinates `i, j`. -/
def HasTwoContainmentExclusions {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) (i j : Fin m) : Prop :=
  let F : Set (Fin m) := {i, j}ᶜ
  ExcludesContainmentPattern E F {i} ∧ ExcludesContainmentPattern E F {j} ∧
    ∀ a ∈ F, ∃ P N : Set (Fin m), IsPatternOn {a}ᶜ P N ∧
      ((i ∈ P ∧ j ∈ N) ∨ (i ∈ N ∧ j ∈ P)) ∧ ExcludesContainmentPattern E P N

/-- The same containment pattern is excluded on every increasing choice of coordinates,
with its sole negative sign at `j`. -/
def HasCommonContainmentExclusion {m l : ℕ} {d : Fin m → ℕ} (E : Set (Rectangle d))
    (j : Fin l) : Prop :=
  ∀ e : Fin l ↪o Fin m, ExcludesContainmentPattern E (e '' {j}ᶜ) {e j}

/-- The Sauer–Shelah bound from one exclusion on every `k + 1` coordinates,
both for subsets of the label box and for the distinct-label count of a dyadic family. -/
structure ProjectionLabelCount : Prop where
  /-- The binomial bound for vectors in the label box. -/
  vectors : ∀ m k T : ℕ, 1 ≤ m → k ≤ m →
    ∀ V : Finset (Fin m → Fin (T + 1)), (k < m → HasProjectionExclusions (V : Set (Fin m → Fin (T + 1))) k) →
      V.card ≤ ∑ j ∈ Finset.range (k + 1), m.choose j * T ^ j
  /-- The same bound for the maximum count over dyadic labellings. -/
  dyadic : ∀ m k T : ℕ, 1 ≤ m → k ≤ m →
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∀ D : ∀ i, HalfOpenGrid (d i),
    ∀ E ⊆ halfOpenGridRectangles D, (k < m → HasDyadicProjectionExclusions E k) →
      LabelCounts.pairwiseDistinctCount E T ≤ ∑ j ∈ Finset.range (k + 1), m.choose j * T ^ j
  /-- The binomial bound is at most a dimension constant times `(T + 1)^k`. -/
  power : ∀ m : ℕ, 1 ≤ m → ∃ C > (0 : ℝ), ∀ k T : ℕ, k ≤ m →
    ((∑ j ∈ Finset.range (k + 1), m.choose j * T ^ j : ℕ) : ℝ) ≤ C * (T + 1 : ℝ) ^ k

/-- The two distinguished-coordinate exclusions bound the width of the label box
and the maximum incomparable label count by a constant times `(T + 1)^(m - 5/2)`. -/
def TwoCoordinateLabelCount : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ C > (0 : ℝ), ∀ T : ℕ, ∀ i j : Fin m, i ≠ j →
    (∀ V : Set (Fin m → Fin (T + 1)), HasTwoCoordinateExclusions V i j →
      ∀ A : Finset (Fin m → Fin (T + 1)), (↑A : Set (Fin m → Fin (T + 1))) ⊆ V →
        IsAntichain (· ≤ ·) (↑A : Set (Fin m → Fin (T + 1))) →
          (A.card : ℝ) ≤ C * (T + 1 : ℝ) ^ ((m : ℝ) - 5 / 2)) ∧
    (∀ d : Fin m → ℕ, (∀ a, 0 < d a) → ∀ D : ∀ a, HalfOpenGrid (d a),
      ∀ E ⊆ halfOpenGridRectangles D, HasTwoContainmentExclusions E i j →
        (LabelCounts.pairwiseWidthCount E T : ℝ) ≤ C * (T + 1 : ℝ) ^ ((m : ℝ) - 5 / 2))

/-- Exclusions on all sets of `k + 1` coordinates give strong power `k`
for dyadic families. This includes the full-grid bound at `k = m`. -/
def DyadicProjectionStrong : Prop :=
  ∀ m totalDim k : ℕ, 2 ≤ m → 1 ≤ k → k ≤ m → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ E ⊆ halfOpenGridRectangles D,
    (k < m → HasDyadicProjectionExclusions E k) →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      StrongEstimate (weightedMeasure w) rectangleIco E k C

/-- The two distinguished-coordinate exclusions give endpoint power `m - 5/2`. -/
def DyadicTwoCoordinateEndpoint : Prop :=
  ∀ m totalDim : ℕ, 4 ≤ m → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ E ⊆ halfOpenGridRectangles D,
    (∃ i j, i ≠ j ∧ HasTwoContainmentExclusions E i j) →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      EndpointEstimate (weightedMeasure w) rectangleIco E ((m : ℝ) - 5 / 2) C

/-- The same exclusions also give a distinct-label bound and strong power `m - 2`
because each choice of `m - 1` coordinates has an excluded pattern. -/
def TwoCoordinateDyadicProjection : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ d : Fin m → ℕ, ∀ E : Set (Rectangle d),
    ∀ i j : Fin m, i ≠ j → HasTwoContainmentExclusions E i j →
      HasDyadicProjectionExclusions E (m - 2)

/-- A single exceptional sign common to the ordered coordinate subsets gives
the two exclusions for adjacent distinguished coordinates and the width bound. -/
structure CommonPatternLabelCount : Prop where
  /-- The adjacent distinguished positions in a real side-length family. -/
  vectors : ∀ n : ℕ, 2 ≤ n → ∀ V : Set (Fin (n + 2) → ℝ), ∀ j : Fin (n + 1),
    HasCommonExclusion V j → HasTwoCoordinateExclusions V j.castSucc j.succ
  /-- The width bound for subsets of the label box. -/
  labels : ∀ n : ℕ, 2 ≤ n → ∃ C > (0 : ℝ), ∀ T : ℕ,
    ∀ (V : Set (Fin (n + 2) → Fin (T + 1))) (j : Fin (n + 1)), HasCommonExclusion V j →
    ∀ A : Finset (Fin (n + 2) → Fin (T + 1)),
      (↑A : Set (Fin (n + 2) → Fin (T + 1))) ⊆ V →
      IsAntichain (· ≤ ·) (↑A : Set (Fin (n + 2) → Fin (T + 1))) →
        (A.card : ℝ) ≤ C * (T + 1 : ℝ) ^ ((n : ℝ) - 1 / 2)
  /-- The width bound for dyadic label counts. -/
  dyadic : ∀ n : ℕ, 2 ≤ n → ∃ C > (0 : ℝ), ∀ T : ℕ,
    ∀ d : Fin (n + 2) → ℕ, (∀ a, 0 < d a) → ∀ D : ∀ a, HalfOpenGrid (d a),
    ∀ E ⊆ halfOpenGridRectangles D, ∀ j : Fin (n + 1), HasCommonContainmentExclusion E j →
      (LabelCounts.pairwiseWidthCount E T : ℝ) ≤ C * (T + 1 : ℝ) ^ ((n : ℝ) - 1 / 2)

/-- In the order with `t` last, every `k + 1` coordinates exclude an increase
in all selected sides except the penultimate one, which decreases. -/
structure SuccessiveSideExclusions : Prop where
  /-- The exclusion for positively valued lengths. -/
  continuous : ∀ k r : ℕ, ∀ hk : 0 < k, 2 ≤ k → 1 ≤ r →
    ∀ (φ : SideLengthMap k) (χ : Fin r → PositiveSide → PositiveSide → PositiveSide),
    Monotone φ → (∀ j : Fin r, 0 < j.val → Monotone (Function.uncurry (χ j))) →
      HasCommonExclusion (l := k + 1) (successiveSideLengthsLastFree hk φ χ) ⟨k - 1, by omega⟩
  /-- The exclusion for dyadic families, whose recurrence is in integer exponents. -/
  dyadic : ∀ k r : ℕ, ∀ hk : 0 < k, 2 ≤ k → 1 ≤ r →
    ∀ (φ : (Fin k → ℤ) → ℤ) (χ : Fin r → ℤ → ℤ → ℤ),
    Monotone φ → (∀ j : Fin r, 0 < j.val → Monotone (Function.uncurry (χ j))) →
    ∀ d : Fin (k + r) → ℕ, (∀ a, 0 < d a) → ∀ D : ∀ a, HalfOpenGrid (d a),
      HasCommonContainmentExclusion (l := k + 1) (dyadicScaleRectangles D
        (successiveSideLengthsLastFree hk φ χ)) ⟨k - 1, by omega⟩

/-- Linear relations in the logarithms give the projection exclusions for
monomial sides and the two-coordinate exclusions for two nonnegative monomials. -/
structure MonomialExclusions : Prop where
  /-- Any `k + 1` coordinate linear forms have an excluded sign pattern. -/
  projections : ∀ k r : ℕ, 1 ≤ k → 1 ≤ r → ∀ a : Fin r → Fin k → ℝ,
    HasProjectionExclusions (linearSideLengths a) k
  /-- The two dependent coordinates with all coefficients nonnegative. -/
  twoCoordinates : ∀ k : ℕ, 2 ≤ k → ∀ a : Fin 2 → Fin k → ℝ, (∀ j i, 0 ≤ a j i) →
    HasTwoCoordinateExclusions (linearSideLengths a)
      (Fin.natAdd k (0 : Fin 2)) (Fin.natAdd k (1 : Fin 2))

/-- The side exponents of `(s,t,st,st²)` in the natural order. -/
def soriaDyadicSideLengths : Set (Fin 4 → ℤ) :=
  Set.range fun st : ℤ × ℤ => ![st.1, st.2, st.1 + st.2, st.1 + 2 * st.2]

/-- The standard dyadic `(s,t,st,st²)` family has at least `N³` incomparable
labels at budget `N² - 1`. -/
def SoriaCountLowerBound : Prop :=
  ∀ D : Fin 4 → HalfOpenGrid 1, (∀ i, (D i).cubes = shiftedCubes (fun _ => 0)) →
    let E := dyadicScaleRectangles (d := fun _ : Fin 4 => 1) D soriaDyadicSideLengths
    (∀ N : ℕ, 2 ≤ N → N ^ 3 ≤ LabelCounts.pairwiseWidthCount E (N ^ 2 - 1)) ∧
    (∀ α B : ℝ, 0 < B → (∀ T : ℕ,
      (LabelCounts.pairwiseWidthCount E T : ℝ) ≤ B * (T + 1 : ℝ) ^ α) → (3 / 2 : ℝ) ≤ α)

end

end Zygmund.Specification
