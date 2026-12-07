module

public import Zygmund.Specification.Lacunary
public import Zygmund.Definitions.SideLengths
public import Zygmund.Definitions.LabelCounts

/-! # The lacunary count and the corner test -/

open MeasureTheory
open scoped BigOperators Classical ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- The logarithmic side-length tuples of the continuous lacunary family. -/
def lacunaryLogScales : Set (Fin 3 → ℝ) :=
  {v | ∃ s > (0 : ℝ), ∃ j : ℕ, 1 ≤ j ∧ v = lacunaryScaleTuple (Real.logb 2 s) (j : ℤ)}

/-- The lacunary side tuples are the exponentials of the permitted log tuples and all
have volume one. -/
def LacunarySideLengthGeometry : Prop :=
  (fun (v : Fin 3 → ℝ) i => (2 : ℝ) ^ v i) '' lacunaryLogScales = lacunarySides ∧
  (∀ R ∈ lacunaryFamily, volume (openRectangle R) = 1)

/-- The finite coordinate groups admit separating points that avoid the group values.
A component of the complement can meet at most one group in each coordinate. -/
def FiniteCoordinateSeparators : Prop :=
  ∀ T : ℕ, ∀ S : Fin 3 → Fin (T + 1) → Finset ℝ,
    (∀ i,
      (∀ j k, j < k → ∀ a ∈ S i j, ∀ b ∈ S i k, a < b) ∨
      (∀ j k, j < k → ∀ a ∈ S i j, ∀ b ∈ S i k, b < a)) →
    ∃ Y : Finset ℝ, Y.card ≤ 3 * (T + 1) ∧
      (∀ i j, Disjoint Y (S i j)) ∧
      (∀ i j k, j < k → ∀ a ∈ S i j, ∀ b ∈ S i k,
        ∃ y ∈ Y, min a b < y ∧ y < max a b)

/-- The marks in each interval with between `2^q` and `2^(q+1) - 1` marks
include one whose index in the ordered list is a multiple of `2^q`.
The other marks in that interval are within `2^(q+1) - 1` indices of it. -/
structure LacunaryWindowSelection : Prop where
  /-- A marked index hitting each interval in the group. -/
  hitting : ∀ n q : ℕ, ∀ y : Fin n ↪o ℝ, ∀ a b : ℝ,
    let hits := Finset.univ.filter (fun j : Fin n => y j ∈ Set.Ioo a b)
    2 ^ q ≤ hits.card → hits.card < 2 ^ (q + 1) →
      ∃ h ∈ hits, 2 ^ q ∣ (h.val + 1)
  /-- The range of the other marked indices in a hit interval. -/
  nearby : ∀ n q : ℕ, ∀ y : Fin n ↪o ℝ, ∀ a b : ℝ,
    let hits := Finset.univ.filter (fun j : Fin n => y j ∈ Set.Ioo a b)
    hits.card < 2 ^ (q + 1) → ∀ h ∈ hits, ∀ j ∈ hits,
      (j.val : ℤ) - (h.val : ℤ) < (2 : ℤ) ^ (q + 1) ∧
      (h.val : ℤ) - (j.val : ℤ) < (2 : ℤ) ^ (q + 1)

/-- On either side of the separator and on either side of the half-gap threshold,
two of the left endpoint, centre and right endpoint are at distances between
half and twice the gap parameter. -/
def LacunaryDistanceCases : Prop :=
  ∀ t δ : ℝ, 0 < δ →
    ((0 < t ∧ t < δ / 2) → -δ < t - δ ∧ t - δ < -δ / 2 ∧
      δ < t + δ ∧ t + δ < 3 * δ / 2) ∧
    ((δ / 2 ≤ t ∧ t < δ) → δ / 2 ≤ t ∧ t < δ ∧
      3 * δ / 2 ≤ t + δ ∧ t + δ < 2 * δ) ∧
    ((-δ / 2 < t ∧ t < 0) → δ / 2 < t + δ ∧ t + δ < δ ∧
      -(3 * δ / 2) < t - δ ∧ t - δ < -δ) ∧
    ((-δ < t ∧ t ≤ -δ / 2) → -δ < t ∧ t ≤ -δ / 2 ∧
      -2 * δ < t - δ ∧ t - δ ≤ -(3 * δ / 2))

/-- The number of strict crossings of a fixed distance is at most seven when
the gaps are dyadic and the points are ordered first by gap, then by centre. -/
def LacunaryDistanceCrossings : Prop :=
  ∀ M : ℕ, ∀ k : Fin (M + 1) → ℤ, Monotone k →
    ∀ center : Fin (M + 1) → ℝ,
    (∀ b c, b ≤ c → k b = k c → center b ≤ center c) →
    ∀ y offset distance : ℝ, 0 < distance →
    (let displacement := fun b => center b + offset * (2 : ℝ) ^ k b - y
     (∀ b, 0 < displacement b) ∨ (∀ b, displacement b < 0)) →
    (∀ b, (2 : ℝ) ^ k b / 2 ≤ |center b + offset * (2 : ℝ) ^ k b - y| ∧
      |center b + offset * (2 : ℝ) ^ k b - y| ≤ 2 * (2 : ℝ) ^ k b) →
    let r := fun b => |center b + offset * (2 : ℝ) ^ k b - y|
    (Finset.univ.filter fun b : Fin M =>
      (r b.castSucc - distance) * (r b.succ - distance) < 0).card ≤ 7

/-- At scale class `q`, at most a constant multiple of `2^q` incomparable
cells cross a fixed qualifying mark. Here `label` gives ordered coordinate
groups, and the marked set separates different attained groups. -/
def LacunaryLocalCellCount : Prop :=
  ∃ C : ℕ, ∀ T q : ℕ, ∀ U : Finset (ℝ × ℤ),
    ∀ label : Fin 3 → ℝ → Fin (T + 1), (∀ i, Monotone (label i)) →
    let v := fun a : ℝ × ℤ => lacunaryScaleTuple a.1 a.2
    let lab := fun a i => label i (v a i)
    let positions := fun (a : ℝ × ℤ) (i : Fin 3) => if i = 2 then a.1 else v a i
    Set.InjOn lab (↑U : Set (ℝ × ℤ)) → IsAntichain (· ≤ ·) (lab '' (↑U : Set (ℝ × ℤ))) →
    ∀ (Y : Finset ℝ) (y₀ : ℝ), y₀ ∈ Y →
    (∀ a ∈ U, ∀ i, positions a i ∉ Y) →
    (∀ a ∈ U, ∀ b ∈ U, ∀ i, lab a i ≠ lab b i →
      ∃ y ∈ Y, min (positions a i) (positions b i) < y ∧ y < max (positions a i) (positions b i)) →
    (∀ a ∈ U,
      let J := Set.Ioo (a.1 - (2 : ℝ) ^ a.2) (a.1 + (2 : ℝ) ^ a.2)
      let number := (Y.filter fun y => y ∈ J).card
      y₀ ∈ J ∧ 2 ^ q ≤ number ∧ number < 2 ^ (q + 1)) →
    U.card ≤ C * 2 ^ q

/-- On finite sets, a nondecreasing coordinate labelling is realized, up to the
ordering of its attained labels, by an ordered interval partition. -/
def MonotoneLabelsToIntervalCells : Prop :=
  ∀ T : ℕ, ∀ V : Finset ℝ, ∀ label : ℝ → Fin (T + 1), MonotoneOn label (V : Set ℝ) →
    ∃ I : Fin (T + 1) → Set ℝ, OrderedIntervalPartition I ∧
      ∀ x ∈ V, ∀ y ∈ V, ∀ j k, x ∈ I j → y ∈ I k → (j ≤ k ↔ label x ≤ label y)

/-- Rounded lacunary families have incomparable count bounded by a constant
times `(T + 1) log(e + T)`. -/
def LacunaryRoundedWidth : Prop :=
  ∃ C > (0 : ℝ), ∀ D : ∀ _ : Fin 3, HalfOpenGrid 1, ∀ T : ℕ,
    (LabelCounts.pairwiseWidthCount
      (roundedRectangles (d := fun _ : Fin 3 => 1) D lacunarySides) T : ℝ) ≤
      C * (T + 1) * Real.log (Real.exp 1 + T)

/-- The upper bound on every rounded lacunary family before the continuous transfer. -/
def LacunaryDyadicEndpoint : Prop :=
  ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
  ∀ D : ∀ _ : Fin 3, HalfOpenGrid 1,
  ∀ w : Point (fun _ : Fin 3 => 1) → ℝ, IsWeight w → ApBound s A w →
    WeakEndpoint (weightedMeasure w) rectangleIco
      (roundedRectangles (d := fun _ : Fin 3 => 1) D lacunarySides) iteratedLogGrowth C

/-- On the nonnegative axis the iterated-log endpoint integrand is
nondecreasing and doubling. -/
def IteratedLogDoubling : Prop :=
  MonotoneOn iteratedLogGrowth (Set.Ici 0) ∧
    ∃ D > (0 : ℝ), ∀ t > (0 : ℝ), iteratedLogGrowth (2 * t) ≤ D * iteratedLogGrowth t

/-- The small cube used for the Lebesgue sharpness test. -/
def lacunaryTestCube (N : ℕ) : Set (Point (fun _ : Fin 3 => 1)) :=
  {x | ∀ i, 0 < x i ∧ x i < ((2 : ℝ) ^ N)⁻¹}

/-- The disjoint corners from the integer log-side family yield the indicated
Lebesgue lower bound at the test threshold `2^(-3N-1)`. -/
def LacunaryCornerTest : Prop :=
  ∀ N : ℕ, 16 ≤ N →
    ((((N / 4 + 1) * Nat.log 2 (N / 4)) : ℕ) : ℝ≥0∞) / 8 ≤
      volume {x | ((2 : ℝ≥0∞) ^ (3 * N + 1))⁻¹ <
        setAverageMaximal volume openRectangle lacunaryFamily
          ((lacunaryTestCube N).indicator fun _ => 1) x}

/-- Allowing every positive ratio parametrizes the volume-one rectangles
in three one-dimensional blocks. -/
def fullVolumeOneSideLengths : Set (Fin 3 → ℝ) :=
  {l | ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ l = ![r * s, s / r, (s ^ 2)⁻¹]}

/-- The unrestricted volume-one family has sharp Lebesgue endpoint power two. -/
def FullVolumeOneBenchmark : Prop :=
  let E := scaleRectangles (d := fun _ : Fin 3 => 1) fullVolumeOneSideLengths
  (∀ R : Rectangle (fun _ : Fin 3 => 1), R ∈ E ↔ volume (openRectangle R) = 1) ∧
  (∃ C > (0 : ℝ), EndpointEstimate volume openRectangle E 2 C) ∧
  (∀ α C : ℝ, 0 ≤ α → 0 < C → EndpointEstimate volume openRectangle E α C → 2 ≤ α)

end

end Zygmund.Specification
