module
public import Zygmund.Specification.Main.DependentSides

public import Zygmund.Specification.DependentSides
public import Mathlib.Data.Fin.VecNotation

/-! # Sharpness and concrete families with dependent sides -/

open MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

/-- Lower bounds for every successive family, and for its extension by a free side. -/
structure SuccessiveSideSharpness : Prop where
  /-- The original family has strong growth `(p')^k` and needs at least
  `k - 1` logarithms. -/
  original : ∀ k r totalDim : ℕ, ∀ hk : 0 < k, 2 ≤ k → 1 ≤ r → ∃ c > (0 : ℝ),
    ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (φ : SideLengthMap k) (χ : Fin r → PositiveSide → PositiveSide → PositiveSide),
      let E := successiveRectangles d hk φ χ
      StrongGrowthLowerBound volume openRectangle E k c ∧
      EndpointPowerLowerBound volume openRectangle E ((k : ℝ) - 1)
  /-- The family with the independent side has the lower strong power
  `k + 1` and lower endpoint power `k`. -/
  independent : ∀ k r totalDim : ℕ, ∀ hk : 0 < k, 2 ≤ k → 1 ≤ r → ∃ c > (0 : ℝ),
    ∀ d : Fin (k + r + 1) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ (φ : SideLengthMap k) (χ : Fin r → PositiveSide → PositiveSide → PositiveSide),
      let E := scaleRectangles (d := d)
        (adjoinSideLength (realSideLengths (successiveSideLengths hk φ χ)))
      StrongGrowthLowerBound volume openRectangle E ((k : ℝ) + 1) c ∧
      EndpointPowerLowerBound volume openRectangle E k

/-- Every real monomial family, and every dyadic family of integer monomials,
has strong lower power `k` and endpoint lower power `k - 1`. -/
structure MonomialSideSharpness : Prop where
  /-- Positive real sides with real exponents. -/
  continuous : ∀ k r totalDim : ℕ, 1 ≤ k → 1 ≤ r → ∃ c > (0 : ℝ),
    ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ a : Fin r → Fin k → ℝ,
      let E := scaleRectangles (d := d) (monomialSideLengths a)
      StrongGrowthLowerBound volume openRectangle E k c ∧
      EndpointPowerLowerBound volume openRectangle E ((k : ℝ) - 1)
  /-- Dyadic sides with integer exponents in each product grid. -/
  dyadic : ∀ k r totalDim : ℕ, 1 ≤ k → 1 ≤ r → ∃ c > (0 : ℝ),
    ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ D : ∀ i, HalfOpenGrid (d i), ∀ a : Fin r → Fin k → ℤ,
      let E := dyadicScaleRectangles D (linearSideLengths a)
      StrongGrowthLowerBound volume rectangleIco E k c ∧
      EndpointPowerLowerBound volume rectangleIco E ((k : ℝ) - 1)

/-- With `k` dyadic sides and the remaining side lengths fixed at one,
the strong lower power is `k` even under every projection exclusion.
For one fixed side the same family has every full sign exclusion and the
lower weak endpoint power `k - 1`. -/
def FixedSideProjectionSharpness : Prop :=
  ∀ k r totalDim : ℕ, 1 ≤ k → 1 ≤ r → ∃ c > (0 : ℝ),
    ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
    ∀ D : ∀ i, HalfOpenGrid (d i),
      let V : Set (Fin (k + r) → ℤ) := linearSideLengths (fun _ _ => 0)
      let E := dyadicScaleRectangles D V
      HasDyadicProjectionExclusions E k ∧ StrongGrowthLowerBound volume rectangleIco E k c ∧
      (∀ P : Set (Fin (k + r)), SignedWeaklyIncomparable E P) ∧
      EndpointPowerLowerBound volume rectangleIco E ((k : ℝ) - 1)

/-- The four dyadic side exponents `(a,b,a+b,a+2b)` in the order for the
common exclusion, with the second free side last. -/
def soriaOrderedDyadicSideLengths : Set (Fin 4 → ℤ) :=
  (fun v : Fin 4 → ℤ => ![v 0, v 2, v 3, v 1]) '' soriaDyadicSideLengths

/-- The reciprocal-pair exponents for the family with sides `(s,s⁻¹,t,t⁻¹)`. -/
def reciprocalPairDyadicSideLengths : Set (Fin 4 → ℤ) :=
  Set.range fun st : ℤ × ℤ => ![st.1, -st.1, st.2, -st.2]

/-- Reciprocal pairs have a projection exclusion on every triple but need
two logarithms in the Lebesgue endpoint. -/
def ReciprocalPairEndpoint : Prop :=
  ∃ C > (0 : ℝ), ∀ D : ∀ _ : Fin 4, HalfOpenGrid 1,
    let E := dyadicScaleRectangles (d := fun _ : Fin 4 => 1) D reciprocalPairDyadicSideLengths
    ExcludesContainmentPattern E {0, 1} {2} ∧ ExcludesContainmentPattern E {0, 1} {3} ∧
    ExcludesContainmentPattern E {2, 3} {0} ∧ ExcludesContainmentPattern E {2, 3} {1} ∧
    HasDyadicProjectionExclusions E 2 ∧ EndpointEstimate volume rectangleIco E 2 C ∧
      EndpointPowerLowerBound volume rectangleIco E 2

/-- The monomials `st` and `(st)²` give the two dependent sides ordered together. -/
def orderedPairSideLengths : Set (Fin 4 → ℝ) :=
  monomialSideLengths (k := 2) (r := 2) ![![1,1], ![2,2]]

/-- The two dependent coordinates ordered together give `2T + 1` as the
incomparable label bound, the weighted weak endpoint at one logarithm, and
the matching Lebesgue lower endpoint. -/
structure OrderedCoordinatePairBounds : Prop where
  /-- Incomparable tuples are distinguished by their free labels. -/
  labels : ∀ (T : ℕ) (label : Fin 4 → ℝ → Fin (T + 1)),
    (∀ i, Monotone (label i)) →
    ∀ U : Finset (Fin 4 → Fin (T + 1)),
      (↑U : Set (Fin 4 → Fin (T + 1))) ⊆ (fun a i => label i (a i)) '' orderedPairSideLengths →
      IsAntichain (· ≤ ·) (↑U : Set (Fin 4 → Fin (T + 1))) →
      Set.InjOn (fun v : Fin 4 → Fin (T + 1) => (v 0, v 1)) ↑U ∧ U.card ≤ 2 * T + 1
  /-- The continuous endpoint and its Lebesgue lower bound. -/
  endpoint : ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ w : Point (fun _ : Fin 4 => 1) → ℝ, IsWeight w → ApBound s A w →
      let E := scaleRectangles (d := fun _ : Fin 4 => 1) orderedPairSideLengths
      EndpointEstimate (weightedMeasure w) openRectangle E 1 C ∧
      EndpointPowerLowerBound volume openRectangle E 1

/-- The side-length family `(s,t,u,stu,st²u³)`. -/
def threeFreeMonomialSideLengths : Set (Fin 5 → ℝ) :=
  monomialSideLengths (k := 3) (r := 2) ![![1,1,1], ![1,2,3]]

/-- The two five-block endpoint examples. The independent-side example has
power two, and the three-free monomial example has powers between two and
five halves. -/
def FiveSideEndpointExamples : Prop :=
  ∃ C > (0 : ℝ),
    let E := scaleRectangles (d := fun _ : Fin 5 => 1)
      (adjoinSideLength (monomialSideLengths (k := 2) (r := 2) ![![1,1], ![1,2]]))
    let F := scaleRectangles (d := fun _ : Fin 5 => 1) threeFreeMonomialSideLengths
    EndpointEstimate volume openRectangle E 2 C ∧ EndpointPowerLowerBound volume openRectangle E 2 ∧
    EndpointEstimate volume openRectangle F (5 / 2) C ∧ EndpointPowerLowerBound volume openRectangle F 2

/-- Sorting positive two-variable monomials by the ratio of exponents places
them in the order of successive nonnegative dependence. -/
structure PositiveMonomialOrder : Prop where
  /-- The exponents may be arranged in nondecreasing ratio order. -/
  order : ∀ r : ℕ, ∀ a b : Fin r → ℝ, (∀ j, 0 < a j) → (∀ j, 0 < b j) →
    ∃ e : Equiv.Perm (Fin r), Monotone (fun j => b (e j) / a (e j))
  /-- Two adjacent monomials in this order satisfy the stated formula and
  both derived exponents are nonnegative. -/
  identity : ∀ a b a' b' s t : ℝ, 0 < a → 0 < b → 0 < a' → 0 < b' →
    0 < s → 0 < t → b / a ≤ b' / a' →
      0 ≤ a' / a ∧ 0 ≤ a' * (b' / a' - b / a) ∧
      s ^ a' * t ^ b' = (s ^ a * t ^ b) ^ (a' / a) * t ^ (a' * (b' / a' - b / a))

/-- The three-free-side monomial illustration has two genuinely different
excluded patterns and no common single exceptional sign. -/
structure ThreeFreeMonomialPatterns : Prop where
  /-- The exclusions coming from `X = stu` and `Y = X²u/s`. -/
  exclusions :
    TuplesExclude threeFreeMonomialSideLengths {0, 1, 2} {3} ∧
    TuplesExclude threeFreeMonomialSideLengths {0, 4} {2, 3}
  /-- Both projected triples of input sides attain all positive values. -/
  freeProjectedInputs : ∀ s t u : PositiveSide,
    (∃ z ∈ threeFreeMonomialSideLengths, z 0 = s ∧ z 1 = t ∧ z 2 = u) ∧
    (∃ z ∈ threeFreeMonomialSideLengths, z 0 = s ∧ z 2 = t ∧ z 3 = u)
  /-- For each four-coordinate projection these are the only excluded strict
  patterns, up to reversing the ordered pair. -/
  onlyExclusions : ∀ P N : Set (Fin 5),
    (IsPatternOn {0, 1, 2, 3} P N →
      (TuplesExclude threeFreeMonomialSideLengths P N ↔ P = {0, 1, 2} ∨ P = {3})) ∧
    (IsPatternOn {0, 2, 3, 4} P N →
      (TuplesExclude threeFreeMonomialSideLengths P N ↔ P = {0, 4} ∨ P = {2, 3}))
  /-- Fixing `X` and one free side leaves `Y` variable. -/
  variableLast : ∀ i : Fin 3,
    ∃ u ∈ threeFreeMonomialSideLengths, ∃ v ∈ threeFreeMonomialSideLengths,
      u (Fin.castAdd 2 i) = v (Fin.castAdd 2 i) ∧ u 3 = v 3 ∧ u 4 ≠ v 4
  /-- No reordering gives a common exclusion with one exceptional sign. -/
  noCommon : ∀ e : Equiv.Perm (Fin 5), ∀ j : Fin 4,
    ¬ HasCommonExclusion ((fun (s : Fin 5 → ℝ) i => s (e i)) '' threeFreeMonomialSideLengths) j

/-- Fixing the remaining sides at one also witnesses the strong lower bound
within the continuous projection class. -/
def ContinuousFixedSideProjectionSharpness : Prop :=
  ∀ k r totalDim : ℕ, 1 ≤ k → 1 ≤ r → ∃ c > (0 : ℝ),
    ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
      let S : Set (Fin (k + r) → ℝ) := freeDyadicSideLengths (fun _ _ => ⟨1, zero_lt_one⟩)
      HasProjectionExclusions S k ∧
        StrongGrowthLowerBound volume openRectangle (scaleRectangles (d := d) S) k c

/-- The successive functions in the original four-side monomial example
yield the two side lengths `(st)^(1/2)` and `(st²)^(1/3)`. -/
def OriginalSoriaSideLengths : Prop :=
  ∀ s t : ℝ, 0 < s → 0 < t →
    ((s * t) ^ (1 / 2 : ℝ)) ^ (2 / 3 : ℝ) * t ^ (1 / 3 : ℝ) =
      (s * t ^ (2 : ℕ)) ^ (1 / 3 : ℝ)

/-- Freeing the fourth side gives endpoint power two for the cited
counterexample family with two monotone dependent sides. -/
def SoriaCounterexampleUpper : Prop :=
  ∃ C > (0 : ℝ), ∀ f g : PositiveSide → PositiveSide, Monotone f → Monotone g →
    let S : Set (Fin 4 → ℝ) :=
      Set.range fun (st : PositiveSide × PositiveSide) =>
        let s : ℝ := st.1
        let t : ℝ := st.2
        ![s, t, t * Real.exp t * (f st.1 : ℝ), t * Real.exp t * (g st.1 : ℝ)]
    EndpointEstimate volume openRectangle (scaleRectangles (d := fun _ : Fin 4 => 1) S) 2 C

end

end Zygmund.Specification
