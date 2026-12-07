module

public import Zygmund.Specification.DependentSideExamples
public import Zygmund.Specification.Lacunary
public import Zygmund.Specification.Monotone
public import Zygmund.Specification.SignedDyadic
public import Zygmund.Specification.Slicing
public import Zygmund.Specification.WeaklyIncomparable

/-!
# Maximal estimates and sharpness for rectangle families

The weighted estimates use the same measure for averages, norms, level sets and sparseness.
The dyadic singleton-sign endpoints require a uniform rectangular weight bound on the
complementary slices. Their continuous counterpart also requires doubling on the rectangle
family. The other weighted upper bounds use a rectangular weight on the whole space.
The sharpness assertions use Lebesgue measure.
-/

open MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.Statements
open _root_.Zygmund.Specification
noncomputable section

/-- The Zygmund conjecture for a side-length map nondecreasing in each variable.
With `m = n + 1` factors, the weighted endpoint power is `m - 2`, sharp for
Lebesgue measure for every such map. -/
structure ZygmundConjecture : Prop where
  endpoint : ∀ n N : ℕ, 2 ≤ n → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ φ : SideLengthMap n, (∀ i, CoordinateMonotone φ i) →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      EndpointEstimate (weightedMeasure w) openRectangle (zygmundRectangles d φ) (n - 1 : ℕ) C
  sharpness : ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ φ : SideLengthMap n, (∀ i, CoordinateMonotone φ i) →
      EndpointPowerLowerBound volume openRectangle (zygmundRectangles d φ) (n - 1 : ℕ)

/-- Weakly incomparable families have strong power `m - 1`. For families that
are also sparse for the density, the overlap has moment and exponential bounds. -/
structure ReyMaximalAndSparseOverlap : Prop where
  maximal : WeightedWeaklyIncomparableMaximal
  overlap : WeaklyIncomparableOverlap

/-- Dyadic endpoint with the last coordinate as the negative singleton. -/
def DyadicZygmundEndpoint : Prop :=
  ∀ n N : ℕ, 2 ≤ n → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    SignedWeaklyIncomparable E ({Fin.last n}ᶜ) →
    ∀ w : Point d → ℝ, IsWeight w → SliceApBoundAt (Fin.last n) s A w →
      EndpointEstimate (weightedMeasure w) rectangleIco E (n - 1 : ℕ) C

/-- Dyadic endpoint when either sign occurs in a single coordinate. The slice
weight hypothesis is imposed off that same coordinate. -/
def SingletonSignDyadicEndpoint : Prop := SingletonSignedEndpoint

/-- All sign patterns give the strong estimate, and mixed signs improve the endpoint.
The volume-one family gives the obstruction for ordinary weak incomparability.
`SignedClassSharpPowers` gives the sharp exponents for each fixed choice of signs. -/
structure SignedDyadicMaximalBounds : Prop where
  strong : ∀ m N : ℕ, 2 ≤ m → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ P : Set (Fin m), SignedWeaklyIncomparable E P →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      StrongEstimate (weightedMeasure w) rectangleIco E (m - 1 : ℕ) C
  mixedEndpoint : WeightedMixedSignDyadicEndpoint
  ordinaryObstruction : ∀ m : ℕ, 2 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    Incomparable (volumeOneDyadicRectangles d) ∧
      EndpointPowerLowerBound volume rectangleIco (volumeOneDyadicRectangles d) (m - 1 : ℕ)

/-- Every separately monotone graph has sharp strong power `m - 1`. If a variable
is nondecreasing, the endpoint power `m - 2` is sharp for each graph. In the
all-nonincreasing class the volume-one graph requires endpoint power `m - 1`. -/
structure SeparatelyMonotoneMaximalBounds : Prop where
  upper : WeightedMonotoneBounds
  nonincreasingEndpoint : WeightedNonincreasingEndpoint
  strongSharp : ∀ n N : ℕ, 2 ≤ n → ∃ c > (0 : ℝ), ∀ d : Fin (n + 1) → ℕ,
    (∀ i, 0 < d i) → ∑ i, d i = N → ∀ φ : SideLengthMap n, SeparatelyMonotone φ →
      StrongGrowthLowerBound volume openRectangle (zygmundRectangles d φ) n c
  endpointSharp : ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ φ : SideLengthMap n, SeparatelyMonotone φ → (∃ i, CoordinateMonotone φ i) →
      EndpointPowerLowerBound volume openRectangle (zygmundRectangles d φ) (n - 1 : ℕ)
  volumeOne : ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    (∀ i, CoordinateAntitone (volumeOnePhiReal d) i) ∧
    (∀ R : Rectangle d, R ∈ zygmundRectangles d (volumeOnePhiReal d) ↔
      R ∈ cubeRectangles d ∧ volume (openRectangle R) = 1) ∧
    EndpointPowerLowerBound volume openRectangle (zygmundRectangles d (volumeOnePhiReal d)) n

/-- The counting principle. Width controls the modular inequality, and the
distinct-label count controls the strong norm. The reverse norm bound is
for families containing every dyadic rectangle at the selected scales. -/
structure MaximalCountingPrinciple : Prop where
  upper : ∀ m N : ℕ, 2 ≤ m → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      let μ := weightedMeasure w
      WeakEndpoint μ rectangleIco E (fun t => t * widthCount E (Real.log (Real.exp 1 + t))) C ∧
      ∀ p : ℝ, 1 < p →
        maximalOpNorm μ rectangleIco E p ≤ ENNReal.ofReal C * (distinctCount E (p / (p - 1)) : ℝ≥0∞)
  lower : ∀ m N : ℕ, 2 ≤ m → ∃ c > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ)) (p : ℝ), 1 < p →
      let E := dyadicScaleRectangles D Γ
      ENNReal.ofReal c * (distinctCount E (p / (p - 1)) : ℝ≥0∞) ≤ maximalOpNorm volume rectangleIco E p

/-- Successive monotone dependence, an independent side, and real monomial
relations with `k` free sides. In the monomial norm comparison the upper
constant is uniform in the coefficients. Each individual family gives the lower bound. -/
structure DependentSideMaximalBounds : Prop where
  successive : SuccessiveSideMaximalBounds
  successiveSharpness : SuccessiveSideSharpness
  monomialStrong : ∀ k r N : ℕ, 1 ≤ k → 1 ≤ r → ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ a : Fin r → Fin k → ℝ, ∀ w : Point d → ℝ, IsWeight w → ApBound s A w →
      StrongEstimate (weightedMeasure w) openRectangle (scaleRectangles (monomialSideLengths a)) k C
  monomialSharpness : ∀ k r N : ℕ, 1 ≤ k → 1 ≤ r → ∃ c > (0 : ℝ),
    ∀ d : Fin (k + r) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ a : Fin r → Fin k → ℝ,
      StrongGrowthLowerBound volume openRectangle (scaleRectangles (d := d) (monomialSideLengths a)) k c

/-- For the volume-one lacunary family in three dimensions, the weighted
endpoint has growth `t log(e+t) log log(e^e+t)` and the weighted strong norm
grows at most quadratically in `p'`. Both bounds are sharp for Lebesgue measure. -/
structure LacunaryVolumeOneMaximalBounds : Prop where
  upper : ∀ s A : ℝ, 1 < s → ∃ C > (0 : ℝ),
    ∀ w : Point (fun _ : Fin 3 => 1) → ℝ, IsWeight w → ApBound s A w →
      WeakEndpoint (weightedMeasure w) openRectangle lacunaryFamily iteratedLogGrowth C ∧
      StrongEstimate (weightedMeasure w) openRectangle lacunaryFamily 2 C
  youngLower : ∃ c > (0 : ℝ), ∀ Θ : ℝ → ℝ, YoungFunction Θ → ∀ B : ℝ, 0 < B →
    WeakEndpoint volume openRectangle lacunaryFamily Θ B →
      ∀ᶠ t : ℝ in Filter.atTop, iteratedLogGrowth t ≤ c * B * Θ t
  strongLower : ∃ c > (0 : ℝ), StrongGrowthLowerBound volume openRectangle lacunaryFamily 2 c

end

end Zygmund.Statements
