module

public import Zygmund.DyadicFamilies.Containment
public import Zygmund.FixedFamily.Definitions
public import Zygmund.FixedFamily.OptimalExponents

/-!
# Uniform estimates for dyadic classes

The fixed-family implications combine classical full-grid bounds with maximal
and sparse overlap bounds for dyadic families satisfying the indicated pattern
exclusions. The constant is uniform over product grids and families of the
given class at fixed block count and total dimension. The lower bounds use
products of one-parameter tests, volume-one rectangles, and sparse examples.
Rey’s two-parameter sparse example is an explicit input where used.
-/

open MeasureTheory BoxIntegral
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily

noncomputable section

/-! ## Half-open dyadic grids -/

/-- A dyadic grid of half-open cubes in `ℝⁿ` : for every `k ∈ ℤ`, the cubes
`cubeIco Q` with `Q ∈ cubes k` have side length `2^k` and partition `ℝⁿ`, and any two
intersecting cubes of the grid are nested. -/
structure HalfOpenGrid (n : ℕ) where
  cubes : ℤ → Set (Box (Fin n))
  side_length : ∀ k Q, Q ∈ cubes k → ∀ j, Q.upper j - Q.lower j = (2 : ℝ) ^ k
  pairwise_disjoint : ∀ k, (cubes k).Pairwise (fun Q R => Disjoint (cubeIco Q) (cubeIco R))
  covers : ∀ k x, ∃ Q ∈ cubes k, x ∈ cubeIco Q
  nested : ∀ k l Q R, Q ∈ cubes k → R ∈ cubes l →
    Disjoint (cubeIco Q) (cubeIco R) ∨ cubeIco Q ⊆ cubeIco R ∨ cubeIco R ⊆ cubeIco Q

/-- The rectangles of a product of half-open grids. -/
def halfOpenGridRectangles {m : ℕ} {d : Fin m → ℕ} (G : ∀ i, HalfOpenGrid (d i)) :
    Set (Rectangle d) :=
  {R | ∀ i, ∃ k : ℤ, R i ∈ (G i).cubes k}

/-- **Grid identification.** The half-open grids are exactly the foundation's cube grids
whose half-open cubes partition and nest: every `HalfOpenGrid` has the cubes of a
`CubeGrid` satisfying `IcoGrid`, and conversely. -/
def HalfOpenGridEquivalence : Prop :=
  ∀ n : ℕ,
    (∀ G : HalfOpenGrid n, ∃ D : CubeGrid n, D.cubes = G.cubes ∧ IcoGrid D) ∧
    (∀ D : CubeGrid n, IcoGrid D → ∃ G : HalfOpenGrid n, G.cubes = D.cubes)

/-- **Inclusion of whole rectangles** is determined by the corners: it agrees for the
half-open rectangles `rectangleIco` and the `(lower, upper]` rectangles `rectangle` used by
`Incomparable`. In particular `Incomparable E` says that no member's half-open rectangle
contains another's. -/
def RectangleInclusionInBothConventions : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (R S : Rectangle d),
    rectangleIco R ⊆ rectangleIco S ↔ rectangle R ⊆ rectangle S

/-! ## Uniform estimates over a class of dyadic families -/

/-- A class of dyadic families: a condition on a family of rectangles. -/
abbrev FamilyClass {m : ℕ} (d : Fin m → ℕ) : Type :=
  Set (Rectangle d) → Prop

variable {m : ℕ} {d : Fin m → ℕ}

/-- The logarithmic endpoint inequality with logarithmic power `α`, for Lebesgue measure, uniformly over
the half-open grids and the families of the class. -/
def UniformEndpoint (C : FamilyClass d) (α : ℝ) : Prop :=
  ∃ K : ℝ, ∀ G : ∀ i, HalfOpenGrid (d i),
    ∀ E ⊆ halfOpenGridRectangles G, C E → EndpointEstimate volume rectangleIco E α K

/-- The strong bound with power growth in p′ with power `β`, for Lebesgue measure, uniformly over the half-open
grids and the families of the class. -/
def UniformStrong (C : FamilyClass d) (β : ℝ) : Prop :=
  ∃ K : ℝ, ∀ G : ∀ i, HalfOpenGrid (d i),
    ∀ E ⊆ halfOpenGridRectangles G, C E → StrongEstimate volume rectangleIco E β K

/-- The sparse exponential overlap bound with power `1/γ` for all finite `1/2`-sparse subfamilies, for
Lebesgue measure; the constants `c > 0` and `K` serve every half-open grid and every family
of the class. -/
def UniformExponential (C : FamilyClass d) (γ : ℝ) : Prop :=
  ∃ c K : ℝ, 0 < c ∧ ∀ G : ∀ i, HalfOpenGrid (d i),
    ∀ E ⊆ halfOpenGridRectangles G, C E → HalfSparseExponential volume rectangleIco E γ c K

/-- A uniform bound for the maximal operators of the class on `L²`. -/
def UniformL2 (C : FamilyClass d) : Prop :=
  ∃ A : ℝ, ∀ G : ∀ i, HalfOpenGrid (d i),
    ∀ E ⊆ halfOpenGridRectangles G, C E → StrongBound volume rectangleIco E 2 A

/-- One row of the table: endpoint power `α`, strong power `β` and exponential power
`1/γ`. -/
def TableRow (C : FamilyClass d) (α β γ : ℝ) : Prop :=
  UniformEndpoint C α ∧ UniformStrong C β ∧ UniformExponential C γ

/-! ## The classes of the table -/

/-- All dyadic rectangles. -/
def allRectangles (d : Fin m → ℕ) : FamilyClass d := fun _ => True

/-- Incomparable families. -/
def incomparableClass (d : Fin m → ℕ) : FamilyClass d := fun E => Incomparable E

/-- Weakly incomparable families. -/
def weaklyIncomparableClass (d : Fin m → ℕ) : FamilyClass d := fun E => WeaklyIncomparable E

/-- Families weakly incomparable with signs, for some partition into two nonempty groups. -/
def signedClass (d : Fin m → ℕ) : FamilyClass d :=
  fun E => ∃ P : Finset (Fin m), SignedWeaklyIncomparable E P

/-- Coupled weakly incomparable families, in four parameters. -/
def coupledClass (d : Fin 4 → ℕ) : FamilyClass d := fun E => CoupledWeaklyIncomparable E

/-- Families excluding some strict sign pattern on every set of `k + 1` coordinates. -/
def subsetExclusionClass (d : Fin m → ℕ) (k : ℕ) : FamilyClass d :=
  fun E => ExcludesOnSubsets E k

/-- **Passage between nested classes.** If every family of `C'` belongs to `C`, uniform
estimates for `C` hold for `C'`, and uniform lower bounds for `C'` hold for `C`. With
`IncomparableWeaklyIncomparable` this transfers the weakly incomparable upper bounds to
incomparable families and the incomparable lower bounds to weakly incomparable families. -/
def ClassInclusionTransfer : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (C C' : FamilyClass d), (∀ E, C' E → C E) →
    ∀ α β γ : ℝ,
      (UniformEndpoint C α → UniformEndpoint C' α) ∧
      (UniformStrong C β → UniformStrong C' β) ∧
      (UniformExponential C γ → UniformExponential C' γ) ∧
      (UniformL2 C → UniformL2 C')

/-! ## The table -/

/-- **Estimates for the dyadic classes**. For `m ≥ 2` and Lebesgue
measure, uniformly in the grid and the family:

| class | endpoint `α` | strong `β` | exponential `1/γ` |
| --- | --- | --- | --- |
| all dyadic rectangles | `m - 1` | `m` | `1/m` |
| incomparable or weakly incomparable | `m - 1` | `m - 1` | `1/(m - 1)` |
| weakly incomparable with signs | `m - 2` | `m - 1` | `1/(m - 1)` |
| coupled weakly incomparable (`m = 4`) | `3/2` | `2` | `1/2` |
| an exclusion on every `k + 1` coordinates, `1 ≤ k < m` | `k` | `k` | `1/k` |

The second row is stated for both incomparable and weakly incomparable families. -/
def DyadicClassesTable : Prop :=
  (∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    TableRow (allRectangles d) ((m : ℝ) - 1) m m ∧
    TableRow (incomparableClass d) ((m : ℝ) - 1) ((m : ℝ) - 1) ((m : ℝ) - 1) ∧
    TableRow (weaklyIncomparableClass d) ((m : ℝ) - 1) ((m : ℝ) - 1) ((m : ℝ) - 1) ∧
    TableRow (signedClass d) ((m : ℝ) - 2) ((m : ℝ) - 1) ((m : ℝ) - 1) ∧
    ∀ k : ℕ, 1 ≤ k → k < m → TableRow (subsetExclusionClass d k) k k k) ∧
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → TableRow (coupledClass d) (3 / 2) 2 2

/-! ## Estimates for the individual dyadic classes -/

/-- The Jessen–Marcinkiewicz–Zygmund endpoint for all dyadic rectangles: logarithmic power
`m - 1`. -/
def JMZEndpoint : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    UniformEndpoint (allRectangles d) ((m : ℝ) - 1)

/-- The strong bound with power `m` for all dyadic rectangles (the product of one-parameter dyadic maximal bounds). -/
def FullGridStrong : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) → UniformStrong (allRectangles d) m

/-- The strong bound with power `m - 1` for weakly incomparable families (the maximal estimate for weakly incomparable families,
range `1 < p ≤ 2`). -/
def WeaklyIncomparableStrong : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    UniformStrong (weaklyIncomparableClass d) ((m : ℝ) - 1)

/-- The endpoint with logarithmic power `m - 2` for families weakly incomparable with signs:
the dyadic endpoint under weak incomparability with mixed signs for `m ≥ 3`, and for `m = 2` the weak `(1,1)` estimate for nested or
disjoint signed families. -/
def SignedEndpoint : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    UniformEndpoint (signedClass d) ((m : ℝ) - 2)

/-- The endpoint power `3/2` and strong power `2` for coupled weakly incomparable families
(the endpoint with two distinguished coordinates). -/
def CoupledEstimates : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) →
    UniformEndpoint (coupledClass d) (3 / 2) ∧ UniformStrong (coupledClass d) 2

/-- The strong power `k` for families with an excluded strict pattern on every set of `k + 1`
coordinates (the counting principle for geometric maximal operators with the label count under exclusions on every set of k + 1 coordinates). -/
def SubsetExclusionStrong : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (k : ℕ), 1 ≤ k → k < m → (∀ i, 0 < d i) →
    UniformStrong (subsetExclusionClass d k) k

/-- **Estimates for the dyadic classes.** The individual estimates give the estimates for the dyadic classes through the
fixed-family implications: endpoint to strong (the passage from the endpoint to strong L^p), strong to
sparse exponential (the passage from strong L^p to sparse overlap) and sparse exponential to endpoint
(the passage from sparse overlap to the endpoint), with the uniform `L²` bound supplied by the strong estimate
at `p = 2`; the incomparable row follows from the weakly incomparable row by
`ClassInclusionTransfer`. -/
def DyadicClassesTableFromClassEstimates : Prop :=
  JMZEndpoint → FullGridStrong → WeaklyIncomparableStrong → SignedEndpoint →
    CoupledEstimates → SubsetExclusionStrong → DyadicClassesTable

/-! ## Sharpness -/

/-- **Lower bounds pass between the estimates** (with the fixed-family estimates). For `m ≥ 2`,
positive block dimensions and a class of dyadic families:
* if no strong power below `β₀` holds uniformly, then no endpoint power `α ≥ 0` with
  `α + 1 < β₀` holds uniformly (the passage from the endpoint to strong L^p);
* if no strong power below `β₀` holds uniformly and the class has a uniform `L²` bound, then
  no exponential power `1/γ` with `0 < γ < β₀` holds uniformly
  (the passage from strong L^p to sparse overlap and the passage from sparse overlap to strong L^p);
* if no exponential power `1/γ` with `0 < γ < γ₀` holds uniformly, then no strong power
  `β` with `0 < β < γ₀` holds uniformly (the passage from strong L^p to sparse overlap). -/
def LowerBoundTransfers : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) → ∀ C : FamilyClass d,
    (∀ β₀ : ℝ, (∀ β < β₀, ¬ UniformStrong C β) →
      ∀ α : ℝ, 0 ≤ α → α + 1 < β₀ → ¬ UniformEndpoint C α) ∧
    (∀ β₀ : ℝ, (∀ β < β₀, ¬ UniformStrong C β) → UniformL2 C →
      ∀ γ : ℝ, 0 < γ → γ < β₀ → ¬ UniformExponential C γ) ∧
    (∀ γ₀ : ℝ, (∀ γ, 0 < γ → γ < γ₀ → ¬ UniformExponential C γ) →
      ∀ β : ℝ, 0 < β → β < γ₀ → ¬ UniformStrong C β)

/-! ### Sharpness statements

Each lower bound is derived from its corresponding example. The uniform
`L²` bounds needed for exponential lower bounds come from `FullGridStrong` through
`ClassInclusionTransfer`, since every class consists of dyadic rectangles.
-/

/-- **Incomparable families, `m ≥ 3`**. For incomparable and weakly
incomparable families: no strong power below `m - 1` and no exponential power `1/γ` with
`γ < m - 1`. -/
def IncomparableSharpness : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 3 ≤ m → (∀ i, 0 < d i) →
    (∀ β : ℝ, β < (m : ℝ) - 1 → ¬ UniformStrong (incomparableClass d) β) ∧
    (∀ γ : ℝ, 0 < γ → γ < (m : ℝ) - 1 → ¬ UniformExponential (incomparableClass d) γ) ∧
    (∀ β : ℝ, β < (m : ℝ) - 1 → ¬ UniformStrong (weaklyIncomparableClass d) β) ∧
    (∀ γ : ℝ, 0 < γ → γ < (m : ℝ) - 1 →
      ¬ UniformExponential (weaklyIncomparableClass d) γ)

/-- **Endpoint sharpness for incomparable families, scalar factors**: with
all block dimensions `1`, no endpoint power below `m - 1` for incomparable and weakly
incomparable families. -/
def IncomparableEndpointSharpness : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ α : ℝ, 0 ≤ α → α < (m : ℝ) - 1 →
      ¬ UniformEndpoint (incomparableClass (fun _ : Fin m => 1)) α) ∧
    (∀ α : ℝ, 0 ≤ α → α < (m : ℝ) - 1 →
      ¬ UniformEndpoint (weaklyIncomparableClass (fun _ : Fin m => 1)) α)

/-- **All dyadic rectangles**: no endpoint power below `m - 1`, strong power
below `m` or exponential power `1/γ` with `γ < m`. -/
def FullGridSharpness : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    (∀ α : ℝ, 0 ≤ α → α < (m : ℝ) - 1 → ¬ UniformEndpoint (allRectangles d) α) ∧
    (∀ β : ℝ, β < m → ¬ UniformStrong (allRectangles d) β) ∧
    (∀ γ : ℝ, 0 < γ → γ < m → ¬ UniformExponential (allRectangles d) γ)

/-- **Weakly incomparable families with signs**: no endpoint power below
`m - 2`, strong power below `m - 1` or exponential power `1/γ` with `γ < m - 1`. -/
def SignedSharpness : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    (∀ α : ℝ, 0 ≤ α → α < (m : ℝ) - 2 → ¬ UniformEndpoint (signedClass d) α) ∧
    (∀ β : ℝ, β < (m : ℝ) - 1 → ¬ UniformStrong (signedClass d) β) ∧
    (∀ γ : ℝ, 0 < γ → γ < (m : ℝ) - 1 → ¬ UniformExponential (signedClass d) γ)

/-- **Coupled families**: no strong power below `2` and no exponential power
`1/γ` with `γ < 2`. It remains open whether Soria's family `(s, t, st, st²)` has
endpoint power `1`; the table's endpoint entry `3/2` is an upper bound. -/
def CoupledSharpness : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) →
    (∀ β : ℝ, β < 2 → ¬ UniformStrong (coupledClass d) β) ∧
    (∀ γ : ℝ, 0 < γ → γ < 2 → ¬ UniformExponential (coupledClass d) γ)

/-- **An exclusion on every `k + 1` coordinates**, `1 ≤ k < m`: no strong
power below `k` and no exponential power `1/γ` with `γ < k`. -/
def SubsetExclusionSharpness : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (k : ℕ), 1 ≤ k → k < m → (∀ i, 0 < d i) →
    (∀ β : ℝ, β < k → ¬ UniformStrong (subsetExclusionClass d k) β) ∧
    (∀ γ : ℝ, 0 < γ → γ < k → ¬ UniformExponential (subsetExclusionClass d k) γ)

/-- **Two-parameter sharpness for incomparable families** (`m = 2`): no strong
power below `1` and no exponential power `1/γ` with `γ < 1`, for incomparable and weakly
incomparable families. Rey’s examples give the sparse lower bound in two parameters. -/
def DyadicClassesSharpnessTwoParameter : Prop :=
  ∀ d : Fin 2 → ℕ, (∀ i, 0 < d i) →
    (∀ β : ℝ, β < 1 → ¬ UniformStrong (incomparableClass d) β) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1 → ¬ UniformExponential (incomparableClass d) γ) ∧
    (∀ β : ℝ, β < 1 → ¬ UniformStrong (weaklyIncomparableClass d) β) ∧
    (∀ γ : ℝ, 0 < γ → γ < 1 → ¬ UniformExponential (weaklyIncomparableClass d) γ)

/-- The endpoint lower bounds for incomparable, weakly incomparable and
coordinate-subset families, formulated for arbitrary positive block dimensions.
-/
def DyadicClassesSharpnessBlocks : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    (∀ α : ℝ, 0 ≤ α → α < (m : ℝ) - 1 → ¬ UniformEndpoint (incomparableClass d) α) ∧
    (∀ α : ℝ, 0 ≤ α → α < (m : ℝ) - 1 → ¬ UniformEndpoint (weaklyIncomparableClass d) α) ∧
    ∀ k : ℕ, 1 ≤ k → k < m → ∀ α : ℝ, 0 ≤ α → α < k →
      ¬ UniformEndpoint (subsetExclusionClass d k) α

/-!
# Lower-bound examples

The full-grid bounds use one-parameter tensor tests. The endpoint obstruction
uses volume-one rectangles, and the sparse overlap bounds use sparse examples.
Fixing the remaining factors carries a lower bound to a larger grid.
-/

/-- The one-parameter strong lower bound gives the power `m` on the
full product grid by tensor testing.
-/
def FullGridStrongLower : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    ∀ β : ℝ, β < m → ¬ UniformStrong (allRectangles d) β

/-- The fixed-volume example (the volume-one rectangle example), with scalar
factors: with all block dimensions `1`, no endpoint power below `m - 1` for incomparable
families. -/
def IncomparableEndpointLower : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ α : ℝ, 0 ≤ α → α < (m : ℝ) - 1 →
    ¬ UniformEndpoint (incomparableClass (fun _ : Fin m => 1)) α

/-- The volume-one endpoint obstruction in arbitrary positive block dimensions. -/
def IncomparableEndpointLowerBlocks : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    ∀ α : ℝ, 0 ≤ α → α < (m : ℝ) - 1 → ¬ UniformEndpoint (incomparableClass d) α

/-- The sparse examples (sharpness of sparse overlap under weak incomparability, for
`m ≥ 3`): no exponential power `1/γ` with `γ < m - 1` for incomparable families. -/
def IncomparableExponentialLower : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 3 ≤ m → (∀ i, 0 < d i) →
    ∀ γ : ℝ, 0 < γ → γ < (m : ℝ) - 1 → ¬ UniformExponential (incomparableClass d) γ

/-- Rey’s two-parameter sparse example supplies the lower-bound hypothesis
for incomparable families.
-/
def ReyTwoParameterExponentialLower : Prop :=
  ∀ d : Fin 2 → ℕ, (∀ i, 0 < d i) →
    ∀ γ : ℝ, 0 < γ → γ < 1 → ¬ UniformExponential (incomparableClass d) γ

/-- **Signed families.** Fixing one cube factor
leaves the full `(m - 1)`-parameter maximal operator, so the classical full-grid lower bound
gives no strong power below `m - 1` for families weakly incomparable with signs. -/
def SignedStrongLower : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) →
    ∀ β : ℝ, β < (m : ℝ) - 1 → ¬ UniformStrong (signedClass d) β

/-- **Two free factors.** Two free factors and the
classical two-parameter lower bound: no strong power below `2` for coupled families. -/
def CoupledStrongLower : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ β : ℝ, β < 2 → ¬ UniformStrong (coupledClass d) β

/-- **Coordinate-subset exclusions.** Fixing `m - k` factors
leaves the full `k`-parameter maximal operator, so the classical full-grid lower bound gives
no strong power below `k`. -/
def SubsetExclusionStrongLower : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (k : ℕ), 1 ≤ k → k < m → (∀ i, 0 < d i) →
    ∀ β : ℝ, β < k → ¬ UniformStrong (subsetExclusionClass d k) β

/-- **Endpoint lower bound.** The fixed-volume example in `k + 1` factors
with the other factors fixed: no endpoint power below `k`. For `k = m - 1` this is the
volume-one example; for smaller `k` it is
the sketched extension by fixed factors. The sketch needs scalar factors only on the
`k + 1` volume coordinates; this statement records the case in which all block dimensions
are `1`. -/
def SubsetExclusionEndpointLower : Prop :=
  ∀ (m k : ℕ), 1 ≤ k → k < m → ∀ α : ℝ, 0 ≤ α → α < k →
    ¬ UniformEndpoint (subsetExclusionClass (fun _ : Fin m => 1) k) α

/-- The endpoint lower bound under an exclusion on every `k + 1` coordinates,
formulated for arbitrary positive block dimensions. The volume-one construction
with fixed additional factors gives the corresponding result for scalar blocks.
-/
def SubsetExclusionEndpointLowerBlocks : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (k : ℕ), 1 ≤ k → k < m → (∀ i, 0 < d i) →
    ∀ α : ℝ, 0 ≤ α → α < k → ¬ UniformEndpoint (subsetExclusionClass d k) α

/-- **Sharpness of the table**, with scalar endpoint
witnesses: the conjunction of the class-specific conclusions. The endpoint lower bounds for
coordinate subsets are `SubsetExclusionEndpointLower`. The endpoint lower bounds in
arbitrary block dimensions are `DyadicClassesSharpnessBlocks`. -/
def DyadicClassesSharpness : Prop :=
  FullGridSharpness ∧ IncomparableSharpness ∧ IncomparableEndpointSharpness ∧
    DyadicClassesSharpnessTwoParameter ∧ SignedSharpness ∧ CoupledSharpness ∧
    SubsetExclusionSharpness ∧ SubsetExclusionEndpointLower

/-! ### Sharpness from the lower-bound examples -/

/-- **Incomparable families from the sparse-overlap sharpness argument.** `IncomparableExponentialLower` gives
`IncomparableSharpness`: the strong lower bound follows from the exponential one
(`LowerBoundTransfers`), and the weakly incomparable lower bounds from the incomparable ones
by class inclusion. -/
def IncomparableSharpnessOfWitness : Prop :=
  IncomparableExponentialLower → IncomparableSharpness

/-- **Scalar endpoint sharpness from the fixed-volume example.** `IncomparableEndpointLower`
gives `IncomparableEndpointSharpness`, the weakly incomparable case by class inclusion. -/
def IncomparableEndpointSharpnessOfWitness : Prop :=
  IncomparableEndpointLower → IncomparableEndpointSharpness

/-- **All dyadic rectangles from the classical witness.** `FullGridStrongLower` gives the
strong lower bound; `LowerBoundTransfers`, with the `L²` bound from `FullGridStrong`, gives
the endpoint and exponential lower bounds. -/
def FullGridSharpnessOfWitness : Prop :=
  FullGridStrong → FullGridStrongLower → FullGridSharpness

/-- **Signed families from the classical witness**, with the `L²` bound from
`FullGridStrong` by class inclusion. -/
def SignedSharpnessOfWitness : Prop :=
  FullGridStrong → SignedStrongLower → SignedSharpness

/-- **Coupled families from the classical witness**, with the `L²` bound from
`FullGridStrong` by class inclusion. -/
def CoupledSharpnessOfWitness : Prop :=
  FullGridStrong → CoupledStrongLower → CoupledSharpness

/-- **Coordinate subsets from the classical witness**, with the `L²` bound from
`FullGridStrong` by class inclusion. -/
def SubsetExclusionSharpnessOfWitness : Prop :=
  FullGridStrong → SubsetExclusionStrongLower → SubsetExclusionSharpness

/-- **Two-parameter sharpness from the cited examples.** `ReyTwoParameterExponentialLower`
gives `DyadicClassesSharpnessTwoParameter`: the strong lower bound follows from the
exponential one (`LowerBoundTransfers`), and the weakly incomparable lower bounds from the
incomparable ones by class inclusion. -/
def DyadicClassesSharpnessTwoParameterOfRey : Prop :=
  ReyTwoParameterExponentialLower → DyadicClassesSharpnessTwoParameter

/-- **Arbitrary block dimensions from the block witnesses.** The block-dimension forms of
the fixed-volume witnesses give `DyadicClassesSharpnessBlocks`, the weakly incomparable case
through `ClassInclusionTransfer`. -/
def DyadicClassesSharpnessBlocksOfWitnesses : Prop :=
  IncomparableEndpointLowerBlocks → SubsetExclusionEndpointLowerBlocks →
    DyadicClassesSharpnessBlocks

end

end Zygmund.DyadicFamilies

/-!
## Proofs

The grid and rectangle conventions are reconciled first: inclusion of whole rectangles is
the comparison of corners for both boundary conventions, and a half-open grid also
partitions with `(lower, upper]` cubes, so it is a `CubeGrid` satisfying `IcoGrid`. A family
of rectangles of a product of half-open grids is therefore a dyadic or open family
(`DyadicOrOpenFamily`), and the fixed-family implications apply to it with Lebesgue
measure. Their constants depend only on the exponents and on the constants of their
hypotheses, so they pass to estimates that are uniform over a class.
-/

namespace Zygmund.DyadicFamilies

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily Filter Topology

section Proofs

variable {m : ℕ} {d : Fin m → ℕ}

/-! ### Inclusion of rectangles -/

/-- The half-open rectangle is the product of the intervals `[lower, upper)` over the scalar
coordinates. -/
lemma rectangleIco_eq_pi (R : Rectangle d) :
    rectangleIco R = Set.univ.pi fun q =>
      Set.Ico ((R ((finSigmaFinEquiv (n := d)).symm q).1).lower
          ((finSigmaFinEquiv (n := d)).symm q).2)
        ((R ((finSigmaFinEquiv (n := d)).symm q).1).upper
          ((finSigmaFinEquiv (n := d)).symm q).2) := by
  ext x
  simp only [rectangleIco, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ico]
  constructor
  · intro h q
    have := h ((finSigmaFinEquiv (n := d)).symm q).1 ((finSigmaFinEquiv (n := d)).symm q).2
    rwa [Sigma.eta, Equiv.apply_symm_apply] at this
  · intro h i j
    have := h (finSigmaFinEquiv (n := d) ⟨i, j⟩)
    rwa [Equiv.symm_apply_apply] at this

/-- The `(lower, upper]` rectangle is the product of the intervals `(lower, upper]` over the
scalar coordinates. -/
lemma rectangle_eq_pi (R : Rectangle d) :
    rectangle R = Set.univ.pi fun q =>
      Set.Ioc ((R ((finSigmaFinEquiv (n := d)).symm q).1).lower
          ((finSigmaFinEquiv (n := d)).symm q).2)
        ((R ((finSigmaFinEquiv (n := d)).symm q).1).upper
          ((finSigmaFinEquiv (n := d)).symm q).2) := by
  ext x
  simp only [rectangle, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioc]
  constructor
  · intro h q
    have := h ((finSigmaFinEquiv (n := d)).symm q).1 ((finSigmaFinEquiv (n := d)).symm q).2
    rwa [Sigma.eta, Equiv.apply_symm_apply] at this
  · intro h i j
    have := h (finSigmaFinEquiv (n := d) ⟨i, j⟩)
    rwa [Equiv.symm_apply_apply] at this

/-- Inclusion of half-open rectangles is the comparison of corners in every factor. -/
lemma rectangleIco_subset_iff {R S : Rectangle d} :
    rectangleIco R ⊆ rectangleIco S ↔ ∀ i, R i ≤ S i := by
  rw [rectangleIco_eq_pi, rectangleIco_eq_pi, Set.pi_subset_pi_iff,
    or_iff_left (Set.univ_pi_nonempty_iff.2 fun q =>
      Set.nonempty_Ico.2 ((R _).lower_lt_upper _)).ne_empty]
  simp only [Set.mem_univ, forall_const]
  constructor
  · intro h i
    have hij : ∀ j, (S i).lower j ≤ (R i).lower j ∧ (R i).upper j ≤ (S i).upper j := fun j => by
      have := h (finSigmaFinEquiv (n := d) ⟨i, j⟩)
      rw [Equiv.symm_apply_apply] at this
      exact (Set.Ico_subset_Ico_iff ((R i).lower_lt_upper j)).1 this
    exact Box.le_iff_bounds.2 ⟨fun j => (hij j).1, fun j => (hij j).2⟩
  · intro h q
    have hb := Box.le_iff_bounds.1 (h ((finSigmaFinEquiv (n := d)).symm q).1)
    exact Set.Ico_subset_Ico (hb.1 _) (hb.2 _)

/-- Inclusion of `(lower, upper]` rectangles is the comparison of corners in every factor. -/
lemma rectangle_subset_iff {R S : Rectangle d} :
    rectangle R ⊆ rectangle S ↔ ∀ i, R i ≤ S i := by
  rw [rectangle_eq_pi, rectangle_eq_pi, Set.pi_subset_pi_iff,
    or_iff_left (Set.univ_pi_nonempty_iff.2 fun q =>
      Set.nonempty_Ioc.2 ((R _).lower_lt_upper _)).ne_empty]
  simp only [Set.mem_univ, forall_const]
  constructor
  · intro h i
    have hij : ∀ j, (R i).upper j ≤ (S i).upper j ∧ (S i).lower j ≤ (R i).lower j := fun j => by
      have := h (finSigmaFinEquiv (n := d) ⟨i, j⟩)
      rw [Equiv.symm_apply_apply] at this
      exact (Set.Ioc_subset_Ioc_iff ((R i).lower_lt_upper j)).1 this
    exact Box.le_iff_bounds.2 ⟨fun j => (hij j).2, fun j => (hij j).1⟩
  · intro h q
    have hb := Box.le_iff_bounds.1 (h ((finSigmaFinEquiv (n := d)).symm q).1)
    exact Set.Ioc_subset_Ioc (hb.1 _) (hb.2 _)

/-- `RectangleInclusionInBothConventions`: both kinds of inclusion of whole rectangles are the
comparison of corners. -/
theorem rectangleInclusionInBothConventions : RectangleInclusionInBothConventions := by
  intro m d R S
  rw [rectangleIco_subset_iff, rectangle_subset_iff]

/-- Incomparability of half-open rectangles means no member's
half-open rectangle contains another's. -/
theorem incomparable_iff_rectangleIco {E : Set (Rectangle d)} :
    Incomparable E ↔ ∀ R ∈ E, ∀ S ∈ E, rectangleIco R ⊆ rectangleIco S → R = S := by
  simp only [Incomparable, rectangleInclusionInBothConventions m d]

/-! ### Half-open grids -/

/-- Disjointness of cubes does not depend on the boundary convention. -/
lemma disjoint_coe_iff_cubeIco {n : ℕ} {Q R : Box (Fin n)} :
    Disjoint (Q : Set (Fin n → ℝ)) (R : Set (Fin n → ℝ)) ↔ Disjoint (cubeIco Q) (cubeIco R) := by
  rw [Set.disjoint_iff_inter_eq_empty, Set.disjoint_iff_inter_eq_empty,
    ← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    cubeIco_inter_nonempty_iff_coe]

/-- Near a point `x`, a half-open grid has finitely many cubes of side `2^k`: those with lower
corner in `[x - 2·2^k, x]` are finite in number. Distinct cubes of one scale are disjoint, so
in some coordinate their lower corners differ by at least `2^k`; hence the integer parts of
`lower / 2^k` separate them, and these integer parts range over a bounded box of `ℤⁿ`. -/
lemma HalfOpenGrid.finite_near {n : ℕ} (G : HalfOpenGrid n) (k : ℤ) (x : Fin n → ℝ) :
    {Q | Q ∈ G.cubes k ∧ ∀ j, x j - 2 * (2 : ℝ) ^ k ≤ Q.lower j ∧ Q.lower j ≤ x j}.Finite := by
  have hs : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  set F := {Q | Q ∈ G.cubes k ∧ ∀ j, x j - 2 * (2 : ℝ) ^ k ≤ Q.lower j ∧ Q.lower j ≤ x j}
  let φ : Box (Fin n) → (Fin n → ℤ) := fun Q j => ⌊Q.lower j / 2 ^ k⌋
  have hinj : Set.InjOn φ F := by
    intro Q hQ R hR hQR
    by_contra hne
    refine Set.not_nonempty_iff_eq_empty.2
      (Set.disjoint_iff_inter_eq_empty.1 (G.pairwise_disjoint k hQ.1 hR.1 hne)) ?_
    rw [cubeIco_inter_nonempty_iff]
    intro j
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hQR j)
    rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at h1
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    have hQs := G.side_length k Q hQ.1 j
    have hRs := G.side_length k R hR.1 j
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [Q.lower_lt_upper j, R.lower_lt_upper j]
  refine Set.Finite.of_finite_image ((Set.Finite.pi fun j =>
    Set.finite_Icc ⌊(x j - 2 * 2 ^ k) / 2 ^ k⌋ ⌊x j / 2 ^ k⌋).subset ?_) hinj
  rintro _ ⟨Q, hQ, rfl⟩
  refine Set.mem_univ_pi.2 fun j => ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
  · exact div_le_div_of_nonneg_right (hQ.2 j).1 hs.le
  · exact div_le_div_of_nonneg_right (hQ.2 j).2 hs.le

/-- A half-open grid also partitions with `(lower, upper]` cubes. For `x ∈ ℝⁿ` and small
`δ > 0`, the point `x - δ𝟙` lies in a half-open cube `Q` of side `2^k`, among finitely many
candidates (`HalfOpenGrid.finite_near`). A candidate not containing `x` in `(lower, upper]`
misses `x - δ𝟙` for all small `δ`, so for `δ` small enough the cube containing `x - δ𝟙`
contains `x` in `(lower, upper]`. -/
lemma HalfOpenGrid.covers_coe {n : ℕ} (G : HalfOpenGrid n) (k : ℤ) (x : Fin n → ℝ) :
    ∃ Q ∈ G.cubes k, x ∈ (Q : Set (Fin n → ℝ)) := by
  have hs : (0 : ℝ) < 2 ^ k := zpow_pos two_pos k
  set F := {Q | Q ∈ G.cubes k ∧ ∀ j, x j - 2 * (2 : ℝ) ^ k ≤ Q.lower j ∧ Q.lower j ≤ x j}
    with hF_def
  have hF : F.Finite := G.finite_near k x
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 2 ^ k ∧
      ∀ Q ∈ F, x ∈ (Q : Set (Fin n → ℝ)) ∨ (fun j => x j - δ) ∉ cubeIco Q := by
    refine ((eventually_lt_nhds hs).filter_mono nhdsWithin_le_nhds).and
      ((Filter.eventually_all_finite hF).2 fun Q _ => ?_)
    by_cases hx : x ∈ (Q : Set (Fin n → ℝ))
    · exact Filter.Eventually.of_forall fun _ => Or.inl hx
    · rw [Box.mem_coe, Box.mem_def, not_forall] at hx
      obtain ⟨j, hj⟩ := hx
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hj
      rcases hj with hlj | hu
      · -- `x j ≤ lower j`: every `x - δ𝟙` with `δ > 0` lies below the cube in coordinate `j`
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        refine Or.inr fun hmem => ?_
        simp only [cubeIco, Set.mem_ofPred_eq] at hmem
        have h1 := (hmem j).1
        have h2 : 0 < δ := hδ
        linarith
      · -- `upper j < x j`: `x - δ𝟙` lies above the cube in coordinate `j` for small `δ`
        filter_upwards [(eventually_lt_nhds (sub_pos.2 hu)).filter_mono nhdsWithin_le_nhds]
          with δ hδ
        refine Or.inr fun hmem => ?_
        simp only [cubeIco, Set.mem_ofPred_eq] at hmem
        have h1 := (hmem j).2
        have h2 : δ < x j - Q.upper j := hδ
        linarith
  obtain ⟨δ, ⟨hδs, hδF⟩, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδ0' : 0 < δ := hδ0
  obtain ⟨Q, hQ, hxQ⟩ := G.covers k (fun j => x j - δ)
  have hQF : Q ∈ F := by
    refine ⟨hQ, fun j => ?_⟩
    simp only [cubeIco, Set.mem_ofPred_eq] at hxQ
    have h1 := (hxQ j).1
    have h2 := (hxQ j).2
    have h3 := G.side_length k Q hQ j
    constructor <;> linarith
  rcases hδF Q hQF with h | h
  · exact ⟨Q, hQ, h⟩
  · exact absurd hxQ h

/-- The foundation's cube grid with the cubes of a half-open grid. -/
def HalfOpenGrid.toCubeGrid {n : ℕ} (G : HalfOpenGrid n) : CubeGrid n where
  cubes := G.cubes
  side_length := G.side_length
  pairwise_disjoint k := by
    intro Q hQ R hR hQR
    exact disjoint_coe_iff_cubeIco.2 (G.pairwise_disjoint k hQ hR hQR)
  covers := G.covers_coe
  nested k l Q R hQ hR := by
    rcases G.nested k l Q R hQ hR with h | h | h
    · exact Or.inl (disjoint_coe_iff_cubeIco.2 h)
    · exact Or.inr (Or.inl (Box.coe_subset_coe.2 (cubeIco_subset_iff.1 h)))
    · exact Or.inr (Or.inr (Box.coe_subset_coe.2 (cubeIco_subset_iff.1 h)))

/-- `HalfOpenGridEquivalence`: a half-open grid is a cube grid whose half-open cubes partition and
nest, and conversely. -/
theorem halfOpenGridEquivalence : HalfOpenGridEquivalence := by
  intro n
  refine ⟨fun G => ⟨G.toCubeGrid, rfl, G.pairwise_disjoint, G.covers, G.nested⟩,
    fun D hD => ⟨⟨D.cubes, D.side_length, hD.1, hD.2.1, hD.2.2⟩, rfl⟩⟩

/-- A subfamily of a product of half-open grids satisfies `DyadicOrOpenFamily`. -/
theorem dyadicOrOpenFamily_of_halfOpenGrid (G : ∀ i, HalfOpenGrid (d i)) {E : Set (Rectangle d)}
    (hE : E ⊆ halfOpenGridRectangles G) : DyadicOrOpenFamily rectangleIco E := by
  choose D hD hIco using fun i => (halfOpenGridEquivalence (d i)).1 (G i)
  refine Or.inl ⟨rfl, D, hIco, fun R hR i => ?_⟩
  obtain ⟨k, hk⟩ := hE hR i
  exact ⟨k, by rw [hD i]; exact hk⟩

/-- For Lebesgue measure, the members of a family of rectangles of a product of half-open
grids are measurable sets of finite measure, and the maximal function is exhausted by finite
subfamilies. -/
theorem halfOpenGrid_familyData (G : ∀ i, HalfOpenGrid (d i)) {E : Set (Rectangle d)}
    (hE : E ⊆ halfOpenGridRectangles G) :
    (∀ R ∈ E, MeasurableSet (rectangleIco R) ∧ volume (rectangleIco R) ≠ ⊤) ∧
      FiniteExhaustion volume rectangleIco E :=
  dyadicOrOpenFamilyData m d volume rectangleIco E inferInstance (dyadicOrOpenFamily_of_halfOpenGrid G hE)

/-! ### Nested classes -/

/-- `ClassInclusionTransfer`: uniform estimates pass to subclasses. -/
theorem classInclusionTransfer : ClassInclusionTransfer := by
  intro m d C C' hCC' α β γ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨K, hK⟩
    exact ⟨K, fun G E hE hC => hK G E hE (hCC' E hC)⟩
  · rintro ⟨K, hK⟩
    exact ⟨K, fun G E hE hC => hK G E hE (hCC' E hC)⟩
  · rintro ⟨c, K, hc, hK⟩
    exact ⟨c, K, hc, fun G E hE hC => hK G E hE (hCC' E hC)⟩
  · rintro ⟨A, hA⟩
    exact ⟨A, fun G E hE hC => hA G E hE (hCC' E hC)⟩

/-! ### The fixed-family implications with explicit constants -/

/-- **Strong bound to sparse exponential integrability** with constants depending only on
`β` and the strong constant `B` (the passage from strong L^p to sparse overlap at `η = 1/2`, as in
`exponentialPower_of_strongPower`). -/
theorem halfSparseExponential_of_strongEstimate {β B : ℝ} (hβ : 0 < β) :
    ∃ c K : ℝ, 0 < c ∧ ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d))
      (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
      IsLocallyFiniteMeasure μ → (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
      FiniteExhaustion μ S E → StrongEstimate μ S E β B →
        HalfSparseExponential μ S E β c K := by
  obtain ⟨c, C, hc, hexp⟩ := sparseMomentsExponential β B hβ
  refine ⟨c * (1 / 2) ^ (1 / β), C, mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro m d μ S E hμ hE hX hB
  have hmom : SparseMomentEstimate μ S E (1 / 2) β B :=
    fixedStrongOverlap β B hβ _ _ μ S E hμ hE hX hB (1 / 2) (by norm_num) (by norm_num)
  exact (halfSparseExponential_iff_sparseExponentialEstimate hc.le hβ).2
    (hexp _ _ μ S E hE (1 / 2) (by norm_num) hmom)

/-- **Sparse exponential integrability to the strong bound** with a constant depending only on
`γ`, the exponential constants `c`, `K` and the `L²` bound `A` (the passage from strong L^p to sparse overlap
followed by the passage from sparse overlap to strong L^p, as in `strongPower_of_exponentialPower`). -/
theorem strongEstimate_of_halfSparseExponential {γ c K A : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    ∃ C' : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d))
      (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
      IsLocallyFiniteMeasure μ → (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) →
      FiniteExhaustion μ S E → StrongBound μ S E 2 A → HalfSparseExponential μ S E γ c K →
        StrongEstimate μ S E γ C' := by
  -- the constant `c 2^{1/γ}` for `h_G/2` corresponds to `c` for `h_G`
  have hc' : 0 < c * 2 ^ (1 / γ) := mul_pos hc (Real.rpow_pos_of_pos two_pos _)
  have hcc : c * 2 ^ (1 / γ) * (1 / 2) ^ (1 / γ) = c := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨B, hB⟩ := sparseExponentialMoments γ (c * 2 ^ (1 / γ)) K hγ hc'
  obtain ⟨C₀, hC₀⟩ := fixedOverlapStrong γ A hγ
  refine ⟨C₀ * (2 * max B 1), ?_⟩
  intro m d μ S E hμ hE hX hA hexp
  have hsp : SparseExponentialEstimate μ S E (1 / 2) γ (c * 2 ^ (1 / γ)) K :=
    (halfSparseExponential_iff_sparseExponentialEstimate hc'.le hγ).1 (by rwa [hcc])
  have hmom : SparseMomentEstimate μ S E (1 / 2) γ B := hB _ _ μ S E hE (1 / 2) (by norm_num) hsp
  refine hC₀ _ _ μ S E (2 * max B 1) (by positivity) hμ hE hX hA ?_
  -- the moments of `h_G` from those of `h_G/2`
  intro G hGE hG hGs q hq
  have hq0 : 0 ≤ q ^ γ := Real.rpow_nonneg (by linarith) _
  calc eLpNorm (setOverlap S G) (ENNReal.ofReal q) μ
      ≤ 2 * eLpNorm (fun x => ENNReal.ofReal (1 / 2) * setOverlap S G x)
          (ENNReal.ofReal q) μ :=
        eLpNorm_setOverlap_le_two_mul hG (fun R hR => (hE R (hGE hR)).1) _
    _ ≤ 2 * (ENNReal.ofReal (B * q ^ γ) * μ (setShadow S G) ^ (1 / q)) := by
        gcongr
        exact hmom G hGE hG hGs q hq
    _ = ENNReal.ofReal (2 * (B * q ^ γ)) * μ (setShadow S G) ^ (1 / q) := by
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
    _ ≤ ENNReal.ofReal (2 * max B 1 * q ^ γ) * μ (setShadow S G) ^ (1 / q) := by
        gcongr ENNReal.ofReal ?_ * _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left B 1) hq0)
          (by norm_num)

/-! ### Uniform implications over a class -/

/-- Endpoint power `α ≥ 0` gives strong power `α + 1`, uniformly over the class
(the passage from the endpoint to strong L^p). -/
theorem uniformStrong_of_uniformEndpoint {C : FamilyClass d} {α : ℝ} (hα : 0 ≤ α)
    (h : UniformEndpoint C α) : UniformStrong C (α + 1) := by
  obtain ⟨K, hK⟩ := h
  obtain ⟨K', hK'⟩ := fixedEndpointStrong α K hα
  refine ⟨K', fun G E hE hCE => ?_⟩
  obtain ⟨hdata, hX⟩ := halfOpenGrid_familyData G hE
  exact hK' m d volume rectangleIco E inferInstance hdata hX (hK G E hE hCE)

/-- Strong power `β > 0` gives sparse exponential power `1/β`, uniformly over the class
(the passage from strong L^p to sparse overlap). -/
theorem uniformExponential_of_uniformStrong {C : FamilyClass d} {β : ℝ} (hβ : 0 < β)
    (h : UniformStrong C β) : UniformExponential C β := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨c, K, hc, hK⟩ := halfSparseExponential_of_strongEstimate (B := B) hβ
  refine ⟨c, K, hc, fun G E hE hCE => ?_⟩
  obtain ⟨hdata, hX⟩ := halfOpenGrid_familyData G hE
  exact hK m d volume rectangleIco E inferInstance hdata hX (hB G E hE hCE)

/-- The strong estimate at `p = 2` is a uniform `L²` bound. -/
theorem uniformL2_of_uniformStrong {C : FamilyClass d} {β : ℝ} (h : UniformStrong C β) :
    UniformL2 C := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B * (2 / (2 - 1)) ^ β, fun G E hE hCE => hB G E hE hCE 2 (by norm_num) le_rfl⟩

/-- With a uniform `L²` bound, sparse exponential power `1/γ` gives strong power `γ`,
uniformly over the class (the passage from strong L^p to sparse overlap and the passage from sparse overlap to strong L^p). -/
theorem uniformStrong_of_uniformExponential {C : FamilyClass d} {γ : ℝ} (hγ : 0 < γ)
    (hA : UniformL2 C) (h : UniformExponential C γ) : UniformStrong C γ := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨c, K, hc, hK⟩ := h
  obtain ⟨C', hC'⟩ := strongEstimate_of_halfSparseExponential (K := K) (A := A) hγ hc
  refine ⟨C', fun G E hE hCE => ?_⟩
  obtain ⟨hdata, hX⟩ := halfOpenGrid_familyData G hE
  exact hC' m d volume rectangleIco E inferInstance hdata hX (hA G E hE hCE) (hK G E hE hCE)

/-- With a uniform `L²` bound, sparse exponential power `1/γ` gives endpoint power `γ`,
uniformly over the class (the passage from sparse overlap to the endpoint). -/
theorem uniformEndpoint_of_uniformExponential {C : FamilyClass d} {γ : ℝ} (hγ : 0 < γ)
    (hA : UniformL2 C) (h : UniformExponential C γ) : UniformEndpoint C γ := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨c, K, hc, hK⟩ := h
  obtain ⟨C', hC'⟩ := fixedOverlapEndpoint γ c K A hγ hc
  refine ⟨C', fun G E hE hCE => ?_⟩
  obtain ⟨hdata, hX⟩ := halfOpenGrid_familyData G hE
  exact hC' m d volume rectangleIco E inferInstance hdata hX (hA G E hE hCE) (hK G E hE hCE)

/-- `LowerBoundTransfers`: each uniform implication, read contrapositively, transfers a lower
bound. -/
theorem lowerBoundTransfers : LowerBoundTransfers := by
  intro m d _ _ C
  refine ⟨fun β₀ hβ₀ α hα hαβ hE => hβ₀ (α + 1) hαβ (uniformStrong_of_uniformEndpoint hα hE),
    fun β₀ hβ₀ hL2 γ hγ hγβ hX => hβ₀ γ hγβ (uniformStrong_of_uniformExponential hγ hL2 hX),
    fun γ₀ hγ₀ β hβ hβγ hS => hγ₀ β hβ hβγ (uniformExponential_of_uniformStrong hβ hS)⟩

/-! ### The rows of the table -/

/-- Endpoint power `α` and strong power `β > 0` give the row `(α, β, β)`. -/
theorem tableRow_of_endpoint_strong {C : FamilyClass d} {α β : ℝ} (hβ : 0 < β)
    (hE : UniformEndpoint C α) (hS : UniformStrong C β) : TableRow C α β β :=
  ⟨hE, hS, uniformExponential_of_uniformStrong hβ hS⟩

/-- Strong power `β > 0` gives the row `(β, β, β)`: the exponential power `1/β`, and from it
with the `L²` bound at `p = 2` the endpoint power `β`. -/
theorem tableRow_of_strong {C : FamilyClass d} {β : ℝ} (hβ : 0 < β) (hS : UniformStrong C β) :
    TableRow C β β β :=
  tableRow_of_endpoint_strong hβ
    (uniformEndpoint_of_uniformExponential hβ (uniformL2_of_uniformStrong hS)
      (uniformExponential_of_uniformStrong hβ hS)) hS

/-- Endpoint power `α ≥ 0` gives the row `(α, α + 1, α + 1)`. -/
theorem tableRow_of_endpoint {C : FamilyClass d} {α : ℝ} (hα : 0 ≤ α)
    (hE : UniformEndpoint C α) : TableRow C α (α + 1) (α + 1) :=
  tableRow_of_endpoint_strong (by linarith) hE (uniformStrong_of_uniformEndpoint hα hE)

/-- `DyadicClassesTableFromClassEstimates`: the table from the individual estimates. The first and the
coupled rows combine the supplied endpoint and strong powers; the weakly incomparable and
coordinate-subset rows follow from their strong powers; the signed row follows from its
endpoint power; the incomparable row is the weakly incomparable row restricted to the
subclass of incomparable families. -/
theorem dyadicClassesTableFromClassEstimates : DyadicClassesTableFromClassEstimates := by
  intro hJMZ hFull hWI hSigned hCoupled hSub
  refine ⟨fun m d hm hd => ?_, fun d hd => ?_⟩
  · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hWIrow := tableRow_of_strong hm1 (hWI m d hm hd)
    refine ⟨tableRow_of_endpoint_strong (by linarith) (hJMZ m d hm hd) (hFull m d hm hd),
      ?_, hWIrow, ?_, fun k hk hkm => tableRow_of_strong (by exact_mod_cast hk)
        (hSub m d k hk hkm hd)⟩
    · obtain ⟨h1, h2, h3, -⟩ := classInclusionTransfer m d (weaklyIncomparableClass d)
        (incomparableClass d) (fun E hE => incomparableWeaklyIncomparable m d E (by omega) hE)
        ((m : ℝ) - 1) ((m : ℝ) - 1) ((m : ℝ) - 1)
      exact ⟨h1 hWIrow.1, h2 hWIrow.2.1, h3 hWIrow.2.2⟩
    · have h := tableRow_of_endpoint (by linarith) (hSigned m d hm hd)
      rwa [show (m : ℝ) - 2 + 1 = (m : ℝ) - 1 by ring] at h
  · obtain ⟨hE, hS⟩ := hCoupled d hd
    exact tableRow_of_endpoint_strong (by norm_num) hE hS

/-! ### Sharpness

The sharpness parts follow from their witnesses through `LowerBoundTransfers`
and `ClassInclusionTransfer`. Two elementary facts are used: strong powers are closed upward,
since `p' = p/(p-1) ≥ 1`, and the uniform `L²` bound for every class comes from the strong
bound for all dyadic rectangles at `p = 2`. -/

/-- A strong bound persists when its constant is enlarged. -/
lemma StrongBound.mono_const {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {E : Set (Rectangle d)} {p B B' : ℝ} (h : StrongBound μ S E p B) (hB : B ≤ B') :
    StrongBound μ S E p B' := fun f hf =>
  (h f hf).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hB) zero_le)

/-- Strong powers are closed upward: for `1 < p ≤ 2` the dual exponent `p' = p/(p-1)` is at
least `1`, so `C (p')^β ≤ max C 0 · (p')^{β'}` for `β ≤ β'`. -/
theorem UniformStrong.mono {C : FamilyClass d} {β β' : ℝ} (h : UniformStrong C β)
    (hββ' : β ≤ β') : UniformStrong C β' := by
  obtain ⟨K, hK⟩ := h
  refine ⟨max K 0, fun G E hE hCE p hp1 hp2 => ?_⟩
  have hp' : 1 ≤ p / (p - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  refine StrongBound.mono_const (hK G E hE hCE p hp1 hp2) ?_
  calc K * (p / (p - 1)) ^ β ≤ max K 0 * (p / (p - 1)) ^ β :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
    _ ≤ max K 0 * (p / (p - 1)) ^ β' :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp' hββ')
          (le_max_right _ _)

/-- A lower bound for the positive strong powers below `β₀ > 0` is a lower bound for all
strong powers below `β₀`: a power `β ≤ 0` would give the power `β₀/2` by upward closure. -/
theorem not_uniformStrong_of_pos {C : FamilyClass d} {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (h : ∀ β : ℝ, 0 < β → β < β₀ → ¬ UniformStrong C β) :
    ∀ β < β₀, ¬ UniformStrong C β := by
  intro β hβ hS
  by_cases hβ0 : 0 < β
  · exact h β hβ0 hβ hS
  · exact h (β₀ / 2) (by linarith) (by linarith) (hS.mono (by linarith))

/-- Every incomparable family is weakly incomparable (`IncomparableWeaklyIncomparable`). -/
theorem incomparableClass_le_weaklyIncomparableClass (hm : 0 < m) :
    ∀ E, incomparableClass d E → weaklyIncomparableClass d E :=
  fun E hE => incomparableWeaklyIncomparable m d E hm hE

/-- Every class has the uniform `L²` bound of all dyadic rectangles: `FullGridStrong` at
`p = 2`, passed to the class by `ClassInclusionTransfer`. -/
theorem uniformL2_of_fullGridStrong (hFull : FullGridStrong) (hm : 2 ≤ m) (hd : ∀ i, 0 < d i)
    (C : FamilyClass d) : UniformL2 C :=
  (classInclusionTransfer m d (allRectangles d) C (fun _ _ => trivial) 0 0 0).2.2.2
    (uniformL2_of_uniformStrong (hFull m d hm hd))

/-- `IncomparableSharpnessOfWitness` (`m ≥ 3`): the sparse examples of
the sparse-overlap sharpness argument exclude the exponential powers `1/γ` with `γ < m - 1`; the third item of
`LowerBoundTransfers` with `γ₀ = m - 1` then excludes the positive strong powers below
`m - 1`, and upward closure the others. The weakly incomparable lower bounds follow from the
incomparable ones by class inclusion. -/
theorem incomparableSharpnessOfWitness : IncomparableSharpnessOfWitness := by
  intro hW m d hm hd
  have hm2 : 2 ≤ m := by omega
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hexp := hW m d hm hd
  have hstrong : ∀ β : ℝ, β < (m : ℝ) - 1 → ¬ UniformStrong (incomparableClass d) β :=
    not_uniformStrong_of_pos hm1
      ((lowerBoundTransfers m d hm2 hd (incomparableClass d)).2.2 ((m : ℝ) - 1) hexp)
  have hsub := incomparableClass_le_weaklyIncomparableClass (d := d) (by omega)
  refine ⟨hstrong, hexp, fun β hβ hS => ?_, fun γ hγ hγm hX => ?_⟩
  · exact hstrong β hβ ((classInclusionTransfer m d _ _ hsub 0 β 0).2.1 hS)
  · exact hexp γ hγ hγm ((classInclusionTransfer m d _ _ hsub 0 0 γ).2.2.1 hX)

/-- `IncomparableEndpointSharpnessOfWitness`: the fixed-volume example
excludes the endpoint powers below `m - 1` for incomparable families with scalar factors,
and hence, by class inclusion, for weakly incomparable families. -/
theorem incomparableEndpointSharpnessOfWitness : IncomparableEndpointSharpnessOfWitness := by
  intro hW m hm
  refine ⟨hW m hm, fun α hα hαm hE => hW m hm α hα hαm ?_⟩
  exact (classInclusionTransfer m _ _ _
    (incomparableClass_le_weaklyIncomparableClass (by omega)) α 0 0).1 hE

/-- `FullGridSharpnessOfWitness`: the classical witness excludes the strong powers
below `m`; the first item of `LowerBoundTransfers` with `β₀ = m` excludes the endpoint
powers below `m - 1`, and the second, with the `L²` bound of `FullGridStrong`, the
exponential powers `1/γ` with `γ < m`. -/
theorem fullGridSharpnessOfWitness : FullGridSharpnessOfWitness := by
  intro hFull hLow m d hm hd
  have hS := hLow m d hm hd
  have T := lowerBoundTransfers m d hm hd (allRectangles d)
  exact ⟨fun α hα hαm => T.1 m hS α hα (by linarith), hS,
    T.2.1 m hS (uniformL2_of_uniformStrong (hFull m d hm hd))⟩

/-- `SignedSharpnessOfWitness`: the classical witness excludes the strong
powers below `m - 1`; the first item of `LowerBoundTransfers` with `β₀ = m - 1` excludes the
endpoint powers below `m - 2`, and the second, with the `L²` bound from `FullGridStrong`,
the exponential powers `1/γ` with `γ < m - 1`. -/
theorem signedSharpnessOfWitness : SignedSharpnessOfWitness := by
  intro hFull hLow m d hm hd
  have hS := hLow m d hm hd
  have T := lowerBoundTransfers m d hm hd (signedClass d)
  exact ⟨fun α hα hαm => T.1 ((m : ℝ) - 1) hS α hα (by linarith), hS,
    T.2.1 ((m : ℝ) - 1) hS (uniformL2_of_fullGridStrong hFull hm hd _)⟩

/-- `CoupledSharpnessOfWitness`: the classical witness excludes the strong
powers below `2`, and the second item of `LowerBoundTransfers`, with the `L²` bound from
`FullGridStrong`, the exponential powers `1/γ` with `γ < 2`. -/
theorem coupledSharpnessOfWitness : CoupledSharpnessOfWitness := by
  intro hFull hLow d hd
  have hS := hLow d hd
  have T := lowerBoundTransfers 4 d (by norm_num) hd (coupledClass d)
  exact ⟨hS, T.2.1 2 hS (uniformL2_of_fullGridStrong hFull (by norm_num) hd _)⟩

/-- `SubsetExclusionSharpnessOfWitness`: the classical witness excludes the
strong powers below `k`, and the second item of `LowerBoundTransfers`, with the `L²` bound
from `FullGridStrong`, the exponential powers `1/γ` with `γ < k`. -/
theorem subsetExclusionSharpnessOfWitness : SubsetExclusionSharpnessOfWitness := by
  intro hFull hLow m d k hk hkm hd
  have hm : 2 ≤ m := by omega
  have hS := hLow m d k hk hkm hd
  have T := lowerBoundTransfers m d hm hd (subsetExclusionClass d k)
  exact ⟨hS, T.2.1 k hS (uniformL2_of_fullGridStrong hFull hm hd _)⟩

/-- `DyadicClassesSharpnessTwoParameterOfRey` (`m = 2`): the cited examples of
Rey exclude the exponential powers `1/γ` with `γ < 1`; the third item of
`LowerBoundTransfers` with `γ₀ = 1` then excludes the positive strong powers below `1`, and
upward closure the others. The weakly incomparable lower bounds follow by class inclusion. -/
theorem dyadicClassesSharpnessTwoParameterOfRey : DyadicClassesSharpnessTwoParameterOfRey := by
  intro hRey d hd
  have hexp := hRey d hd
  have hstrong : ∀ β : ℝ, β < 1 → ¬ UniformStrong (incomparableClass d) β :=
    not_uniformStrong_of_pos one_pos
      ((lowerBoundTransfers 2 d le_rfl hd (incomparableClass d)).2.2 1 hexp)
  have hsub := incomparableClass_le_weaklyIncomparableClass (d := d) (by norm_num)
  refine ⟨hstrong, hexp, fun β hβ hS => ?_, fun γ hγ hγ1 hX => ?_⟩
  · exact hstrong β hβ ((classInclusionTransfer 2 d _ _ hsub 0 β 0).2.1 hS)
  · exact hexp γ hγ hγ1 ((classInclusionTransfer 2 d _ _ hsub 0 0 γ).2.2.1 hX)

/-- `DyadicClassesSharpnessBlocksOfWitnesses`: the block-dimension
witnesses give the incomparable and coordinate-subset endpoint lower bounds, and class
inclusion gives the weakly incomparable one. -/
theorem dyadicClassesSharpnessBlocksOfWitnesses : DyadicClassesSharpnessBlocksOfWitnesses := by
  intro hI hSub m d hm hd
  refine ⟨hI m d hm hd, fun α hα hαm hE => hI m d hm hd α hα hαm ?_,
    fun k hk hkm => hSub m d k hk hkm hd⟩
  exact (classInclusionTransfer m d _ _
    (incomparableClass_le_weaklyIncomparableClass (by omega)) α 0 0).1 hE

end Proofs

end Zygmund.DyadicFamilies
