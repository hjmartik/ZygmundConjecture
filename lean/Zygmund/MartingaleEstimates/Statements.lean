module

public import Zygmund.Rectangles.Definitions
public import Mathlib.Analysis.BoxIntegral.Partition.SubboxInduction
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Independent statements for maximal operators, martingale projections and sparse overlap

`Zygmund.Rectangles.Definitions` supplies the cube grids, rectangles,
products of grid cubes, weak incomparability, sparseness, the shadow, the
overlap, the Lebesgue maximal function `maximal` on flattened points and the
dyadic `Φ`-Zygmund rectangles. This file adds the coordinate averaging and
martingale-difference operators, the finite grids and the projection used in
the finite maximal argument, and then states the results as propositions.
It imports only Mathlib and that definition module.

## Conventions

* The operators act in grouped coordinates `x = (x i)_i ∈ ∏ i, ℝ^(d i)`
  (`ProductPoint d`). The main theorem uses flattened points `Point d`; the two
  are identified by `finSigmaFinEquiv`, block by block.
* A box denotes the product of its intervals `(lower, upper]`. All measures are
  Lebesgue measure; `volume.real` is the volume as a real number.
* `eLpNorm g (ENNReal.ofReal p) volume` is the `L^p` norm `‖g‖_p` with values in
  `[0, ∞]`; `MemLp f (ENNReal.ofReal p) volume` means `f ∈ L^p`.
* `p / (p - 1)` is the conjugate exponent `p'`. Real powers with real exponents
  use `Real.rpow` on positive bases.
* A grid index `k` is a side-length exponent: cubes of `D.cubes l` have side `2 ^ l`.
  The smallest side length of the finite grids below is `2 ^ (-k)`.
* `totalDim` is the total dimension `d = ∑ i, d i`. A constant chosen after
  `m` and `totalDim`, before the block dimensions, depends only on `m` and `d`.
-/

open BoxIntegral MeasureTheory Filter
open scoped BigOperators ENNReal Classical Topology

@[expose] public section

namespace Zygmund.Dyadic.Specification

open Zygmund.RectangleGeometry

noncomputable section

/-! ## Coordinate averages and martingale differences -/

/-- A point of `∏ i, ℝ^(d i)`, with its coordinates grouped into cube factors. -/
abbrev ProductPoint {m : ℕ} (d : Fin m → ℕ) := ∀ i, Fin (d i) → ℝ

/-- The product of the box factors, in grouped coordinates. -/
def productRectangle {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) :
    Set (ProductPoint d) :=
  {x | ∀ i, x i ∈ (R i : Set (Fin (d i) → ℝ))}

/-- The signed average `⟨u⟩_Q = |Q|⁻¹ ∫_Q u`. -/
def cubeMean {d : ℕ} (Q : Box (Fin d)) (u : (Fin d → ℝ) → ℝ) : ℝ :=
  (∫ x in (Q : Set (Fin d → ℝ)), u x ∂volume) /
    volume.real (Q : Set (Fin d → ℝ))

/-- The averaging operator `E_Q u = 1_Q ⟨u⟩_Q`. -/
def cubeAverage {d : ℕ} (Q : Box (Fin d)) (u : (Fin d → ℝ) → ℝ) :
    (Fin d → ℝ) → ℝ :=
  (Q : Set (Fin d → ℝ)).indicator (fun _ => cubeMean Q u)

/-- The martingale difference `Δ_Q u = ∑_{J ∈ ch(Q)} E_J u - E_Q u`.
`Prepartition.splitCenter Q` cuts each side at its midpoint, giving the `2^d`
dyadic children of `Q`. -/
def cubeDifference {d : ℕ} (Q : Box (Fin d)) (u : (Fin d → ℝ) → ℝ) :
    (Fin d → ℝ) → ℝ :=
  (∑ J ∈ (Prepartition.splitCenter Q).boxes, cubeAverage J u) - cubeAverage Q u

/-- `E_Q` acting in coordinate block `i`. `Function.update x i y` replaces the
`i`th block of `x` by `y` and leaves the other blocks unchanged. -/
def coordinateAverage {m : ℕ} {d : Fin m → ℕ} (i : Fin m)
    (Q : Box (Fin (d i))) (f : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ :=
  cubeAverage Q (fun y => f (Function.update x i y)) (x i)

/-- `Δ_Q` acting in coordinate block `i`, with the other blocks held fixed. -/
def coordinateDifference {m : ℕ} {d : Fin m → ℕ} (i : Fin m)
    (Q : Box (Fin (d i))) (f : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ :=
  cubeDifference Q (fun y => f (Function.update x i y)) (x i)

/-- A tuple `K^A = (K^i)_{i ∈ A}` of cubes in the selected coordinate blocks.
An index `i : A` is a block index together with the assertion that it lies in `A`. -/
abbrev PartialRectangle {m : ℕ} (d : Fin m → ℕ) (A : Finset (Fin m)) :=
  ∀ i : A, Box (Fin (d i))

/-- `E_{K^A} = ∏_{i ∈ A} E_{K^i}`. The sorted list and `foldr` compose the
one-block operators in increasing block order: `E_{i₁}(E_{i₂}(… f))`.
For the empty set this is the identity. -/
def partialAverage {m : ℕ} {d : Fin m → ℕ} (A : Finset (Fin m))
    (K : PartialRectangle d A) (f : ProductPoint d → ℝ) : ProductPoint d → ℝ :=
  ((Finset.univ : Finset A).sort (· ≤ ·)).foldr
    (fun i g => coordinateAverage i.1 (K i) g) f

/-- The full averaging operator `E_R = ∏_i E_{R^i}`. -/
def fullAverage {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d)
    (f : ProductPoint d → ℝ) : ProductPoint d → ℝ :=
  partialAverage Finset.univ (fun i => R i) f

/-- `Δ_{K^A} = ∏_{i ∈ A} Δ_{K^i}`, composed in the same block order.
Blocks outside `A` are left unchanged. -/
def partialDifference {m : ℕ} {d : Fin m → ℕ} (A : Finset (Fin m))
    (K : PartialRectangle d A) (f : ProductPoint d → ℝ) : ProductPoint d → ℝ :=
  ((Finset.univ : Finset A).sort (· ≤ ·)).foldr
    (fun i g => coordinateDifference i.1 (K i) g) f

/-- The rectangular martingale difference `Δ_R = ∏_i Δ_{R^i}`. -/
def fullDifference {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d)
    (f : ProductPoint d → ℝ) : ProductPoint d → ℝ :=
  partialDifference Finset.univ (fun i => R i) f

/-! ## Maximal and square functions -/

/-- `M_G f(x) = sup_{R ∈ G, x ∈ R} |R|⁻¹ ∫_R |f|` in grouped coordinates, with
values in `[0, ∞]`. It is zero when no member of `G` contains `x`. -/
def productMaximal {m : ℕ} {d : Fin m → ℕ} (G : Set (Rectangle d))
    (f : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  ⨆ R ∈ G, ⨆ (_ : x ∈ productRectangle R),
    (∫⁻ y in productRectangle R, ENNReal.ofReal |f y| ∂volume) /
      volume (productRectangle R)

/-- The signed dyadic maximal function `𝓜_D g(x) = sup_{R ∈ D, x ∈ R} |⟨g⟩_R|`,
with values in `[0, ∞]`. The absolute value is taken after the integral. -/
def signedMaximal {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  ⨆ R ∈ gridRectangles D, ⨆ (_ : x ∈ productRectangle R),
    ENNReal.ofReal |(∫ y in productRectangle R, g y ∂volume) /
      volume.real (productRectangle R)|

/-- The rectangular dyadic square function `S_D g = (∑_{R ∈ D} |Δ_R g|²)^(1/2)`,
with values in `[0, ∞]`. An index `R : gridRectangles D` is a rectangle with its
membership proof, and `R.1` is the rectangle. -/
def squareFunction {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  (∑' R : gridRectangles D, ENNReal.ofReal |fullDifference R.1 g x| ^ 2) ^ (1 / 2 : ℝ)

/-! ## The finite setting of the finite maximal argument

Fix a top rectangle `I = I₀` and the smallest side length `2^(-k)`. -/

/-- The smallest cubes in `I`: grid cubes of side length `2^(-k)` contained in `I`. -/
def bottomCubes {d : ℕ} (D : CubeGrid d) (I : Box (Fin d)) (k : ℤ) :
    Set (Box (Fin d)) :=
  {Q | Q ∈ D.cubes (-k) ∧ (Q : Set (Fin d → ℝ)) ⊆ I}

/-- The cubes `(D₀)°` of side larger than `2^(-k)` contained in `I`; these index
the martingale differences. "Interior" refers to the scale range. -/
def interiorCubes {d : ℕ} (D : CubeGrid d) (I : Box (Fin d)) (k : ℤ) :
    Set (Box (Fin d)) :=
  {Q | (∃ l : ℤ, -k < l ∧ Q ∈ D.cubes l) ∧ (Q : Set (Fin d → ℝ)) ⊆ I}

/-- The finite cube family `D₀`: grid cubes inside `I` of side at least `2^(-k)`.
The smallest cubes are included. -/
def finiteCubes {d : ℕ} (D : CubeGrid d) (I : Box (Fin d)) (k : ℤ) :
    Set (Box (Fin d)) :=
  {Q | (∃ l : ℤ, -k ≤ l ∧ Q ∈ D.cubes l) ∧ (Q : Set (Fin d → ℝ)) ⊆ I}

/-- The product finite grid `D₀ = ∏_i D₀^i`. -/
def finiteRectangles {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) : Set (Rectangle d) :=
  {R | ∀ i, R i ∈ finiteCubes (D i) (I i) k}

/-- Constancy on each smallest cube in `I`; values on distinct cubes may differ. -/
def ConstantOnBottomCubes {d : ℕ} (D : CubeGrid d) (I : Box (Fin d))
    (k : ℤ) (u : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ Q ∈ bottomCubes D I k, ∀ x ∈ Q, ∀ y ∈ Q, u x = u y

/-- Constancy on every product of smallest cubes in the top rectangle.
The same cutoff `2^(-k)` is used in every block. -/
def ConstantOnBottomRectangles {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ)
    (f : ProductPoint d → ℝ) : Prop :=
  ∀ J : Rectangle d, (∀ i, J i ∈ bottomCubes (D i) (I i) k) →
    ∀ x ∈ productRectangle J, ∀ y ∈ productRectangle J, f x = f y

/-- The partial indices `(D₀^A)°`: one interior cube for each `i ∈ A`. -/
def partialInterior {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) (A : Finset (Fin m)) :
    Set (PartialRectangle d A) :=
  {K | ∀ i : A, K i ∈ interiorCubes (D i) (I i) k}

/-- `S_A g = (∑_{K^A ∈ (D₀^A)°} |Δ_{K^A} g|²)^(1/2)`: only the blocks in `A`
are differenced, and the smallest scale is excluded. -/
def partialSquareFunction {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) (A : Finset (Fin m))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  (∑' K : partialInterior D I k A,
    ENNReal.ofReal |partialDifference A K.1 g x| ^ 2) ^ (1 / 2 : ℝ)

/-- `W g = (∑_j (S_{A_j} g)²)^(1/2)`, where `A_j` omits block `j`. -/
def combinedSquareFunction {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ)
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  (∑ j : Fin m, partialSquareFunction D I k (Finset.univ.erase j) g x ^ 2) ^
    (1 / 2 : ℝ)

/-- The region `K^A × I^(Aᶜ)`: blocks in `A` lie in the factors of `K`, and
the other blocks lie in those of the top rectangle `I`. -/
def partialRectangleRegion {m : ℕ} {d : Fin m → ℕ} (I : Rectangle d)
    (A : Finset (Fin m)) (K : PartialRectangle d A) : Set (ProductPoint d) :=
  {x | ∀ i, if hi : i ∈ A then x i ∈ (K ⟨i, hi⟩ : Set (Fin (d i) → ℝ))
    else x i ∈ (I i : Set (Fin (d i) → ℝ))}

/-! ## The projection and cross-coordinate averages -/

/-- The interior rectangles contained in some member of `G`.
Each rectangle occurs once, even if several members of `G` contain it. -/
def removedRectangles {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ)
    (G : Set (Rectangle d)) : Set (Rectangle d) :=
  {L | (∀ i, L i ∈ interiorCubes (D i) (I i) k) ∧
    ∃ R ∈ G, ∀ i, (L i : Set (Fin (d i) → ℝ)) ⊆ R i}

/-- The projection `F_G = f - ∑_{L ∈ D₀°, L ⊆ R ∈ G} Δ_L f`
(the martingale projection). Under the standing hypotheses the index set is
finite, so `∑'` is an ordinary finite sum. -/
def projection {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ)
    (G : Set (Rectangle d)) (f : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ :=
  f x - ∑' L : removedRectangles D I k G, fullDifference L.1 f x

/-- The candidates `𝒜_{K^{A_j}}`: the cubes `R^j` of members `R ∈ G` whose other
factors contain those of `K`, together with all smallest cubes of `I^j`. -/
def crossCandidates {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ)
    (G : Set (Rectangle d)) (j : Fin m)
    (K : PartialRectangle d (Finset.univ.erase j)) : Set (Box (Fin (d j))) :=
  {P | ∃ R ∈ G, P = R j ∧
    ∀ i : (Finset.univ.erase j : Finset (Fin m)),
      (K i : Set (Fin (d i) → ℝ)) ⊆ R i} ∪ bottomCubes (D j) (I j) k

/-- The partition `𝒫_{K^{A_j}}`: the maximal candidate cubes, for the box order
`≤` (containment). -/
def crossPartition {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ)
    (G : Set (Rectangle d)) (j : Fin m)
    (K : PartialRectangle d (Finset.univ.erase j)) : Set (Box (Fin (d j))) :=
  {P | Maximal (· ∈ crossCandidates D I k G j K) P}

/-- The cross-coordinate average `X_{K^{A_j}} g = ∑_{P ∈ 𝒫_{K^{A_j}}} E_P g`,
acting in block `j`. -/
def crossAverage {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ)
    (G : Set (Rectangle d)) (j : Fin m)
    (K : PartialRectangle d (Finset.univ.erase j))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ :=
  ∑' P : crossPartition D I k G j K, coordinateAverage j P.1 g x

/-- The averaging rectangles `ℬ` are the
members of the finite product grid whose `j`th factor belongs to the partition
determined by the other factors, for at least one block `j`. -/
def averagingRectangles {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ)
    (G : Set (Rectangle d)) : Set (Rectangle d) :=
  {R | R ∈ finiteRectangles D I k ∧
    ∃ j, R j ∈ crossPartition D I k G j (fun i => R i)}

/-! ## Product maximal and square functions -/

/-- The iterated ordinary dyadic maximal inequality `‖M_D g‖_p ≤ (p')^m ‖g‖_p`,
`1 < p < ∞`, for products of `m ≥ 1` cube grids (the product of one-parameter dyadic maximal bounds). -/
def OrdinaryProductMaximalEstimate : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (p : ℝ), 1 < p →
      ∀ (g : ProductPoint d → ℝ), MemLp g (ENNReal.ofReal p) volume →
        eLpNorm (productMaximal (gridRectangles D) g) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal ((p / (p - 1)) ^ m) * eLpNorm g (ENNReal.ofReal p) volume

/-- Product maximal square-function estimate: if
`g = ∑_{R ∈ H} Δ_R g` for a finite `H ⊆ D`, then
`‖𝓜_D g‖_p ≤ 2^(6d+10) ‖S_D g‖_p` for `1 ≤ p ≤ 3/2`, where `d = ∑ i, d i`.
Here `m ≥ 1`; both operators use the whole product grid. -/
def MaximalSquareFunctionEstimate : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (H : Finset (Rectangle d)),
      (H : Set (Rectangle d)) ⊆ gridRectangles D →
      ∀ (g : ProductPoint d → ℝ),
        g = (fun x => ∑ R ∈ H, fullDifference R g x) →
        ∀ (p : ℝ), 1 ≤ p → p ≤ 3 / 2 →
          eLpNorm (signedMaximal D g) (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal ((2 : ℝ) ^ (6 * (∑ i, d i) + 10)) *
              eLpNorm (squareFunction D g) (ENNReal.ofReal p) volume

/-! ## The maximal theorem -/

/-- Maximal estimate for weakly incomparable families:
for `m ≥ 2` and a weakly incomparable family of products of grid cubes,
`‖M_G f‖_p ≤ C (p')^(m-1) ‖f‖_p` for every `1 < p < ∞`.
The constant `C` depends only on `m` and the total dimension. The maximal function
is the Lebesgue maximal function `maximal` of the common definitions. -/
def WeaklyIncomparableMaximalEstimate : Prop :=
  ∀ (m totalDim : ℕ), 2 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
      ∀ (grids : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)),
        G ⊆ gridRectangles grids → WeaklyIncomparable G →
        ∀ (p : ℝ), 1 < p →
          ∀ (f : Point d → ℝ), MemLp f (ENNReal.ofReal p) volume →
            eLpNorm (maximal G f) (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
                eLpNorm f (ENNReal.ofReal p) volume

/-! ## The projection and the reduction to square functions

The standing hypotheses of `m ≥ 2`; a top rectangle `I` of grid cubes
with `2^(-k) ≤ ℓ(I^i)`; `f` supported on `I`, strictly positive there and
constant on the smallest product cubes; and `G ⊆ D₀`. -/

/-- Preserved averages: for weakly incomparable
`G ⊆ D₀`, `E_R f = E_R F_G` for every `R ∈ G`, as functions. -/
def ProjectionPreservesAverages : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ),
      (∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l) →
      ∀ (f : ProductPoint d → ℝ),
        (∀ x ∉ productRectangle I, f x = 0) →
        (∀ x ∈ productRectangle I, 0 < f x) →
        ConstantOnBottomRectangles D I k f →
        ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
          WeaklyIncomparable G → ∀ R ∈ G,
            fullAverage R f = fullAverage R (projection D I k G f)

/-- Averages in fewer coordinates (the formula in fewer coordinates): for
every `G ⊆ D₀`, `R ∈ G` and `x ∈ R`,
`E_R F_G(x) = ∑_{B ⊊ {1,…,m}} (-1)^(m+1+|B|) (∏_{i ∈ B} E_{R^i}) F_G(x)`.
For the empty set the operator product is the identity, so it contributes
`(-1)^(m+1) F_G(x)`. -/
def ProjectionPartialAverages : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ),
      (∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l) →
      ∀ (f : ProductPoint d → ℝ),
        (∀ x ∉ productRectangle I, f x = 0) →
        (∀ x ∈ productRectangle I, 0 < f x) →
        ConstantOnBottomRectangles D I k f →
        ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
          let F := projection D I k G f
          ∀ R ∈ G, ∀ x ∈ productRectangle R,
            fullAverage R F x =
              ∑ B ∈ (Finset.univ : Finset (Fin m)).ssubsets,
                (-1 : ℝ) ^ (m + 1 + B.card) * partialAverage B (fun i => R i) F x

/-- Differences of the projected function: for every block `j`
and `K^{A_j} ∈ D₀^{A_j}`, `Δ_{K^{A_j}} F_G = X_{K^{A_j}} Δ_{K^{A_j}} f`, as functions. -/
def ProjectionDifferences : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ),
      (∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l) →
      ∀ (f : ProductPoint d → ℝ),
        (∀ x ∉ productRectangle I, f x = 0) →
        (∀ x ∈ productRectangle I, 0 < f x) →
        ConstantOnBottomRectangles D I k f →
        ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
          ∀ (j : Fin m) (K : PartialRectangle d (Finset.univ.erase j)),
            (∀ i : (Finset.univ.erase j : Finset (Fin m)),
              K i ∈ finiteCubes (D i) (I i) k) →
            partialDifference (Finset.univ.erase j) K (projection D I k G f) =
              crossAverage D I k G j K (partialDifference (Finset.univ.erase j) K f)

/-- The containment of averaging rectangles: every averaging rectangle all of
whose factors lie above the smallest scale (`R ∈ ℬ ∩ D₀°`) is contained,
factor by factor, in some member of `G`. -/
def AveragingRectangleContainment : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ),
      (∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l) →
      ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
        ∀ R ∈ averagingRectangles D I k G,
          (∀ i, R i ∈ interiorCubes (D i) (I i) k) →
            ∃ S ∈ G, ∀ i, (R i : Set (Fin (d i) → ℝ)) ⊆ S i

/-- Enlarging the family to `Ĝ = G ∪ ℬ` preserves the projection:
`F_Ĝ = F_G`. Also, `Ĝ` is weakly
incomparable when `G` is. -/
def AveragingFamilyGeometry : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ),
      (∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l) →
      ∀ (f : ProductPoint d → ℝ),
        (∀ x ∉ productRectangle I, f x = 0) →
        (∀ x ∈ productRectangle I, 0 < f x) →
        ConstantOnBottomRectangles D I k f →
        ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
          let Ghat := G ∪ averagingRectangles D I k G
          projection D I k Ghat f = projection D I k G f ∧
            (WeaklyIncomparable G → WeaklyIncomparable Ghat)

/-- Representation of the averages (the formula in fewer coordinates on the enlarged family): for weakly
incomparable `G`, every `R ∈ Ĝ` and `x ∈ R`,
`E_R f(x) = ∑_{B ⊊ {1,…,m}} (-1)^(m+1+|B|) (∏_{i ∈ B} E_{R^i}) F_G(x)`. -/
def RepresentationOfAverages : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ),
      (∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l) →
      ∀ (f : ProductPoint d → ℝ),
        (∀ x ∉ productRectangle I, f x = 0) →
        (∀ x ∈ productRectangle I, 0 < f x) →
        ConstantOnBottomRectangles D I k f →
        ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
          WeaklyIncomparable G →
          let F := projection D I k G f
          ∀ R ∈ G ∪ averagingRectangles D I k G, ∀ x ∈ productRectangle R,
            fullAverage R f x =
              ∑ B ∈ (Finset.univ : Finset (Fin m)).ssubsets,
                (-1 : ℝ) ^ (m + 1 + B.card) * partialAverage B (fun i => R i) F x

/-- Reduction to square functions: for weakly
incomparable `G` and `1 < p ≤ 3/2`,
`‖M_Ĝ f‖_p ≤ C (p')^(m-2) ‖f‖_p + C ‖W F‖_p`, where `F = F_G`.
The constant depends only on `m` and the total dimension. -/
def MaximalSquareFunctionReduction : Prop :=
  ∀ (m totalDim : ℕ), 2 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
      ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ),
        (∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l) →
        ∀ (f : ProductPoint d → ℝ),
          (∀ x ∉ productRectangle I, f x = 0) →
          (∀ x ∈ productRectangle I, 0 < f x) →
          ConstantOnBottomRectangles D I k f →
          ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
            WeaklyIncomparable G → ∀ (p : ℝ), 1 < p → p ≤ 3 / 2 →
              let F := projection D I k G f
              let Ghat := G ∪ averagingRectangles D I k G
              eLpNorm (productMaximal Ghat f) (ENNReal.ofReal p) volume ≤
                ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 2)) *
                    eLpNorm f (ENNReal.ofReal p) volume +
                  ENNReal.ofReal C *
                    eLpNorm (combinedSquareFunction D I k F) (ENNReal.ofReal p) volume

/-! ## The finite maximal estimate and weighted square functions -/

/-- Finite maximal estimate: let `m ≥ 2`, let
`I₀` be a product of grid cubes and `G ⊆ D` weakly incomparable with every member
contained in `I₀` and of side lengths at least `2^(-k)` (that is, `G ⊆ D₀`, a
finite family). If `f` is supported on `I₀`, strictly positive there and
constant on every smallest product cube, then `‖M_G f‖_p ≤ C (p')^(m-1) ‖f‖_p`
for every `1 < p < ∞`. The constant depends only on `m` and the total dimension. -/
def FiniteMaximalEstimate : Prop :=
  ∀ (m totalDim : ℕ), 2 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
      ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ),
        (∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l) →
        ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
          WeaklyIncomparable G →
          ∀ (f : ProductPoint d → ℝ),
            (∀ x ∉ productRectangle I, f x = 0) →
            (∀ x ∈ productRectangle I, 0 < f x) →
            ConstantOnBottomRectangles D I k f →
            ∀ (p : ℝ), 1 < p →
              eLpNorm (productMaximal G f) (ENNReal.ofReal p) volume ≤
                ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
                  eLpNorm f (ENNReal.ofReal p) volume

/-- A scalar estimate for `Ψ_p(a,b) = a² / b^(2-p)`:
for `1 < p ≤ 2`, real `a, h, η` and `b > 0` with `b + η > 0`,
`Ψ_p(a+h, b+η) - Ψ_p(a,b) - 2ah/b^(2-p) + (2-p)a²η/b^(3-p) ≥
(p-1)/(3-p) · h² / max{b, b+η}^(2-p)`. -/
def ScalarEstimate : Prop :=
  ∀ (p a h b eta : ℝ), 1 < p → p ≤ 2 → 0 < b → 0 < b + eta →
    (p - 1) / (3 - p) * (h ^ 2 / (max b (b + eta)) ^ (2 - p)) ≤
      (a + h) ^ 2 / (b + eta) ^ (2 - p) - a ^ 2 / b ^ (2 - p) -
        2 * a * h / b ^ (2 - p) + (2 - p) * a ^ 2 * eta / b ^ (3 - p)

/-- A weighted square-function estimate: for one
cube grid in `ℝ^d`, a top cube `I` of side at least `2^(-k)`, functions `u, v`
constant on the smallest cubes of `I` with `v > 0` on `I`, and `1 < p ≤ 2`,
`∑_{Q ∈ D₀°} ∫_Q |Δ_Q u|² / ⟨v⟩_Q^(2-p) ≤ 2^(d(2-p)) (3-p)/(p-1) ∫_I |u|² / v^(2-p)`. -/
def WeightedSquareFunctionEstimate : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (D : CubeGrid d) (I : Box (Fin d)) (k : ℤ),
    (∃ l : ℤ, I ∈ D.cubes l ∧ -k ≤ l) →
    ∀ (u v : (Fin d → ℝ) → ℝ),
      ConstantOnBottomCubes D I k u → ConstantOnBottomCubes D I k v →
      (∀ x ∈ I, 0 < v x) →
      ∀ (p : ℝ), 1 < p → p ≤ 2 →
        (∑' Q : interiorCubes D I k,
          ∫⁻ x in (Q.1 : Set (Fin d → ℝ)),
            ENNReal.ofReal ((cubeDifference Q.1 u x) ^ 2 /
              (cubeMean Q.1 v) ^ (2 - p)) ∂volume) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
            ∫⁻ x in (I : Set (Fin d → ℝ)),
              ENNReal.ofReal ((u x) ^ 2 / (v x) ^ (2 - p)) ∂volume

/-- A product square-function estimate: for every
nonempty block set `A` and `1 < p ≤ 2`,
`∑_{K^A ∈ (D₀^A)°} ∫_{K^A × I₀^(Aᶜ)} |Δ_{K^A} f|² / (E_{K^A} f)^(2-p)
≤ 2^((2-p) ∑_{i ∈ A} d_i) ((3-p)/(p-1))^|A| ‖f‖_p^p`. -/
def ProductWeightedSquareFunctionEstimate : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ),
      (∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l) →
      ∀ (f : ProductPoint d → ℝ),
        (∀ x ∉ productRectangle I, f x = 0) →
        (∀ x ∈ productRectangle I, 0 < f x) →
        ConstantOnBottomRectangles D I k f →
        ∀ (A : Finset (Fin m)), A.Nonempty →
          ∀ (p : ℝ), 1 < p → p ≤ 2 →
            (∑' K : partialInterior D I k A,
              ∫⁻ x in partialRectangleRegion I A K.1,
                ENNReal.ofReal ((partialDifference A K.1 f x) ^ 2 /
                  (partialAverage A K.1 f x) ^ (2 - p)) ∂volume) ≤
              ENNReal.ofReal ((2 : ℝ) ^ ((2 - p) * ∑ i ∈ A, (d i : ℝ)) *
                ((3 - p) / (p - 1)) ^ A.card) *
                  eLpNorm f (ENNReal.ofReal p) volume ^ p

/-- A square-function estimate for the projected function:
for `1 < p ≤ 2`,
`∫_{I₀} (W F)² / (M_ℬ f)^(2-p) ≤ C (p')^(m-1) ‖f‖_p^p`, with `F = F_G`.
The constant depends only on `m` and the total dimension. -/
def ProjectedSquareFunctionEstimate : Prop :=
  ∀ (m totalDim : ℕ), 2 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
      ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ),
        (∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l ∧ -k ≤ l) →
        ∀ (f : ProductPoint d → ℝ),
          (∀ x ∉ productRectangle I, f x = 0) →
          (∀ x ∈ productRectangle I, 0 < f x) →
          ConstantOnBottomRectangles D I k f →
          ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
            ∀ (p : ℝ), 1 < p → p ≤ 2 →
              let F := projection D I k G f
              let B := averagingRectangles D I k G
              (∫⁻ x in productRectangle I,
                combinedSquareFunction D I k F x ^ 2 /
                  productMaximal B f x ^ (2 - p) ∂volume) ≤
                ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
                  eLpNorm f (ENNReal.ofReal p) volume ^ p

/-! ## The sparse-overlap sharpness argument: sharpness for sparse `Φ`-Zygmund families -/

/-- Sharpness under incomparability (sharpness of sparse overlap under weak incomparability): let
`m = n + 1 ≥ 3`, `0 < η < 1` and `Φ(k₁,…,k_{m-1}) = k₁ + ⋯ + k_{m-1}`. For every
choice of grids there is one sequence of finite incomparable `η`-sparse families
`G_N ⊆ 𝒵_Φ`, `N ≥ 2`, with shadows of measure one, such that
`∫_{sh(G_N)} [exp(c h_{G_N}^β) - 1] → ∞` for every `c > 0` and `β > 1/(m-1)`.
The sequence is chosen before `c` and `β`. The real indicator sum
`h_{G_N}(x) = ∑_{R ∈ G_N} 1_R(x)` is the overlap of the finite family. -/
def PhiSparseSharpness : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (d : Fin (n + 1) → ℕ), (∀ i, 0 < d i) →
    ∀ (grids : ∀ i, CubeGrid (d i)) (eta : ℝ), 0 < eta → eta < 1 →
      ∃ G : ℕ → Finset (Rectangle d),
        (∀ N : ℕ, 2 ≤ N →
          (G N : Set (Rectangle d)) ⊆
              dyadicZygmundRectangles grids (fun k : Fin n → ℤ => ∑ i, k i) ∧
            Incomparable (G N : Set (Rectangle d)) ∧
            Sparse eta (G N : Set (Rectangle d)) ∧
            volume (shadow (G N : Set (Rectangle d))) = 1) ∧
        ∀ (c beta : ℝ), 0 < c → 1 / (n : ℝ) < beta →
          Tendsto (fun N : ℕ =>
            ∫ x in shadow (G N : Set (Rectangle d)),
              (Real.exp (c * Real.rpow
                (∑ R ∈ G N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) beta) - 1)
                  ∂volume) atTop atTop

end

end Zygmund.Dyadic.Specification
