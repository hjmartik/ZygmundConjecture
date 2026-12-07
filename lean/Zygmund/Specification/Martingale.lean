module

public import Zygmund.Definitions.Dyadic
public import Mathlib.Analysis.BoxIntegral.Partition.SubboxInduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Rectangular martingale operators

Coordinates are grouped by cube factor, so a one-coordinate average leaves all
other factors fixed. All operators below use half-open cubes.
-/

open BoxIntegral MeasureTheory Filter
open scoped BigOperators ENNReal Classical Topology

@[expose] public section

namespace Zygmund.Specification.Martingale

noncomputable section

/-- A point of `∏ i, ℝ^(d i)`, with its coordinates grouped into cube factors. -/
abbrev ProductPoint {m : ℕ} (d : Fin m → ℕ) := ∀ i, Fin (d i) → ℝ

/-- The product of the box factors, in grouped coordinates. -/
def productRectangle {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) :
    Set (ProductPoint d) :=
  {x | ∀ i, x i ∈ (cubeIco (R i))}

/-- The signed average `⟨u⟩_Q = |Q|⁻¹ ∫_Q u`. -/
def cubeMean {d : ℕ} (Q : Box (Fin d)) (u : (Fin d → ℝ) → ℝ) : ℝ :=
  (∫ x in (cubeIco Q), u x ∂volume) /
    volume.real (cubeIco Q)

/-- The averaging operator `E_Q u = 1_Q ⟨u⟩_Q`. -/
def cubeAverage {d : ℕ} (Q : Box (Fin d)) (u : (Fin d → ℝ) → ℝ) :
    (Fin d → ℝ) → ℝ :=
  (cubeIco Q).indicator (fun _ => cubeMean Q u)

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

/-- The maximal function of the signed averages over the specified family. -/
def signedFamilyMaximal {m : ℕ} {d : Fin m → ℕ} (G : Set (Rectangle d)) (f : ProductPoint d → ℝ)
    (x : ProductPoint d) : ℝ≥0∞ :=
  ⨆ R ∈ G, ⨆ (_ : x ∈ productRectangle R),
    ENNReal.ofReal |(∫ y in productRectangle R, f y ∂volume) /
      volume.real (productRectangle R)|

/-- The rectangular dyadic square function `S_D g = (∑_{R ∈ D} |Δ_R g|²)^(1/2)`,
with values in `[0, ∞]`. An index `R : halfOpenGridRectangles D` is a rectangle with its
membership proof, and `R.1` is the rectangle. -/
def squareFunction {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  (∑' R : halfOpenGridRectangles D, ENNReal.ofReal |fullDifference R.1 g x| ^ 2) ^ (1 / 2 : ℝ)

/-!
## The finite product grid

Fix a top rectangle `I` and a smallest side length `2^(-k)`.
-/

/-- The smallest cubes in `I`: grid cubes of side length `2^(-k)` contained in `I`. -/
def bottomCubes {d : ℕ} (D : HalfOpenGrid d) (I : Box (Fin d)) (k : ℤ) :
    Set (Box (Fin d)) :=
  {Q | Q ∈ D.cubes (-k) ∧ (cubeIco Q) ⊆ cubeIco I}

/-- The cubes `(D₀)°` of side larger than `2^(-k)` contained in `I`; these index
the martingale differences. "Interior" refers to the scale range. -/
def interiorCubes {d : ℕ} (D : HalfOpenGrid d) (I : Box (Fin d)) (k : ℤ) :
    Set (Box (Fin d)) :=
  {Q | (∃ l : ℤ, -k < l ∧ Q ∈ D.cubes l) ∧ (cubeIco Q) ⊆ cubeIco I}

/-- The finite cube family `D₀`: grid cubes inside `I` of side at least `2^(-k)`.
The smallest cubes are included. -/
def finiteCubes {d : ℕ} (D : HalfOpenGrid d) (I : Box (Fin d)) (k : ℤ) :
    Set (Box (Fin d)) :=
  {Q | (∃ l : ℤ, -k ≤ l ∧ Q ∈ D.cubes l) ∧ (cubeIco Q) ⊆ cubeIco I}

/-- The product finite grid `D₀ = ∏_i D₀^i`. -/
def finiteRectangles {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ) : Set (Rectangle d) :=
  {R | ∀ i, R i ∈ finiteCubes (D i) (I i) k}

/-- Constancy on each smallest cube in `I`; values on distinct cubes may differ. -/
def ConstantOnBottomCubes {d : ℕ} (D : HalfOpenGrid d) (I : Box (Fin d))
    (k : ℤ) (u : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ Q ∈ bottomCubes D I k, ∀ x ∈ cubeIco Q, ∀ y ∈ cubeIco Q, u x = u y

/-- Constancy on every product of smallest cubes in the top rectangle.
The same cutoff `2^(-k)` is used in every block. -/
def ConstantOnBottomRectangles {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ)
    (f : ProductPoint d → ℝ) : Prop :=
  ∀ J : Rectangle d, (∀ i, J i ∈ bottomCubes (D i) (I i) k) →
    ∀ x ∈ productRectangle J, ∀ y ∈ productRectangle J, f x = f y

/-- The partial indices `(D₀^A)°`: one interior cube for each `i ∈ A`. -/
def partialInterior {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ) (A : Finset (Fin m)) :
    Set (PartialRectangle d A) :=
  {K | ∀ i : A, K i ∈ interiorCubes (D i) (I i) k}

/-- `S_A g = (∑_{K^A ∈ (D₀^A)°} |Δ_{K^A} g|²)^(1/2)`: only the blocks in `A`
are differenced, and the smallest scale is excluded. -/
def partialSquareFunction {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ) (A : Finset (Fin m))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  (∑' K : partialInterior D I k A,
    ENNReal.ofReal |partialDifference A K.1 g x| ^ 2) ^ (1 / 2 : ℝ)

/-- `W g = (∑_j (S_{A_j} g)²)^(1/2)`, where `A_j` omits block `j`. -/
def combinedSquareFunction {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ)
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ≥0∞ :=
  (∑ j : Fin m, partialSquareFunction D I k (Finset.univ.erase j) g x ^ 2) ^
    (1 / 2 : ℝ)

/-- The region `K^A × I^(Aᶜ)`: blocks in `A` lie in the factors of `K`, and
the other blocks lie in those of the top rectangle `I`. -/
def partialRectangleRegion {m : ℕ} {d : Fin m → ℕ} (I : Rectangle d)
    (A : Finset (Fin m)) (K : PartialRectangle d A) : Set (ProductPoint d) :=
  {x | ∀ i, if hi : i ∈ A then x i ∈ cubeIco (K ⟨i, hi⟩)
    else x i ∈ cubeIco (I i)}

/-! ## The martingale projection and cross-coordinate averages -/

/-- The interior rectangles contained in some member of `G`.
Each rectangle occurs once, even if several members of `G` contain it. -/
def removedRectangles {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ)
    (G : Set (Rectangle d)) : Set (Rectangle d) :=
  {L | (∀ i, L i ∈ interiorCubes (D i) (I i) k) ∧
    ∃ R ∈ G, ∀ i, (cubeIco (L i)) ⊆ cubeIco (R i)}

/-- The martingale projection `F_G = f - ∑_{L ∈ D₀°, L ⊆ R ∈ G} Δ_L f`.
The top rectangle and the lower scale cutoff make the sum finite. -/
def projection {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ)
    (G : Set (Rectangle d)) (f : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ :=
  f x - ∑' L : removedRectangles D I k G, fullDifference L.1 f x

/-- The candidates `𝒜_{K^{A_j}}`: the cubes `R^j` of members `R ∈ G` whose other
factors contain those of `K`, together with all smallest cubes of `I^j`. -/
def crossCandidates {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ)
    (G : Set (Rectangle d)) (j : Fin m)
    (K : PartialRectangle d (Finset.univ.erase j)) : Set (Box (Fin (d j))) :=
  {P | ∃ R ∈ G, P = R j ∧
    ∀ i : (Finset.univ.erase j : Finset (Fin m)),
      (cubeIco (K i)) ⊆ cubeIco (R i)} ∪ bottomCubes (D j) (I j) k

/-- The partition `𝒫_{K^{A_j}}`: the maximal candidate cubes, for the box order
`≤` (containment). -/
def crossPartition {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ)
    (G : Set (Rectangle d)) (j : Fin m)
    (K : PartialRectangle d (Finset.univ.erase j)) : Set (Box (Fin (d j))) :=
  {P | Maximal (· ∈ crossCandidates D I k G j K) P}

/-- The cross-coordinate average `X_{K^{A_j}} g = ∑_{P ∈ 𝒫_{K^{A_j}}} E_P g`,
acting in block `j`. -/
def crossAverage {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ)
    (G : Set (Rectangle d)) (j : Fin m)
    (K : PartialRectangle d (Finset.univ.erase j))
    (g : ProductPoint d → ℝ) (x : ProductPoint d) : ℝ :=
  ∑' P : crossPartition D I k G j K, coordinateAverage j P.1 g x

/-- The averaging rectangles `ℬ` are the rectangles in the finite grid for which
some factor belongs to the partition determined by the other factors. -/
def averagingRectangles {m : ℕ} {d : Fin m → ℕ}
    (D : ∀ i, HalfOpenGrid (d i)) (I : Rectangle d) (k : ℤ)
    (G : Set (Rectangle d)) : Set (Rectangle d) :=
  {R | R ∈ finiteRectangles D I k ∧
    ∃ j, R j ∈ crossPartition D I k G j (fun i => R i)}

end

end Zygmund.Specification.Martingale
