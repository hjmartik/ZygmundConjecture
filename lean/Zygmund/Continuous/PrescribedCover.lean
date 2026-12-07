module

public import Zygmund.Rectangles.Definitions
public import Zygmund.Endpoint.Specification.Statements
public import Zygmund.Weights.Specification.Statements

/-!
# Continuous scale families and dyadic covers

A point of `ℝ^d = ℝ^{d₁} × ⋯ × ℝ^{d_m}` is `x : Point d`, and a rectangle is a tuple
`R : Rectangle d` of boxes. Continuous rectangles are **open** products of cubes
(`openRectangle`), and the dyadic rectangles of the prescribed shifted grids are
`[lower, upper)` products (`rectangleIco`). For a measure `μ`,
`setAverageMaximal μ S G f x` is
`M_{G,μ} f(x) = sup_{R ∈ G, x ∈ S R} ⟨|f|⟩^μ_{S R}`, with average zero over a null set.

* `scaleRectangles S` is `𝓡(S)`: all products of axis-parallel cubes with side-length
  tuple in `S ⊆ (0, ∞)^m`, at every position.
* `roundedFamily τ S` is `𝓔^τ(S)` (the rounded side lengths): the cubes of the shifted grids
  `𝒟_τ` whose side-length exponents are the rounded exponents `n(s_i)` of a tuple
  `s ∈ S`, where `n(s) = ⌈log₂ s⌉ + 2` is `rounding s`.
* `EndpointBound μ S G α C` is the logarithmic endpoint inequality with real logarithmic power `α`, and
  `StrongBound μ S G β C` is the strong bound with power growth in p′ with real power `β`, for `1 < p ≤ 2`.
* `NormLowerBound μ S G p c` says that the `L^p(μ)` operator norm of `M_{G,μ}`, tested on
  `L^p(μ)` functions, is at least `c`.

The conditional forms assume bounds for the corresponding shifted dyadic families.
-/

open BoxIntegral MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Continuous

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted

noncomputable section

/-! ## Rectangles and families -/

/-- An open rectangle is the product of its open coordinate intervals. -/
def openRectangle {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) : Set (Point d) :=
  {x | ∀ i j, (R i).lower j < x (finSigmaFinEquiv (n := d) ⟨i, j⟩) ∧
    x (finSigmaFinEquiv (n := d) ⟨i, j⟩) < (R i).upper j}

/-- `R` is a product of cubes with side-length tuple `s`: every side of the `i`th factor
has length `s i`. -/
def HasSides {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) (s : Fin m → ℝ) : Prop :=
  ∀ i j, (R i).upper j - (R i).lower j = s i

/-- `𝓡(S)`: all products of axis-parallel cubes whose side-length tuple lies in `S`. -/
def scaleRectangles {m : ℕ} {d : Fin m → ℕ} (S : Set (Fin m → ℝ)) : Set (Rectangle d) :=
  {R | ∃ s ∈ S, HasSides R s}

/-- `𝓔^τ(S)` (the rounded side lengths): products of shifted cubes `2^k([0,1)^{dᵢ} + z + (-1)^k τᵢ/3)`
whose exponents are `n(sᵢ)` for some `s ∈ S`. -/
def roundedFamily {m : ℕ} {d : Fin m → ℕ} (tau : ∀ i, Fin (d i) → Fin 3)
    (S : Set (Fin m → ℝ)) : Set (Rectangle d) :=
  {R | ∃ s ∈ S, ∀ i, R i ∈ shiftedCubes (tau i) (rounding (s i))}

/-- The dyadic rectangles of the grids `D` whose side-length tuple lies in `S`. -/
def dyadicScaleRectangles {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i))
    (S : Set (Fin m → ℝ)) : Set (Rectangle d) :=
  {R | R ∈ gridRectangles D ∧ ∃ s ∈ S, HasSides R s}

/-- The doubling condition on a family `G` of open rectangles:
`μ(2R) ≤ D μ(R)`, where `2R` is the open concentric dilate by two. -/
def FamilyDoubling {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) (Dc : ℝ)
    (G : Set (Rectangle d)) : Prop :=
  ∀ R ∈ G, μ (concentricDilate 2 R) ≤ ENNReal.ofReal Dc * μ (openRectangle R)

/-! ## The three estimates -/

/-- The Orlicz function `u [log(e + u)]^α` with a real power `α ≥ 0`. -/
def logOrliczReal (α u : ℝ) : ℝ :=
  u * Real.log (Real.exp 1 + u) ^ α

/-- The logarithmic endpoint inequality with real logarithmic power `α` and constant `C`: for
`f ∈ L¹_loc(μ)` and `λ > 0`,
`μ{M_{G,μ} f > λ} ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^α dμ`. -/
def EndpointBound {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (α C : ℝ) : Prop :=
  ∀ f : Point d → ℝ, LocallyIntegrable f μ → ∀ lam : ℝ, 0 < lam →
    μ {x | ENNReal.ofReal lam < setAverageMaximal μ S G f x} ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) ∂μ

/-- The strong bound with power growth in p′ with real power `β` and constant `C`:
`‖M_{G,μ} f‖_{L^p(μ)} ≤ C (p')^β ‖f‖_{L^p(μ)}` for `1 < p ≤ 2` and `μ`-measurable `f`,
where `p' = p/(p-1)`. -/
def StrongBound {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (β C : ℝ) : Prop :=
  ∀ p : ℝ, 1 < p → p ≤ 2 → ∀ f : Point d → ℝ, AEMeasurable f μ →
    eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (C * (p / (p - 1)) ^ β) * eLpNorm f (ENNReal.ofReal p) μ

/-- The `L^p(μ)` operator norm of `M_{G,μ}` is at least `c`: every constant `B` with
`‖M_{G,μ} f‖_{L^p(μ)} ≤ B ‖f‖_{L^p(μ)}` for all `f ∈ L^p(μ)` satisfies `c ≤ B`. -/
def NormLowerBound {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (p c : ℝ) : Prop :=
  ∀ B : ℝ, (∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) μ →
      eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ) → c ≤ B

/-! ## Comparison with dyadic families -/

/-- The rule for rounding side lengths: `4s ≤ 2^{n(s)} < 8s` for `s > 0`. -/
def RoundingBounds : Prop :=
  ∀ s : ℝ, 0 < s → 4 * s ≤ (2 : ℝ) ^ rounding s ∧ (2 : ℝ) ^ rounding s < 8 * s

/-- The sentence after the rounded side lengths: a strict containment between intersecting members
of `𝓔^τ(S)` in coordinate `i` forces a strict inequality of the `i`th side lengths, for any
tuples of `S` from which the two members are rounded. Thus every strict sign pattern of an
intersecting pair in `𝓔^τ(S)` is realized by two tuples in `S`. -/
def RoundedStrictOrder : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (tau : ∀ i, Fin (d i) → Fin 3) (I J : Rectangle d)
    (s t : Fin m → ℝ), (∀ i, 0 < s i) → (∀ i, 0 < t i) →
    (∀ i, I i ∈ shiftedCubes (tau i) (rounding (s i))) →
    (∀ i, J i ∈ shiftedCubes (tau i) (rounding (t i))) →
    (rectangleIco I ∩ rectangleIco J).Nonempty →
    ∀ i, cubeIco (I i) ⊂ cubeIco (J i) → s i < t i

/-- The transfer of dyadic maximal estimates, doubling case (domination by the shifted-grid maximal operators): for a locally
finite Borel measure doubling on `𝓡(S)` with constant `D`,
`M_{𝓡(S),μ} f ≤ K max_τ M_{𝓔^τ(S),μ} f`, with `K` depending only on `d` and `D`. -/
def ContinuousComparison : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ Dc : ℝ, ∃ K : ℝ,
    ∀ (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
    ∀ (μ : Measure (Point d)), IsLocallyFiniteMeasure μ →
      FamilyDoubling μ Dc (scaleRectangles S) →
      ∀ (f : Point d → ℝ) (x : Point d),
        setAverageMaximal μ openRectangle (scaleRectangles S) f x ≤
          ENNReal.ofReal K * ⨆ tau : ∀ i, Fin (d i) → Fin 3,
            setAverageMaximal μ rectangleIco (roundedFamily tau S) f x

/-- The transfer of dyadic maximal estimates, rectangular `A_s` case: for `dμ = ϱ dx` with `ϱ ∈ A_s`,
one can take `K = 8^{ds} [ϱ]_{A_s}` for every `S`, where `d = d₁ + ⋯ + d_m`. -/
def ContinuousComparisonAp : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ (s : ℝ) (w : Point d → ℝ),
    RectangularAp s w →
    ∀ (S : Set (Fin m → ℝ)), (∀ t ∈ S, ∀ i, 0 < t i) →
    ∀ (f : Point d → ℝ) (x : Point d),
      setAverageMaximal (weightedMeasure w) openRectangle (scaleRectangles S) f x ≤
        ENNReal.ofReal ((8 : ℝ) ^ (((∑ i, d i : ℕ) : ℝ) * s)) * rectangularCharacteristic s w *
          ⨆ tau : ∀ i, Fin (d i) → Fin 3,
            setAverageMaximal (weightedMeasure w) rectangleIco (roundedFamily tau S) f x

/-- Transfer of the dyadic endpoint estimate: if every one of the `3^d`
rounded families satisfies the endpoint with power `α ≥ 0` and constant `C`, then so does
`𝓡(S)`, with a constant depending only on `d, D, α, C`. -/
def ContinuousEndpointTransfer : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ Dc α C : ℝ, 0 ≤ α → ∃ C' : ℝ,
    ∀ (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
    ∀ (μ : Measure (Point d)), IsLocallyFiniteMeasure μ →
      FamilyDoubling μ Dc (scaleRectangles S) →
      (∀ tau : ∀ i, Fin (d i) → Fin 3, EndpointBound μ rectangleIco (roundedFamily tau S) α C) →
      EndpointBound μ openRectangle (scaleRectangles S) α C'

/-- Transfer of the strong bound under family doubling. -/
def ContinuousStrongTransfer : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ Dc β C : ℝ, ∃ C' : ℝ,
    ∀ (S : Set (Fin m → ℝ)), (∀ s ∈ S, ∀ i, 0 < s i) →
    ∀ (μ : Measure (Point d)), IsLocallyFiniteMeasure μ →
      FamilyDoubling μ Dc (scaleRectangles S) →
      (∀ tau : ∀ i, Fin (d i) → Fin 3, StrongBound μ rectangleIco (roundedFamily tau S) β C) →
      StrongBound μ openRectangle (scaleRectangles S) β C'

/-- Both transfers with the `A_s` comparison: constants depending only on `d, s, A` and the
dyadic constant, for every `ϱ ∈ A_s` with `[ϱ]_{A_s} ≤ A`. -/
def ContinuousTransferAp : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ s A α β C : ℝ, 1 < s → 0 ≤ α →
    ∃ C' : ℝ, ∀ (w : Point d → ℝ), IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (S : Set (Fin m → ℝ)), (∀ t ∈ S, ∀ i, 0 < t i) →
      ((∀ tau : ∀ i, Fin (d i) → Fin 3,
          EndpointBound (weightedMeasure w) rectangleIco (roundedFamily tau S) α C) →
        EndpointBound (weightedMeasure w) openRectangle (scaleRectangles S) α C') ∧
      ((∀ tau : ∀ i, Fin (d i) → Fin 3,
          StrongBound (weightedMeasure w) rectangleIco (roundedFamily tau S) β C) →
        StrongBound (weightedMeasure w) openRectangle (scaleRectangles S) β C')

/-! ## Lower bounds from free scales -/

/-- The lower bound from the free sides, continuous case: if every tuple of dyadic side lengths in the first
`k` coordinates (`1 ≤ k < m`) has a completion in `S`, then for Lebesgue measure
`‖M_{𝓡(S)}‖_{L^p → L^p} ≥ c (p')^k` for `1 < p ≤ 2`, with `c > 0` depending only on `d, k`. -/
def FreeScaleLower : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
    ∃ c : ℝ, 0 < c ∧ ∀ S : Set (Fin m → ℝ), (∀ s ∈ S, ∀ i, 0 < s i) →
      (∀ a : Fin m → ℤ, ∃ s ∈ S, ∀ i : Fin m, (i : ℕ) < k → s i = (2 : ℝ) ^ a i) →
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        NormLowerBound volume openRectangle (scaleRectangles (d := d) S) p
          (c * (p / (p - 1)) ^ k)

/-- The lower bound from the free sides, dyadic case: if every such tuple has a completion in `S` with all
side lengths dyadic, the same lower bound holds for the dyadic rectangles of any product grid
with side-length tuple in `S`. -/
def FreeScaleLowerDyadic : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
    ∃ c : ℝ, 0 < c ∧ ∀ S : Set (Fin m → ℝ),
      (∀ a : Fin m → ℤ, ∃ b : Fin m → ℤ, (∀ i : Fin m, (i : ℕ) < k → b i = a i) ∧
        (fun i => (2 : ℝ) ^ b i) ∈ S) →
      ∀ (D : ∀ i, CubeGrid (d i)) (p : ℝ), 1 < p → p ≤ 2 →
        NormLowerBound volume rectangle (dyadicScaleRectangles D S) p (c * (p / (p - 1)) ^ k)

/-- Fixing the cube factors `Q i` for `i ≥ k` and letting the first `k` factors range over
their full grids leaves the `k`-parameter strong maximal operator, whose norm is at least
`c (p')^k`; `k = m` is the full product of the grids. -/
def FixedFactorLower : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k ≤ m →
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ∀ i, CubeGrid (d i)) (Q : Rectangle d),
      (∀ i : Fin m, k ≤ (i : ℕ) → ∃ l : ℤ, Q i ∈ (D i).cubes l) →
      ∀ p : ℝ, 1 < p → p ≤ 2 →
        NormLowerBound volume rectangle
          {R | R ∈ gridRectangles D ∧ ∀ i : Fin m, k ≤ (i : ℕ) → R i = Q i} p
          (c * (p / (p - 1)) ^ k)

/-! ## Dyadic containment classes used by the estimate hypotheses -/

/-- For dyadic cubes with `[lower, upper)` boundaries, `I` realizes the strict sign `true`
(`+`) in coordinate `i` against `J` if `Iᵢ ⊊ Jᵢ`, and the sign `false` (`-`) if `Jᵢ ⊊ Iᵢ`. -/
def RealizesSign {m : ℕ} {d : Fin m → ℕ} (I J : Rectangle d) (i : Fin m) (σ : Bool) :
    Prop :=
  if σ then cubeIco (I i) ⊂ cubeIco (J i) else cubeIco (J i) ⊂ cubeIco (I i)

/-- `G` excludes the strict pattern `σ` on the coordinates `T`: no intersecting pair realizes
all of these signs. -/
def ExcludesPattern {m : ℕ} {d : Fin m → ℕ} (T : Set (Fin m)) (σ : Fin m → Bool)
    (G : Set (Rectangle d)) : Prop :=
  ∀ I ∈ G, ∀ J ∈ G, (rectangleIco I ∩ rectangleIco J).Nonempty →
    ¬ ∀ i ∈ T, RealizesSign I J i (σ i)

/-- Weak incomparability with signs `(P₊, P₋)` (the order with the prescribed signs), where `P₊ = {i | σ i}` and
`P₋ = {i | ¬ σ i}` are both nonempty. -/
def SignedWeaklyIncomparable {m : ℕ} {d : Fin m → ℕ} (σ : Fin m → Bool)
    (G : Set (Rectangle d)) : Prop :=
  (∃ i, σ i = true) ∧ (∃ i, σ i = false) ∧ ExcludesPattern Set.univ σ G

/-- Coupled weak incomparability (four factors, the dyadic containment conditions): in the order `(1,3,4,2)`
of the coordinates, the pattern `(+, -, +)` is excluded on every ordered triple. -/
def CoupledWeaklyIncomparable {d : Fin 4 → ℕ} (G : Set (Rectangle d)) : Prop :=
  ∀ a b c : Fin 4, List.Sublist [a, b, c] [0, 2, 3, 1] →
    ExcludesPattern {a, b, c} (fun i => decide (i ≠ b)) G

/-- On every set of `k + 1` coordinates some strict sign pattern is excluded. -/
def ExcludesOnEverySubset {m : ℕ} {d : Fin m → ℕ} (k : ℕ) (G : Set (Rectangle d)) : Prop :=
  ∀ T : Finset (Fin m), T.card = k + 1 → ∃ σ : Fin m → Bool, ExcludesPattern (↑T) σ G

/-- The products `𝒟_τ` of the shifted cubes of the grids `τ`, at independent scales. -/
def shiftedRectangles {m : ℕ} {d : Fin m → ℕ} (tau : ∀ i, Fin (d i) → Fin 3) :
    Set (Rectangle d) :=
  {R | ∀ i, ∃ k : ℤ, R i ∈ shiftedCubes (tau i) k}

/-! ## Scale functions -/

/-- `φ` is nondecreasing in its `i`th variable when the others are fixed. -/
def MonotoneIn {n : ℕ} (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (i : Fin n) :
    Prop :=
  ∀ s t : Fin n → Set.Ioi (0 : ℝ), (∀ j, j ≠ i → s j = t j) → s i ≤ t i → phi s ≤ phi t

/-- `φ` is nonincreasing in its `i`th variable when the others are fixed. -/
def AntitoneIn {n : ℕ} (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (i : Fin n) :
    Prop :=
  ∀ s t : Fin n → Set.Ioi (0 : ℝ), (∀ j, j ≠ i → s j = t j) → s i ≤ t i → phi t ≤ phi s

/-- The hypothesis of the maximal estimates for separately monotone maps: `φ` is nondecreasing in the variables of a
nonempty set `P` and nonincreasing in the others. -/
def SeparatelyMonotone {n : ℕ} (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) : Prop :=
  ∃ P : Set (Fin n), P.Nonempty ∧ (∀ i ∈ P, MonotoneIn phi i) ∧ ∀ i ∉ P, AntitoneIn phi i

/-- The singleton sign group `{j}` of the maximal estimates for separately monotone maps, after including the dependent
coordinate `m` in the minus group: either `j = m` and `φ` is nondecreasing in every variable,
or `j < m`, `φ` is nondecreasing in variable `j` and nonincreasing in the others. -/
def SingletonGroup {n : ℕ} (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ))
    (j : Fin (n + 1)) : Prop :=
  (j = Fin.last n ∧ ∀ i, MonotoneIn phi i) ∨
    ∃ i : Fin n, j = i.castSucc ∧ MonotoneIn phi i ∧ ∀ i', i' ≠ i → AntitoneIn phi i'

/-- The graph `{(s, φ(s))}` of a scale function as a set of side-length tuples. -/
def graphScales {n : ℕ} (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) :
    Set (Fin (n + 1) → ℝ) :=
  Set.range fun s => Fin.snoc (fun i => (s i : ℝ)) (phi s : ℝ)

/-- The point with coordinate block `t` in factor `j` and the blocks of `x'` in the other
factors, in their order. -/
def insertBlock {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (x' : Point (fun k : Fin n => d (j.succAbove k))) (t : Fin (d j) → ℝ) : Point d :=
  fun q => Fin.insertNth (α := fun i => Fin (d i) → ℝ) j t
    (fun k l => x' (finSigmaFinEquiv (n := fun k : Fin n => d (j.succAbove k)) ⟨k, l⟩))
    ((finSigmaFinEquiv (n := d)).symm q).1 ((finSigmaFinEquiv (n := d)).symm q).2

/-- The uniform rectangular weight condition on complementary slices for the distinguished factor `j`: for almost every `t`, the
slice `ϱ(·, t)` satisfies `[ϱ(·, t)]_{A_s} ≤ A` in all the other factors. -/
def SliceApBoundAt {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1)) (s A : ℝ)
    (w : Point d → ℝ) : Prop :=
  ∀ᵐ t ∂(volume : Measure (Fin (d j) → ℝ)),
    ApBound s A (fun x' : Point (fun k : Fin n => d (j.succAbove k)) => w (insertBlock j x' t))

/-! ## Continuous Zygmund, Soria and monomial families (the continuous maximal estimates) -/

/-- The maximal estimates for separately monotone maps, rectangular `A_∞` case: for `m = n + 1 ≥ 3`, every separately
monotone `φ` nondecreasing in at least one variable, and `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`,
the open family `𝓡_φ` satisfies the continuous Zygmund endpoint inequality with power `m - 2`, with a constant
depending only on `m, d, s, A`. -/
def ContinuousZygmund : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
    ∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), SeparatelyMonotone phi →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle (zygmundRectangles d phi)
          ((n : ℝ) - 1) C

/-- The maximal estimates for separately monotone maps, singleton case: if the signs can be chosen with a singleton group
`{j}`, it suffices that `ϱ > 0` is locally integrable, satisfies the uniform rectangular weight condition on complementary slices off
coordinate `j` and that `μ` is doubling on `𝓡_φ` with constant `D`; the constant depends only on
`m, d, s, A, D`. -/
def ContinuousZygmundSingleton : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A Dc : ℝ, 1 < s →
    ∃ C : ℝ, ∀ (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (j : Fin (n + 1)),
      SingletonGroup phi j →
      ∀ w : Point d → ℝ, IsWeight w → SliceApBoundAt j s A w →
        FamilyDoubling (weightedMeasure w) Dc (zygmundRectangles d phi) →
        EndpointBound (weightedMeasure w) openRectangle (zygmundRectangles d phi)
          ((n : ℝ) - 1) C

/-- The Lebesgue lower bound after the maximal estimates for separately monotone maps: the `m - 1` free scales force strong
power at least `m - 1` for each full graph `𝓡_φ`. -/
def ContinuousZygmundStrongLower : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∃ c : ℝ, 0 < c ∧
    ∀ (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (p : ℝ), 1 < p → p ≤ 2 →
      NormLowerBound volume openRectangle (zygmundRectangles d phi) p (c * (p / (p - 1)) ^ n)

/-- The side-length tuples `(s, t, φ(s,t), χ(φ(s,t), t))` of the endpoint with two distinguished side lengths. -/
def soriaScales (phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) :
    Set (Fin 4 → ℝ) :=
  Set.range fun st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) =>
    ![(st.1 : ℝ), st.2, phi st, chi (phi st, st.2)]

/-- The endpoint with two distinguished side lengths, upper bounds: for coordinatewise nondecreasing `φ, χ`, the open family
with sides `(s, t, φ(s,t), χ(φ(s,t),t))` satisfies the endpoint with power `3/2` and the strong
estimate with power `2`, for every `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`, uniformly in `φ, χ`. -/
def NonlinearSoria : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ), Monotone phi → Monotone chi →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle (scaleRectangles (soriaScales phi chi))
            (3 / 2) C ∧
          StrongBound (weightedMeasure w) openRectangle (scaleRectangles (soriaScales phi chi))
            2 C

/-- The endpoint with two distinguished side lengths, sharpness of the strong power for Lebesgue measure, for each family. -/
def NonlinearSoriaStrongLower : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∃ c : ℝ, 0 < c ∧
    ∀ (phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) (p : ℝ), 1 < p → p ≤ 2 →
      NormLowerBound volume openRectangle (scaleRectangles (d := d) (soriaScales phi chi)) p
        (c * (p / (p - 1)) ^ 2)

/-- The monomial side lengths of the monomial families with k free sides: `sᵢ` free for `i < k` and
`s_j = ∏_{i<k} sᵢ^{a j i}` for `j ≥ k`. -/
def monomialScales {m : ℕ} (k : ℕ) (a : Fin m → Fin m → ℝ) : Set (Fin m → ℝ) :=
  {s | (∀ i, 0 < s i) ∧ ∀ j : Fin m, k ≤ (j : ℕ) →
    s j = ∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), s i ^ a j i}

/-- The monomial families with k free sides, continuous family: the weighted upper bound with power `k` for every
`dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`, and the Lebesgue lower bound `≳ (p')^k`, both uniform in the
real exponents. -/
def MonomialStrong : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
    (∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ a : Fin m → Fin m → ℝ,
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        StrongBound (weightedMeasure w) openRectangle (scaleRectangles (monomialScales k a))
          (k : ℝ) C) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (a : Fin m → Fin m → ℝ) (p : ℝ), 1 < p → p ≤ 2 →
      NormLowerBound volume openRectangle (scaleRectangles (d := d) (monomialScales k a)) p
        (c * (p / (p - 1)) ^ k)

/-- The monomial families with k free sides, integer exponents: the same two bounds for the full dyadic family of
any product grid. -/
def MonomialStrongDyadic : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
    (∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ a : Fin m → Fin m → ℤ, ∀ D : ∀ i, CubeGrid (d i),
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        StrongBound (weightedMeasure w) rectangle
          (dyadicScaleRectangles D (monomialScales k fun j i => (a j i : ℝ))) (k : ℝ) C) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)) (p : ℝ),
      1 < p → p ≤ 2 →
      NormLowerBound volume rectangle
        (dyadicScaleRectangles D (monomialScales k fun j i => (a j i : ℝ))) p
        (c * (p / (p - 1)) ^ k)

/-! ## Estimates on shifted dyadic grids

The dyadic bounds used in the continuous transfer are stated for the families of the
shifted grids `𝒟_τ` with `[lower, upper)` rectangles.
-/

/-- The dyadic endpoint under weak incomparability with mixed signs on the shifted grids: for `[ϱ]_{A_s} ≤ A`, every signed weakly
incomparable family of `𝒟_τ` satisfies the endpoint with power `m - 2`, uniformly. -/
def SignedShiftedGridEstimates {n : ℕ} (d : Fin (n + 1) → ℕ) (s A C : ℝ) : Prop :=
  ∀ (tau : ∀ i, Fin (d i) → Fin 3) (σ : Fin (n + 1) → Bool) (G : Set (Rectangle d)),
    G ⊆ shiftedRectangles tau → SignedWeaklyIncomparable σ G →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      EndpointBound (weightedMeasure w) rectangleIco G ((n : ℝ) - 1) C

/-- The weighted dyadic Zygmund endpoint on the shifted grids, singleton group `{j}`: under
the uniform rectangular weight condition on complementary slices off `j`, the endpoint with power `m - 2`, uniformly. -/
def SingletonShiftedGridEndpoint {n : ℕ} (d : Fin (n + 1) → ℕ) (s A C : ℝ) : Prop :=
  ∀ (tau : ∀ i, Fin (d i) → Fin 3) (j : Fin (n + 1)) (G : Set (Rectangle d)),
    G ⊆ shiftedRectangles tau →
    SignedWeaklyIncomparable (fun i => decide (i ≠ j)) G →
    ∀ w : Point d → ℝ, IsWeight w → SliceApBoundAt j s A w →
      EndpointBound (weightedMeasure w) rectangleIco G ((n : ℝ) - 1) C

/-- The endpoint with two distinguished coordinates on the shifted grids: coupled weakly incomparable families satisfy the
endpoint with power `3/2` and the strong estimate with power `2`, uniformly. -/
def CoupledShiftedGridEstimates (d : Fin 4 → ℕ) (s A C : ℝ) : Prop :=
  ∀ (tau : ∀ i, Fin (d i) → Fin 3) (G : Set (Rectangle d)),
    G ⊆ shiftedRectangles tau → CoupledWeaklyIncomparable G →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      EndpointBound (weightedMeasure w) rectangleIco G (3 / 2) C ∧
        StrongBound (weightedMeasure w) rectangleIco G 2 C

/-- The label count under exclusions on every set of k + 1 coordinates with the counting principle for geometric maximal operators on the shifted grids: an exclusion on every
`k + 1` coordinates gives the strong estimate with power `k`, uniformly. -/
def ShiftedGridProjectionStrongBound {m : ℕ} (d : Fin m → ℕ) (k : ℕ) (s A C : ℝ) : Prop :=
  ∀ (tau : ∀ i, Fin (d i) → Fin 3) (G : Set (Rectangle d)),
    G ⊆ shiftedRectangles tau → ExcludesOnEverySubset k G →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      StrongBound (weightedMeasure w) rectangleIco G (k : ℝ) C

/-- The same strong estimate from projection exclusions for the dyadic rectangles of any product grid, used for the
integer-exponent monomial families. -/
def DyadicProjectionStrongBound {m : ℕ} (d : Fin m → ℕ) (k : ℕ) (s A C : ℝ) : Prop :=
  ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)),
    G ⊆ gridRectangles D →
    (∀ T : Finset (Fin m), T.card = k + 1 → ∃ σ : Fin m → Bool,
      ∀ I ∈ G, ∀ J ∈ G, (rectangle I ∩ rectangle J).Nonempty →
        ¬ ∀ i ∈ T, if σ i then (I i : Set (Fin (d i) → ℝ)) ⊂ (J i : Set (Fin (d i) → ℝ))
          else (J i : Set (Fin (d i) → ℝ)) ⊂ (I i : Set (Fin (d i) → ℝ))) →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      StrongBound (weightedMeasure w) rectangle G (k : ℝ) C

/-! ## Conditional formulations -/

/-- The maximal estimates for separately monotone maps, `A_∞` case, from the dyadic endpoint under weak incomparability with mixed signs. -/
def ContinuousZygmundFromDyadicBounds : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A C₀ : ℝ, 1 < s →
    SignedShiftedGridEstimates d s A C₀ →
    ∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), SeparatelyMonotone phi →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle (zygmundRectangles d phi)
          ((n : ℝ) - 1) C

/-- The maximal estimates for separately monotone maps, singleton case, from the weighted dyadic Zygmund endpoint. -/
def ContinuousZygmundSingletonFromDyadicSlicing : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A Dc C₀ : ℝ, 1 < s →
    SingletonShiftedGridEndpoint d s A C₀ →
    ∃ C : ℝ, ∀ (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (j : Fin (n + 1)),
      SingletonGroup phi j →
      ∀ w : Point d → ℝ, IsWeight w → SliceApBoundAt j s A w →
        FamilyDoubling (weightedMeasure w) Dc (zygmundRectangles d phi) →
        EndpointBound (weightedMeasure w) openRectangle (zygmundRectangles d phi)
          ((n : ℝ) - 1) C

/-- The endpoint with two distinguished side lengths upper bounds from the endpoint with two distinguished coordinates. -/
def NonlinearSoriaFromDyadicBounds : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s A C₀ : ℝ, 1 < s → CoupledShiftedGridEstimates d s A C₀ →
    ∃ C : ℝ, ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointBound (weightedMeasure w) openRectangle (scaleRectangles (soriaScales phi chi))
            (3 / 2) C ∧
          StrongBound (weightedMeasure w) openRectangle (scaleRectangles (soriaScales phi chi))
            2 C

/-- The monomial families with k free sides upper bounds from the strong estimate from projection exclusions, continuous and dyadic. -/
def MonomialStrongFromProjectionBounds : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m → ∀ s A C₀ : ℝ, 1 < s →
    (ShiftedGridProjectionStrongBound d k s A C₀ →
      ∃ C : ℝ, ∀ a : Fin m → Fin m → ℝ,
        ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          StrongBound (weightedMeasure w) openRectangle (scaleRectangles (monomialScales k a))
            (k : ℝ) C) ∧
    (DyadicProjectionStrongBound d k s A C₀ →
      ∀ a : Fin m → Fin m → ℤ, ∀ D : ∀ i, CubeGrid (d i),
        ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          StrongBound (weightedMeasure w) rectangle
            (dyadicScaleRectangles D (monomialScales k fun j i => (a j i : ℝ))) (k : ℝ) C₀)

/-! ## Sparse overlap and lower bounds for continuous families

The fixed-family inequalities relate upper strong bounds to sparse overlap
and convert strong lower bounds into necessary endpoint powers.

-/

/-- The scale tuples `(2^a, 2^b, 2^{Φ(a,b)}, 2^{Ψ(Φ(a,b),b)})` of the dyadic graphs of
the common exclusion for successive monotone dependence. -/
def coupledDyadicScales (Phi Psi : ℤ × ℤ → ℤ) : Set (Fin 4 → ℝ) :=
  Set.range fun ab : ℤ × ℤ =>
    ![(2 : ℝ) ^ ab.1, (2 : ℝ) ^ ab.2, (2 : ℝ) ^ Phi ab, (2 : ℝ) ^ Psi (Phi ab, ab.2)]

/-- The proof of the endpoint with two distinguished side lengths: for Lebesgue measure, each full dyadic graph of
the common exclusion for successive monotone dependence in any product grid has strong maximal norm at least `c (p')^2`. -/
def CoupledDyadicGraphStrongLower : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∃ c : ℝ, 0 < c ∧
    ∀ (Phi Psi : ℤ × ℤ → ℤ) (D : ∀ i, CubeGrid (d i)) (p : ℝ), 1 < p → p ≤ 2 →
      NormLowerBound volume rectangle (dyadicScaleRectangles D (coupledDyadicScales Phi Psi)) p
        (c * (p / (p - 1)) ^ 2)

/-- The shadow `⋃_{R ∈ G} R` of a family of open rectangles. -/
def openShadow {m : ℕ} {d : Fin m → ℕ} (G : Set (Rectangle d)) : Set (Point d) :=
  ⋃ R ∈ G, openRectangle R

/-- The overlap `h_G = ∑_{R ∈ G} 1_R` of a family of open rectangles, in `[0, ∞]`. -/
def openOverlap {m : ℕ} {d : Fin m → ℕ} (G : Set (Rectangle d)) (x : Point d) : ℝ≥0∞ :=
  ∑' R : G, (openRectangle R.1).indicator (fun _ => (1 : ℝ≥0∞)) x

/-- `η`-sparseness of a family of open rectangles with respect to `μ`: pairwise disjoint
`μ`-measurable `E R ⊆ R` with `μ(E R) ≥ η μ(R)`. -/
def OpenSparse {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) (eta : ℝ)
    (G : Set (Rectangle d)) : Prop :=
  ∃ E : Rectangle d → Set (Point d),
    (∀ R ∈ G, NullMeasurableSet (E R) μ ∧ E R ⊆ openRectangle R ∧
      ENNReal.ofReal eta * μ (openRectangle R) ≤ μ (E R)) ∧
    G.Pairwise (fun R S => Disjoint (E R) (E S))

/-- The exponential overlap estimate with power `1/γ`:
`∫_{sh G} exp(c (η h_G)^{1/γ}) dμ ≤ C μ(sh G)`. -/
def ExponentialOverlap {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (G : Set (Rectangle d)) (γ c C eta : ℝ) : Prop :=
  ∫⁻ x in openShadow G,
      exp (ENNReal.ofReal c * (ENNReal.ofReal eta * openOverlap G x) ^ (1 / γ)) ∂μ ≤
    ENNReal.ofReal C * μ (openShadow G)

/-- The passage from the endpoint to strong L^p for open-rectangle families: an endpoint estimate with power
`α ≥ 0` and constant `C` gives a strong estimate with power `α + 1`, with a constant
depending only on `α, C`. -/
def OpenEndpointImpliesStrong {m : ℕ} (d : Fin m → ℕ) : Prop :=
  ∀ α C : ℝ, 0 ≤ α → ∃ C' : ℝ, ∀ (μ : Measure (Point d)), IsLocallyFiniteMeasure μ →
    ∀ G : Set (Rectangle d), EndpointBound μ openRectangle G α C →
      StrongBound μ openRectangle G (α + 1) C'

/-- The passage from strong L^p to sparse overlap, forward direction, for open-rectangle families: a strong
estimate with power `β > 0` and constant `B` gives the exponential overlap estimate with
power `1/β` for every finite `η`-sparse subfamily, with `c, C` depending only on `β, B`. -/
def OpenStrongImpliesSparseOverlap {m : ℕ} (d : Fin m → ℕ) : Prop :=
  ∀ β B : ℝ, 0 < β → ∃ c C : ℝ, 0 < c ∧ ∀ (μ : Measure (Point d)), IsLocallyFiniteMeasure μ →
    ∀ G : Set (Rectangle d), StrongBound μ openRectangle G β B →
      ∀ H ⊆ G, H.Finite → ∀ eta : ℝ, 0 < eta → eta ≤ 1 → OpenSparse μ eta H →
        ExponentialOverlap μ H β c C eta

/-- By the equivalence between overlap moments and exponential integrability, the exponential overlap estimate with power
`1/γ` gives the moments `‖η h_H‖_{L^q(μ)} ≤ B q^γ μ(sh H)^{1/q}` for `q ≥ 2`, with `B`
depending only on `γ, c, C`. -/
def OpenExponentialOverlapImpliesMoments {m : ℕ} (d : Fin m → ℕ) : Prop :=
  ∀ γ c C : ℝ, 0 < γ → 0 < c → ∃ B : ℝ, ∀ (μ : Measure (Point d)), IsLocallyFiniteMeasure μ →
    ∀ H : Set (Rectangle d), H.Finite → ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
      ExponentialOverlap μ H γ c C eta → ∀ q : ℝ, 2 ≤ q →
        eLpNorm (fun x => ENNReal.ofReal eta * openOverlap H x) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (B * q ^ γ) * μ (openShadow H) ^ (1 / q)

/-- The passage from sparse overlap to strong L^p for open-rectangle families: if `M_{G,μ}` is bounded on
`L^2(μ)` with constant `K` and every finite `1/2`-sparse subfamily satisfies
`‖h_H‖_{L^q(μ)} ≤ B q^β μ(sh H)^{1/q}` for `q ≥ 2`, then the strong estimate with power `β`
holds, with a constant depending only on `β, B, K`. -/
def OpenOverlapImpliesStrong {m : ℕ} (d : Fin m → ℕ) : Prop :=
  ∀ β B K : ℝ, 0 < β → ∃ C' : ℝ, ∀ (μ : Measure (Point d)), IsLocallyFiniteMeasure μ →
    ∀ G : Set (Rectangle d),
      (∀ f : Point d → ℝ, AEMeasurable f μ →
        eLpNorm (setAverageMaximal μ openRectangle G f) 2 μ ≤
          ENNReal.ofReal K * eLpNorm f 2 μ) →
      (∀ H ⊆ G, H.Finite → OpenSparse μ (1 / 2) H → ∀ q : ℝ, 2 ≤ q →
        eLpNorm (openOverlap H) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (B * q ^ β) * μ (openShadow H) ^ (1 / q)) →
      StrongBound μ openRectangle G β C'

/-- For Lebesgue measure, an endpoint estimate with power `α` for a full graph
`𝓡_φ` forces `α ≥ m - 2`, given the passage from the endpoint to strong L^p. -/
def ContinuousZygmundEndpointLowerFromStrongGrowth : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → OpenEndpointImpliesStrong d →
    ∀ (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) (α C : ℝ), 0 ≤ α →
      EndpointBound volume openRectangle (zygmundRectangles d phi) α C → (n : ℝ) - 1 ≤ α

/-- By the passage from the endpoint to strong L^p, for Lebesgue measure, an endpoint estimate with
power `α` for a nonlinear Soria family forces `α ≥ 1`, since the two free scales force strong
power at least `2`. -/
def NonlinearSoriaEndpointLowerFromStrongGrowth : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → OpenEndpointImpliesStrong d →
    ∀ (phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) (α C : ℝ), 0 ≤ α →
      EndpointBound volume openRectangle (scaleRectangles (d := d) (soriaScales phi chi)) α C →
        1 ≤ α

/-- Monomial families: finite `η`-sparse subfamilies satisfy the exponential
estimate with power `1/k`, uniformly in the exponents, for `dμ = ϱ dx` with
`[ϱ]_{A_s} ≤ A`, given the strong estimate from projection exclusions and the passage from strong L^p to sparse overlap. -/
def MonomialSparseFromProjectionBounds : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m → ∀ s A C₀ : ℝ, 1 < s →
    ShiftedGridProjectionStrongBound d k s A C₀ → OpenStrongImpliesSparseOverlap d →
    ∃ c C : ℝ, 0 < c ∧ ∀ (a : Fin m → Fin m → ℝ) (w : Point d → ℝ), IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ H ⊆ scaleRectangles (monomialScales k a), H.Finite → ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
        OpenSparse (weightedMeasure w) eta H →
        ExponentialOverlap (weightedMeasure w) H (k : ℝ) c C eta

/-- Soria families: finite `η`-sparse subfamilies satisfy the exponential
estimate with power `1/2`, uniformly in `φ, χ`, given the endpoint with two distinguished coordinates and
the passage from strong L^p to sparse overlap. -/
def NonlinearSoriaSparseFromDyadicBounds : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s A C₀ : ℝ, 1 < s →
    CoupledShiftedGridEstimates d s A C₀ → OpenStrongImpliesSparseOverlap d →
    ∃ c C : ℝ, 0 < c ∧ ∀ (phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)),
      Monotone phi → Monotone chi → ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ H ⊆ scaleRectangles (soriaScales phi chi), H.Finite → ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
        OpenSparse (weightedMeasure w) eta H →
        ExponentialOverlap (weightedMeasure w) H 2 c C eta

/-- Monomial families: for Lebesgue measure and sparsity `1/2`, no exponential
power `1/γ > 1/k` holds on all finite sparse subfamilies of a full monomial family, given
the strong estimate from projection exclusions (for the `L^2` bound) and both directions of the fixed-family estimates. -/
def MonomialSparseSharpFromStrongGrowth : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m → ∀ s C₀ : ℝ, 1 < s →
    ShiftedGridProjectionStrongBound d k s 1 C₀ → OpenExponentialOverlapImpliesMoments d →
    OpenOverlapImpliesStrong d →
    ∀ (a : Fin m → Fin m → ℝ) (γ c C : ℝ), 0 < γ → γ < k → 0 < c →
      ¬ ∀ H ⊆ scaleRectangles (d := d) (monomialScales k a), H.Finite →
        OpenSparse volume (1 / 2) H →
        ExponentialOverlap volume H γ c C (1 / 2)

/-- Soria families: for Lebesgue measure and sparsity `1/2`, no exponential power
`1/γ > 1/2` holds on all finite sparse subfamilies of a nonlinear Soria family. -/
def NonlinearSoriaSparseSharpFromStrongGrowth : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s C₀ : ℝ, 1 < s →
    CoupledShiftedGridEstimates d s 1 C₀ → OpenExponentialOverlapImpliesMoments d → OpenOverlapImpliesStrong d →
    ∀ (phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)), Monotone phi →
      Monotone chi → ∀ γ c C : ℝ, 0 < γ → γ < 2 → 0 < c →
      ¬ ∀ H ⊆ scaleRectangles (d := d) (soriaScales phi chi), H.Finite →
        OpenSparse volume (1 / 2) H →
        ExponentialOverlap volume H γ c C (1 / 2)

end

end Zygmund.DyadicFamilies.Continuous
