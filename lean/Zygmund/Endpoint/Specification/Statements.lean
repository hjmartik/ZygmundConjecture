module

public import Zygmund.Rectangles.Definitions
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The weighted dyadic endpoint by slicing

The statements use products of cubes, rectangular density measures and uniform
characteristic bounds on the complementary slices. For finite families ordered
by their distinguished side length, the selected slices satisfy a halo estimate.
The resulting exponential overlap bound gives the endpoint for the dyadic
maximal operator. The continuous transfer also uses doubling on the given family.

-/

open BoxIntegral MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Endpoint.Specification

open Zygmund.RectangleGeometry

noncomputable section

/-! ## Averages, weights and sparseness -/

/-- The maximal function of averages of `|f|` with respect to `μ`, over the sets `S R`
with `R ∈ G` that contain `x`:
`sup_{R ∈ G, x ∈ S R} (∫_{S R} |f| dμ) / μ(S R)`.
With `ℝ≥0∞` division, an average over a `μ`-null set is `0`.
The concrete settings use `S = rectangle`, `S = rectangleIco` or the open rectangles
`S R = interior (rectangle R)` according to the boundary convention of the family. -/
def setAverageMaximal {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d))
    (f : Point d → ℝ) (x : Point d) : ℝ≥0∞ :=
  ⨆ R ∈ G, ⨆ (_ : x ∈ S R), (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)

/-- Every factor of `R` is a cube: all of its side lengths are equal. -/
def IsCubeProduct {m : ℕ} {d : Fin m → ℕ} (R : Rectangle d) : Prop :=
  ∀ i j j', (R i).upper j - (R i).lower j = (R i).upper j' - (R i).lower j'

/-- The rectangular `A_s` bound `[v]_{A_s} ≤ A`:
`⟨v⟩_R ⟨v^{-1/(s-1)}⟩_R^{s-1} ≤ A` for every product of axis-parallel cubes `R`,
with Lebesgue averages. -/
def ApBound {m : ℕ} {d : Fin m → ℕ} (s A : ℝ) (v : Point d → ℝ) : Prop :=
  ∀ R : Rectangle d, IsCubeProduct R →
    ((∫⁻ x in rectangle R, ENNReal.ofReal (v x)) / volume (rectangle R)) *
        ((∫⁻ x in rectangle R, ENNReal.ofReal (v x ^ (-(s - 1)⁻¹))) /
          volume (rectangle R)) ^ (s - 1) ≤
      ENNReal.ofReal A

/-- The slice hypothesis (the uniform rectangular weight condition on complementary slices): `[w(·, t)]_{A_s} ≤ A` in the first
`n` factors for almost every `t` in the last factor. -/
def SliceApBound {n : ℕ} {d : Fin (n + 1) → ℕ} (s A : ℝ) (w : Point d → ℝ) : Prop :=
  ∀ᵐ t ∂(volume : Measure (Fin (d (Fin.last n)) → ℝ)),
    ApBound s A (fun x' : Point (fun i : Fin n => d i.castSucc) => w (appendLastPoint x' t))

/-- `η`-sparseness with respect to `μ`: pairwise disjoint Lebesgue-measurable
`E R ⊆ rectangle R` with `μ(E R) ≥ η μ(R)`. For `μ = volume` this is `Sparse`. -/
def MeasureSparse {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d)) (eta : ℝ)
    (G : Set (Rectangle d)) : Prop :=
  ∃ E : Rectangle d → Set (Point d),
    (∀ R ∈ G, NullMeasurableSet (E R) volume ∧ E R ⊆ rectangle R ∧
      ENNReal.ofReal eta * μ (rectangle R) ≤ μ (E R)) ∧
    G.Pairwise (fun R S => Disjoint (E R) (E S))

/-- The Orlicz function `u [log(e + u)]^k`. -/
def logOrlicz (k : ℕ) (u : ℝ) : ℝ :=
  u * Real.log (Real.exp 1 + u) ^ k

/-- The weighted `L log^{n-1} L` endpoint for the family `G` (the weighted dyadic endpoint inequality):
for `f ∈ L¹_loc(μ)` and `λ > 0`,
`μ{M_{G,μ} f > λ} ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^{m-2} dμ`, where `m - 2 = n - 1`. -/
def LogEndpointBound {n : ℕ} {d : Fin (n + 1) → ℕ} (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (C : ℝ) : Prop :=
  ∀ f : Point d → ℝ, LocallyIntegrable f μ → ∀ lam : ℝ, 0 < lam →
    μ {x | ENNReal.ofReal lam < setAverageMaximal μ S G f x} ≤
      ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (logOrlicz (n - 1) (|f x| / lam)) ∂μ

/-- The open concentric dilate `cR`: in every scalar coordinate, the points at distance
less than `c` times half the side length from the centre. For `c = 1` this is the open
rectangle `interior (rectangle R)`. -/
def concentricDilate {m : ℕ} {d : Fin m → ℕ} (c : ℝ) (R : Rectangle d) :
    Set (Point d) :=
  {x | ∀ i j, |x (finSigmaFinEquiv (n := d) ⟨i, j⟩) - ((R i).lower j + (R i).upper j) / 2| <
    c * (((R i).upper j - (R i).lower j) / 2)}

/-! ## Geometry -/

/-- The dyadic covering at a prescribed scale. For each `τ ∈ {0, 1, 2}^d` (standing for `{0, 1/3, 2/3}^d`), the
shifted cubes form a dyadic grid, also with `[lower, upper)` boundaries. Every cube `Q` of side
`s` lies in a shifted cube `P` of side `2^{ρ(s)}` from one of these grids; in fact the closed
cube lies in the open cube. -/
def PrescribedCover : Prop :=
  ∀ d : ℕ,
    (∀ tau : Fin d → Fin 3, ∃ D : CubeGrid d, D.cubes = shiftedCubes tau ∧ IcoGrid D) ∧
    ∀ (Q : Box (Fin d)) (s : ℝ), (∀ j, Q.upper j - Q.lower j = s) →
      ∃ tau : Fin d → Fin 3, ∃ P ∈ shiftedCubes tau (rounding s),
        ∀ j, P.lower j < Q.lower j ∧ Q.upper j < P.upper j

/-- The rounding preserves exclusions. If all free rounded scales increase strictly, the last rounded
scale does not decrease. -/
def RoundedOrder : Prop :=
  ∀ (n : ℕ) (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)), Monotone phi →
    ∀ k ∈ roundedScales phi, ∀ l ∈ roundedScales phi,
      (∀ i : Fin n, k i.castSucc < l i.castSucc) → k (Fin.last n) ≤ l (Fin.last n)

/-- The weak incomparability of slices, for both boundary conventions. For an incomparable subfamily of a
rounded family, every slice is weakly incomparable, the projection onto the slice is
injective, and the overlap of `G` at `(x', t)` is the overlap of the slice at `x'`
(the slice overlap identity). -/
def RoundedSlices : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), Monotone phi → ∀ (tau : ∀ i, Fin (d i) → Fin 3) (G : Set (Rectangle d)),
      G ⊆ roundedRectangles tau phi → Incomparable G →
      ∀ t : Fin (d (Fin.last n)) → ℝ,
        (WeaklyIncomparable (sliceFamily G t) ∧
          Set.InjOn initialProjection {R | R ∈ G ∧ t ∈ R (Fin.last n)} ∧
          ∀ x', overlap G (appendLastPoint x' t) = overlap (sliceFamily G t) x') ∧
        (WeaklyIncomparable (sliceFamilyIco G t) ∧
          Set.InjOn initialProjection {R | R ∈ G ∧ t ∈ cubeIco (R (Fin.last n))} ∧
          ∀ x', overlapIco G (appendLastPoint x' t) = overlapIco (sliceFamilyIco G t) x')

/-- The remark after the weak incomparability of slices: in the dyadic `Φ`-Zygmund family the slices of an
incomparable subfamily are incomparable, and the slice identities hold. -/
def DyadicSlices : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ), Monotone Phi → ∀ G : Set (Rectangle d), G ⊆ dyadicZygmundRectangles D Phi →
      Incomparable G → ∀ t : Fin (d (Fin.last n)) → ℝ,
        Incomparable (sliceFamily G t) ∧
          Set.InjOn initialProjection {R | R ∈ G ∧ t ∈ R (Fin.last n)} ∧
          ∀ x', overlap G (appendLastPoint x' t) = overlap (sliceFamily G t) x'

/-! ## The endpoint theorems -/

/-- The weighted dyadic Zygmund endpoint with the slice `A_s` hypothesis, the rounded families `E_φ^τ`
(products of `[lower, upper)` shifted cubes with rounded scales) satisfy the weighted
`L log^{m-2} L` endpoint with a constant depending only on `m, d, s, A`. No doubling. -/
def RoundedEndpoint : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
    ∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), Monotone phi →
      ∀ (tau : ∀ i, Fin (d i) → Fin 3) (w : Point d → ℝ), (∀ x, 0 < w x) →
        LocallyIntegrable w volume → SliceApBound s A w →
        ∀ μ : Measure (Point d), μ = volume.withDensity (fun x => ENNReal.ofReal (w x)) →
          LogEndpointBound μ rectangleIco (roundedRectangles tau phi) C

/-- The dyadic Zygmund estimate by slicing. The same endpoint for the dyadic `Φ`-Zygmund family of any grids,
with `Φ : ℤ^{m-1} → ℤ` coordinatewise nondecreasing; the constant depends only on
`m, d, s, A`. -/
def DyadicZygmund : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
    ∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ), Monotone Phi →
      ∀ w : Point d → ℝ, (∀ x, 0 < w x) → LocallyIntegrable w volume → SliceApBound s A w →
        ∀ μ : Measure (Point d), μ = volume.withDensity (fun x => ENNReal.ofReal (w x)) →
          LogEndpointBound μ rectangle (dyadicZygmundRectangles D Phi) C

/-- The maximal estimates for separately monotone maps. For coordinatewise nondecreasing `φ`, the open rectangles of
`R_φ`, the slice hypothesis and doubling `μ(2R) ≤ D μ(R)` on `R_φ` (the family doubling condition), the
weighted endpoint holds with a constant depending only on `m, d, s, A, D`. -/
def ContinuousZygmund : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A Dc : ℝ, 1 < s →
    ∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), Monotone phi →
      ∀ w : Point d → ℝ, (∀ x, 0 < w x) → LocallyIntegrable w volume → SliceApBound s A w →
        ∀ μ : Measure (Point d), μ = volume.withDensity (fun x => ENNReal.ofReal (w x)) →
          (∀ R ∈ zygmundRectangles d phi,
            μ (concentricDilate 2 R) ≤ ENNReal.ofReal Dc * μ (interior (rectangle R))) →
          LogEndpointBound μ (fun R => interior (rectangle R)) (zygmundRectangles d phi) C

/-- The sparse overlap under the slice condition. For a `μ`-sparse subfamily of a dyadic `Φ`-Zygmund family, with sparsity
constant `0 < η ≤ 1`, `∫_{sh G} exp(c (η h_G)^{1/(m-1)}) dμ ≤ C μ(sh G)` with `c, C`
depending only on `m, d, s, A`. Here `1/(m-1) = 1/n`. -/
def PhiSparseOverlap : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
    ∃ c C : ℝ, 0 < c ∧
      ∀ (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ), Monotone Phi →
      ∀ w : Point d → ℝ, (∀ x, 0 < w x) → LocallyIntegrable w volume → SliceApBound s A w →
        ∀ μ : Measure (Point d), μ = volume.withDensity (fun x => ENNReal.ofReal (w x)) →
        ∀ G : Set (Rectangle d), G ⊆ dyadicZygmundRectangles D Phi →
        ∀ eta : ℝ, 0 < eta → eta ≤ 1 → MeasureSparse μ eta G →
          ∫⁻ x in shadow G,
              exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ ((n : ℝ)⁻¹)) ∂μ ≤
            ENNReal.ofReal C * μ (shadow G)

/-! ## Fixed-family estimates on complementary slices

Apply the density, strong maximal and overlap estimates in the first `n` factors
to the slice densities `w(·, t)`. -/

/-- The Córdoba–Fefferman selection for dyadic slicing: every finite
family `F` of grid rectangles has an incomparable subfamily `G` such that, for every `t`, the
slice `G_t` is `1/2`-sparse and the slice halo containment
`sh(F_t) ⊆ {M_{D'} 1_{sh(G_t)} ≥ 1/2}` holds, with `D'` the grids of the first `n` factors. -/
def OrderedSliceSelection {n : ℕ} {d : Fin (n + 1) → ℕ} (D : ∀ i, CubeGrid (d i)) : Prop :=
  ∀ F : Set (Rectangle d), F.Finite → F ⊆ gridRectangles D →
    ∃ G ⊆ F, Incomparable G ∧ ∀ t : Fin (d (Fin.last n)) → ℝ,
      Sparse (1 / 2) (sliceFamily G t) ∧
      shadow (sliceFamily F t) ⊆
        {x' | (2 : ℝ≥0∞)⁻¹ ≤ maximal (gridRectangles fun i : Fin n => D i.castSucc)
          ((shadow (sliceFamily G t)).indicator fun _ => (1 : ℝ)) x'}

/-- The first inequality of the rectangular weight density inequalities for `ν = v dx`:
`A⁻¹ (|E|/|R|)^s ≤ ν(E)/ν(R)` for every product of cubes `R` and measurable `E ⊆ R`. -/
def LowerDensity {m : ℕ} {d : Fin m → ℕ} (s A : ℝ) (v : Point d → ℝ) : Prop :=
  ∀ R : Rectangle d, IsCubeProduct R → ∀ E ⊆ rectangle R, NullMeasurableSet E volume →
    ENNReal.ofReal A⁻¹ * (volume E / volume (rectangle R)) ^ s ≤
      (volume.withDensity fun x => ENNReal.ofReal (v x)) E /
        (volume.withDensity fun x => ENNReal.ofReal (v x)) (rectangle R)

/-- The weighted strong maximal estimate on `L^s(v dx)`, tested on indicators:
`‖M_D 1_E‖_{L^s(ν)}^s ≤ C ν(E)` for all grids `D` and measurable `E`. -/
def StrongMaximalBound {m : ℕ} {d : Fin m → ℕ} (s C : ℝ) (v : Point d → ℝ) : Prop :=
  ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Point d)), MeasurableSet E →
    ∫⁻ x, maximal (gridRectangles D) (E.indicator fun _ => (1 : ℝ)) x ^ s
        ∂(volume.withDensity fun x => ENNReal.ofReal (v x)) ≤
      ENNReal.ofReal C * (volume.withDensity fun x => ENNReal.ofReal (v x)) E

/-- The sparse exponential overlap bound of the sparse overlap in `m` parameters, for finite weakly incomparable
grid families that are `η`-sparse with respect to `ν = v dx`:
`∫_{sh G} exp(c (η h_G)^{1/(m-1)}) dν ≤ C ν(sh G)`. -/
def SparseOverlapExponential {m : ℕ} {d : Fin m → ℕ} (v : Point d → ℝ) (eta c C : ℝ) :
    Prop :=
  ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D → G.Finite →
    WeaklyIncomparable G →
    MeasureSparse (volume.withDensity fun x => ENNReal.ofReal (v x)) eta G →
    ∫⁻ x in shadow G, exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^
        (((m : ℝ) - 1)⁻¹)) ∂(volume.withDensity fun x => ENNReal.ofReal (v x)) ≤
      ENNReal.ofReal C * (volume.withDensity fun x => ENNReal.ofReal (v x)) (shadow G)

/-- The fixed-family estimates for slice weights in the first `n` factors, with fixed constants:
lower density, the strong maximal bound with constant `C₁`, and the slice overlap estimate
with sparsity `η = 2^{-s} A^{-1}` and constants `c₂, C₂`. -/
def DensityMaximalAndOverlapOnSlices (n : ℕ) (d' : Fin n → ℕ) (s A C₁ c₂ C₂ : ℝ) : Prop :=
  ∀ v : Point d' → ℝ, (∀ x, 0 < v x) → LocallyIntegrable v volume → ApBound s A v →
    LowerDensity s A v ∧ StrongMaximalBound s C₁ v ∧
      SparseOverlapExponential v ((2 : ℝ) ^ (-s) * A⁻¹) c₂ C₂

/-! ## Conditional formulations -/

/-- The weighted dyadic Zygmund endpoint with the fixed-family estimates as explicit hypotheses. -/
def RoundedEndpointFromSliceEstimates : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A C₁ c₂ C₂ : ℝ, 1 < s →
    0 < c₂ → (∀ D : ∀ i, CubeGrid (d i), OrderedSliceSelection D) →
    DensityMaximalAndOverlapOnSlices n (fun i => d i.castSucc) s A C₁ c₂ C₂ →
    ∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), Monotone phi →
      ∀ (tau : ∀ i, Fin (d i) → Fin 3) (w : Point d → ℝ), (∀ x, 0 < w x) →
        LocallyIntegrable w volume → SliceApBound s A w →
        ∀ μ : Measure (Point d), μ = volume.withDensity (fun x => ENNReal.ofReal (w x)) →
          LogEndpointBound μ rectangleIco (roundedRectangles tau phi) C

/-- The dyadic Zygmund estimate by slicing with the fixed-family estimates as explicit hypotheses. -/
def DyadicZygmundFromSliceEstimates : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A C₁ c₂ C₂ : ℝ, 1 < s →
    0 < c₂ → (∀ D : ∀ i, CubeGrid (d i), OrderedSliceSelection D) →
    DensityMaximalAndOverlapOnSlices n (fun i => d i.castSucc) s A C₁ c₂ C₂ →
    ∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ), Monotone Phi →
      ∀ w : Point d → ℝ, (∀ x, 0 < w x) → LocallyIntegrable w volume → SliceApBound s A w →
        ∀ μ : Measure (Point d), μ = volume.withDensity (fun x => ENNReal.ofReal (w x)) →
          LogEndpointBound μ rectangle (dyadicZygmundRectangles D Phi) C

/-- The continuous transfer in the proof of the maximal estimates for separately monotone maps: the rounded endpoints
with constant `C` for every `τ` and the doubling hypothesis give the continuous endpoint
with a constant depending only on `m, d, D, C`. -/
def ContinuousFromRounded : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ Dc C : ℝ,
    ∃ C' : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), Monotone phi →
      ∀ w : Point d → ℝ, (∀ x, 0 < w x) → LocallyIntegrable w volume →
        ∀ μ : Measure (Point d), μ = volume.withDensity (fun x => ENNReal.ofReal (w x)) →
          (∀ R ∈ zygmundRectangles d phi,
            μ (concentricDilate 2 R) ≤ ENNReal.ofReal Dc * μ (interior (rectangle R))) →
          (∀ tau : ∀ i, Fin (d i) → Fin 3,
            LogEndpointBound μ rectangleIco (roundedRectangles tau phi) C) →
          LogEndpointBound μ (fun R => interior (rectangle R)) (zygmundRectangles d phi) C'

/-- The proof of the sparse overlap under the slice condition from the dyadic Zygmund estimate by slicing: a dyadic endpoint with constant `C`
gives the sparse exponential estimate with `c, C'` depending only on `m, d, C`. -/
def PhiSparseFromDyadic : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ C : ℝ,
    ∃ c C' : ℝ, 0 < c ∧
      ∀ (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ), Monotone Phi →
      ∀ w : Point d → ℝ, (∀ x, 0 < w x) → LocallyIntegrable w volume →
        ∀ μ : Measure (Point d), μ = volume.withDensity (fun x => ENNReal.ofReal (w x)) →
        LogEndpointBound μ rectangle (dyadicZygmundRectangles D Phi) C →
        ∀ G : Set (Rectangle d), G ⊆ dyadicZygmundRectangles D Phi →
        ∀ eta : ℝ, 0 < eta → eta ≤ 1 → MeasureSparse μ eta G →
          ∫⁻ x in shadow G,
              exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ ((n : ℝ)⁻¹)) ∂μ ≤
            ENNReal.ofReal C' * μ (shadow G)

end

end Zygmund.Endpoint.Specification
