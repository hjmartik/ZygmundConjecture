module

public import Zygmund.Rectangles.Definitions
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Change of measure and sparse overlap

A rectangle is a product of boxes in coordinate blocks, using the
`(lower, upper]` convention. The estimates fix the dimensions, an
exponent `s > 1` and a bound `A` for the rectangular characteristic.
Their constants are uniform over weights with `[w]_{A_s} ≤ A`,
the grids and the families. The exponent conjugate to `p` is
`p / (p - 1)`.

| Lean | Meaning |
| --- | --- |
| `weightedMeasure w` | The density measure `dμ = w dx` |
| `measureAverage μ R F` | `μ(R)⁻¹ ∫_R F dμ`, with value zero if `μ(R)=0` |
| `measureMaximal μ G f` | `sup_{R ∈ G} 1_R ⟨|f|⟩^μ_R` |
| `MeasureSparse μ η G` | Sparseness with parameter `η` for `μ` |
| `cubeRectangles d` | Products of axis-parallel cubes |
| `rectangularCharacteristic s w` | `[w]_{A_s}` |
| `RectangularAp s w`, `RectangularAInfty w` | Rectangular `A_s` and `A_∞` |

The norms of maximal functions and overlaps can take values in
`[0,∞]`. The norm inequalities use functions measurable for the
density measure, up to almost-everywhere equality.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.Weighted

open Zygmund.RectangleGeometry

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## Measures, averages and maximal functions -/

/-- The measure `dμ = w dx`: Lebesgue measure with density `w`. -/
def weightedMeasure (w : Point d → ℝ) : Measure (Point d) :=
  volume.withDensity fun x => ENNReal.ofReal (w x)

/-- The `μ`-average of a nonnegative function `F`
is `μ(R)⁻¹ ∫_R F dμ`, with value zero when `μ(R)=0`. -/
def measureAverage (μ : Measure (Point d)) (R : Rectangle d) (F : Point d → ℝ≥0∞) :
    ℝ≥0∞ :=
  (∫⁻ y in rectangle R, F y ∂μ) / μ (rectangle R)

/-- The maximal function `M_{G,μ} f(x) = sup_{R ∈ G} 1_R(x) ⟨|f|⟩^μ_R` over the family `G`,
using `μ`-averages. For `μ = volume` it is the common `maximal G f`. -/
def measureMaximal (μ : Measure (Point d)) (G : Set (Rectangle d)) (f : Point d → ℝ)
    (x : Point d) : ℝ≥0∞ :=
  ⨆ R ∈ G, ⨆ (_ : x ∈ rectangle R), measureAverage μ R fun y => ENNReal.ofReal |f y|

/-- `G` is `η`-sparse with respect to `μ`: there are pairwise disjoint `μ`-measurable sets
`E R ⊆ R` with `μ(E R) ≥ η μ(R)`. For `μ = volume` this is the common `Sparse η G`. -/
def MeasureSparse (μ : Measure (Point d)) (eta : ℝ) (G : Set (Rectangle d)) : Prop :=
  ∃ E : Rectangle d → Set (Point d),
    (∀ R ∈ G, NullMeasurableSet (E R) μ ∧ E R ⊆ rectangle R ∧
      ENNReal.ofReal eta * μ (rectangle R) ≤ μ (E R)) ∧
    G.Pairwise (fun R S => Disjoint (E R) (E S))

/-! ## Rectangular `A_s` weights -/

/-- Products of axis-parallel cubes: in each coordinate block, all side lengths agree.
Positions and side lengths are arbitrary; the boxes need not belong to any grid. -/
def cubeRectangles (d : Fin m → ℕ) : Set (Rectangle d) :=
  {R | ∀ i j j', (R i).upper j - (R i).lower j = (R i).upper j' - (R i).lower j'}

/-- The rectangular characteristic
`[w]_{A_s} = sup_R ⟨w⟩_R ⟨w^{-1/(s-1)}⟩_R^{s-1}`, the supremum over all products of
axis-parallel cubes, with Lebesgue averages. The value lies in `[0, ∞]`. -/
def rectangularCharacteristic (s : ℝ) (w : Point d → ℝ) : ℝ≥0∞ :=
  ⨆ R ∈ cubeRectangles d,
    measureAverage volume R (fun x => ENNReal.ofReal (w x)) *
      measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (-(s - 1)⁻¹))) ^ (s - 1)

/-- A weight: a positive locally integrable function. -/
def IsWeight (w : Point d → ℝ) : Prop :=
  (∀ x, 0 < w x) ∧ LocallyIntegrable w volume

/-- `w ∈ A_s` (rectangular), for an exponent `s > 1`. -/
def RectangularAp (s : ℝ) (w : Point d → ℝ) : Prop :=
  1 < s ∧ IsWeight w ∧ rectangularCharacteristic s w < ⊤

/-- `w ∈ A_∞ = ⋃_{s>1} A_s` (rectangular). -/
def RectangularAInfty (w : Point d → ℝ) : Prop :=
  ∃ s, RectangularAp s w

/-- The norm inequality `‖M_{G,μ} f‖_{L^p(μ)} ≤ B ‖f‖_{L^p(μ)}` for every `μ`-measurable `f`. -/
def MaximalBound (μ : Measure (Point d)) (G : Set (Rectangle d)) (p B : ℝ) : Prop :=
  ∀ f : Point d → ℝ, AEMeasurable f μ →
    eLpNorm (measureMaximal μ G f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ

/-! ## The results of change of measure and sparse overlap -/

/-- **Córdoba–Fefferman selection**. Write `𝒟'` for the products of
cubes from the first `n` grids and `G_t` for the slice of `G` above `t` in the last
coordinate block. Every finite `F ⊆ 𝒟` contains an incomparable `1/2`-sparse `G` whose
slices `G_t` are all `1/2`-sparse, with the slice halo containment
`sh(F_t) ⊆ {M_{𝒟'} 1_{sh(G_t)} ≥ 1/2}` for every `t` and the full halo containment
`sh(F) ⊆ {M_𝒟 1_{sh(G)} ≥ 1/2}`. -/
def CordobaFeffermanSelection {n : ℕ} (d : Fin (n + 1) → ℕ) : Prop :=
  (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (F : Set (Rectangle d)), F ⊆ gridRectangles D → F.Finite →
      ∃ G ⊆ F, Incomparable G ∧ Sparse (1 / 2) G ∧
        (∀ t, Sparse (1 / 2) (sliceFamily G t)) ∧
        (∀ t, shadow (sliceFamily F t) ⊆
          {x | 1 / 2 ≤ maximal (gridRectangles fun i : Fin n => D i.castSucc)
            ((shadow (sliceFamily G t)).indicator fun _ => 1) x}) ∧
        shadow F ⊆ {x | 1 / 2 ≤ maximal (gridRectangles D) ((shadow G).indicator fun _ => 1) x}

/-- **Same-family comparison** (the comparison of weighted and Lebesgue maximal operators). For `dμ = w dx` with
`w ∈ A_s`,
`‖M_{G,μ} f‖_{L^p(μ)} ≲_μ ‖w⁻¹ M_G(w f)‖_{L^p(μ)}` for all `G ⊆ 𝒟` and `1 < p < ∞`,
with a constant independent of `G`, the grids and `p`. Here `M_G` is the Lebesgue
maximal function over the same family `G`. -/
def WeightedMaximalComparison (d : Fin m → ℕ) : Prop :=
  (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
    ∀ p : ℝ, 1 < p → ∀ f : Point d → ℝ, AEMeasurable f (weightedMeasure w) →
      eLpNorm (measureMaximal (weightedMeasure w) G f) (ENNReal.ofReal p) (weightedMeasure w) ≤
        ENNReal.ofReal C *
          eLpNorm (fun x => (ENNReal.ofReal (w x))⁻¹ * maximal G (fun y => w y * f y) x)
            (ENNReal.ofReal p) (weightedMeasure w)

/-- **Change of measure**. If a family `G ⊆ 𝒟` satisfies
`‖M_G f‖_p ≤ C₀ (p')^k ‖f‖_p` for `1 < p ≤ 2` (Lebesgue measure), then
`‖M_{G,μ} f‖_{L^p(μ)} ≲_{μ,C₀,k} (p')^k ‖f‖_{L^p(μ)}` for `1 < p < ∞` and every
`dμ = w dx` with `w ∈ A_s`. The constant depends on `d, s, A, C₀, k` only. -/
def WeightedMaximalTransfer (d : Fin m → ℕ) : Prop :=
  (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A C₀ k : ℝ, 0 ≤ k → ∃ C : ℝ,
    ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
    (∀ p : ℝ, 1 < p → p ≤ 2 → MaximalBound volume G p (C₀ * (p / (p - 1)) ^ k)) →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ p : ℝ, 1 < p → MaximalBound (weightedMeasure w) G p (C * (p / (p - 1)) ^ k)

/-- **Weighted maximal estimate for weakly incomparable families**.
For `m ≥ 2`, `dμ = w dx` with `w ∈ A_s` and weakly incomparable `G ⊆ 𝒟`,
`‖M_{G,μ} f‖_{L^p(μ)} ≲_μ (p')^{m-1} ‖f‖_{L^p(μ)}` for `1 < p < ∞`. -/
def WeightedWeaklyIncomparableMaximal (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
    WeaklyIncomparable G →
    ∀ p : ℝ, 1 < p →
      MaximalBound (weightedMeasure w) G p (C * (p / (p - 1)) ^ ((m : ℝ) - 1))

/-- The two overlap bounds of the sparse overlap with explicit constants `C, c`, for all weights
with `[w]_{A_s} ≤ A`: for weakly incomparable `G ⊆ 𝒟` that is `η`-sparse with respect to
`dμ = w dx`, the overlap `h_G` satisfies
`‖h_G‖_{L^q(μ)} ≤ C η⁻¹ q^{m-1} μ(sh G)^{1/q}` for `1 ≤ q < ∞` and
`∫_{sh G} exp(c (η h_G)^{1/(m-1)}) dμ ≤ C μ(sh G)`.
This is the form used for coordinate slices in dyadic slicing, where it is applied in the
dimensions of the free coordinates with fixed `s, A` and constants. -/
def WeightedOverlapBound (d : Fin m → ℕ) (s A C c : ℝ) : Prop :=
  ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
  ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
  WeaklyIncomparable G →
  ∀ eta : ℝ, 0 < eta → eta ≤ 1 → MeasureSparse (weightedMeasure w) eta G →
    (∀ q : ℝ, 1 ≤ q →
      eLpNorm (overlap G) (ENNReal.ofReal q) (weightedMeasure w) ≤
        ENNReal.ofReal (C * eta⁻¹ * q ^ ((m : ℝ) - 1)) *
          weightedMeasure w (shadow G) ^ (1 / q)) ∧
    ∫⁻ x in shadow G,
        exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ (1 / ((m : ℝ) - 1)))
          ∂(weightedMeasure w) ≤
      ENNReal.ofReal C * weightedMeasure w (shadow G)

/-- **Sparse weakly incomparable overlap** (the sparse overlap). For `m ≥ 2` and every `s > 1`
and `A`, the bounds `WeightedOverlapBound d s A C c` hold with some constants `C` and
`c > 0`; thus `C_μ, c_μ` are independent of `η`, `G` and the grids. -/
def WeightedSparseOverlap (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∃ C c : ℝ, 0 < c ∧
    WeightedOverlapBound d s A C c

/-! ## Lebesgue maximal, full-grid weighted maximal and reverse Hölder estimates

-/

/-- The unweighted maximal estimate of the maximal estimate for weakly incomparable families in the range
`1 < p ≤ 2`, which is all that the change of measure uses: for `m ≥ 2` and weakly
incomparable `G ⊆ 𝒟`, `‖M_G f‖_p ≤ C_{m,d} (p')^{m-1} ‖f‖_p`. -/
def LebesgueWeaklyIncomparableMaximalBound (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∃ C : ℝ,
    ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)), G ⊆ gridRectangles D →
    WeaklyIncomparable G →
    ∀ p : ℝ, 1 < p → p ≤ 2 → MaximalBound volume G p (C * (p / (p - 1)) ^ ((m : ℝ) - 1))

/-- The weighted strong maximal estimate: the Lebesgue-average maximal function over all of
`𝒟` is bounded on `L^s(w dx)` when `w ∈ A_s` (rectangular), with a constant depending on
`d, s` and an upper bound `A` for `[w]_{A_s}`. -/
def WeightedFullGridBoundAtWeightExponent (d : Fin m → ℕ) : Prop :=
  (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (g : Point d → ℝ), AEMeasurable g volume →
      eLpNorm (maximal (gridRectangles D) g) (ENNReal.ofReal s) (weightedMeasure w) ≤
        ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal s) (weightedMeasure w)

/-- The reverse Hölder inequality for rectangular `A_s` weights:
`⟨w^{1+ε}⟩_R^{1/(1+ε)} ≤ C ⟨w⟩_R` for all products of cubes `R`, with `ε > 0` and `C`
depending on `d, s` and an upper bound `A` for `[w]_{A_s}`. -/
def RectangularReverseHolderPrinciple (d : Fin m → ℕ) : Prop :=
  (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∃ ε C : ℝ, 0 < ε ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ R ∈ cubeRectangles d,
      measureAverage volume R (fun x => ENNReal.ofReal (w x ^ (1 + ε))) ^ (1 / (1 + ε)) ≤
        ENNReal.ofReal C * measureAverage volume R (fun x => ENNReal.ofReal (w x))

end

end Zygmund.Weighted
