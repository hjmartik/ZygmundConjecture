module

public import Zygmund.MaximalEstimates.Dyadic.Definitions

/-!
# The maximal and square-function estimates: statements

The results of the maximal and square-function estimates (maximal estimates and sparse overlap, the square-function estimates, the cross-coordinate averaging and the projection,
the projected square-function estimates), stated as propositions. Definitions come from
`Zygmund.MaximalEstimates.Dyadic.Definitions` and the specification modules it imports;
no proof module is imported.

Conventions, as in the imported specifications: `eLpNorm g (ENNReal.ofReal p) volume`
is `‖g‖_p` with values in `[0, ∞]`; `p / (p - 1)` is `p'`; a grid index `l` means side
length `2^l`, so `-k ≤ l` is `2^(-k) ≤ 2^l`. Containment `R ⊂ S` of products of cubes is
expressed factor by factor; for nonempty boxes it is containment of the product sets.
A constant chosen after `m` and the total dimension `totalDim = ∑ i, d i` depends only on
`m` and `d`. Constants indexed by `μ = ϱ dx` are chosen after the block dimensions, an
exponent `s > 1` and an upper bound `A` for `[ϱ]_{A_s}`, and before the weight, the grids,
the family and the norm exponent. The number of parameters satisfies `m ≥ 2`, except in
the square-function estimates, which allows `m ≥ 1`.
-/

open BoxIntegral MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Maximal

open Zygmund.RectangleGeometry Zygmund.Dyadic.Specification

noncomputable section

/-! ## Maximal estimates and sparse overlap -/

/-- **Maximal estimate** (the maximal estimate for weakly incomparable families): for `m ≥ 2` and weakly incomparable
`G ⊂ 𝒟`, `‖M_G f‖_p ≤ C_{m,d} (p')^(m-1) ‖f‖_p` for `1 < p < ∞`. -/
abbrev MaximalEstimate : Prop :=
  WeaklyIncomparableMaximalEstimate

/-- **Change of measure**: if `G ⊂ 𝒟` satisfies the
Lebesgue bound `‖M_G f‖_p ≤ C₀ (p')^k ‖f‖_p` for `1 < p ≤ 2`, with `k ≥ 0`, then
`‖M_{G,μ} f‖_{L^p(μ)} ≲_{μ,C₀,k} (p')^k ‖f‖_{L^p(μ)}` for `1 < p < ∞` and every
`dμ = ϱ dx` with `ϱ ∈ A_∞`, for the same family `G`. -/
abbrev WeightedTransfer : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ d : Fin m → ℕ, Weighted.WeightedMaximalTransfer d

/-- **Córdoba–Fefferman selection**, for `m = n + 1 ≥ 2`, with slices
taken in the last coordinate block: a finite `F ⊂ 𝒟` contains an incomparable
`1/2`-sparse `G` whose slices `G_t` are `1/2`-sparse, with the slice halo containment
the ordered selection halo on the complementary slices for every `t` and the halo containment the halo of the selected family. -/
abbrev Selection : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ d : Fin (n + 1) → ℕ, Weighted.CordobaFeffermanSelection d

/-- **Same-family comparison** (the comparison of weighted and Lebesgue maximal operators):
`‖M_{G,μ} f‖_{L^p(μ)} ≲_μ ‖ϱ⁻¹ M_G(ϱ f)‖_{L^p(μ)}` for `dμ = ϱ dx`, `ϱ ∈ A_∞`,
`G ⊂ 𝒟` and `1 < p < ∞`. -/
abbrev WeightedComparison : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ d : Fin m → ℕ, Weighted.WeightedMaximalComparison d

/-- **Weighted maximal estimate**: for `m ≥ 2`, weakly
incomparable `G ⊂ 𝒟` and `dμ = ϱ dx` with `ϱ ∈ A_∞`,
`‖M_{G,μ} f‖_{L^p(μ)} ≲_μ (p')^(m-1) ‖f‖_{L^p(μ)}` for `1 < p < ∞`. The hypothesis
`m ≥ 2` is part of `WeightedWeaklyIncomparableMaximal`. -/
abbrev WeightedMaximal : Prop :=
  ∀ m : ℕ, ∀ d : Fin m → ℕ, Weighted.WeightedWeaklyIncomparableMaximal d

/-- **Sparse overlap**: for `m ≥ 2`, `dμ = ϱ dx` with `ϱ ∈ A_∞` and
weakly incomparable `G ⊂ 𝒟` that is `η`-sparse with respect to `μ`, `0 < η ≤ 1`,
`‖h_G‖_{L^q(μ)} ≤ C_μ η⁻¹ q^(m-1) μ(sh G)^(1/q)` for `1 ≤ q < ∞` and
`∫_{sh G} exp(c_μ (η h_G)^(1/(m-1))) dμ ≤ C_μ μ(sh G)`. The family may be infinite, and
`C_μ, c_μ` do not depend on `η`. The hypothesis `m ≥ 2` is part of
`WeightedSparseOverlap`. -/
abbrev SparseOverlap : Prop :=
  ∀ m : ℕ, ∀ d : Fin m → ℕ, Weighted.WeightedSparseOverlap d

/-! ### Background estimates for `dμ = ϱ dx` used in maximal estimates and sparse overlap

The density comparison and the weighted full-grid maximal estimate are the standard
facts invoked in the proofs of the comparison of weighted and Lebesgue maximal operators,
the change of measure and the weighted dyadic Zygmund endpoint. The intrinsic full-grid `L²`
bound is the boundedness of `M_{𝒟,μ}` recalled at the start of the change of measure and
used in the label-count section. -/

/-- Rectangular weight density inequalities: for `ϱ ∈ A_s` there is
`δ > 0` with
`[ϱ]_{A_s}⁻¹ (|E|/|R|)^s ≤ μ(E)/μ(R) ≲_μ (|E|/|R|)^δ` for every product of cubes `R` and
measurable `E ⊂ R`. Both inequalities are written without division; `C, δ` depend only on
the block dimensions, `s` and an upper bound `A` for `[ϱ]_{A_s}`. -/
def RectangularDensity : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ,
    ∃ C δ : ℝ, 0 < δ ∧
      ∀ w : Point d → ℝ, Weighted.IsWeight w →
        Weighted.rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ R ∈ Weighted.cubeRectangles d, ∀ E ⊆ rectangle R, MeasurableSet E →
          volume E ^ s * Weighted.weightedMeasure w (rectangle R) ≤
              Weighted.rectangularCharacteristic s w * Weighted.weightedMeasure w E *
                volume (rectangle R) ^ s ∧
            Weighted.weightedMeasure w E * volume (rectangle R) ^ δ ≤
              ENNReal.ofReal C * Weighted.weightedMeasure w (rectangle R) * volume E ^ δ

/-- The weighted strong maximal estimate for Lebesgue averages over the whole grid: for
`ϱ ∈ A_s`, `‖M_𝒟 g‖_{L^s(μ)} ≲_μ ‖g‖_{L^s(μ)}`, uniformly in the grids. -/
abbrev WeightedFullGridMaximal : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), Weighted.WeightedFullGridBoundAtWeightExponent d

/-- The intrinsic full-grid `L²` bound: for `dμ = ϱ dx` with `ϱ ∈ A_s`, the maximal operator
`M_{𝒟,μ}` with `μ`-averages over all grid rectangles satisfies
`‖M_{𝒟,μ} f‖_{L²(μ)} ≲_μ ‖f‖_{L²(μ)}`, uniformly in the grids. -/
def IntrinsicFullGridL2 : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∃ C : ℝ,
    ∀ w : Point d → ℝ, Weighted.IsWeight w →
      Weighted.rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ D : ∀ i, CubeGrid (d i),
        Weighted.MaximalBound (Weighted.weightedMeasure w) (gridRectangles D) 2 C

/-! ## Square-function estimates -/

/-- The iterated one-parameter dyadic maximal bound gives
`‖M_𝒟 g‖_p ≤ (p′)^m ‖g‖_p` for `1 < p < ∞` and `m ≥ 1`.
-/
abbrev OrdinaryMaximal : Prop :=
  OrdinaryProductMaximalEstimate

/-- **Product maximal square-function estimate**:
`‖𝓜_𝒟 g‖_p ≤ 2^(6d+10) ‖S_𝒟 g‖_p` for `1 ≤ p ≤ 3/2` whenever
`g = ∑_{I ∈ ℋ} Δ_I g` for a finite `ℋ ⊂ 𝒟`, for `m ≥ 1`. -/
abbrev SquareEstimate : Prop :=
  MaximalSquareFunctionEstimate

/-- **A scalar estimate** (the scalar estimate) for `Ψ_p(a, b) = a² / b^(2-p)`. -/
abbrev Scalar : Prop :=
  ScalarEstimate

/-- **A weighted square-function estimate** (the weighted square-function estimate): for a cube grid
`𝒟^i` in `ℝ^(d_i)`, a cube `I₀^i ∈ 𝒟^i`, functions `u, v ∈ L¹(I₀^i)` with `v > 0`
almost everywhere on `I₀^i`, and `1 < p ≤ 2`,
`∑_{Q ∈ 𝒟^i, Q ⊂ I₀^i} ∫_Q |Δ_Q u|² / ⟨v⟩_Q^(2-p)
  ≤ 2^(d_i(2-p)) (3-p)/(p-1) ∫_{I₀^i} |u|² / v^(2-p)`.
The sum runs over all scales, including `Q = I₀^i`; both sides lie in `[0, ∞]`. -/
def WeightedSquareEstimate : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (D : CubeGrid d) (Q₀ : Box (Fin d)), (∃ l : ℤ, Q₀ ∈ D.cubes l) →
    ∀ (u v : (Fin d → ℝ) → ℝ),
      IntegrableOn u (Q₀ : Set (Fin d → ℝ)) volume →
      IntegrableOn v (Q₀ : Set (Fin d → ℝ)) volume →
      (∀ᵐ x ∂(volume.restrict (Q₀ : Set (Fin d → ℝ))), 0 < v x) →
      ∀ (p : ℝ), 1 < p → p ≤ 2 →
        (∑' Q : subcubes D Q₀,
          ∫⁻ x in (Q.1 : Set (Fin d → ℝ)),
            ENNReal.ofReal ((cubeDifference Q.1 u x) ^ 2 /
              (cubeMean Q.1 v) ^ (2 - p)) ∂volume) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * (2 - p)) * ((3 - p) / (p - 1))) *
            ∫⁻ x in (Q₀ : Set (Fin d → ℝ)),
              ENNReal.ofReal ((u x) ^ 2 / (v x) ^ (2 - p)) ∂volume

/-- **A product square-function estimate** (the product square-function estimate): for `m ≥ 1`,
`I₀ ∈ 𝒟`, `u, v ∈ L¹(I₀)` with `v > 0` almost everywhere on `I₀`, every nonempty
block set `A` and `1 < p ≤ 2`,
`∑_{K^A ∈ 𝒟^A, K^A ⊂ I₀^A} ∫_{K^A × I₀^(Aᶜ)} |Δ_{K^A} u|² / (E_{K^A} v)^(2-p)
  ≤ 2^((2-p) ∑_{i ∈ A} d_i) ((3-p)/(p-1))^|A| ∫_{I₀} |u|² / v^(2-p)`.
The sum runs over all scales; both sides lie in `[0, ∞]`. -/
def ProductSquareEstimate : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d), (∀ i, ∃ l : ℤ, I i ∈ (D i).cubes l) →
    ∀ (u v : ProductPoint d → ℝ),
      IntegrableOn u (productRectangle I) volume →
      IntegrableOn v (productRectangle I) volume →
      (∀ᵐ x ∂(volume.restrict (productRectangle I)), 0 < v x) →
      ∀ (A : Finset (Fin m)), A.Nonempty → ∀ (p : ℝ), 1 < p → p ≤ 2 →
        (∑' K : partialSubrectangles D I A,
          ∫⁻ x in partialRectangleRegion I A K.1,
            ENNReal.ofReal ((partialDifference A K.1 u x) ^ 2 /
              (partialAverage A K.1 v x) ^ (2 - p)) ∂volume) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((2 - p) * ∑ i ∈ A, (d i : ℝ)) *
            ((3 - p) / (p - 1)) ^ A.card) *
            ∫⁻ x in productRectangle I, ENNReal.ofReal ((u x) ^ 2 / (v x) ^ (2 - p)) ∂volume

/-! ## The martingale projection and cross-coordinate averaging

Each statement below fixes `m ≥ 2`, grids `D`, a top rectangle `I = I₀`, a cutoff `k`
and a function `f` in the finite setting (`FiniteSetting D I k f`), and an arbitrary
family `G ⊂ 𝒟₀` (`G ⊆ finiteRectangles D I k`), unless weak incomparability is stated.
The projection is `F_G = projection D I k G f` (the martingale projection) and the averaging
rectangles are `ℬ = averagingRectangles D I k G` (the averaging rectangles). -/

/-- The projection identities the basic martingale projection identities:
`E_{I₀^i} F_G = E_{I₀^i} f` for every block `i`, and `Δ_L F_G = 0` whenever `L ∈ 𝒟` is
contained in a member of `G`. -/
def ProjectionProperties : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ),
      FiniteSetting D I k f →
      ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
        let F := projection D I k G f
        (∀ i, coordinateAverage i (I i) F = coordinateAverage i (I i) f) ∧
        ∀ L ∈ gridRectangles D, (∃ S ∈ G, ∀ i, (L i : Set (Fin (d i) → ℝ)) ⊆ S i) →
          fullDifference L F = 0

/-- **Averages in fewer coordinates** (the formula in fewer coordinates): for
`G ⊂ 𝒟₀`, `R ∈ G` and `x ∈ R`,
`E_R F_G(x) = ∑_{B ⊊ {1,…,m}} (-1)^(m+1+|B|) (∏_{i ∈ B} E_{R^i}) F_G(x)`. -/
abbrev LowerCoordinateAverages : Prop :=
  ProjectionPartialAverages

/-- **Differences of the projected function**: for every block `j` and
`K^{A_j} ∈ 𝒟₀^{A_j}`, `Δ_{K^{A_j}} F_G = X_{K^{A_j}} Δ_{K^{A_j}} f`. -/
abbrev Cross : Prop :=
  ProjectionDifferences

/-- The containment of averaging rectangles: every `R ∈ ℬ ∩ 𝒟₀°` is contained in
some member of `G`. -/
abbrev AveragingContainment : Prop :=
  AveragingRectangleContainment

/-- **Properties of the averaging rectangles** (the geometry of the enlarged family): with
`Ĝ = G ∪ ℬ`, the projection is unchanged, `F_Ĝ = F_G` (the preserved projection term), and
an averaging rectangle contained in a member of `G` shares a factor with it:
`R ∈ ℬ, I ∈ G, R ⊂ I ⟹ R^i = I^i` for some `i` (the excluded containment pattern on averaging rectangles). -/
def AveragingGeometry : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ),
      FiniteSetting D I k f →
      ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
        projection D I k (G ∪ averagingRectangles D I k G) f = projection D I k G f ∧
        ∀ R ∈ averagingRectangles D I k G, ∀ S ∈ G,
          (∀ i, (R i : Set (Fin (d i) → ℝ)) ⊆ S i) → ∃ i, R i = S i

/-- **Representation of the averages** (the formula in fewer coordinates on the enlarged family): for every `G ⊂ 𝒟₀`,
`R ∈ Ĝ = G ∪ ℬ` and `x ∈ R`,
`E_R F_G(x) = ∑_{B ⊊ {1,…,m}} (-1)^(m+1+|B|) (∏_{i ∈ B} E_{R^i}) F_G(x)`
(the formula in fewer coordinates); moreover `E_R F_G = E_R f` for `R ∈ ℬ`
(preservation of the averages). -/
def Representation : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ),
      FiniteSetting D I k f →
      ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
        let F := projection D I k G f
        (∀ R ∈ G ∪ averagingRectangles D I k G, ∀ x ∈ productRectangle R,
          fullAverage R F x =
            ∑ B ∈ (Finset.univ : Finset (Fin m)).ssubsets,
              (-1 : ℝ) ^ (m + 1 + B.card) * partialAverage B (fun i => R i) F x) ∧
        ∀ R ∈ averagingRectangles D I k G, fullAverage R F = fullAverage R f

/-- **Reduction to square functions**: for every `G ⊂ 𝒟₀`
and `1 < p ≤ 3/2`,
`‖𝓜_Ĝ F‖_p ≤ C_{m,d} (p')^(m-2) ‖f‖_p + C_{m,d} ‖W F‖_p`, where `F = F_G`,
`Ĝ = G ∪ ℬ`, `𝓜_Ĝ` is the signed maximal function and
`W F = (∑_j (S_{A_j} F)²)^(1/2)` (the projected square functions). -/
def MaximalToSquare : Prop :=
  ∀ (m totalDim : ℕ), 2 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
      ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ),
        FiniteSetting D I k f →
        ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
          ∀ (p : ℝ), 1 < p → p ≤ 3 / 2 →
            let F := projection D I k G f
            eLpNorm (familySignedMaximal (G ∪ averagingRectangles D I k G) F)
                (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 2)) *
                  eLpNorm f (ENNReal.ofReal p) volume +
                ENNReal.ofReal C *
                  eLpNorm (combinedSquareFunction D I k F) (ENNReal.ofReal p) volume

/-! ## Estimates for the projected function -/

/-- **A square-function estimate for the projected function**:
for every `G ⊂ 𝒟₀` and `1 < p ≤ 2`,
`∫_{I₀} (W F)² / (M_ℬ f)^(2-p) ≤ C_{m,d} (p')^(m-1) ‖f‖_p^p`, with `F = F_G`. -/
abbrev ProjectedSquare : Prop :=
  ProjectedSquareFunctionEstimate

/-- **Maximal estimate for the projected function**: for every
`G ⊂ 𝒟₀`, `‖𝓜_G F_G‖_p ≤ C_{m,d} (p')^(m-1) ‖f‖_p` for `1 < p ≤ 3/2`, where `𝓜_G` is
the signed maximal function. -/
def ProjectedMaximal : Prop :=
  ∀ (m totalDim : ℕ), 2 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
      ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ),
        FiniteSetting D I k f →
        ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k →
          ∀ (p : ℝ), 1 < p → p ≤ 3 / 2 →
            eLpNorm (familySignedMaximal G (projection D I k G f)) (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
                eLpNorm f (ENNReal.ofReal p) volume

/-- **Preserved averages**: for weakly incomparable
`G ⊂ 𝒟₀`, `E_R f = E_R F_G` for every `R ∈ G`. -/
abbrev PreservedAverages : Prop :=
  ProjectionPreservesAverages

/-- **Finite maximal estimate**: for weakly incomparable
`G ⊂ 𝒟₀`, `‖M_G f‖_p ≤ C_{m,d} (p')^(m-1) ‖f‖_p` for `1 < p < ∞`. -/
def FiniteMaximal : Prop :=
  ∀ (m totalDim : ℕ), 2 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin m → ℕ), (∀ i, 0 < d i) → (∑ i, d i) = totalDim →
      ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d) (k : ℤ) (f : ProductPoint d → ℝ),
        FiniteSetting D I k f →
        ∀ (G : Set (Rectangle d)), G ⊆ finiteRectangles D I k → WeaklyIncomparable G →
          ∀ (p : ℝ), 1 < p →
            eLpNorm (productMaximal G f) (ENNReal.ofReal p) volume ≤
              ENNReal.ofReal (C * (p / (p - 1)) ^ (m - 1)) *
                eLpNorm f (ENNReal.ofReal p) volume

end

end Zygmund.DyadicFamilies.Maximal
