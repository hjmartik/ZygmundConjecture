module

public import Mathlib.Data.Fin.Tuple.Basic
public import Zygmund.Weights.Specification.Statements
public import Zygmund.Endpoint.Specification.Statements

/-!
# The dyadic Zygmund estimate by slicing: independent statements

Conventions.

* `m = n + 1 ≥ 3` is the number of coordinate factors, so `2 ≤ n`; `d i ≥ 1` is the
  dimension of the `i`th factor. Constants are chosen after `m`, the total dimension
  `∑ i, d i`, `s` and `A`, before the individual block dimensions.
* `dμ = w dx` is `Weighted.weightedMeasure w`, for a weight `w` (`Weighted.IsWeight`: positive
  and locally integrable). `Weighted.rectangularCharacteristic s v` is the rectangular
  characteristic `[v]_{A_s}`, a supremum over all products of axis-parallel cubes.
* `Endpoint.Specification.LogEndpointBound μ rectangle E C` is the endpoint estimate
  `μ{M_{E,μ} f > λ} ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^{m-2} dμ` for `f ∈ L¹_loc(μ)`, `λ > 0`,
  where `M_{E,μ}` uses `μ`-averages over the rectangles of `E` (an average over a `μ`-null
  rectangle is zero).
* For a distinguished coordinate `j`, `insertBlock j x' t` is the point `x = (x', t)` whose
  `j`th block is `t` and whose remaining blocks, in their original order, are those of `x'`.
  For the last coordinate, the notation `sliceFamily`, `appendLastPoint` and
  `initialProjection` of the common definitions is used.

| Lean | Mathematical meaning |
| --- | --- |
| `SignedWeaklyIncomparable P G` | `G` weakly incomparable with signs `(P, Pᶜ)` |
| `NondecreasingInVariable Phi i` | `Φ` nondecreasing in its `i`th variable |
| `NonincreasingInVariable Phi i` | `Φ` nonincreasing in its `i`th variable |
| `insertBlock j x' t` | the point `(x', t)` with `t = x_j` |
| `SliceCoordinateWeight j s A w` | the uniform rectangular weight condition on complementary slices |
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Slicing

open Zygmund.RectangleGeometry

noncomputable section

/-! ## Signed classes and monotone scale functions -/

/-- Weak incomparability with signs `(P₊, P₋)`,
where `P₊ = P` and `P₋ = Pᶜ` are both nonempty: no members `R, S` of `G` satisfy
`R^i ⊊ S^i` for every `i ∈ P₊` and `S^i ⊊ R^i` for every `i ∈ P₋`. Here `⊂` is strict
inclusion of the factor cubes, and `R, S` range over ordered pairs of members. -/
def SignedWeaklyIncomparable {m : ℕ} {d : Fin m → ℕ} (P : Set (Fin m))
    (G : Set (Rectangle d)) : Prop :=
  P.Nonempty ∧ Pᶜ.Nonempty ∧
    ∀ R ∈ G, ∀ S ∈ G, ¬ ((∀ i ∈ P, (R i : Set (Fin (d i) → ℝ)) ⊂ (S i : Set (Fin (d i) → ℝ))) ∧
      ∀ i ∈ Pᶜ, (S i : Set (Fin (d i) → ℝ)) ⊂ (R i : Set (Fin (d i) → ℝ)))

/-- `Φ : ℤ^n → ℤ` is nondecreasing in its `i`th variable when the others are fixed.
`Function.update k i a` replaces the `i`th entry of `k` by `a`. -/
def NondecreasingInVariable {n : ℕ} (Phi : (Fin n → ℤ) → ℤ) (i : Fin n) : Prop :=
  ∀ k : Fin n → ℤ, Monotone fun a : ℤ => Phi (Function.update k i a)

/-- `Φ : ℤ^n → ℤ` is nonincreasing in its `i`th variable when the others are fixed. -/
def NonincreasingInVariable {n : ℕ} (Phi : (Fin n → ℤ) → ℤ) (i : Fin n) : Prop :=
  ∀ k : Fin n → ℤ, Antitone fun a : ℤ => Phi (Function.update k i a)

/-! ## Slicing in a distinguished coordinate -/

/-- The point `x = (x', t)` of `ℝ^d` whose `j`th coordinate block is `t` and whose other
blocks, listed in their original order, are the blocks of `x' ∈ ℝ^{d - d_j}`.
`j.succAbove i` is the `i`th index different from `j`, and `Fin.insertNth j t` inserts the
block `t` at position `j`; `finSigmaFinEquiv` lists scalar coordinates block by block. -/
def insertBlock {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1))
    (x' : Point (fun i : Fin n => d (j.succAbove i))) (t : Fin (d j) → ℝ) : Point d :=
  fun k =>
    let b := (finSigmaFinEquiv (n := d)).symm k
    Fin.insertNth (α := fun i => Fin (d i) → ℝ) j t
      (fun i l => x' (finSigmaFinEquiv (n := fun i : Fin n => d (j.succAbove i)) ⟨i, l⟩))
      b.1 b.2

/-- The uniform rectangular weight condition on complementary slices in the distinguished coordinate `j`:
`[w(·, t)]_{A_s} ≤ A` for almost every `t ∈ ℝ^{d_j}`, where the rectangular characteristic is
taken over products of cubes in the factors other than `j`. -/
def SliceCoordinateWeight {n : ℕ} {d : Fin (n + 1) → ℕ} (j : Fin (n + 1)) (s A : ℝ)
    (w : Point d → ℝ) : Prop :=
  ∀ᵐ t ∂(volume : Measure (Fin (d j) → ℝ)),
    Weighted.rectangularCharacteristic (d := fun i : Fin n => d (j.succAbove i)) s
        (fun x' => w (insertBlock j x' t)) ≤
      ENNReal.ofReal A

/-! ## The results of the dyadic slicing argument -/

/-- **Weak incomparability of slices**. Let `E ⊆ 𝒟` be weakly
incomparable with signs `({1, …, m-1}, {m})` and let `G ⊆ E` be incomparable. For every `t`
in the last factor, the slice `G_t` is weakly incomparable; each member of `G_t` is the
projection `I'` of exactly one `I ∈ G` with `t ∈ I^m`; and `h_G(x', t) = h_{G_t}(x')`
(the slice overlap identity). -/
def SliceWeakIncomparability : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      SignedWeaklyIncomparable ({Fin.last n}ᶜ) E →
      ∀ G ⊆ E, Incomparable G → ∀ t : Fin (d (Fin.last n)) → ℝ,
        WeaklyIncomparable (sliceFamily G t) ∧
          (∀ R' ∈ sliceFamily G t,
            ∃! R : Rectangle d, R ∈ G ∧ t ∈ R (Fin.last n) ∧ initialProjection R = R') ∧
          ∀ x', overlap G (appendLastPoint x' t) = overlap (sliceFamily G t) x'

/-- **The weighted dyadic slicing estimate.** Assume the uniform rectangular weight
bound on the slices complementary to coordinate `j`, with `s > 1` and `A`, and let `E ⊆ 𝒟` be
signed weakly incomparable with one sign group equal to `{j}`. Then
`μ{M_{E,μ} f > λ} ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^{m-2} dμ` for `f ∈ L¹_loc(μ)` and `λ > 0`.
The constant depends only on `m`, the total dimension, `s` and `A`; it is uniform over the
distinguished coordinate, the block dimensions, the grids, the weights and the families. -/
def SlicingEndpoint : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ totalDim : ℕ, ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (j : Fin (n + 1)) (D : ∀ i, CubeGrid (d i)) (w : Point d → ℝ),
      Weighted.IsWeight w → SliceCoordinateWeight j s A w →
      ∀ E ⊆ gridRectangles D,
        (SignedWeaklyIncomparable {j} E ∨ SignedWeaklyIncomparable ({j}ᶜ) E) →
        Endpoint.Specification.LogEndpointBound (n := n) (d := d)
          (Weighted.weightedMeasure w) rectangle E C

/-- **Dyadic Zygmund estimate by slicing**. Let `Φ : ℤ^{m-1} → ℤ` and
suppose either that `Φ` is nondecreasing in every variable and `j = m`, or that `j < m` and
`Φ` is nondecreasing in variable `j` and nonincreasing in all other variables. Under the
slice hypothesis in coordinate `j`, the dyadic family `𝒵_Φ` satisfies the weighted dyadic
endpoint estimate with a constant depending only on `m`, the total dimension, `s` and `A`.
The free variable `i : Fin n` of `Φ` is the coordinate `i.castSucc`. -/
def DyadicZygmundBySlicing : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ totalDim : ℕ, ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ) (j : Fin (n + 1)),
      (((∀ i, NondecreasingInVariable Phi i) ∧ j = Fin.last n) ∨
        ∃ i : Fin n, j = i.castSucc ∧ NondecreasingInVariable Phi i ∧
          ∀ i' : Fin n, i' ≠ i → NonincreasingInVariable Phi i') →
      ∀ w : Point d → ℝ, Weighted.IsWeight w → SliceCoordinateWeight j s A w →
        Endpoint.Specification.LogEndpointBound (n := n) (d := d)
          (Weighted.weightedMeasure w) rectangle (dyadicZygmundRectangles D Phi) C

/-- **Sparse overlap from slicing** (the sparse overlap under the slice condition). Under the assumptions of the dyadic
slicing estimate, let `G ⊆ E` be `η`-sparse with respect to `μ`, `0 < η ≤ 1`. Then
`∫_{sh G} exp(c (η h_G)^{1/(m-1)}) dμ ≤ C μ(sh G)`, with `c, C > 0` depending only on `m`, the
total dimension, `s` and `A`. Here `1/(m-1) = 1/n`, and the overlap `h_G` and the exponential
take values in `[0, ∞]`. -/
def SparseOverlapBySlicing : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ totalDim : ℕ, ∀ s A : ℝ, 1 < s → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
    ∀ (j : Fin (n + 1)) (D : ∀ i, CubeGrid (d i)) (w : Point d → ℝ),
      Weighted.IsWeight w → SliceCoordinateWeight j s A w →
      ∀ E ⊆ gridRectangles D,
        (SignedWeaklyIncomparable {j} E ∨ SignedWeaklyIncomparable ({j}ᶜ) E) →
        ∀ G ⊆ E, ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
          Weighted.MeasureSparse (Weighted.weightedMeasure w) eta G →
          ∫⁻ x in shadow G,
              exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap G x) ^ ((n : ℝ)⁻¹))
                ∂(Weighted.weightedMeasure w) ≤
            ENNReal.ofReal C * Weighted.weightedMeasure w (shadow G)

end

end Zygmund.DyadicFamilies.Slicing
