module

public import Zygmund.Counting.LabelVectors
public import Zygmund.Weights.Specification.Statements

/-!
# Dyadic label counts

The counting principle for geometric maximal operators uses labels on finite
subfamilies of rectangles with a common point. Each coordinate label is
nondecreasing under inclusion.

| Lean | Meaning |
| --- | --- |
| `AdmissibleLabels E T H r` | Admissible coordinate labels in `{0,…,T}` on `H ⊆ E` |
| `labelVector r I`, `labelImage r H` | The label vector of `I` and the set of vectors attained on `H` |
| `distinctCount E T`, `widthCount E T` | The distinct-label count `N_ℰ(T)` and width count `W_ℰ(T)` |
| `SmallOverlap ρ G` | Each member `I` meets the shadow of the others in volume at most `ρ |I|` |
| `densityFamily μ S K G` | Members `I` with `μ(S ∩ I) ≥ 2^{-K} μ(I)` |
| `cubeAverage ν F P` | The average of `1_F` on `P` with respect to `ν` |
| `relativeVariance ν D k P F`, `pathSum ν D F J Q` | The relative signed depth and its sum along the dyadic chain |

Rectangles use the `(lower, upper]` convention. For the density measure
`μ = weightedMeasure w`, constants may depend on the coordinate dimensions,
the exponent `s` and an upper bound for `rectangularCharacteristic s w`.
-/

open MeasureTheory
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.LabelCounting

open Zygmund.RectangleGeometry Zygmund.Weighted

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## Admissible labels and the two counts -/

/-- An admissible label assignment (the counting principle for geometric maximal operators): a finite subfamily `H ⊆ E`
whose members contain a common point, and for each coordinate `i` labels
`r i : (cubes of the i-th factor) → {0, …, T}` that are nondecreasing under inclusion
on the cubes `Iⁱ`, `I ∈ H`. Labels are functions of the cube `Iⁱ`, so rectangles
with the same `i`-th factor receive the same `i`-th label. -/
def AdmissibleLabels (E : Set (Rectangle d)) (T : ℕ) (H : Finset (Rectangle d))
    (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)) : Prop :=
  (↑H ⊆ E) ∧ (∃ x, ∀ I ∈ H, x ∈ rectangle I) ∧
    ∀ i, ∀ I ∈ H, ∀ J ∈ H,
      (I i : Set (Fin (d i) → ℝ)) ⊆ (J i : Set (Fin (d i) → ℝ)) → r i (I i) ≤ r i (J i)

/-- The label vector `r(I) = (r₁(I¹), …, r_m(I^m))`. -/
def labelVector {T : ℕ} (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1))
    (I : Rectangle d) : Fin m → Fin (T + 1) :=
  fun i => r i (I i)

/-- The set of label vectors `V = {r(I) : I ∈ H}`. Several rectangles may give one
vector. -/
def labelImage {T : ℕ} (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1))
    (H : Finset (Rectangle d)) : Finset (Fin m → Fin (T + 1)) :=
  H.image (labelVector r)

/-- The distinct-label count `N_ℰ(T)`: the largest `|V|` over admissible assignments.
The values are bounded by `(T + 1)^m` (`distinctCount_bddAbove`), and the empty family
gives the value `0`, so this supremum is a maximum. -/
def distinctCount (E : Set (Rectangle d)) (T : ℕ) : ℕ :=
  sSup {n | ∃ H r, AdmissibleLabels E T H r ∧ (labelImage r H).card = n}

/-- The width count `W_ℰ(T)`: the largest cardinality of a pairwise incomparable subset
of `V`, in the coordinatewise order, over admissible assignments. -/
def widthCount (E : Set (Rectangle d)) (T : ℕ) : ℕ :=
  sSup {n | ∃ H r, AdmissibleLabels E T H r ∧ _root_.Zygmund.IncomparableLabelVectors.width (labelImage r H) = n}

/-! ### Basic properties of the counts

Each count is a maximum: it is attained, it dominates every admissible value, and a
common bound for all admissible values bounds it. The coordinate-sum partition gives
`W_ℰ(T) ≤ N_ℰ(T) ≤ (mT + 1) W_ℰ(T)`. -/

section CountProperties

variable {E : Set (Rectangle d)} {T : ℕ}

theorem card_labelImage_le (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1))
    (H : Finset (Rectangle d)) : (labelImage r H).card ≤ (T + 1) ^ m := by
  calc (labelImage r H).card ≤ Fintype.card (Fin m → Fin (T + 1)) := Finset.card_le_univ _
    _ = (T + 1) ^ m := by simp

/-- The empty family is admissible for every labelling. -/
theorem admissibleLabels_empty (r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)) :
    AdmissibleLabels E T ∅ r :=
  ⟨by simp, ⟨0, by simp⟩, by simp⟩

private theorem distinct_nonempty :
    {n | ∃ H r, AdmissibleLabels E T H r ∧ (labelImage r H).card = n}.Nonempty :=
  ⟨0, ∅, fun _ _ => 0, admissibleLabels_empty _, by simp [labelImage]⟩

private theorem distinct_bddAbove :
    BddAbove {n | ∃ H r, AdmissibleLabels E T H r ∧ (labelImage r H).card = n} :=
  ⟨(T + 1) ^ m, by rintro n ⟨H, r, -, rfl⟩; exact card_labelImage_le r H⟩

private theorem width_nonempty :
    {n | ∃ H r, AdmissibleLabels E T H r ∧ _root_.Zygmund.IncomparableLabelVectors.width (labelImage r H) = n}.Nonempty :=
  ⟨_, ∅, fun _ _ => 0, admissibleLabels_empty _, rfl⟩

private theorem width_bddAbove :
    BddAbove {n | ∃ H r, AdmissibleLabels E T H r ∧ _root_.Zygmund.IncomparableLabelVectors.width (labelImage r H) = n} :=
  ⟨(T + 1) ^ m, by
    rintro n ⟨H, r, -, rfl⟩
    exact (_root_.Zygmund.IncomparableLabelVectors.width_le_card _).trans (card_labelImage_le r H)⟩

/-- `N_ℰ(T)` is attained by an admissible assignment. -/
theorem exists_card_eq_distinctCount :
    ∃ H r, AdmissibleLabels E T H r ∧ (labelImage r H).card = distinctCount E T :=
  Nat.sSup_mem distinct_nonempty distinct_bddAbove

/-- `W_ℰ(T)` is attained by an admissible assignment. -/
theorem exists_width_eq_widthCount :
    ∃ H r, AdmissibleLabels E T H r ∧ _root_.Zygmund.IncomparableLabelVectors.width (labelImage r H) = widthCount E T :=
  Nat.sSup_mem width_nonempty width_bddAbove

/-- Every admissible assignment has at most `N_ℰ(T)` distinct label vectors. -/
theorem card_labelImage_le_distinctCount {H : Finset (Rectangle d)}
    {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)} (h : AdmissibleLabels E T H r) :
    (labelImage r H).card ≤ distinctCount E T :=
  le_csSup distinct_bddAbove ⟨H, r, h, rfl⟩

/-- Every admissible assignment has label width at most `W_ℰ(T)`. -/
theorem width_labelImage_le_widthCount {H : Finset (Rectangle d)}
    {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)} (h : AdmissibleLabels E T H r) :
    _root_.Zygmund.IncomparableLabelVectors.width (labelImage r H) ≤ widthCount E T :=
  le_csSup width_bddAbove ⟨H, r, h, rfl⟩

/-- A common bound for all admissible assignments bounds `N_ℰ(T)`. -/
theorem distinctCount_le {n : ℕ}
    (h : ∀ H r, AdmissibleLabels E T H r → (labelImage r H).card ≤ n) :
    distinctCount E T ≤ n :=
  csSup_le distinct_nonempty (by rintro _ ⟨H, r, hadm, rfl⟩; exact h H r hadm)

/-- A common bound for all admissible assignments bounds `W_ℰ(T)`. -/
theorem widthCount_le {n : ℕ}
    (h : ∀ H r, AdmissibleLabels E T H r → _root_.Zygmund.IncomparableLabelVectors.width (labelImage r H) ≤ n) :
    widthCount E T ≤ n :=
  csSup_le width_nonempty (by rintro _ ⟨H, r, hadm, rfl⟩; exact h H r hadm)

/-- `W_ℰ(T) ≤ N_ℰ(T)`. -/
theorem widthCount_le_distinctCount : widthCount E T ≤ distinctCount E T :=
  widthCount_le fun _ _ h =>
    (_root_.Zygmund.IncomparableLabelVectors.width_le_card _).trans (card_labelImage_le_distinctCount h)

/-- `N_ℰ(T) ≤ (mT + 1) W_ℰ(T)`: partition a maximal image by coordinate sums. -/
theorem distinctCount_le_mul_widthCount :
    distinctCount E T ≤ (m * T + 1) * widthCount E T := by
  obtain ⟨H, r, h, hN⟩ := exists_card_eq_distinctCount (E := E) (T := T)
  rw [← hN]
  exact (_root_.Zygmund.IncomparableLabelVectors.card_le_mul_width _).trans
    (Nat.mul_le_mul_left _ (width_labelImage_le_widthCount h))

end CountProperties

/-! ### Strict label comparison

At a common point the cubes of one coordinate are nested. Hence a strict inequality
between labels forces strict inclusion of the cubes. Equal labels allow different
cubes. -/

/-- The `i`-th coordinate block of a point of a rectangle lies in the `i`-th factor. -/
theorem block_mem_of_mem_rectangle {x : Point d} {I : Rectangle d} (hx : x ∈ rectangle I)
    (i : Fin m) : (fun j => x (finSigmaFinEquiv ⟨i, j⟩)) ∈ (I i : Set (Fin (d i) → ℝ)) := by
  rw [BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def]
  exact fun j => hx i j

/-- For an admissible assignment on a grid family, `rᵢ(Iⁱ) < rᵢ(Jⁱ)` implies
`Iⁱ ⊊ Jⁱ`. -/
theorem ssubset_of_label_lt {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)}
    (hE : E ⊆ gridRectangles D) {T : ℕ} {H : Finset (Rectangle d)}
    {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)} (h : AdmissibleLabels E T H r)
    {I J : Rectangle d} (hI : I ∈ H) (hJ : J ∈ H) {i : Fin m}
    (hlt : r i (I i) < r i (J i)) :
    (I i : Set (Fin (d i) → ℝ)) ⊂ (J i : Set (Fin (d i) → ℝ)) := by
  obtain ⟨hHE, ⟨x, hx⟩, hmono⟩ := h
  obtain ⟨k, hk⟩ := hE (hHE hI) i
  obtain ⟨l, hl⟩ := hE (hHE hJ) i
  have hxI := block_mem_of_mem_rectangle (hx I hI) i
  have hxJ := block_mem_of_mem_rectangle (hx J hJ) i
  rcases (D i).nested k l (I i) (J i) hk hl with hdisj | hsub | hsub
  · exact absurd (hdisj.ne_of_mem hxI hxJ) (fun h => h rfl)
  · refine ⟨hsub, fun hsup => ?_⟩
    have heq : I i = J i := BoxIntegral.Box.injective_coe (subset_antisymm hsub hsup)
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · exact absurd (hmono i J hJ I hI hsub) (not_le.mpr hlt)

/-! ## Families with small mutual overlap and density subfamilies -/

/-- The small mutual overlap condition, in Lebesgue measure:
`|I ∩ sh(𝒢 ∖ {I})| ≤ ρ |I|` for every `I ∈ 𝒢`. -/
def SmallOverlap (ρ : ℝ) (G : Set (Rectangle d)) : Prop :=
  ∀ I ∈ G, volume (rectangle I ∩ shadow (G \ {I})) ≤ ENNReal.ofReal ρ * volume (rectangle I)

/-- The subfamily `𝒢_K = {I ∈ 𝒢 : μ(S ∩ I) ≥ 2^{-K} μ(I)}` for a real `K`. -/
def densityFamily (μ : Measure (Point d)) (S : Set (Point d)) (K : ℝ)
    (G : Finset (Rectangle d)) : Finset (Rectangle d) :=
  G.filter fun I => ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangle I) ≤ μ (S ∩ rectangle I)

/-! ## One-coordinate dyadic objects

A reference measure `ν` on `ℝⁿ` and one dyadic grid `D`. A cube is recorded together
with its scale `k`; its children are the cubes of scale `k - 1` contained in it. -/

/-- The `ν`-density `⟨1_F⟩^ν_P = ν(F ∩ P) / ν(P)` of `F` in `P`, zero when `ν(P) = 0`. -/
def cubeAverage {n : ℕ} (ν : Measure (Fin n → ℝ)) (F : Set (Fin n → ℝ))
    (P : BoxIntegral.Box (Fin n)) : ℝ≥0∞ :=
  ν (F ∩ P) / ν P

/-- The dyadic children `ch(P)` of a cube `P` of scale `k`. -/
def children {n : ℕ} (D : CubeGrid n) (k : ℤ) (P : BoxIntegral.Box (Fin n)) :
    Set (BoxIntegral.Box (Fin n)) :=
  {J | J ∈ D.cubes (k - 1) ∧ (J : Set (Fin n → ℝ)) ⊆ P}

/-- The relative variance `b^ν_P(F) = ⟨|Δ^ν_P 1_F|²⟩^ν_P / (⟨1_F⟩^ν_P)²`
(the relative signed depth), for a cube `P` of scale `k`. The children partition `P`, so
`⟨|Δ^ν_P 1_F|²⟩^ν_P = ν(P)⁻¹ ∑_{J ∈ ch(P)} ν(J) (⟨1_F⟩^ν_J - ⟨1_F⟩^ν_P)²`.
The value is zero when `ν(F ∩ P) = 0`. -/
def relativeVariance {n : ℕ} (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (k : ℤ)
    (P : BoxIntegral.Box (Fin n)) (F : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  if ν (F ∩ P) = 0 then 0 else
    (∑' J : children D k P, ν J *
        ENNReal.ofReal (((cubeAverage ν F J).toReal - (cubeAverage ν F P).toReal) ^ 2)) /
      (ν P * ENNReal.ofReal ((cubeAverage ν F P).toReal ^ 2))

/-- The scaled grid cubes `(k, P)` with `y ∈ P ⊆ Q`. -/
def cubesBetween {n : ℕ} (D : CubeGrid n) (y : Fin n → ℝ) (Q : BoxIntegral.Box (Fin n)) :
    Set (ℤ × BoxIntegral.Box (Fin n)) :=
  {p | p.2 ∈ D.cubes p.1 ∧ y ∈ (p.2 : Set (Fin n → ℝ)) ∧
    (p.2 : Set (Fin n → ℝ)) ⊆ Q}

/-- The scaled grid cubes `(k, P)` with `J ⊊ P ⊆ Q`. -/
def cubesAbove {n : ℕ} (D : CubeGrid n) (J Q : BoxIntegral.Box (Fin n)) :
    Set (ℤ × BoxIntegral.Box (Fin n)) :=
  {p | p.2 ∈ D.cubes p.1 ∧ (J : Set (Fin n → ℝ)) ⊂ p.2 ∧
    (p.2 : Set (Fin n → ℝ)) ⊆ Q}

/-- The path sum `τ^ν_F(J, Q) = ∑_{J ⊊ P ⊆ Q} b^ν_P(F)` (the signed depth threshold). -/
def pathSum {n : ℕ} (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (F : Set (Fin n → ℝ))
    (J Q : BoxIntegral.Box (Fin n)) : ℝ≥0∞ :=
  ∑' p : cubesAbove D J Q, relativeVariance ν D p.1.1 p.1.2 F

/-- `ν = w dx` for a positive locally integrable density `w` on `ℝⁿ`. -/
def IsDensityMeasure {n : ℕ} (ν : Measure (Fin n → ℝ)) : Prop :=
  ∃ w : (Fin n → ℝ) → ℝ, (∀ x, 0 < w x) ∧ LocallyIntegrable w volume ∧
    ν = volume.withDensity fun x => ENNReal.ofReal (w x)

/-! ## Coordinate fibres

For `x ∈ ℝ^{d₁+⋯+d_m}` and a coordinate `i`, the `i`-th fibre through `x` replaces the
`i`-th coordinate block of `x` by `y ∈ ℝ^{dᵢ}`. -/

/-- The point whose coordinate blocks are `z i`; `finSigmaFinEquiv` lists them block by
block. -/
def ofBlocks (z : ∀ i, Fin (d i) → ℝ) : Point d :=
  fun k => z (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2

/-- The `i`-th coordinate block of `x`. -/
def block (x : Point d) (i : Fin m) : Fin (d i) → ℝ :=
  fun j => x (finSigmaFinEquiv ⟨i, j⟩)

/-- `(x₁, …, x_{i-1}, y, x_{i+1}, …, x_m)`. -/
def updateBlock (x : Point d) (i : Fin m) (y : Fin (d i) → ℝ) : Point d :=
  ofBlocks (Function.update (block x) i y)

/-- The fibre measure `dν^x_i(y) = w(x₁, …, y, …, x_m) dy` on `ℝ^{dᵢ}`. -/
def fibreMeasure (w : Point d → ℝ) (i : Fin m) (x : Point d) : Measure (Fin (d i) → ℝ) :=
  volume.withDensity fun y => ENNReal.ofReal (w (updateBlock x i y))

/-- The fibre `F_i(x) = {y : (x₁, …, y, …, x_m) ∈ F}`. -/
def fibreSet (F : Set (Point d)) (i : Fin m) (x : Point d) : Set (Fin (d i) → ℝ) :=
  {y | updateBlock x i y ∈ F}

/-- The points `x ∈ F` lying in some `J ∈ 𝒥` whose fibre path sums satisfy
`τ^{ν^x_i}_{F_i(x)}(Jⁱ, Qⁱ) ≤ η` for every `i` (the set `F_η(𝒥)` before
the product estimate for signed labels). -/
def goodFibrePoints (w : Point d → ℝ) (D : ∀ i, CubeGrid (d i)) (Q : Rectangle d)
    (F : Set (Point d)) (𝒥 : Finset (Rectangle d)) (η : ℝ) : Set (Point d) :=
  {x | x ∈ F ∧ ∃ J ∈ 𝒥, x ∈ rectangle J ∧
    ∀ i, pathSum (fibreMeasure w i x) (D i) (fibreSet F i x) (J i) (Q i) ≤ ENNReal.ofReal η}

/-- The upper `A_∞` comparison `ν(H) ≤ B₀ (|H|/|P|)^δ ν(P)` for measurable `H ⊆ P` and
every cube `P` of the grid `D`. -/
def UpperComparison {n : ℕ} (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (B₀ δ : ℝ) : Prop :=
  ∀ k P, P ∈ D.cubes k → ∀ H : Set (Fin n → ℝ), MeasurableSet H →
    H ⊆ (P : Set (Fin n → ℝ)) →
    ν H ≤ ENNReal.ofReal B₀ * (volume H / volume (P : Set (Fin n → ℝ))) ^ δ * ν P

/-- The lower child comparison `ν(J) ≥ c ν(P)` for every child `J` of every grid cube. -/
def LowerChildComparison {n : ℕ} (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (c : ℝ) :
    Prop :=
  ∀ k P, P ∈ D.cubes k → ∀ J ∈ children D k P, ENNReal.ofReal c * ν P ≤ ν J

/-! ## Statements -/

/-- **Lower density** (the signed lower density). For `[w]_{A_s} ≤ A`, every product of
cubes `R` and measurable `H ⊆ R`, `μ(H) ≥ A⁻¹ (|H|/|R|)^s μ(R)`. -/
def SignedLowerDensity (d : Fin m → ℕ) : Prop :=
  ∀ s : ℝ, 1 < s → ∀ A : ℝ, 0 < A →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ R ∈ cubeRectangles d, ∀ H : Set (Point d), MeasurableSet H → H ⊆ rectangle R →
      ENNReal.ofReal A⁻¹ * (volume H / volume (rectangle R)) ^ s *
          weightedMeasure w (rectangle R) ≤ weightedMeasure w H

/-- **Conditional density** (the signed conditional density). There are `B₀ ≥ 1` and
`0 < δ ≤ 1`, depending on `d, s, A`, such that for `[w]_{A_s} ≤ A`, all grids and every
coordinate `i`, almost every fibre measure `ν^x_i` satisfies the child bound
`ν(J) ≥ cᵢ ν(P)` with `cᵢ = A⁻¹ 2^{-dᵢ s}` and the upper comparison with data `B₀, δ`. -/
def ConditionalDensity (d : Fin m → ℕ) : Prop :=
  (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, 0 < A →
    ∃ B₀ δ : ℝ, 1 ≤ B₀ ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (i : Fin m), ∀ᵐ x ∂(volume : Measure (Point d)),
      LowerChildComparison (fibreMeasure w i x) (D i) (A⁻¹ * (2 : ℝ) ^ (-((d i : ℝ) * s))) ∧
      UpperComparison (fibreMeasure w i x) (D i) B₀ δ

/-- **A logarithmic square-function estimate** (the quadratic estimate for signed overlap). If every dyadic
child `J` of every grid cube `P` satisfies `ν(J) ≥ c ν(P)` with `c > 0`, then for a grid
cube `Q` and measurable `F ⊆ Q` with `ν(F) > 0`,
`∫_F ∑_{y ∈ P ⊆ Q} b^ν_P(F) dν(y) ≤ (2/c) ν(F) log(ν(Q)/ν(F))`. -/
def SignedSquare (n : ℕ) : Prop :=
  0 < n → ∀ (ν : Measure (Fin n → ℝ)), IsDensityMeasure ν → ∀ (D : CubeGrid n) (c : ℝ),
    0 < c →
    (∀ k P, P ∈ D.cubes k → ∀ J ∈ children D k P, ENNReal.ofReal c * ν P ≤ ν J) →
    ∀ (kQ : ℤ) (Q : BoxIntegral.Box (Fin n)), Q ∈ D.cubes kQ →
    ∀ F : Set (Fin n → ℝ), MeasurableSet F → F ⊆ Q → 0 < ν F →
      ∫⁻ y in F, (∑' p : cubesBetween D y Q, relativeVariance ν D p.1.1 p.1.2 F) ∂ν ≤
        ENNReal.ofReal (2 / c) * ν F *
          ENNReal.ofReal (Real.log ((ν Q).toReal / (ν F).toReal))

/-- **Stopped variance and covering estimate** (the signed cover in one coordinate). For a grid cube `Q`
and measurable `F ⊆ Q`:

* for every finite family of pairwise disjoint grid subcubes `J` of `Q`,
  `∑_J e^{-τ^ν_F(J,Q)} ν(F ∩ J)² / ν(J) ≤ ν(F)² / ν(Q)` (the quadratic signed overlap bound);
* for every finite family of grid subcubes of `Q` with `τ^ν_F(J,Q) ≤ η` whenever
  `ν(F ∩ J) > 0`, `ν(F ∩ ⋃ J) ≤ e^{η/2} (ν(⋃ J)/ν(Q))^{1/2} ν(F)`
  (the covering rule in one signed coordinate).

The reciprocal `(exp τ)⁻¹` is `e^{-τ}`, with value `0` when `τ = ∞`. -/
def SignedOne (n : ℕ) : Prop :=
  0 < n → ∀ (ν : Measure (Fin n → ℝ)), IsDensityMeasure ν → ∀ (D : CubeGrid n)
    (kQ : ℤ) (Q : BoxIntegral.Box (Fin n)), Q ∈ D.cubes kQ →
    ∀ F : Set (Fin n → ℝ), MeasurableSet F → F ⊆ Q →
      (∀ 𝒥 : Finset (BoxIntegral.Box (Fin n)),
        (∀ J ∈ 𝒥, (∃ k, J ∈ D.cubes k) ∧ (J : Set (Fin n → ℝ)) ⊆ Q) →
        (↑𝒥 : Set (BoxIntegral.Box (Fin n))).PairwiseDisjoint
          (fun J => (J : Set (Fin n → ℝ))) →
        ∑ J ∈ 𝒥, (exp (pathSum ν D F J Q))⁻¹ * ν (F ∩ J) ^ 2 / ν J ≤ ν F ^ 2 / ν Q) ∧
      (∀ (𝒥 : Finset (BoxIntegral.Box (Fin n))) (η : ℝ), 0 ≤ η →
        (∀ J ∈ 𝒥, (∃ k, J ∈ D.cubes k) ∧ (J : Set (Fin n → ℝ)) ⊆ Q) →
        (∀ J ∈ 𝒥, 0 < ν (F ∩ J) → pathSum ν D F J Q ≤ ENNReal.ofReal η) →
        ν (F ∩ ⋃ J ∈ 𝒥, (J : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal (Real.exp (η / 2)) *
            (ν (⋃ J ∈ 𝒥, (J : Set (Fin n → ℝ))) / ν Q) ^ (1 / 2 : ℝ) * ν F)

/-- **Product covering estimate** (the product estimate for signed labels). Let `Q ∈ 𝒟` be a product of
`m ≥ 1` cube factors, `ν = w dx`, and suppose almost every one-coordinate fibre measure
satisfies the upper comparison with data `B₀, δ`. For measurable `F ⊆ Q`, a finite family
`𝒥` of grid subrectangles of `Q` and `η, ρ ≥ 0` with `|⋃ 𝒥| ≤ ρ |Q|`,
`ν(F_η(𝒥)) ≤ m √B₀ e^{η/2} ρ^{δ/(2m)} ν(F)`. -/
def SignedProduct (d : Fin m → ℕ) : Prop :=
  1 ≤ m → (∀ i, 0 < d i) → ∀ (w : Point d → ℝ), IsWeight w →
    ∀ (D : ∀ i, CubeGrid (d i)) (B₀ δ : ℝ), 1 ≤ B₀ → 0 < δ → δ ≤ 1 →
    (∀ i, ∀ᵐ x ∂(volume : Measure (Point d)), UpperComparison (fibreMeasure w i x) (D i) B₀ δ) →
    ∀ Q ∈ gridRectangles D, ∀ F : Set (Point d), MeasurableSet F → F ⊆ rectangle Q →
    ∀ 𝒥 : Finset (Rectangle d), (∀ J ∈ 𝒥, J ∈ gridRectangles D ∧ rectangle J ⊆ rectangle Q) →
    ∀ η ρ : ℝ, 0 ≤ η → 0 ≤ ρ →
      volume (⋃ J ∈ 𝒥, rectangle J) ≤ ENNReal.ofReal ρ * volume (rectangle Q) →
      weightedMeasure w (goodFibrePoints w D Q F 𝒥 η) ≤
        ENNReal.ofReal ((m : ℝ) * Real.sqrt B₀ * Real.exp (η / 2) * ρ ^ (δ / (2 * m))) *
          weightedMeasure w F

/-- **Local overlap** (the local overlap estimate). There are `0 < ρ_μ < 1/2` and constants
`C_μ, C` such that, with `T = ⌊C_μ (K + 1)⌋`, for every finite `𝒢 ⊆ ℰ ⊆ 𝒟`, measurable
`S` of finite `μ`-measure and real `K ≥ 0`,
`∑_{I ∈ 𝒢_K} μ(S ∩ I) ≤ C W_ℰ(T) μ(S)` if `𝒢` satisfies the small mutual overlap condition with `ρ_μ`,
and `∑_{I ∈ 𝒢_K} μ(S ∩ I) ≤ C N_ℰ(T) μ(S)` if `𝒢` is `1/2`-sparse with respect to `μ`. -/
def LocalOverlap (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ,
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ Cμ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    ∀ G : Finset (Rectangle d), (G : Set (Rectangle d)) ⊆ E →
    ∀ S : Set (Point d), MeasurableSet S → weightedMeasure w S < ⊤ →
    ∀ K : ℝ, 0 ≤ K →
      (SmallOverlap ρ (G : Set (Rectangle d)) →
        ∑ I ∈ densityFamily (weightedMeasure w) S K G, weightedMeasure w (S ∩ rectangle I) ≤
          ENNReal.ofReal C * (widthCount E ⌊Cμ * (K + 1)⌋₊ : ℝ≥0∞) * weightedMeasure w S) ∧
      (MeasureSparse (weightedMeasure w) (1 / 2) (G : Set (Rectangle d)) →
        ∑ I ∈ densityFamily (weightedMeasure w) S K G, weightedMeasure w (S ∩ rectangle I) ≤
          ENNReal.ofReal C * (distinctCount E ⌊Cμ * (K + 1)⌋₊ : ℝ≥0∞) * weightedMeasure w S)

/-- **Tails and exponential integrability from local overlap** (the label tail bound). Let
`𝒢 ⊆ 𝒟` be finite, satisfying the small mutual overlap condition with some `0 < ρ < 1` or `1/2`-sparse
with respect to `μ`, and suppose `∑_{I ∈ 𝒢_K} μ(S ∩ I) ≤ B₁ (K+1)^σ μ(S)` for every
measurable `S` of finite measure and every real `K ≥ 0`. For `σ > 0`,
`μ({h_𝒢 > t}) ≤ C e^{-a t^{1/σ}} μ(sh 𝒢)` for `t > 0` and
`∫_{sh 𝒢} exp(c h_𝒢^{1/σ}) dμ ≤ C μ(sh 𝒢)`. For `σ = 0`, `h_𝒢 ≤ B₁` `μ`-almost
everywhere. The constants depend on `m, d, s, A, ρ, B₁, σ`. -/
def LabelTail (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A ρ B₁ σ : ℝ, 0 < ρ → ρ < 1 → 0 ≤ σ →
    ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (G : Finset (Rectangle d)), (G : Set (Rectangle d)) ⊆ gridRectangles D →
    (SmallOverlap ρ (G : Set (Rectangle d)) ∨ MeasureSparse (weightedMeasure w) (1 / 2) (G : Set (Rectangle d))) →
    (∀ S : Set (Point d), MeasurableSet S → weightedMeasure w S < ⊤ → ∀ K : ℝ, 0 ≤ K →
      ∑ I ∈ densityFamily (weightedMeasure w) S K G, weightedMeasure w (S ∩ rectangle I) ≤
        ENNReal.ofReal (B₁ * (K + 1) ^ σ) * weightedMeasure w S) →
    (0 < σ →
      (∀ t : ℝ, 0 < t →
        weightedMeasure w {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} ≤
          ENNReal.ofReal (C * Real.exp (-a * t ^ (1 / σ))) * weightedMeasure w (shadow (G : Set (Rectangle d)))) ∧
      ∫⁻ x in shadow (G : Set (Rectangle d)), exp (ENNReal.ofReal c * overlap (G : Set (Rectangle d)) x ^ (1 / σ))
          ∂(weightedMeasure w) ≤
        ENNReal.ofReal C * weightedMeasure w (shadow (G : Set (Rectangle d)))) ∧
    (σ = 0 → ∀ᵐ x ∂(weightedMeasure w), overlap (G : Set (Rectangle d)) x ≤ ENNReal.ofReal B₁)

/-- **Variational selection for Lebesgue measure.** Every
finite family `ℱ` of rectangles and `0 < ρ < 1` admit `𝒢 ⊆ ℱ` with
`|I ∩ sh(𝒢 ∖ {I})| ≤ ρ |I|` for `I ∈ 𝒢` (removal) and `|I ∩ sh(𝒢)| ≥ ρ |I|` for
`I ∈ ℱ ∖ 𝒢` (insertion). -/
def VariationalSelection (d : Fin m → ℕ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ F : Finset (Rectangle d),
    ∃ G ⊆ F, SmallOverlap ρ (G : Set (Rectangle d)) ∧
      ∀ I ∈ F \ G, ENNReal.ofReal ρ * volume (rectangle I) ≤
        volume (rectangle I ∩ shadow (G : Set (Rectangle d)))

/-- **Selection with small overlap.** For
`0 < ρ < 1`, select a subfamily `𝒢` of a finite family `ℱ` with mutual
overlap at most `ρ` and `μ(sh ℱ) ≤ C_μ μ(sh 𝒢)`. The constant depends on the
dimensions, the weight exponent and characteristic bound, and `ρ`. The
signed application uses the small-overlap threshold `ρ_μ < 1/2`. -/
def LabelSelection (d : Fin m → ℕ) : Prop :=
  (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (F : Finset (Rectangle d)), (F : Set (Rectangle d)) ⊆ gridRectangles D →
      ∃ G ⊆ F, SmallOverlap ρ (G : Set (Rectangle d)) ∧
        weightedMeasure w (shadow (F : Set (Rectangle d))) ≤ ENNReal.ofReal C * weightedMeasure w (shadow (G : Set (Rectangle d)))

/-- **Dyadic label counts, endpoint part** (the counting principle for geometric maximal operators (1)). If
`W_ℰ(T) ≤ B (T+1)^α` for every integer `T ≥ 0`, with `α ≥ 0`, then
`μ({M_{ℰ,μ} f > λ}) ≤ C ∫ (|f|/λ) [log(e + |f|/λ)]^α dμ` for every
`f ∈ L¹_loc(μ)` and `λ > 0`, with `C` depending on `m, d, s, A, B, α`. -/
def LabelCountEndpoint (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A B α : ℝ, 0 ≤ α → ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    (∀ T : ℕ, (widthCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ α) →
    ∀ f : Point d → ℝ, LocallyIntegrable f (weightedMeasure w) → ∀ lam : ℝ, 0 < lam →
      weightedMeasure w {x | ENNReal.ofReal lam < measureMaximal (weightedMeasure w) E f x} ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
          Real.log (Real.exp 1 + |f x| / lam) ^ α) ∂(weightedMeasure w)

/-- **Dyadic label counts, strong part** (the counting principle for geometric maximal operators (2)). If
`N_ℰ(T) ≤ B (T+1)^β` for every integer `T ≥ 0`, with `β ≥ 0`, then
`‖M_{ℰ,μ} f‖_{L^p(μ)} ≤ C (p')^β ‖f‖_{L^p(μ)}` for `1 < p ≤ 2`, with `C` depending on
`m, d, s, A, B, β`. -/
def LabelCountStrong (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A B β : ℝ, 0 ≤ β → ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    (∀ T : ℕ, (distinctCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ β) →
    ∀ p : ℝ, 1 < p → p ≤ 2 →
      MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ β)

/-- **Dyadic label counts, exponential overlap** (the counting principle for geometric maximal operators (2), second part).
If `N_ℰ(T) ≤ B (T+1)^β` for every integer `T ≥ 0`, with `β > 0`, then every finite
`η`-sparse `𝒢 ⊆ ℰ` with respect to `μ` satisfies
`∫_{sh 𝒢} exp(c (η h_𝒢)^{1/β}) dμ ≤ C μ(sh 𝒢)`, with `c, C` depending only on
`m, d, s, A, B, β`. -/
def LabelCountExponential (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A B β : ℝ, 0 < β →
    ∃ c C : ℝ, 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    (∀ T : ℕ, (distinctCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ β) →
    ∀ (eta : ℝ) (G : Finset (Rectangle d)), (G : Set (Rectangle d)) ⊆ E → 0 < eta →
      MeasureSparse (weightedMeasure w) eta (G : Set (Rectangle d)) →
      ∫⁻ x in shadow (G : Set (Rectangle d)), exp (ENNReal.ofReal c * (ENNReal.ofReal eta * overlap (G : Set (Rectangle d)) x) ^ (1 / β))
          ∂(weightedMeasure w) ≤
        ENNReal.ofReal C * weightedMeasure w (shadow (G : Set (Rectangle d)))

end

end Zygmund.DyadicFamilies.LabelCounting
