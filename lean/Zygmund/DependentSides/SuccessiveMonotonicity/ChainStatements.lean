module

public import Zygmund.DependentSides.SuccessiveMonotonicity.CountStatements
public import Zygmund.FixedFamily.Exhaustion.StrongRange

/-!
# A common excluded pattern and successive monotone dependence: statements

Statements of the common excluded pattern and the common exclusion for successive monotone dependence and of the
applications in the two paragraphs after the common exclusion for successive monotone dependence. The statements are
propositions; this module proves nothing about them. Patterns, exclusions and the width
count are as in `CountStatements`.

**Deleting a coordinate.** In `ℝ^m` with `m = n + 1`, omitting the coordinate `l` leaves
`n` coordinates, listed in increasing order as `l.succAbove 0 < ⋯ < l.succAbove (n - 1)`.
A sign vector `ε ∈ {+, -}^n` (with `true` for `+`) gives the pattern on the remaining
coordinates with sign `ε k` on `l.succAbove k`.

**Successive monotone dependence.** With `k = a + 1` free sides and `r = b + 1` dependent
sides, a tuple `(s₁, …, s_{k-1}, c₁, …, c_r, t)` is a map `Fin (a + (b + 2)) → α`:
the free sides `s_q` occupy the first `a = k - 1` places, then come `c₁, …, c_r`, and
`t` is last. The dependent sides satisfy
`c₁ = φ(s, t)` and `c_{j+1} = χ_j(c_j, t)` for `1 ≤ j < r`;
The map `χ_{j+1}` is `χ ⟨j - 1, _⟩` here, with the index in `Fin b`.

| Lean | Mathematical meaning |
| --- | --- |
| `omittedPatternPos ε l`, `omittedPatternNeg ε l` | the pattern with signs `ε` after omitting `l` |
| `TuplesCommonExclusion V ε` | whichever coordinate is omitted, `V` excludes that pattern |
| `OneDifferentSign ε j₀` | `ε` has one sign different from all the others, at `j₀` |
| `CommonPatternStatement` | the common excluded pattern, the two exclusions with `i = j₀`, `j = j₀ + 1` |
| `CommonPatternCountStatement`, `CommonPatternWidthStatement` | its consequences |
| `chainFree q`, `chainDep j`, `chainLast` | the places of `s_q`, `c_{j+1}`, `t` |
| `IsSuccessiveChain φ χ Γ` | the tuples of `Γ` satisfy the dependence relations |
| `SeparatelyMonotoneChainMaps φ χ` | all maps are nondecreasing in each variable |
| `chainPatternPos p`, `chainPatternNeg p` | `(+, …, +, -, +)` on the retained coordinates `p` |
| `CoupledGraphStatement` | the common exclusion for successive monotone dependence for tuples |
| `CoupledGraphGridStatement` | the common exclusion for successive monotone dependence for `𝒟_Γ`, `Γ ⊆ ℤ^{k+r}` |
| `CoupledGraphStrongStatement` | strong power `k` for `𝒟_Γ` |
| `CoupledGraphEndpointStatement` | endpoint power `m - 5/2 = k - 1/2` for `r = 2` |
| `CoupledGraphDistinctCountStatement` | `W ≤ N ≲ (1 + T)^k` for every `r` |
| `CoupledGraphStrongUniformStatement` | strong power `k`, constant uniform in `[w]_{A_s} ≤ A` |
| `CoupledGraphEndpointUniformStatement` | endpoint `k - 1/2` for `r = 2`, uniform constant |
| `penultimateMinus n`, `CoupledGraphCommonPatternStatement` | the common pattern `(+, …, +, -, +)` for `r ≥ 2` |
| `CoupledGraphEndpointPowerUniformStatement` | endpoint power `k` for every `r`, uniform constant |
-/

open MeasureTheory

@[expose] public section

namespace Zygmund.SuccessiveMonotonicity

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open Zygmund.DyadicFamilies.HalfOpen.Exhaustion.StrongRange

noncomputable section

/-! ## A common excluded pattern -/

section CommonPattern

variable {n : ℕ}

/-- The `+` part of the pattern with signs `ε` on the coordinates remaining after `l` is
omitted: the coordinates `l.succAbove k` with `ε k = +`. -/
def omittedPatternPos (ε : Fin n → Bool) (l : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  (Finset.univ.filter fun k => ε k = true).image l.succAbove

/-- The `-` part of the pattern with signs `ε` on the coordinates remaining after `l` is
omitted: the coordinates `l.succAbove k` with `ε k = -`. -/
def omittedPatternNeg (ε : Fin n → Bool) (l : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  (Finset.univ.filter fun k => ε k = false).image l.succAbove

/-- Whichever coordinate is omitted, `V` excludes the pattern with signs `ε` on the
remaining coordinates. -/
def TuplesCommonExclusion {α : Type*} [LinearOrder α] (V : Set (Fin (n + 1) → α))
    (ε : Fin n → Bool) : Prop :=
  ∀ l : Fin (n + 1), TuplesExclude V (omittedPatternPos ε l) (omittedPatternNeg ε l)

/-- Whichever coordinate is omitted, the family `ℰ` of dyadic rectangles excludes the
pattern with signs `ε` on the remaining coordinates. -/
def FamilyCommonExclusion {d : Fin (n + 1) → ℕ} (E : Set (Rectangle d))
    (ε : Fin n → Bool) : Prop :=
  ∀ l : Fin (n + 1), FamilyExcludes E (omittedPatternPos ε l) (omittedPatternNeg ε l)

/-- The sign vector `ε` has one sign different from all the others, at position `j₀`. -/
def OneDifferentSign (ε : Fin n → Bool) (j₀ : Fin n) : Prop :=
  ∀ k, k ≠ j₀ → ε k ≠ ε j₀

end CommonPattern

/-- **A common excluded pattern** (the common excluded pattern, first assertion). Let `m = n + 1 ≥ 4`
and let `ε ∈ {+, -}^{m-1}` have one sign different from all the others, at position `j₀`.
If, whichever coordinate is omitted, a set `V` of vectors excludes the pattern with signs
`ε` on the remaining coordinates, then `V` has the two exclusions of the incomparable vectors with two distinguished coordinates with
`i = j₀` and `j = j₀ + 1`. The entries of the vectors lie in any linear order, in
particular in `ℝ` or in `{0, …, T}`. In `Fin (n + 1)` the two consecutive coordinates are `j₀.castSucc` and `j₀.succ`. -/
def CommonPatternStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (α : Type) [LinearOrder α] (V : Set (Fin (n + 1) → α))
    (ε : Fin n → Bool) (j₀ : Fin n), OneDifferentSign ε j₀ → TuplesCommonExclusion V ε →
      TuplesTwoCoordinateExclusions V j₀.castSucc j₀.succ

/-- **Consequence of the common excluded pattern for vectors.** For `m = n + 1 ≥ 4` there is `C`,
depending only on `m`, such that if `V ⊆ {0, …, T}^m` has a common excluded pattern with
one different sign, every incomparable `𝒜 ⊆ V` satisfies `|𝒜| ≤ C (1 + T)^{m - 5/2}`. -/
def CommonPatternCountStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ (T : ℕ) (ε : Fin n → Bool) (j₀ : Fin n), OneDifferentSign ε j₀ →
    ∀ V : Set (Fin (n + 1) → Fin (T + 1)), TuplesCommonExclusion V ε →
    ∀ A : Finset (Fin (n + 1) → Fin (T + 1)), (A : Set (Fin (n + 1) → Fin (T + 1))) ⊆ V →
      IsAntichain (· ≤ ·) (A : Set (Fin (n + 1) → Fin (T + 1))) →
        (A.card : ℝ) ≤ C * (1 + (T : ℝ)) ^ (((n + 1 : ℕ) : ℝ) - 5 / 2)

/-- **Consequence of the common excluded pattern for families.** For `m = n + 1 ≥ 4` there is `C`,
depending only on `m`, such that every family `ℰ` of rectangles of a product of dyadic
grids with a common excluded pattern with one different sign satisfies
`W_ℰ(T) ≤ C (1 + T)^{m - 5/2}` for every `T ≥ 0`. -/
def CommonPatternWidthStatement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin (n + 1) → ℕ) (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)),
      E ⊆ gridRectangles D →
    ∀ (ε : Fin n → Bool) (j₀ : Fin n), OneDifferentSign ε j₀ → FamilyCommonExclusion E ε →
    ∀ T : ℕ, (pairwiseWidthCount E T : ℝ) ≤ C * (1 + (T : ℝ)) ^ (((n + 1 : ℕ) : ℝ) - 5 / 2)

/-! ## Successive monotone dependence -/

section Chain

variable {a b : ℕ}

/-- The place of the free side `s_{q+1}` in `(s₁, …, s_{k-1}, c₁, …, c_r, t)`, `k = a + 1`,
`r = b + 1`. -/
def chainFree (q : Fin a) : Fin (a + (b + 2)) :=
  Fin.castAdd (b + 2) q

/-- The place of the dependent side `c_{j+1}`. -/
def chainDep (j : Fin (b + 1)) : Fin (a + (b + 2)) :=
  Fin.natAdd a j.castSucc

/-- The place of the last free side `t`. -/
def chainLast : Fin (a + (b + 2)) :=
  Fin.natAdd a (Fin.last (b + 1))

/-- The tuples of `Γ` satisfy the successive dependence relations
`c₁ = φ(s₁, …, s_{k-1}, t)` and `c_{j+1} = χ_j(c_j, t)` for `1 ≤ j < r`. -/
def IsSuccessiveChain {α : Type*} (φ : (Fin a → α) → α → α) (χ : Fin b → α → α → α)
    (Γ : Set (Fin (a + (b + 2)) → α)) : Prop :=
  ∀ γ ∈ Γ,
    γ (chainDep 0) = φ (fun q => γ (chainFree q)) (γ chainLast) ∧
    ∀ j : Fin b, γ (chainDep j.succ) = χ j (γ (chainDep j.castSucc)) (γ chainLast)

/-- All maps of the chain are nondecreasing in each variable: `φ(s, t)` in each `s_q` and
in `t`, and each `χ_j(c, t)` in `c` and in `t`. -/
def SeparatelyMonotoneChainMaps {α : Type*} [Preorder α] (φ : (Fin a → α) → α → α)
    (χ : Fin b → α → α → α) : Prop :=
  (∀ (s : Fin a → α) (t : α) (q : Fin a) (x y : α), x ≤ y →
      φ (Function.update s q x) t ≤ φ (Function.update s q y) t) ∧
  (∀ s : Fin a → α, Monotone (φ s)) ∧
  (∀ (j : Fin b) (t : α), Monotone fun c => χ j c t) ∧
  (∀ (j : Fin b) (c : α), Monotone (χ j c))

/-- The `-` place of `(+, …, +, -, +)` among `k + 1 = a + 2` retained coordinates: the
penultimate one. -/
def chainMinusPlace (a : ℕ) : Fin (a + 2) :=
  (Fin.last a).castSucc

/-- The `+` part of `(+, …, +, -, +)` on the retained coordinates
`p 0 < p 1 < ⋯ < p (a + 1)`: all of them except the penultimate. -/
def chainPatternPos (p : Fin (a + 2) → Fin (a + (b + 2))) : Finset (Fin (a + (b + 2))) :=
  (Finset.univ.erase (chainMinusPlace a)).image p

/-- The `-` part of `(+, …, +, -, +)` on the retained coordinates: the penultimate one. -/
def chainPatternNeg (p : Fin (a + 2) → Fin (a + (b + 2))) : Finset (Fin (a + (b + 2))) :=
  {p (chainMinusPlace a)}

end Chain

/-- **A common exclusion from successive monotone dependence** (the common exclusion for successive monotone dependence), for
tuples. Let `k = a + 1 ≥ 2` and `r = b + 1 ≥ 1`. Let `Γ` consist of tuples
`(s₁, …, s_{k-1}, c₁, …, c_r, t)` with `c₁ = φ(s, t)` and `c_{j+1} = χ_j(c_j, t)`, where
all maps are nondecreasing in each variable. Whichever `k + 1` coordinates
`p 0 < ⋯ < p k` are retained, `Γ` excludes `(+, …, +, -, +)` on them. The entries lie
in any linear order: real side lengths, positive side lengths or integer scales. -/
def CoupledGraphStatement : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → ∀ (α : Type) [LinearOrder α] (φ : (Fin a → α) → α → α)
    (χ : Fin b → α → α → α) (Γ : Set (Fin (a + (b + 2)) → α)),
    SeparatelyMonotoneChainMaps φ χ → IsSuccessiveChain φ χ Γ →
    ∀ p : Fin (a + 2) → Fin (a + (b + 2)), StrictMono p →
      TuplesExclude Γ (chainPatternPos p) (chainPatternNeg p)

/-- **The common exclusion for successive monotone dependence for dyadic families.** In the setting of `CoupledGraphStatement`
with real maps, let `Γ ⊆ ℤ^{k+r}` consist of integer tuples satisfying the dependence
relations. For every product `D` of dyadic grids with positive block dimensions, the
family `𝒟_Γ = scaleRectangles D Γ` excludes `(+, …, +, -, +)` on every set of `k + 1`
retained coordinates. -/
def CoupledGraphGridStatement : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → ∀ (φ : (Fin a → ℝ) → ℝ → ℝ) (χ : Fin b → ℝ → ℝ → ℝ)
    (Γ : Set (Fin (a + (b + 2)) → ℤ)),
    SeparatelyMonotoneChainMaps φ χ →
    IsSuccessiveChain φ χ ((fun γ i => (γ i : ℝ)) '' Γ) →
    ∀ (d : Fin (a + (b + 2)) → ℕ), (∀ i, 0 < d i) → ∀ D : ∀ i, CubeGrid (d i),
    ∀ p : Fin (a + 2) → Fin (a + (b + 2)), StrictMono p →
      FamilyExcludes (scaleRectangles D Γ) (chainPatternPos p) (chainPatternNeg p)

/-- **Strong power `k` for `𝒟_Γ`** (paragraph after the common exclusion for successive monotone dependence). For `k = a + 1 ≥ 2`,
`r = b + 1 ≥ 1`, positive block dimensions and a density `w` in rectangular `A_∞`, there is
`C_μ` with `‖M_{𝒟_Γ,μ} f‖_{L^p(μ)} ≤ C_μ (p')^k ‖f‖_{L^p(μ)}` for every `1 < p < ∞`, every
product `D` of half-open dyadic grids and every integer `Γ` with successive monotone
dependence. -/
def CoupledGraphStrongStatement : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → ∀ d : Fin (a + (b + 2)) → ℕ, (∀ i, 0 < d i) →
    ∀ w : Point d → ℝ, RectangularAInfty w → ∃ C : ℝ, 0 < C ∧
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (φ : (Fin a → ℝ) → ℝ → ℝ) (χ : Fin b → ℝ → ℝ → ℝ)
      (Γ : Set (Fin (a + (b + 2)) → ℤ)),
      SeparatelyMonotoneChainMaps φ χ →
      IsSuccessiveChain φ χ ((fun γ i => (γ i : ℝ)) '' Γ) →
      FullStrongEstimate (weightedMeasure w) rectangleIco
        (scaleRectangles (fun i => (D i).toCubeGrid) Γ) ((a + 1 : ℕ) : ℝ) C

/-- **Endpoint power `k - 1/2` for `r = 2`** (paragraph after the common exclusion for successive monotone dependence). With
`k = a + 1 ≥ 2` free sides and two dependent sides, `m = k + 2`; for positive block
dimensions and a density `w` in rectangular `A_∞` there is `C_μ` such that `𝒟_Γ` satisfies
the endpoint estimate with power `m - 5/2 = k - 1/2`. For `k = 2` this is the power `3/2`
of the dyadic Soria family. -/
def CoupledGraphEndpointStatement : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ d : Fin (a + (1 + 2)) → ℕ, (∀ i, 0 < d i) →
    ∀ w : Point d → ℝ, RectangularAInfty w → ∃ C : ℝ, 0 < C ∧
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (φ : (Fin a → ℝ) → ℝ → ℝ) (χ : Fin 1 → ℝ → ℝ → ℝ)
      (Γ : Set (Fin (a + (1 + 2)) → ℤ)),
      SeparatelyMonotoneChainMaps φ χ →
      IsSuccessiveChain φ χ ((fun γ i => (γ i : ℝ)) '' Γ) →
      EndpointEstimate (weightedMeasure w) rectangleIco
        (scaleRectangles (fun i => (D i).toCubeGrid) Γ) (((a + 1 : ℕ) : ℝ) - 1 / 2) C

/-- **The count comparison for every `r`** (paragraph after the common exclusion for successive monotone dependence). For
`k = a + 1 ≥ 2` and `r = b + 1 ≥ 1` there is `C`, depending only on `k + r`, with
`W_{𝒟_Γ}(T) ≤ N_{𝒟_Γ}(T) ≤ C (1 + T)^k` for every `T ≥ 0`, product `D` of dyadic grids with
positive block dimensions and integer `Γ` with successive monotone dependence. -/
def CoupledGraphDistinctCountStatement : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → ∃ C : ℝ, 0 < C ∧
    ∀ (d : Fin (a + (b + 2)) → ℕ), (∀ i, 0 < d i) → ∀ D : ∀ i, CubeGrid (d i),
    ∀ (φ : (Fin a → ℝ) → ℝ → ℝ) (χ : Fin b → ℝ → ℝ → ℝ) (Γ : Set (Fin (a + (b + 2)) → ℤ)),
      SeparatelyMonotoneChainMaps φ χ →
      IsSuccessiveChain φ χ ((fun γ i => (γ i : ℝ)) '' Γ) →
      ∀ T : ℕ,
        pairwiseWidthCount (scaleRectangles D Γ) T ≤ pairwiseDistinctCount (scaleRectangles D Γ) T ∧
        (pairwiseDistinctCount (scaleRectangles D Γ) T : ℝ) ≤ C * (1 + (T : ℝ)) ^ (a + 1)

/-! ## Uniform constants and the paragraph on `r > 2`

Constants indexed by `μ` depend only on `m`, the block dimensions `d`, `s` and an upper
bound `A` for `[w]_{A_s}`. The statements below choose one constant for all weights with
`[w]_{A_s} ≤ A`; the per-weight statements above are their consequences. -/

/-- **Strong power `k` for `𝒟_Γ`**, with the constant uniform in the weight data. For
`k = a + 1 ≥ 2`, `r = b + 1 ≥ 1`, positive block dimensions `d`, `s > 1` and `A`, there is
`C` with `‖M_{𝒟_Γ,μ} f‖_{L^p(μ)} ≤ C (p')^k ‖f‖_{L^p(μ)}` for every `1 < p < ∞`, every
weight `w` with `[w]_{A_s} ≤ A`, every product `D` of half-open dyadic grids and every
integer `Γ` with successive monotone dependence. -/
def CoupledGraphStrongUniformStatement : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → ∀ d : Fin (a + (b + 2)) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
    ∃ C : ℝ, 0 < C ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (φ : (Fin a → ℝ) → ℝ → ℝ) (χ : Fin b → ℝ → ℝ → ℝ)
      (Γ : Set (Fin (a + (b + 2)) → ℤ)),
      SeparatelyMonotoneChainMaps φ χ →
      IsSuccessiveChain φ χ ((fun γ i => (γ i : ℝ)) '' Γ) →
      FullStrongEstimate (weightedMeasure w) rectangleIco
        (scaleRectangles (fun i => (D i).toCubeGrid) Γ) ((a + 1 : ℕ) : ℝ) C

/-- **Endpoint power `k - 1/2` for `r = 2`**, with the constant uniform in the weight
data: for `k = a + 1 ≥ 2`, positive block dimensions `d`, `s > 1` and `A`, one `C` serves
every weight `w` with `[w]_{A_s} ≤ A`. -/
def CoupledGraphEndpointUniformStatement : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∀ d : Fin (a + (1 + 2)) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
    ∃ C : ℝ, 0 < C ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (φ : (Fin a → ℝ) → ℝ → ℝ) (χ : Fin 1 → ℝ → ℝ → ℝ)
      (Γ : Set (Fin (a + (1 + 2)) → ℤ)),
      SeparatelyMonotoneChainMaps φ χ →
      IsSuccessiveChain φ χ ((fun γ i => (γ i : ℝ)) '' Γ) →
      EndpointEstimate (weightedMeasure w) rectangleIco
        (scaleRectangles (fun i => (D i).toCubeGrid) Γ) (((a + 1 : ℕ) : ℝ) - 1 / 2) C

/-- The sign vector `(+, …, +, -, +)` of length `n`: its single minus is in the penultimate
position `n - 2` (positions counted from `0`). -/
def penultimateMinus (n : ℕ) : Fin n → Bool :=
  fun q => decide ((q : ℕ) + 2 ≠ n)

/-- **The common-pattern criterion for successive monotone dependence** (paragraphs after
the common exclusion for successive monotone dependence). For `k = a + 1 ≥ 2` free sides and `r = b + 1 ≥ 2` dependent sides,
`m = k + r`. Whichever coordinate is omitted, `Γ` excludes `(+, …, +, -, +)` on the
remaining `m - 1` coordinates: a pair realizing it would realize `(+, …, +, -, +)` on the
last `k + 1` of them. For `r = 2` the remaining coordinates are exactly `k + 1`. -/
def CoupledGraphCommonPatternStatement : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → ∀ (α : Type) [LinearOrder α] (φ : (Fin a → α) → α → α)
    (χ : Fin b → α → α → α) (Γ : Set (Fin (a + (b + 2)) → α)),
    SeparatelyMonotoneChainMaps φ χ → IsSuccessiveChain φ χ Γ →
      TuplesCommonExclusion (n := a + (b + 1)) Γ (penultimateMinus (a + (b + 1)))

/-- **Endpoint power `k` for every `r`** (paragraph after the common exclusion for successive monotone dependence, from
`W_{𝒟_Γ}(T) ≤ N_{𝒟_Γ}(T) ≲ (1 + T)^k` and the power and logarithmic bounds for the counts), with the constant uniform in
the weight data. For `r > 2` this power is smaller than the power `m - 5/2 = k + r - 5/2`
given by the common excluded pattern. -/
def CoupledGraphEndpointPowerUniformStatement : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → ∀ d : Fin (a + (b + 2)) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
    ∃ C : ℝ, 0 < C ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (φ : (Fin a → ℝ) → ℝ → ℝ) (χ : Fin b → ℝ → ℝ → ℝ)
      (Γ : Set (Fin (a + (b + 2)) → ℤ)),
      SeparatelyMonotoneChainMaps φ χ →
      IsSuccessiveChain φ χ ((fun γ i => (γ i : ℝ)) '' Γ) →
      EndpointEstimate (weightedMeasure w) rectangleIco
        (scaleRectangles (fun i => (D i).toCubeGrid) Γ) ((a + 1 : ℕ) : ℝ) C

end

end Zygmund.SuccessiveMonotonicity
