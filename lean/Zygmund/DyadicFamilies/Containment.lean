module

public import Zygmund.Rectangles.Definitions
public import Mathlib.Data.List.SignVariations
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Dyadic classes

A rectangle `I = I¹ × ⋯ × Iᵐ` is given by its corner data `I : Rectangle d`.
The dyadic cubes are the half-open cubes `cubeIco (I i)`, and the
dyadic rectangle is `rectangleIco I`. For an ordered pair `I, J` and a coordinate
`i`, the comparison sign is `+` when `Iⁱ ⊊ Jⁱ`, `-` when `Jⁱ ⊊ Iⁱ` and `0`
otherwise; for intersecting cubes of one dyadic grid the last case means `Iⁱ = Jⁱ`.
A family *excludes* a sign pattern on a set `A` of coordinates when no ordered
pair of intersecting members realizes all the signs of the pattern on `A`.

Inclusion and intersection of boxes depend only on their corners, so the same
relations hold for the `(lower, upper]` sets `rectangle I` used by
`Incomparable` and `WeaklyIncomparable`; `HalfOpenBoxRelations` records this.

The class predicates apply to arbitrary families of boxes. Bounds for families `E ⊆ gridRectangles D` of a product of dyadic grids with positive
block dimensions `0 < d i` state these conditions explicitly.

The statements are recorded as propositions; nothing here imports a proof module.
-/

open BoxIntegral
open scoped Classical

@[expose] public section

namespace Zygmund.DyadicFamilies

open Zygmund.RectangleGeometry

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## Comparison signs -/

/-- The half-open rectangles `I` and `J` intersect. -/
def RectanglesIntersect (I J : Rectangle d) : Prop :=
  (rectangleIco I ∩ rectangleIco J).Nonempty

/-- Strict containment `Iⁱ ⊊ Jⁱ` of the `i`th half-open cube factors. -/
def FactorSSubset (I J : Rectangle d) (i : Fin m) : Prop :=
  cubeIco (I i) ⊂ cubeIco (J i)

/-- The comparison sign of the ordered pair `I, J` in coordinate `i`:
`1` (`+`) if `Iⁱ ⊊ Jⁱ`, `-1` (`-`) if `Jⁱ ⊊ Iⁱ`, and `0` otherwise. -/
def factorSign (I J : Rectangle d) (i : Fin m) : SignType :=
  if FactorSSubset I J i then 1 else if FactorSSubset J I i then -1 else 0

/-- The family `E` excludes the sign pattern `σ` on the coordinates `A`: no ordered pair
of intersecting members has comparison sign `σ i` in every coordinate `i ∈ A`.
A pattern is strict on `A` when `σ i ≠ 0` for `i ∈ A`. -/
def ExcludesPattern (E : Set (Rectangle d)) (A : Finset (Fin m)) (σ : Fin m → SignType) :
    Prop :=
  ∀ I ∈ E, ∀ J ∈ E, RectanglesIntersect I J → ¬ ∀ i ∈ A, factorSign I J i = σ i

/-! ## The classes of the dyadic containment conditions -/

/-- Weak incomparability with signs `(P₊, P₋)`, where `P₊ = P` and `P₋ = Pᶜ`
(the order with the prescribed signs): both groups are nonempty, and no members `I, J` satisfy
`Iⁱ ⊊ Jⁱ` for `i ∈ P₊` and `Jⁱ ⊊ Iⁱ` for `i ∈ P₋`. -/
def SignedWeaklyIncomparable (E : Set (Rectangle d)) (P : Finset (Fin m)) : Prop :=
  P.Nonempty ∧ Pᶜ.Nonempty ∧
    ∀ I ∈ E, ∀ J ∈ E, ¬ ((∀ i ∈ P, FactorSSubset I J i) ∧ ∀ i ∉ P, FactorSSubset J I i)

/-- The strict pattern `(+, -, +)` on the coordinates at three increasing positions
`a < b < c` of the coordinate order `o`: the sign is `-1` at `o[b]` and `1` elsewhere. -/
def alternatingPattern (o : List (Fin m)) (b : ℕ) (hb : b < o.length) : Fin m → SignType :=
  fun i => if i = o[b] then -1 else 1

/-- In the coordinate order `o`, the family excludes `(+, -, +)` on every ordered triple
of coordinates. Since interchanging a pair reverses every sign, `(-, +, -)` is excluded
as well. -/
def ExcludesAlternatingTriples (E : Set (Rectangle d)) (o : List (Fin m)) : Prop :=
  ∀ (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < o.length),
    ExcludesPattern E {o[a], o[b], o[c]} (alternatingPattern o b (hbc.trans hc))

/-- The coordinate order `(1, 3, 4, 2)` of the coupled condition, written with the
indices `0, 2, 3, 1` of `Fin 4`. -/
def coupledOrder : List (Fin 4) := [0, 2, 3, 1]

/-- Coupled weak incomparability in four parameters: in the order `(1, 3, 4, 2)` the
family excludes `(+, -, +)` on every ordered triple. -/
def CoupledWeaklyIncomparable {d : Fin 4 → ℕ} (E : Set (Rectangle d)) : Prop :=
  ExcludesAlternatingTriples E coupledOrder

/-- On every set of `k + 1` coordinates the family excludes some strict sign pattern,
which may depend on the set. -/
def ExcludesOnSubsets (E : Set (Rectangle d)) (k : ℕ) : Prop :=
  ∀ A : Finset (Fin m), A.card = k + 1 →
    ∃ σ : Fin m → SignType, (∀ i ∈ A, σ i ≠ 0) ∧ ExcludesPattern E A σ

/-- In the coordinate order `o`, every ordered set of `k + 1` coordinates excludes the
alternating pattern read in that order: for positions `p₀ < ⋯ < p_k` of `o`, the sign at
the coordinate `o[p_j]` is `+` for even `j` and `-` for odd `j`. -/
def ExcludesAlternatingSubsets (E : Set (Rectangle d)) (o : List (Fin m)) (k : ℕ) : Prop :=
  ∀ p : Fin (k + 1) → Fin o.length, StrictMono p →
    ExcludesPattern E (Finset.univ.image fun j => o.get (p j))
      (fun i => if ∃ j : Fin (k + 1), o.get (p j) = i ∧ Odd (j : ℕ) then -1 else 1)

/-! ## Families given by scale tuples -/

/-- The rectangles of the product grid `D` whose tuple of side-length exponents lies
in `T`: `I ∈ 𝒟` with `ℓ(Iⁱ) = 2^{κ i}` for some `κ ∈ T`. -/
def scaleRectangles (D : ∀ i, CubeGrid (d i)) (T : Set (Fin m → ℤ)) : Set (Rectangle d) :=
  {R | ∃ κ ∈ T, ∀ i, R i ∈ (D i).cubes (κ i)}

/-- `Φ : ℤⁿ → ℤ` is nondecreasing in the `i`th variable. -/
def MonotoneIn {n : ℕ} (Phi : (Fin n → ℤ) → ℤ) (i : Fin n) : Prop :=
  ∀ a : Fin n → ℤ, ∀ x y : ℤ, x ≤ y → Phi (Function.update a i x) ≤ Phi (Function.update a i y)

/-- `Φ : ℤⁿ → ℤ` is nonincreasing in the `i`th variable. -/
def AntitoneIn {n : ℕ} (Phi : (Fin n → ℤ) → ℤ) (i : Fin n) : Prop :=
  ∀ a : Fin n → ℤ, ∀ x y : ℤ, x ≤ y → Phi (Function.update a i y) ≤ Phi (Function.update a i x)

/-- Comparison sign of two elements of a linear order: `1` if `x < y`, `-1` if `y < x`
and `0` if `x = y`. -/
def cmpSign {α : Type*} [LinearOrder α] (x y : α) : SignType :=
  if x < y then 1 else if y < x then -1 else 0

/-! ## Statements -/

/-- Inclusion and intersection of boxes are determined by their corners: they agree for
the half-open sets used here and the `(lower, upper]` sets used by `rectangle`,
`Incomparable` and `WeaklyIncomparable`. -/
def HalfOpenBoxRelations : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (I J : Rectangle d),
    (RectanglesIntersect I J ↔ (rectangle I ∩ rectangle J).Nonempty) ∧
    ∀ i, FactorSSubset I J i ↔
      ((I i : Set (Fin (d i) → ℝ)) ⊂ (J i : Set (Fin (d i) → ℝ)))

/-- Interchanging the pair reverses every comparison sign. -/
def FactorSignSwap : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (I J : Rectangle d) (i : Fin m),
    factorSign J I i = -factorSign I J i

/-- For intersecting cubes `Iⁱ, Jⁱ` of one dyadic grid, with `ℓ(Iⁱ) = 2^k` and
`ℓ(Jⁱ) = 2^l`, the comparison sign is the sign of `l - k`; in particular `Iⁱ ⊊ Jⁱ`
exactly when `k < l`, and `Iⁱ = Jⁱ` exactly when `k = l`. -/
def FactorSignScale : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (D : ∀ i, CubeGrid (d i)) (I J : Rectangle d) (i : Fin m)
    (k l : ℤ), 0 < d i → I i ∈ (D i).cubes k → J i ∈ (D i).cubes l →
    (cubeIco (I i) ∩ cubeIco (J i)).Nonempty →
      factorSign I J i = cmpSign k l ∧ (I i = J i ↔ k = l)

/-- Ordinary weak incomparability is the exclusion of `(+, …, +)` on all coordinates. -/
def WeaklyIncomparableIffExcludes : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (E : Set (Rectangle d)),
    WeaklyIncomparable E ↔ ExcludesPattern E Finset.univ (fun _ => 1)

/-- Incomparability implies weak incomparability. -/
def IncomparableWeaklyIncomparable : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (E : Set (Rectangle d)), 0 < m →
    Incomparable E → WeaklyIncomparable E

/-- Signed weak incomparability is the exclusion of the full strict pattern with `+` on
`P₊` and `-` on `P₋`, together with nonemptiness of both groups. -/
def SignedIffExcludes : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (E : Set (Rectangle d)) (P : Finset (Fin m)),
    SignedWeaklyIncomparable E P ↔
      P.Nonempty ∧ Pᶜ.Nonempty ∧
        ExcludesPattern E Finset.univ (fun i => if i ∈ P then 1 else -1)

/-- Exchanging the two sign groups. -/
def SignedGroupExchange : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (E : Set (Rectangle d)) (P : Finset (Fin m)),
    SignedWeaklyIncomparable E P ↔ SignedWeaklyIncomparable E Pᶜ

/-- Every containment condition passes to subfamilies. -/
def ClassesHereditary : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (E F : Set (Rectangle d)), F ⊆ E →
    (∀ A σ, ExcludesPattern E A σ → ExcludesPattern F A σ) ∧
    (WeaklyIncomparable E → WeaklyIncomparable F) ∧
    (∀ P, SignedWeaklyIncomparable E P → SignedWeaklyIncomparable F P) ∧
    (∀ o, ExcludesAlternatingTriples E o → ExcludesAlternatingTriples F o) ∧
    (∀ k, ExcludesOnSubsets E k → ExcludesOnSubsets F k)

/-- Ordinary and signed weak incomparability exclude a strict pattern on the set of all
`m` coordinates, the only set of `(m - 1) + 1` coordinates. -/
def FullExclusionsOnSubsets : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (E : Set (Rectangle d)), 0 < m →
    (WeaklyIncomparable E → ExcludesOnSubsets E (m - 1)) ∧
    (∀ P, SignedWeaklyIncomparable E P → ExcludesOnSubsets E (m - 1))

/-- If, in a fixed order of all coordinates, the comparison signs of each intersecting
pair change at most `k - 1` times after zero signs are omitted, then every ordered set of
`k + 1` coordinates excludes the alternating pattern in that order, starting with `+`.
In particular each set of `k + 1` coordinates excludes a strict pattern. -/
def AlternatingExclusion : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (E : Set (Rectangle d)) (o : List (Fin m)) (k : ℕ),
    o.Nodup → (∀ i, i ∈ o) → 1 ≤ k →
    (∀ I ∈ E, ∀ J ∈ E, RectanglesIntersect I J →
      (o.map (factorSign I J)).signVariations ≤ k - 1) →
    ExcludesAlternatingSubsets E o k ∧ ExcludesOnSubsets E k

/-- The coupled condition says equivalently that, for each intersecting pair, the
comparison signs in the order `(1, 3, 4, 2)` change at most once after zero signs are
omitted. It gives an excluded strict pattern on every set of three coordinates. -/
def CoupledCharacterization : Prop :=
  ∀ (d : Fin 4 → ℕ) (E : Set (Rectangle d)),
    (CoupledWeaklyIncomparable E ↔
      ∀ I ∈ E, ∀ J ∈ E, RectanglesIntersect I J →
        (coupledOrder.map (factorSign I J)).signVariations ≤ 1) ∧
    (CoupledWeaklyIncomparable E → ExcludesOnSubsets E 2)

/-- **Dyadic Zygmund families** (the one monotone relation). Let `Φ : ℤⁿ → ℤ` be nondecreasing
in each variable of `P` and nonincreasing in each other variable, with `P` nonempty.
Then `𝒵_Φ` is weakly incomparable with signs `(P, Pᶜ ∪ {n + 1})`, where the first `n`
coordinates are the free ones and the last coordinate carries `Φ`. Taking `P = P₊(Φ)`
gives the lemma; a variable on which `Φ` does not depend may lie in either group. -/
def SignedGraph : Prop :=
  ∀ (n : ℕ) (d : Fin (n + 1) → ℕ) (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ)
    (P : Finset (Fin n)), (∀ i, 0 < d i) → P.Nonempty →
    (∀ i ∈ P, MonotoneIn Phi i) → (∀ i ∉ P, AntitoneIn Phi i) →
      SignedWeaklyIncomparable (dyadicZygmundRectangles D Phi) (P.map Fin.castSuccEmb)

/-- If `Φ` is nonincreasing in every variable, then `𝒵_Φ` is weakly incomparable. -/
def AntitoneGraphWeaklyIncomparable : Prop :=
  ∀ (n : ℕ) (d : Fin (n + 1) → ℕ) (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ),
    (∀ i, 0 < d i) → (∀ i, AntitoneIn Phi i) →
      WeaklyIncomparable (dyadicZygmundRectangles D Phi)

/-- The comparison argument of the common exclusion for successive monotone dependence for scales in a linear order: if
`Φ, Ψ` are nondecreasing in each variable, `c = Φ(a, b)` and `e = Ψ(c, b)`, then the
comparison signs of two tuples in the order `(a, c, e, b)` change at most once after
zero signs are omitted. -/
def CoupledScaleComparison : Prop :=
  ∀ (α : Type) [LinearOrder α] (Phi Psi : α → α → α),
    (∀ a a' b b', a ≤ a' → b ≤ b' → Phi a b ≤ Phi a' b') →
    (∀ c c' b b', c ≤ c' → b ≤ b' → Psi c b ≤ Psi c' b') →
    ∀ a b a' b' : α,
      [cmpSign a a', cmpSign (Phi a b) (Phi a' b'),
        cmpSign (Psi (Phi a b) b) (Psi (Phi a' b') b'), cmpSign b b'].signVariations ≤ 1

/-- **Dyadic Soria families** (the common exclusion for successive monotone dependence). For `Φ, Ψ : ℤ² → ℤ` nondecreasing in
each variable, the dyadic rectangles with scale tuples `(a, b, Φ(a, b), Ψ(Φ(a, b), b))`
are coupled weakly incomparable. -/
def CoupledGraph : Prop :=
  ∀ (d : Fin 4 → ℕ) (D : ∀ i, CubeGrid (d i)) (Phi Psi : ℤ → ℤ → ℤ), (∀ i, 0 < d i) →
    (∀ a a' b b', a ≤ a' → b ≤ b' → Phi a b ≤ Phi a' b') →
    (∀ c c' b b', c ≤ c' → b ≤ b' → Psi c b ≤ Psi c' b') →
      CoupledWeaklyIncomparable
        (scaleRectangles D (Set.range fun ab : ℤ × ℤ =>
          ![ab.1, ab.2, Phi ab.1 ab.2, Psi (Phi ab.1 ab.2) ab.2]))

/-- Soria's family: side lengths `(s, t, st, st²)`, scale tuples `(a, b, a + b, a + 2b)`. -/
def SoriaCoupled : Prop :=
  ∀ (d : Fin 4 → ℕ) (D : ∀ i, CubeGrid (d i)), (∀ i, 0 < d i) →
    CoupledWeaklyIncomparable
      (scaleRectangles D (Set.range fun ab : ℤ × ℤ => ![ab.1, ab.2, ab.1 + ab.2, ab.1 + 2 * ab.2]))

/-- **Affine scale relations.** If the side-length exponents are `(Λ₁(u), …, Λₘ(u))` for
affine maps `Λᵢ : ℝᵏ → ℝ`, taken at the tuples that occur on the grid, then every set
of `k + 1` coordinates excludes a strict sign pattern, read off from the coefficients of
a nontrivial affine relation among the corresponding `Λᵢ`. -/
def AffineExclusion : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ) (D : ∀ i, CubeGrid (d i)) (k : ℕ)
    (Lam : Fin m → (Fin k → ℝ) →ᵃ[ℝ] ℝ), (∀ i, 0 < d i) →
      ExcludesOnSubsets
        (scaleRectangles D {κ | ∃ u : Fin k → ℝ, ∀ i, (κ i : ℝ) = Lam i u}) k

end

end Zygmund.DyadicFamilies

/-!
## Proofs

The geometric assertions are proved below. The geometric part rests on two elementary facts:
inclusion of boxes, with either boundary convention, is the comparison of corners, and
two boxes intersect exactly when, in each scalar coordinate, the larger lower corner lies
below the smaller upper corner. For cubes of one grid, side lengths are powers of two,
so a strict inclusion of cubes is a strict inequality of side-length exponents.
-/

namespace Zygmund.DyadicFamilies

open Zygmund.RectangleGeometry

section Proofs

variable {m : ℕ} {d : Fin m → ℕ}

/-! ### Boxes and half-open cubes -/

/-- The half-open cube is the product of the intervals `[lower j, upper j)`. -/
lemma cubeIco_eq_pi {n : ℕ} (Q : Box (Fin n)) :
    cubeIco Q = Set.pi Set.univ fun j => Set.Ico (Q.lower j) (Q.upper j) := by
  ext x
  simp [cubeIco, Set.mem_pi]

lemma cubeIco_nonempty {n : ℕ} (Q : Box (Fin n)) : (cubeIco Q).Nonempty :=
  ⟨Q.lower, fun j => ⟨le_rfl, Q.lower_lt_upper j⟩⟩

/-- Inclusion of half-open cubes is the comparison of corners, as for the boxes. -/
lemma cubeIco_subset_iff {n : ℕ} {Q R : Box (Fin n)} : cubeIco Q ⊆ cubeIco R ↔ Q ≤ R := by
  have hne := cubeIco_nonempty Q
  rw [cubeIco_eq_pi] at hne
  rw [Box.le_iff_bounds, cubeIco_eq_pi, cubeIco_eq_pi, Set.pi_subset_pi_iff]
  constructor
  · rintro (h | h)
    · exact ⟨fun j => ((Set.Ico_subset_Ico_iff (Q.lower_lt_upper j)).1 (h j trivial)).1,
        fun j => ((Set.Ico_subset_Ico_iff (Q.lower_lt_upper j)).1 (h j trivial)).2⟩
    · exact absurd h hne.ne_empty
  · rintro ⟨h1, h2⟩
    exact Or.inl fun j _ => (Set.Ico_subset_Ico_iff (Q.lower_lt_upper j)).2 ⟨h1 j, h2 j⟩

lemma cubeIco_ssubset_iff {n : ℕ} {Q R : Box (Fin n)} : cubeIco Q ⊂ cubeIco R ↔ Q < R := by
  rw [ssubset_iff_subset_not_subset, cubeIco_subset_iff, cubeIco_subset_iff, lt_iff_le_not_ge]

lemma coe_ssubset_coe_iff {n : ℕ} {Q R : Box (Fin n)} :
    (Q : Set (Fin n → ℝ)) ⊂ R ↔ Q < R := by
  rw [ssubset_iff_subset_not_subset, Box.coe_subset_coe, Box.coe_subset_coe, lt_iff_le_not_ge]

/-- Two half-open cubes intersect exactly when `max lower < min upper` in each coordinate. -/
lemma cubeIco_inter_nonempty_iff {n : ℕ} {Q R : Box (Fin n)} :
    (cubeIco Q ∩ cubeIco R).Nonempty ↔
      ∀ j, max (Q.lower j) (R.lower j) < min (Q.upper j) (R.upper j) := by
  constructor
  · rintro ⟨x, hQ, hR⟩ j
    simp only [cubeIco, Set.mem_ofPred_eq] at hQ hR
    exact lt_of_le_of_lt (max_le (hQ j).1 (hR j).1) (lt_min (hQ j).2 (hR j).2)
  · intro h
    refine ⟨fun j => max (Q.lower j) (R.lower j), ?_, ?_⟩ <;>
      simp only [cubeIco, Set.mem_ofPred_eq] <;> intro j
    · exact ⟨le_max_left _ _, (h j).trans_le (min_le_left _ _)⟩
    · exact ⟨le_max_right _ _, (h j).trans_le (min_le_right _ _)⟩

/-- The same intersection criterion for the `(lower, upper]` boxes. -/
lemma coe_inter_nonempty_iff {n : ℕ} {Q R : Box (Fin n)} :
    ((Q : Set (Fin n → ℝ)) ∩ R).Nonempty ↔
      ∀ j, max (Q.lower j) (R.lower j) < min (Q.upper j) (R.upper j) := by
  constructor
  · rintro ⟨x, hQ, hR⟩ j
    rw [Box.mem_coe, Box.mem_def] at hQ hR
    exact lt_of_lt_of_le (max_lt (hQ j).1 (hR j).1) (le_min (hQ j).2 (hR j).2)
  · intro h
    refine ⟨fun j => min (Q.upper j) (R.upper j), ?_, ?_⟩ <;>
      rw [Box.mem_coe, Box.mem_def] <;> intro j
    · exact ⟨(le_max_left _ _).trans_lt (h j), min_le_left _ _⟩
    · exact ⟨(le_max_right _ _).trans_lt (h j), min_le_right _ _⟩

lemma cubeIco_inter_nonempty_iff_coe {n : ℕ} {Q R : Box (Fin n)} :
    (cubeIco Q ∩ cubeIco R).Nonempty ↔ ((Q : Set (Fin n → ℝ)) ∩ R).Nonempty := by
  rw [cubeIco_inter_nonempty_iff, coe_inter_nonempty_iff]

/-! ### Rectangles -/

/-- Half-open rectangles intersect exactly when all their factors intersect. -/
lemma rectanglesIntersect_iff {I J : Rectangle d} :
    RectanglesIntersect I J ↔ ∀ i, (cubeIco (I i) ∩ cubeIco (J i)).Nonempty := by
  simp only [cubeIco_inter_nonempty_iff]
  constructor
  · rintro ⟨x, hI, hJ⟩ i j
    simp only [rectangleIco, Set.mem_ofPred_eq] at hI hJ
    exact lt_of_le_of_lt (max_le (hI i j).1 (hJ i j).1) (lt_min (hI i j).2 (hJ i j).2)
  · intro h
    have hgex : ∃ g : (Σ i, Fin (d i)) → ℝ,
        ∀ i j, g ⟨i, j⟩ = max ((I i).lower j) ((J i).lower j) :=
      ⟨fun p => max ((I p.1).lower p.2) ((J p.1).lower p.2), fun _ _ => rfl⟩
    obtain ⟨g, hg⟩ := hgex
    refine ⟨fun q => g ((finSigmaFinEquiv (n := d)).symm q), ?_, ?_⟩ <;>
      simp only [rectangleIco, Set.mem_ofPred_eq, Equiv.symm_apply_apply] <;> intro i j <;> rw [hg]
    · exact ⟨le_max_left _ _, (h i j).trans_le (min_le_left _ _)⟩
    · exact ⟨le_max_right _ _, (h i j).trans_le (min_le_right _ _)⟩

/-- The `(lower, upper]` rectangles intersect exactly when all their factors intersect. -/
lemma rectangle_inter_nonempty_iff {I J : Rectangle d} :
    (rectangle I ∩ rectangle J).Nonempty ↔ ∀ i, ((I i : Set (Fin (d i) → ℝ)) ∩ (J i : Set (Fin (d i) → ℝ))).Nonempty := by
  simp only [coe_inter_nonempty_iff]
  constructor
  · rintro ⟨x, hI, hJ⟩ i j
    simp only [rectangle, Set.mem_ofPred_eq] at hI hJ
    exact lt_of_lt_of_le (max_lt (hI i j).1 (hJ i j).1) (le_min (hI i j).2 (hJ i j).2)
  · intro h
    have hgex : ∃ g : (Σ i, Fin (d i)) → ℝ,
        ∀ i j, g ⟨i, j⟩ = min ((I i).upper j) ((J i).upper j) :=
      ⟨fun p => min ((I p.1).upper p.2) ((J p.1).upper p.2), fun _ _ => rfl⟩
    obtain ⟨g, hg⟩ := hgex
    refine ⟨fun q => g ((finSigmaFinEquiv (n := d)).symm q), ?_, ?_⟩ <;>
      simp only [rectangle, Set.mem_ofPred_eq, Equiv.symm_apply_apply] <;> intro i j <;> rw [hg]
    · exact ⟨(le_max_left _ _).trans_lt (h i j), min_le_left _ _⟩
    · exact ⟨(le_max_right _ _).trans_lt (h i j), min_le_right _ _⟩

/-- Rectangles whose factors are pairwise nested intersect. -/
lemma rectanglesIntersect_of_le_or_le {I J : Rectangle d}
    (h : ∀ i, I i ≤ J i ∨ J i ≤ I i) : RectanglesIntersect I J := by
  rw [rectanglesIntersect_iff]
  intro i
  rcases h i with h | h
  · exact (cubeIco_nonempty _).mono (Set.subset_inter le_rfl (cubeIco_subset_iff.2 h))
  · exact (cubeIco_nonempty _).mono (Set.subset_inter (cubeIco_subset_iff.2 h) le_rfl)

lemma RectanglesIntersect.symm {I J : Rectangle d} (h : RectanglesIntersect I J) :
    RectanglesIntersect J I := by
  unfold RectanglesIntersect at *
  rwa [Set.inter_comm]

/-- Factorwise inclusion of boxes gives inclusion of the `(lower, upper]` rectangles. -/
lemma rectangle_mono {I J : Rectangle d} (h : ∀ i, I i ≤ J i) : rectangle I ⊆ rectangle J := by
  intro x hx
  simp only [rectangle, Set.mem_ofPred_eq] at hx ⊢
  intro i j
  have hb := Box.le_iff_bounds.1 (h i)
  exact ⟨(hb.1 j).trans_lt (hx i j).1, (hx i j).2.trans (hb.2 j)⟩

/-! ### Comparison signs -/

lemma factorSSubset_iff {I J : Rectangle d} {i : Fin m} : FactorSSubset I J i ↔ I i < J i :=
  cubeIco_ssubset_iff

/-- The comparison sign in terms of the order of boxes. -/
lemma factorSign_eq (I J : Rectangle d) (i : Fin m) :
    factorSign I J i = if I i < J i then 1 else if J i < I i then -1 else 0 := by
  simp only [factorSign, factorSSubset_iff]

lemma factorSign_eq_one_iff {I J : Rectangle d} {i : Fin m} :
    factorSign I J i = 1 ↔ I i < J i := by
  rw [factorSign_eq]
  by_cases h1 : I i < J i
  · simp [h1]
  · by_cases h2 : J i < I i
    · rw [ite_eq_right h1, ite_eq_left h2]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩
    · rw [ite_eq_right h1, ite_eq_right h2]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h h1⟩

lemma factorSign_eq_neg_one_iff {I J : Rectangle d} {i : Fin m} :
    factorSign I J i = -1 ↔ J i < I i := by
  rw [factorSign_eq]
  by_cases h1 : I i < J i
  · rw [ite_eq_left h1]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h (lt_asymm h1)⟩
  · by_cases h2 : J i < I i
    · simp [h1, h2]
    · rw [ite_eq_right h1, ite_eq_right h2]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h h2⟩

/-- Interchanging the pair reverses every comparison sign. -/
theorem factorSignSwap : FactorSignSwap := by
  intro m d I J i
  rw [factorSign_eq, factorSign_eq]
  by_cases h1 : I i < J i
  · simp [h1, lt_asymm h1]
  · by_cases h2 : J i < I i <;> simp [h1, h2]

/-- `HalfOpenBoxRelations`: inclusion and intersection of boxes are determined by their corners. -/
theorem halfOpenBoxRelations : HalfOpenBoxRelations := by
  intro m d I J
  refine ⟨?_, fun i => ?_⟩
  · rw [rectanglesIntersect_iff, rectangle_inter_nonempty_iff]
    simp only [cubeIco_inter_nonempty_iff_coe]
  · rw [factorSSubset_iff, coe_ssubset_coe_iff]

/-! ### Cubes of a dyadic grid and their scales -/

lemma side_eq_of_mem {n : ℕ} {D : CubeGrid n} {k : ℤ} {Q : Box (Fin n)} (hQ : Q ∈ D.cubes k)
    (j : Fin n) : Q.upper j - Q.lower j = (2 : ℝ) ^ k :=
  D.side_length k Q hQ j

/-- If a cube of side `2^k` lies in a cube of side `2^l`, then `k ≤ l`. -/
lemma exponent_le_of_le {n : ℕ} (hn : 0 < n) {D : CubeGrid n} {k l : ℤ} {Q R : Box (Fin n)}
    (hQ : Q ∈ D.cubes k) (hR : R ∈ D.cubes l) (h : Q ≤ R) : k ≤ l := by
  have hb := Box.le_iff_bounds.1 h
  have hs : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ l := by
    rw [← side_eq_of_mem hQ ⟨0, hn⟩, ← side_eq_of_mem hR ⟨0, hn⟩]
    linarith [hb.1 ⟨0, hn⟩, hb.2 ⟨0, hn⟩]
  exact (zpow_le_zpow_iff_right₀ one_lt_two).1 hs

/-- Nested cubes of the same side length coincide. -/
lemma eq_of_le_of_mem {n : ℕ} {D : CubeGrid n} {k : ℤ} {Q R : Box (Fin n)}
    (hQ : Q ∈ D.cubes k) (hR : R ∈ D.cubes k) (h : Q ≤ R) : Q = R := by
  have hb := Box.le_iff_bounds.1 h
  refine le_antisymm h (Box.le_iff_bounds.2 ⟨fun j => ?_, fun j => ?_⟩)
  · have := side_eq_of_mem hQ j
    have := side_eq_of_mem hR j
    linarith [hb.2 j]
  · have := side_eq_of_mem hQ j
    have := side_eq_of_mem hR j
    linarith [hb.1 j]

/-- The side-length exponent of a cube is unique in positive dimension. -/
lemma exponent_eq_of_mem {n : ℕ} (hn : 0 < n) {D : CubeGrid n} {k l : ℤ} {Q : Box (Fin n)}
    (hk : Q ∈ D.cubes k) (hl : Q ∈ D.cubes l) : k = l :=
  le_antisymm (exponent_le_of_le hn hk hl le_rfl) (exponent_le_of_le hn hl hk le_rfl)

/-- A strict inclusion of cubes is a strict inequality of exponents. -/
lemma exponent_lt_of_lt {n : ℕ} (hn : 0 < n) {D : CubeGrid n} {k l : ℤ} {Q R : Box (Fin n)}
    (hQ : Q ∈ D.cubes k) (hR : R ∈ D.cubes l) (h : Q < R) : k < l := by
  refine lt_of_le_of_ne (exponent_le_of_le hn hQ hR h.le) fun hkl => ?_
  subst hkl
  exact h.ne (eq_of_le_of_mem hQ hR h.le)

/-- Intersecting cubes of one grid are nested. -/
lemma le_or_le_of_inter {n : ℕ} {D : CubeGrid n} {k l : ℤ} {Q R : Box (Fin n)}
    (hQ : Q ∈ D.cubes k) (hR : R ∈ D.cubes l) (h : (cubeIco Q ∩ cubeIco R).Nonempty) :
    Q ≤ R ∨ R ≤ Q := by
  rw [cubeIco_inter_nonempty_iff_coe] at h
  rcases D.nested k l Q R hQ hR with h' | h' | h'
  · exact absurd h (Set.not_nonempty_iff_eq_empty.2 h'.inter_eq)
  · exact Or.inl (Box.coe_subset_coe.1 h')
  · exact Or.inr (Box.coe_subset_coe.1 h')

/-- `FactorSignScale`: for intersecting cubes of one grid, the comparison sign is the
comparison of the side-length exponents. -/
theorem factorSignScale : FactorSignScale := by
  intro m d D I J i k l hd hI hJ hIJ
  have hle := le_or_le_of_inter hI hJ hIJ
  have heq : I i = J i ↔ k = l := by
    constructor
    · intro h
      exact exponent_eq_of_mem hd hI (h ▸ hJ)
    · rintro rfl
      rcases hle with h | h
      · exact eq_of_le_of_mem hI hJ h
      · exact (eq_of_le_of_mem hJ hI h).symm
  refine ⟨?_, heq⟩
  rw [factorSign_eq]
  rcases lt_trichotomy k l with hkl | rfl | hkl
  · have hQR : I i ≤ J i :=
      hle.resolve_right fun h => absurd (exponent_le_of_le hd hJ hI h) (not_le.2 hkl)
    have hlt : I i < J i := lt_of_le_of_ne hQR fun h => hkl.ne (heq.1 h)
    simp [hlt, cmpSign, hkl]
  · have h := heq.2 rfl
    simp [h, cmpSign]
  · have hQR : J i ≤ I i :=
      hle.resolve_left fun h => absurd (exponent_le_of_le hd hI hJ h) (not_le.2 hkl)
    have hlt : J i < I i := lt_of_le_of_ne hQR fun h => hkl.ne (heq.1 h.symm).symm
    simp [hlt, lt_asymm hlt, cmpSign, hkl, not_lt.2 hkl.le]

/-! ### Ordinary and signed weak incomparability -/

/-- `WeaklyIncomparableIffExcludes`. -/
theorem weaklyIncomparableIffExcludes : WeaklyIncomparableIffExcludes := by
  intro m d E
  constructor
  · intro h I hI J hJ _ hall
    exact h I hI J hJ fun i =>
      coe_ssubset_coe_iff.2 (factorSign_eq_one_iff.1 (hall i (Finset.mem_univ i)))
  · intro h R hR S hS hall
    have hlt : ∀ i, R i < S i := fun i => coe_ssubset_coe_iff.1 (hall i)
    exact h R hR S hS (rectanglesIntersect_of_le_or_le fun i => Or.inl (hlt i).le)
      fun i _ => factorSign_eq_one_iff.2 (hlt i)

/-- `IncomparableWeaklyIncomparable`. -/
theorem incomparableWeaklyIncomparable : IncomparableWeaklyIncomparable := by
  intro m d E hm hE R hR S hS hall
  have hlt : ∀ i, R i < S i := fun i => coe_ssubset_coe_iff.1 (hall i)
  have hRS := hE R hR S hS (rectangle_mono fun i => (hlt i).le)
  subst hRS
  exact lt_irrefl _ (hlt ⟨0, hm⟩)

/-- `SignedIffExcludes`. -/
theorem signedIffExcludes : SignedIffExcludes := by
  intro m d E P
  unfold SignedWeaklyIncomparable ExcludesPattern
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h I hI J hJ _ hall
    refine h I hI J hJ ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := hall i (Finset.mem_univ i)
      simp only [hi, ↓reduceIte] at this
      exact factorSSubset_iff.2 (factorSign_eq_one_iff.1 this)
    · have := hall i (Finset.mem_univ i)
      simp only [hi, ↓reduceIte] at this
      exact factorSSubset_iff.2 (factorSign_eq_neg_one_iff.1 this)
  · rintro h I hI J hJ ⟨h1, h2⟩
    refine h I hI J hJ (rectanglesIntersect_of_le_or_le fun i => ?_) fun i _ => ?_
    · by_cases hi : i ∈ P
      · exact Or.inl (factorSSubset_iff.1 (h1 i hi)).le
      · exact Or.inr (factorSSubset_iff.1 (h2 i hi)).le
    · by_cases hi : i ∈ P
      · simp only [hi, ↓reduceIte]
        exact factorSign_eq_one_iff.2 (factorSSubset_iff.1 (h1 i hi))
      · simp only [hi, ↓reduceIte]
        exact factorSign_eq_neg_one_iff.2 (factorSSubset_iff.1 (h2 i hi))

/-- `SignedGroupExchange`: interchanging `I` and `J` exchanges the two sign groups. -/
theorem signedGroupExchange : SignedGroupExchange := by
  intro m d E P
  unfold SignedWeaklyIncomparable
  rw [compl_compl]
  constructor
  · rintro ⟨h1, h2, h⟩
    exact ⟨h2, h1, fun I hI J hJ hIJ => h J hJ I hI
      ⟨fun i hi => hIJ.2 i (by simpa using hi), fun i hi => hIJ.1 i (by simpa using hi)⟩⟩
  · rintro ⟨h1, h2, h⟩
    exact ⟨h2, h1, fun I hI J hJ hIJ => h J hJ I hI
      ⟨fun i hi => hIJ.2 i (by simpa using hi), fun i hi => hIJ.1 i (by simpa using hi)⟩⟩

/-- `ClassesHereditary`. -/
theorem classesHereditary : ClassesHereditary := by
  intro m d E F hFE
  have hpat : ∀ A σ, ExcludesPattern E A σ → ExcludesPattern F A σ :=
    fun A σ h I hI J hJ => h I (hFE hI) J (hFE hJ)
  refine ⟨hpat, fun h R hR S hS => h R (hFE hR) S (hFE hS),
    fun P ⟨h1, h2, h⟩ => ⟨h1, h2, fun I hI J hJ => h I (hFE hI) J (hFE hJ)⟩,
    fun o h a b c hab hbc hc => hpat _ _ (h a b c hab hbc hc), fun k h A hA => ?_⟩
  obtain ⟨σ, hσ, hex⟩ := h A hA
  exact ⟨σ, hσ, hpat A σ hex⟩

/-- `FullExclusionsOnSubsets`: the only set of `m` coordinates is the set of all of them. -/
theorem fullExclusionsOnSubsets : FullExclusionsOnSubsets := by
  intro m d E hm
  have huniv : ∀ A : Finset (Fin m), A.card = m - 1 + 1 → A = Finset.univ := fun A hA =>
    Finset.eq_univ_of_card A (by rw [hA, Fintype.card_fin]; omega)
  refine ⟨fun h A hA => ?_, fun P h A hA => ?_⟩
  · rw [huniv A hA]
    exact ⟨fun _ => 1, fun _ _ => one_ne_zero, (weaklyIncomparableIffExcludes m d E).1 h⟩
  · rw [huniv A hA]
    refine ⟨fun i => if i ∈ P then 1 else -1, fun i _ => ?_,
      ((signedIffExcludes m d E P).1 h).2.2⟩
    by_cases hi : i ∈ P <;> simp [hi]

/-! ### Sign variations -/

section SignVariations

variable {α : Type*} [Zero α] [LinearOrder α]

/-- Prepending an entry cannot decrease the number of sign variations. -/
lemma signVariations_le_cons (a : α) (l : List α) :
    l.signVariations ≤ (a :: l).signVariations := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  induction l with
  | nil => simp
  | cons b l ih =>
    rcases eq_or_ne b 0 with rfl | hb
    · rw [List.signVariations_zero_cons, List.signVariations_cons_zero_cons]
      exact ih
    · rw [List.signVariations_cons_cons_of_ne_zero l ha hb]
      omega

/-- A zero entry in third position does not change the sign variations. -/
lemma signVariations_cons_cons_zero_cons (a x : α) (l : List α) :
    (a :: x :: 0 :: l).signVariations = (a :: x :: l).signVariations := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [List.signVariations_cons_cons_of_ne_zero _ ha hx,
    List.signVariations_cons_cons_of_ne_zero _ ha hx, List.signVariations_cons_zero_cons]

/-- Inserting an entry after the head cannot decrease the number of sign variations. -/
lemma signVariations_cons_le_cons_cons (a x : α) (l : List α) :
    (a :: l).signVariations ≤ (a :: x :: l).signVariations := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rcases eq_or_ne c 0 with rfl | hc
    · rw [List.signVariations_cons_zero_cons, signVariations_cons_cons_zero_cons]
      exact ih
    rcases eq_or_ne a 0 with rfl | ha
    · simpa using signVariations_le_cons x (c :: l)
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    rw [List.signVariations_cons_cons_of_ne_zero _ ha hc,
      List.signVariations_cons_cons_of_ne_zero _ ha hx,
      List.signVariations_cons_cons_of_ne_zero _ hx hc]
    split_ifs <;> first | omega | (exfalso; simp_all)

/-- Passing to a sublist cannot increase the number of sign variations. -/
lemma signVariations_le_of_sublist {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) :
    l₁.signVariations ≤ l₂.signVariations ∧
      ∀ a, (a :: l₁).signVariations ≤ (a :: l₂).signVariations := by
  induction h with
  | slnil => simp
  | @cons l₁ l₂ x _ ih =>
    exact ⟨ih.1.trans (signVariations_le_cons x _),
      fun a => (ih.2 a).trans (signVariations_cons_le_cons_cons a x _)⟩
  | @cons_cons l₁ l₂ x _ ih =>
    refine ⟨ih.2 x, fun a => ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simpa using ih.2 x
    rcases eq_or_ne x 0 with rfl | hx
    · simpa using ih.2 a
    rw [List.signVariations_cons_cons_of_ne_zero _ ha hx,
      List.signVariations_cons_cons_of_ne_zero _ ha hx]
    have := ih.2 x
    omega

end SignVariations

/-- `n + 1` nonzero entries with alternating signs have `n` sign variations. -/
lemma signVariations_ofFn_alternating : ∀ (n : ℕ) (f : Fin (n + 1) → SignType),
    f 0 ≠ 0 → (∀ i : Fin n, f i.succ = -f i.castSucc) → (List.ofFn f).signVariations = n
  | 0, f, _, _ => by simp
  | n + 1, f, h0, hs => by
    have hf1 : f (0 : Fin (n + 1)).succ = -f 0 := hs 0
    have hne : f (0 : Fin (n + 1)).succ ≠ 0 := by
      rw [hf1]
      generalize f 0 = s at h0
      revert h0
      cases s <;> decide
    have ih := signVariations_ofFn_alternating n (fun i => f i.succ) hne fun i => by
      show f i.succ.succ = -f i.castSucc.succ
      rw [Fin.succ_castSucc]
      exact hs i.succ
    rw [List.ofFn_succ]
    rw [List.ofFn_succ] at ih ⊢
    rw [List.signVariations_cons_cons_of_ne_zero _ h0 hne, ih, hf1]
    have : SignType.sign (f 0) ≠ SignType.sign (-f 0) := by
      generalize f 0 = s at h0
      revert h0
      cases s <;> decide
    simp [this]

/-- The entries of a list at strictly increasing positions form a sublist. -/
lemma ofFn_get_sublist {β : Type*} (l : List β) {n : ℕ} (p : Fin n → Fin l.length)
    (hp : StrictMono p) : List.Sublist (List.ofFn fun j => l.get (p j)) l := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨(Fin.castOrderIso List.length_ofFn).toOrderEmbedding.trans
    (OrderEmbedding.ofStrictMono p hp), fun ix => ?_⟩
  rw [List.get_ofFn]
  rfl

/-- A list with entries `+, -, +` at three increasing positions has at least two sign
variations. -/
lemma signVariations_ge_of_triple {β : Type*} (o : List β) (f : β → SignType) {a b c : ℕ}
    (hab : a < b) (hbc : b < c) (hc : c < o.length) (h1 : f o[a] = 1) (h2 : f o[b] = -1)
    (h3 : f o[c] = 1) : 2 ≤ (o.map f).signVariations := by
  let p : Fin 3 → Fin o.length := ![⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hc⟩]
  have hp : StrictMono p := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [p, Fin.lt_def] <;> omega
  have hsub := (ofFn_get_sublist o p hp).map f
  rw [List.map_ofFn] at hsub
  have hlist : List.ofFn (f ∘ fun j => o.get (p j)) = [1, -1, 1] := by
    simp [List.ofFn_succ, p, h1, h2, h3]
  rw [hlist] at hsub
  have := (signVariations_le_of_sublist hsub).1
  have h2' : ([1, -1, 1] : List SignType).signVariations = 2 := by decide
  omega

/-! ### Exclusions from bounded sign changes -/

/-- `AlternatingExclusion`: an alternating pattern on `k + 1` ordered coordinates would give
`k` sign changes. -/
theorem alternatingExclusion : AlternatingExclusion := by
  intro m d E o k ho hall hk hvar
  have part1 : ExcludesAlternatingSubsets E o k := by
    intro p hp I hI J hJ hIJ hpat
    -- the sign at `o.get (p j)` is `+` for even `j` and `-` for odd `j`
    have hsign : ∀ j : Fin (k + 1),
        factorSign I J (o.get (p j)) = if Odd (j : ℕ) then -1 else 1 := by
      intro j
      have hiff : (∃ j' : Fin (k + 1), o.get (p j') = o.get (p j) ∧ Odd (j' : ℕ)) ↔
          Odd (j : ℕ) := by
        constructor
        · rintro ⟨j', hj', hodd⟩
          rwa [hp.injective ((List.Nodup.get_inj_iff ho).1 hj')] at hodd
        · exact fun h => ⟨j, rfl, h⟩
      rw [hpat _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))]
      simp only [hiff]
    have hsub := (ofFn_get_sublist o p hp).map (factorSign I J)
    rw [List.map_ofFn] at hsub
    have hv := (signVariations_le_of_sublist hsub).1
    rw [signVariations_ofFn_alternating k _
      (by simp only [Function.comp_apply, hsign]; split_ifs <;> decide) fun i => ?_] at hv
    · have := hvar I hI J hJ hIJ
      omega
    · simp only [Function.comp_apply, hsign, Fin.val_succ, Fin.val_castSucc, Nat.odd_add_one]
      by_cases h : Odd (i : ℕ) <;> simp [h]
  refine ⟨part1, fun A hA => ?_⟩
  -- list the coordinates of `A` in the order `o`
  have hinj : Function.Injective o.get := List.nodup_iff_injective_get.1 ho
  have hsurj : Function.Surjective o.get := fun i => List.mem_iff_get.1 (hall i)
  let e := Equiv.ofBijective o.get ⟨hinj, hsurj⟩
  let B : Finset (Fin o.length) := A.map e.symm.toEmbedding
  have hB : B.card = k + 1 := by simp [B, hA]
  let p := B.orderEmbOfFin hB
  have himage : Finset.univ.image (fun j => o.get (p j)) = A := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      have hmem : p j ∈ B := B.orderEmbOfFin_mem hB j
      simp only [B, Finset.mem_map_equiv, Equiv.symm_symm] at hmem
      exact hmem
    · intro hi
      have hmem : e.symm i ∈ (B : Set (Fin o.length)) := Finset.mem_coe.2 (Finset.mem_map_of_mem _ hi)
      rw [← Finset.range_orderEmbOfFin B hB] at hmem
      obtain ⟨j, hj⟩ := hmem
      refine ⟨j, ?_⟩
      show o.get (p j) = i
      rw [show p j = e.symm i from hj]
      exact e.apply_symm_apply i
  refine ⟨fun i => if ∃ j : Fin (k + 1), o.get (p j) = i ∧ Odd (j : ℕ) then -1 else 1,
    fun i _ => ?_, ?_⟩
  · dsimp only
    split_ifs <;> decide
  · rw [← himage]
    exact part1 p p.strictMono

/-- Excluding `(+, -, +)` on a triple also excludes `(-, +, -)`, by interchanging the pair. -/
lemma not_alternating_triple {E : Set (Rectangle d)} {o : List (Fin m)}
    (hE : ExcludesAlternatingTriples E o) (ho : o.Nodup) {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hc : c < o.length) {I J : Rectangle d} (hI : I ∈ E) (hJ : J ∈ E)
    (hIJ : RectanglesIntersect I J) {s : SignType} (hs : s ≠ 0)
    (h1 : factorSign I J o[a] = s) (h2 : factorSign I J o[b] = -s)
    (h3 : factorSign I J o[c] = s) : False := by
  have hab' : o[a] ≠ o[b] := fun h => hab.ne ((List.Nodup.getElem_inj_iff ho).1 h)
  have hcb' : o[c] ≠ o[b] := fun h => hbc.ne' ((List.Nodup.getElem_inj_iff ho).1 h)
  have hs' : s = 1 ∨ s = -1 := by revert hs; cases s <;> decide
  rcases hs' with rfl | rfl
  · refine hE a b c hab hbc hc I hI J hJ hIJ fun i hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · simp [alternatingPattern, hab', h1]
    · simp [alternatingPattern, h2]
    · simp [alternatingPattern, hcb', h3]
  · refine hE a b c hab hbc hc J hJ I hI hIJ.symm fun i hi => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · simp [alternatingPattern, hab', factorSignSwap _ _ I J, h1]
    · simp [alternatingPattern, factorSignSwap _ _ I J, h2]
    · simp [alternatingPattern, hcb', factorSignSwap _ _ I J, h3]

/-- If every intersecting pair has at most one sign change in the order `o`, then the family
excludes `(+, -, +)` on every ordered triple. -/
lemma excludesAlternatingTriples_of_signVariations {E : Set (Rectangle d)} {o : List (Fin m)}
    (ho : o.Nodup)
    (h : ∀ I ∈ E, ∀ J ∈ E, RectanglesIntersect I J →
      (o.map (factorSign I J)).signVariations ≤ 1) :
    ExcludesAlternatingTriples E o := by
  intro a b c hab hbc hc I hI J hJ hIJ hpat
  have hab' : o[a] ≠ o[b] := fun h' => hab.ne ((List.Nodup.getElem_inj_iff ho).1 h')
  have hcb' : o[c] ≠ o[b] := fun h' => hbc.ne' ((List.Nodup.getElem_inj_iff ho).1 h')
  have h1 : factorSign I J o[a] = 1 := by
    simpa [alternatingPattern, hab'] using hpat o[a] (by simp)
  have h2 : factorSign I J o[b] = -1 := by
    simpa [alternatingPattern] using hpat o[b] (by simp)
  have h3 : factorSign I J o[c] = 1 := by
    simpa [alternatingPattern, hcb'] using hpat o[c] (by simp)
  have := signVariations_ge_of_triple o (factorSign I J) hab hbc hc h1 h2 h3
  have := h I hI J hJ hIJ
  omega

lemma coupledOrder_nodup : coupledOrder.Nodup := by decide

lemma mem_coupledOrder (i : Fin 4) : i ∈ coupledOrder := by
  fin_cases i <;> decide

/-- The four-sign check for the order `(1, 3, 4, 2)`: if no ordered triple of the signs
alternates, the signs change at most once. -/
lemma signVariations_le_one_of_no_triple : ∀ w x y z : SignType,
    ¬ (w ≠ 0 ∧ x = -w ∧ y = w) → ¬ (w ≠ 0 ∧ x = -w ∧ z = w) →
    ¬ (w ≠ 0 ∧ y = -w ∧ z = w) → ¬ (x ≠ 0 ∧ y = -x ∧ z = x) →
    [w, x, y, z].signVariations ≤ 1 := by
  decide

/-- `CoupledCharacterization`. -/
theorem coupledCharacterization : CoupledCharacterization := by
  intro d E
  have hiff : CoupledWeaklyIncomparable E ↔ ∀ I ∈ E, ∀ J ∈ E, RectanglesIntersect I J →
      (coupledOrder.map (factorSign I J)).signVariations ≤ 1 := by
    constructor
    · intro hE I hI J hJ hIJ
      simp only [coupledOrder, List.map_cons, List.map_nil]
      apply signVariations_le_one_of_no_triple <;> rintro ⟨hs, h2, h3⟩
      · exact not_alternating_triple hE coupledOrder_nodup (a := 0) (b := 1) (c := 2)
          (by norm_num) (by norm_num) (by decide) hI hJ hIJ hs rfl h2 h3
      · exact not_alternating_triple hE coupledOrder_nodup (a := 0) (b := 1) (c := 3)
          (by norm_num) (by norm_num) (by decide) hI hJ hIJ hs rfl h2 h3
      · exact not_alternating_triple hE coupledOrder_nodup (a := 0) (b := 2) (c := 3)
          (by norm_num) (by norm_num) (by decide) hI hJ hIJ hs rfl h2 h3
      · exact not_alternating_triple hE coupledOrder_nodup (a := 1) (b := 2) (c := 3)
          (by norm_num) (by norm_num) (by decide) hI hJ hIJ hs rfl h2 h3
    · exact excludesAlternatingTriples_of_signVariations coupledOrder_nodup
  refine ⟨hiff, fun hE => ?_⟩
  refine (alternatingExclusion 4 d E coupledOrder 2 coupledOrder_nodup mem_coupledOrder
    (by norm_num) fun I hI J hJ hIJ => ?_).2
  have := hiff.1 hE I hI J hJ hIJ
  omega

/-! ### Graphs of monotone scale maps -/

/-- Changing one free coordinate at a time: if every coordinate moves in a direction in which
`Φ` is nondecreasing, then `Φ` does not decrease. -/
lemma le_of_coordinatewise {n : ℕ} (Phi : (Fin n → ℤ) → ℤ) (a b : Fin n → ℤ)
    (h : ∀ i, (MonotoneIn Phi i ∧ a i ≤ b i) ∨ (AntitoneIn Phi i ∧ b i ≤ a i)) :
    Phi a ≤ Phi b := by
  -- the tuple taking the coordinates of `b` on `S` and those of `a` elsewhere
  have key : ∀ S : Finset (Fin n), Phi a ≤ Phi (fun i => if i ∈ S then b i else a i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      refine ih.trans ?_
      set c : Fin n → ℤ := fun i => if i ∈ S then b i else a i with hc
      have e1 : Function.update c j (a j) = c := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp [hc, hj]
        · simp [hij]
      have e2 : (fun i => if i ∈ insert j S then b i else a i) = Function.update c j (b j) := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hc, hij]
      rw [e2]
      rcases h j with ⟨hm, hle⟩ | ⟨ha, hle⟩
      · have := hm c (a j) (b j) hle
        rwa [e1] at this
      · have := ha c (b j) (a j) hle
        rwa [e1] at this
  simpa using key Finset.univ

/-- **Dyadic Zygmund families** (the one monotone relation). The forbidden containments give
`kᵢ < lᵢ` on `P`, `kᵢ > lᵢ` off `P` and `kₘ > lₘ`; changing one free coordinate at a time
gives `kₘ = Φ(k) ≤ Φ(l) = lₘ`, a contradiction. -/
theorem signedGraph : SignedGraph := by
  intro n d D Phi P hd hP hmono hanti
  have hlast : Fin.last n ∉ P.map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  refine ⟨hP.map, ⟨Fin.last n, Finset.mem_compl.2 hlast⟩, ?_⟩
  rintro I ⟨k, hI⟩ J ⟨l, hJ⟩ ⟨hplus, hminus⟩
  have hfree : ∀ i : Fin n,
      (MonotoneIn Phi i ∧ k i ≤ l i) ∨ (AntitoneIn Phi i ∧ l i ≤ k i) := by
    intro i
    by_cases hi : i ∈ P
    · have hlt := factorSSubset_iff.1 (hplus i.castSucc (Finset.mem_map_of_mem _ hi))
      have := exponent_lt_of_lt (hd _) (hI i.castSucc) (hJ i.castSucc) hlt
      simp only [Fin.snoc_castSucc] at this
      exact Or.inl ⟨hmono i hi, this.le⟩
    · have hni : i.castSucc ∉ P.map Fin.castSuccEmb := by simpa using hi
      have hlt := factorSSubset_iff.1 (hminus i.castSucc hni)
      have := exponent_lt_of_lt (hd _) (hJ i.castSucc) (hI i.castSucc) hlt
      simp only [Fin.snoc_castSucc] at this
      exact Or.inr ⟨hanti i hi, this.le⟩
  have hlt := factorSSubset_iff.1 (hminus _ hlast)
  have := exponent_lt_of_lt (hd _) (hJ (Fin.last n)) (hI (Fin.last n)) hlt
  simp only [Fin.snoc_last] at this
  exact absurd (le_of_coordinatewise Phi k l hfree) (not_le.2 this)

/-- `AntitoneGraphWeaklyIncomparable`: increasing all the free scales prevents the last scale
from increasing. -/
theorem antitoneGraphWeaklyIncomparable : AntitoneGraphWeaklyIncomparable := by
  intro n d D Phi hd hanti
  rintro I ⟨k, hI⟩ J ⟨l, hJ⟩ hall
  have hexp : ∀ i, (Fin.snoc k (Phi k) : Fin (n + 1) → ℤ) i <
      (Fin.snoc l (Phi l) : Fin (n + 1) → ℤ) i :=
    fun i => exponent_lt_of_lt (hd i) (hI i) (hJ i) (coe_ssubset_coe_iff.1 (hall i))
  have hfree : ∀ i : Fin n,
      (MonotoneIn Phi i ∧ l i ≤ k i) ∨ (AntitoneIn Phi i ∧ k i ≤ l i) :=
    fun i => Or.inr ⟨hanti i, by simpa using (hexp i.castSucc).le⟩
  have hlast := hexp (Fin.last n)
  simp only [Fin.snoc_last] at hlast
  exact absurd (le_of_coordinatewise Phi l k hfree) (not_le.2 hlast)

/-! ### Coupled families -/

section CmpSign

variable {α : Type*} [LinearOrder α] {x y : α}

lemma cmpSign_nonneg_iff : 0 ≤ cmpSign x y ↔ x ≤ y := by
  unfold cmpSign
  rcases lt_trichotomy x y with h | rfl | h
  · simp only [h, ↓reduceIte]
    exact ⟨fun _ => h.le, fun _ => by decide⟩
  · simp
  · simp only [not_lt.2 h.le, h, ↓reduceIte]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (not_le.2 h)⟩

lemma cmpSign_nonpos_iff : cmpSign x y ≤ 0 ↔ y ≤ x := by
  unfold cmpSign
  rcases lt_trichotomy x y with h | rfl | h
  · simp only [h, ↓reduceIte]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (not_le.2 h)⟩
  · simp
  · simp only [not_lt.2 h.le, h, ↓reduceIte]
    exact ⟨fun _ => h.le, fun _ => by decide⟩

lemma cmpSign_eq_one_iff : cmpSign x y = 1 ↔ x < y := by
  unfold cmpSign
  rcases lt_trichotomy x y with h | rfl | h
  · simp [h]
  · simp only [lt_irrefl, ↓reduceIte, iff_false]
    decide
  · simp only [not_lt.2 h.le, h, ↓reduceIte, iff_false]
    decide

lemma cmpSign_eq_neg_one_iff : cmpSign x y = -1 ↔ y < x := by
  unfold cmpSign
  rcases lt_trichotomy x y with h | rfl | h
  · simp only [h, not_lt.2 h.le, ↓reduceIte, iff_false]
    decide
  · simp only [lt_irrefl, ↓reduceIte, iff_false]
    decide
  · simp [not_lt.2 h.le, h]

end CmpSign

/-- Inserting a sign `z` between `x` and `y`, which is `≥ 0` when both are `≥ 0` and `≤ 0` when
both are `≤ 0`, does not change the number of sign changes. -/
lemma signVariations_insert_three : ∀ x y z : SignType,
    (0 ≤ x → 0 ≤ y → 0 ≤ z) → (x ≤ 0 → y ≤ 0 → z ≤ 0) →
    [x, z, y].signVariations = [x, y].signVariations := by
  decide

/-- The same insertion after a leading entry `w`. -/
lemma signVariations_insert_four : ∀ w x y z : SignType,
    (0 ≤ x → 0 ≤ y → 0 ≤ z) → (x ≤ 0 → y ≤ 0 → z ≤ 0) →
    [w, x, z, y].signVariations = [w, x, y].signVariations := by
  decide

lemma signVariations_pair_le_one : ∀ x y : SignType, [x, y].signVariations ≤ 1 := by
  decide

/-- `CoupledScaleComparison`, the insertion argument of the common exclusion for successive monotone dependence. Inserting
`c = Φ(a, b)` between `a` and `b`, and then `e = Ψ(c, b)` between `c` and `b`, preserves the
number of sign changes, and the pair `(a, b)` has at most one. -/
theorem coupledScaleComparison : CoupledScaleComparison := by
  intro α _ Phi Psi hPhi hPsi a b a' b'
  have hc₁ : 0 ≤ cmpSign a a' → 0 ≤ cmpSign b b' → 0 ≤ cmpSign (Phi a b) (Phi a' b') :=
    fun h1 h2 => cmpSign_nonneg_iff.2
      (hPhi _ _ _ _ (cmpSign_nonneg_iff.1 h1) (cmpSign_nonneg_iff.1 h2))
  have hc₂ : cmpSign a a' ≤ 0 → cmpSign b b' ≤ 0 → cmpSign (Phi a b) (Phi a' b') ≤ 0 :=
    fun h1 h2 => cmpSign_nonpos_iff.2
      (hPhi _ _ _ _ (cmpSign_nonpos_iff.1 h1) (cmpSign_nonpos_iff.1 h2))
  have he₁ : 0 ≤ cmpSign (Phi a b) (Phi a' b') → 0 ≤ cmpSign b b' →
      0 ≤ cmpSign (Psi (Phi a b) b) (Psi (Phi a' b') b') :=
    fun h1 h2 => cmpSign_nonneg_iff.2
      (hPsi _ _ _ _ (cmpSign_nonneg_iff.1 h1) (cmpSign_nonneg_iff.1 h2))
  have he₂ : cmpSign (Phi a b) (Phi a' b') ≤ 0 → cmpSign b b' ≤ 0 →
      cmpSign (Psi (Phi a b) b) (Psi (Phi a' b') b') ≤ 0 :=
    fun h1 h2 => cmpSign_nonpos_iff.2
      (hPsi _ _ _ _ (cmpSign_nonpos_iff.1 h1) (cmpSign_nonpos_iff.1 h2))
  rw [signVariations_insert_four _ _ _ _ he₁ he₂, signVariations_insert_three _ _ _ hc₁ hc₂]
  exact signVariations_pair_le_one _ _

/-- **Dyadic Soria families** (the common exclusion for successive monotone dependence). For intersecting rectangles the
comparison signs are the comparisons of the scale tuples, which change at most once in the
order `(a, c, e, b)` by `coupledScaleComparison`. -/
theorem coupledGraph : CoupledGraph := by
  intro d D Phi Psi hd hPhi hPsi
  apply excludesAlternatingTriples_of_signVariations coupledOrder_nodup
  rintro I ⟨κ, ⟨⟨a, b⟩, rfl⟩, hI⟩ J ⟨κ', ⟨⟨a', b'⟩, rfl⟩, hJ⟩ hIJ
  have hs : ∀ i, factorSign I J i = cmpSign _ _ := fun i =>
    (factorSignScale 4 d D I J i _ _ (hd i) (hI i) (hJ i) (rectanglesIntersect_iff.1 hIJ i)).1
  simp only [coupledOrder, List.map_cons, List.map_nil, hs]
  simpa using coupledScaleComparison ℤ Phi Psi hPhi hPsi a b a' b'

/-- `SoriaCoupled`: Soria's family is the case `c = a + b`, `e = c + b`. -/
theorem soriaCoupled : SoriaCoupled := by
  intro d D hd
  have h := coupledGraph d D (fun a b => a + b) (fun c b => c + b) hd
    (fun _ _ _ _ ha hb => add_le_add ha hb) (fun _ _ _ _ hc hb => add_le_add hc hb)
  have hfun : (fun ab : ℤ × ℤ => ![ab.1, ab.2, ab.1 + ab.2, ab.1 + 2 * ab.2]) =
      fun ab : ℤ × ℤ => ![ab.1, ab.2, ab.1 + ab.2, ab.1 + ab.2 + ab.2] := by
    funext ab
    ext i
    fin_cases i <;> simp
    ring
  rw [hfun]
  exact h

/-! ### Affine scale relations -/

/-- `AffineExclusion`. The linear parts of `k + 1` affine maps on `ℝᵏ` satisfy a nontrivial
relation `∑ gᵢ Λᵢ = 0`. Take `+` where `gᵢ > 0` and `-` where `gᵢ ≤ 0`. For a pair realizing
these signs, the scale comparison makes every term of `∑ gᵢ (Λᵢ(u') - Λᵢ(u))` nonnegative and
the terms with `gᵢ ≠ 0` positive, while the relation makes the sum zero. -/
theorem affineExclusion : AffineExclusion := by
  intro m d D k Lam hd A hA
  classical
  have hdep : ¬ LinearIndependent ℝ (fun i : A => (Lam i).linear) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    have h2 : Module.finrank ℝ (Module.Dual ℝ (Fin k → ℝ)) = k := by
      rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
    have h3 : Fintype.card A ≤ k := h1.trans_eq h2
    rw [Fintype.card_coe, hA] at h3
    omega
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  refine ⟨fun i => if h : i ∈ A then (if 0 < g ⟨i, h⟩ then 1 else -1) else 1,
    fun i _ => ?_, ?_⟩
  · dsimp only
    split_ifs <;> decide
  rintro I ⟨κ, ⟨u, hu⟩, hI⟩ J ⟨κ', ⟨u', hu'⟩, hJ⟩ hIJ hpat
  have hs : ∀ i, factorSign I J i = cmpSign (κ i) (κ' i) := fun i =>
    (factorSignScale m d D I J i _ _ (hd i) (hI i) (hJ i) (rectanglesIntersect_iff.1 hIJ i)).1
  -- each term `gᵢ (κ'ᵢ - κᵢ)` is nonnegative, and positive where `gᵢ ≠ 0`
  have hterm : ∀ i : A, 0 ≤ g i * ((κ' i : ℝ) - κ i) ∧
      (g i ≠ 0 → 0 < g i * ((κ' i : ℝ) - κ i)) := by
    rintro ⟨i, hi⟩
    have hp := hpat i hi
    rw [hs] at hp
    simp only [hi, ↓reduceDIte] at hp
    by_cases hg0 : 0 < g ⟨i, hi⟩
    · simp only [hg0, ↓reduceIte] at hp
      have hlt : κ i < κ' i := cmpSign_eq_one_iff.1 hp
      have hd' : (0 : ℝ) < κ' i - κ i := by exact_mod_cast sub_pos.2 hlt
      exact ⟨(mul_pos hg0 hd').le, fun _ => mul_pos hg0 hd'⟩
    · simp only [hg0, ↓reduceIte] at hp
      have hlt : κ' i < κ i := cmpSign_eq_neg_one_iff.1 hp
      have hd' : (κ' i : ℝ) - κ i < 0 := by exact_mod_cast sub_neg.2 hlt
      have hle : g ⟨i, hi⟩ ≤ 0 := not_lt.1 hg0
      exact ⟨mul_nonneg_of_nonpos_of_nonpos hle hd'.le,
        fun hne => mul_pos_of_neg_of_neg (lt_of_le_of_ne hle hne) hd'⟩
  -- the affine relation makes the sum vanish
  have hsum : ∑ i : A, g i * ((κ' i : ℝ) - κ i) = 0 := by
    have hlin : ∀ i : A, (κ' i : ℝ) - κ i = (Lam i).linear (u' - u) := by
      intro i
      rw [hu' i.1, hu i.1, ← vsub_eq_sub u' u, AffineMap.linear_apply_vsub, vsub_eq_sub]
    simp_rw [hlin]
    have := LinearMap.congr_fun hg (u' - u)
    simpa [LinearMap.sum_apply, smul_eq_mul] using this
  have hpos : 0 < ∑ i : A, g i * ((κ' i : ℝ) - κ i) :=
    Finset.sum_pos' (fun i _ => (hterm i).1) ⟨i₀, Finset.mem_univ _, (hterm i₀).2 hi₀⟩
  linarith

end Proofs

end Zygmund.DyadicFamilies
