module

public import Zygmund.DependentSides.SuccessiveMonotonicity.ChainStatements
public import Zygmund.DependentSides.SuccessiveMonotonicity.DyadicCount

/-!
# A common excluded pattern

Proof of the common excluded pattern. Let `m = n + 1 ≥ 4` and let
`ε ∈ {+, -}^n` have one sign different from all the others, at position `j₀`. If, whichever
coordinate is omitted, a set of vectors (or a family of dyadic rectangles) excludes the
pattern with signs `ε` on the remaining coordinates, then it has the two exclusions of
the incomparable vectors with two distinguished coordinates with distinguished coordinates `i = j₀` and `j = j₀ + 1`; in `Fin (n + 1)`
these are `j₀.castSucc` and `j₀.succ`.

After reversing all signs if necessary, `ε j₀ = -` and every
other sign is `+`. Omitting the coordinate `l` leaves the coordinates `l.succAbove k`, and
position `j₀` is occupied by `c = l.succAbove j₀`, which is `j` if `l ≤ i` and `i` if
`l ≥ j`. The excluded pattern is `+` on `{1, …, m} ∖ {l, c}` and `-` on `c`, giving the
four cases:

| omitted | `+` | `-` |
| --- | --- | --- |
| `i` | `F` | `j` |
| `j` | `F` | `i` |
| `l < i` | `(F ∖ {l}) ∪ {i}` | `j` |
| `l > j` | `(F ∖ {l}) ∪ {j}` | `i` |

The first two rows are exclusion (1) of the incomparable vectors with two distinguished coordinates and the last two, in which `i, j`
have opposite signs, are exclusion (2).

The argument uses only that exclusion of a pattern is unchanged by interchanging its two
parts (interchanging the ordered pair reverses every sign). It is written once for such a
predicate and specialised to vectors (`TuplesExclude`) and to dyadic families
(`FamilyExcludes`). The counting consequences then follow from `soriaCount` and
`soriaWidthCount` with `m = n + 1`.
-/

namespace Zygmund.SuccessiveMonotonicity

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

variable {n : ℕ}

/-! ## The coordinate occupying position `j₀` after a deletion -/

/-- After the coordinate `l` of `Fin (n + 1)` is omitted, position `j₀` of the remaining
coordinates is occupied by `j₀` (if `j₀ < l`) or by `j₀ + 1` (if `l ≤ j₀`). -/
public theorem succAbove_eq_castSucc_or_succ (l : Fin (n + 1)) (j₀ : Fin n) :
    l.succAbove j₀ = j₀.castSucc ∨ l.succAbove j₀ = j₀.succ := by
  rcases lt_or_ge j₀.castSucc l with h | h
  · exact Or.inl (Fin.succAbove_of_castSucc_lt l j₀ h)
  · exact Or.inr (Fin.succAbove_of_le_castSucc l j₀ h)

/-- `F = {1, …, m} ∖ {i, j}` is obtained by removing `i` and then `j`. -/
public theorem twoCoordinateRest_eq_erase_erase (i j : Fin (n + 1)) :
    twoCoordinateRest i j = (Finset.univ.erase i).erase j := by
  ext x
  simp only [twoCoordinateRest, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_erase, ne_eq, true_and, and_true]
  tauto

/-! ## The omitted patterns when one sign is `-` -/

section Normalized

variable {ε : Fin n → Bool} {j₀ : Fin n}

/-- If `ε` has its only `-` at `j₀`, then after omitting `l` the `-` part is the single
coordinate `l.succAbove j₀` occupying position `j₀`. -/
public theorem omittedPatternNeg_eq_singleton (hε : ∀ k, ε k = false ↔ k = j₀)
    (l : Fin (n + 1)) : omittedPatternNeg ε l = {l.succAbove j₀} := by
  have hfilter : (Finset.univ.filter fun k => ε k = false) = {j₀} := by
    ext k
    simp [hε]
  rw [omittedPatternNeg, hfilter, Finset.image_singleton]

/-- If `ε` has its only `-` at `j₀`, then after omitting `l` the `+` part consists of all
coordinates other than `l` and `l.succAbove j₀`. -/
public theorem omittedPatternPos_eq_erase (hε : ∀ k, ε k = false ↔ k = j₀)
    (l : Fin (n + 1)) :
    omittedPatternPos ε l = (Finset.univ.erase l).erase (l.succAbove j₀) := by
  ext x
  simp only [omittedPatternPos, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_erase, ne_eq, and_true]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, Fin.succAbove_ne l k⟩
    rw [Fin.succAbove_right_inj]
    rintro rfl
    have hf := (hε k).2 rfl
    rw [hf] at hk
    exact Bool.false_ne_true hk
  · rintro ⟨hx, hxl⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hxl
    refine ⟨k, ?_, rfl⟩
    rw [Fin.succAbove_right_inj] at hx
    cases h : ε k
    · exact absurd ((hε k).1 h) hx
    · rfl

/-- **The four deletion rows** of the common excluded pattern in the normalised case `ε j₀ = -`,
all other signs `+`, for any notion of exclusion `X` of a pattern `(P₊, P₋)`. Omitting
`i = j₀` or `j = j₀ + 1` gives the exclusions `(F, {j})` and `(F, {i})`; omitting `l ∈ F`
gives a pattern on `{1, …, m} ∖ {l}` whose single `-` is at `i` or at `j`, the other of
the two coordinates carrying `+`. -/
public theorem twoCoordinateExclusions_of_common_normalized
    (X : Finset (Fin (n + 1)) → Finset (Fin (n + 1)) → Prop)
    (hε : ∀ k, ε k = false ↔ k = j₀)
    (h : ∀ l, X (omittedPatternPos ε l) (omittedPatternNeg ε l)) :
    X (twoCoordinateRest j₀.castSucc j₀.succ) {j₀.castSucc} ∧
    X (twoCoordinateRest j₀.castSucc j₀.succ) {j₀.succ} ∧
    ∀ l ∈ twoCoordinateRest j₀.castSucc j₀.succ, ∃ Ppos Pneg : Finset (Fin (n + 1)),
      IsPatternOn (Finset.univ.erase l) Ppos Pneg ∧
      ((j₀.castSucc ∈ Ppos ∧ j₀.succ ∈ Pneg) ∨ (j₀.succ ∈ Ppos ∧ j₀.castSucc ∈ Pneg)) ∧
      X Ppos Pneg := by
  -- The excluded pattern after omitting `l`: `+` off `{l, c}` and `-` on `c = l.succAbove j₀`.
  have hrow : ∀ l, X ((Finset.univ.erase l).erase (l.succAbove j₀)) {l.succAbove j₀} := by
    intro l
    rw [← omittedPatternPos_eq_erase hε, ← omittedPatternNeg_eq_singleton hε]
    exact h l
  have hij : j₀.castSucc ≠ j₀.succ := Fin.castSucc_lt_succ.ne
  refine ⟨?_, ?_, ?_⟩
  · -- Omitting `j`: position `j₀` is occupied by `i`, so `(F, {i})` is excluded.
    have hc : j₀.succ.succAbove j₀ = j₀.castSucc :=
      (succAbove_eq_castSucc_or_succ j₀.succ j₀).resolve_right (Fin.succAbove_ne _ _)
    have := hrow j₀.succ
    rw [hc] at this
    rwa [twoCoordinateRest_eq_erase_erase, Finset.erase_right_comm]
  · -- Omitting `i`: position `j₀` is occupied by `j`, so `(F, {j})` is excluded.
    have hc : j₀.castSucc.succAbove j₀ = j₀.succ :=
      (succAbove_eq_castSucc_or_succ j₀.castSucc j₀).resolve_left (Fin.succAbove_ne _ _)
    have := hrow j₀.castSucc
    rw [hc] at this
    rwa [twoCoordinateRest_eq_erase_erase]
  · -- Omitting `l ∈ F`: the single `-` is at `c ∈ {i, j}` and the other of `i, j` has `+`.
    intro l hl
    have hli : l ≠ j₀.castSucc := by
      intro hli
      simp [twoCoordinateRest, hli] at hl
    have hlj : l ≠ j₀.succ := by
      intro hlj
      simp [twoCoordinateRest, hlj] at hl
    set c := l.succAbove j₀ with hcdef
    have hcl : c ≠ l := Fin.succAbove_ne l j₀
    refine ⟨(Finset.univ.erase l).erase c, {c}, ⟨?_, ?_⟩, ?_, hrow l⟩
    · exact Finset.disjoint_singleton_right.2 (by simp)
    · ext x
      by_cases hx : x = c
      · subst hx
        simp [hcl]
      · simp [hx]
    · rcases succAbove_eq_castSucc_or_succ l j₀ with hc | hc
      · -- `l > j`: the `-` is at `i`, and `j` carries `+`.
        rw [← hcdef] at hc
        right
        rw [hc]
        exact ⟨by simp [hij.symm, Ne.symm hlj], Finset.mem_singleton_self _⟩
      · -- `l < i`: the `-` is at `j`, and `i` carries `+`.
        rw [← hcdef] at hc
        left
        rw [hc]
        exact ⟨by simp [hij, Ne.symm hli], Finset.mem_singleton_self _⟩

end Normalized

/-! ## Reversal of all signs -/

/-- Reversing all signs of `ε` interchanges the two parts of every omitted pattern. -/
public theorem omittedPatternPos_not (ε : Fin n → Bool) (l : Fin (n + 1)) :
    omittedPatternPos (fun k => !ε k) l = omittedPatternNeg ε l := by
  unfold omittedPatternPos omittedPatternNeg
  rw [Finset.filter_congr fun k (_ : k ∈ Finset.univ) =>
    (by simp : ((!ε k) = true) ↔ ε k = false)]

/-- Reversing all signs of `ε` interchanges the two parts of every omitted pattern. -/
public theorem omittedPatternNeg_not (ε : Fin n → Bool) (l : Fin (n + 1)) :
    omittedPatternNeg (fun k => !ε k) l = omittedPatternPos ε l := by
  unfold omittedPatternPos omittedPatternNeg
  rw [Finset.filter_congr fun k (_ : k ∈ Finset.univ) =>
    (by simp : ((!ε k) = false) ↔ ε k = true)]

/-- **The common excluded pattern for an exclusion predicate.** Let `X` be a notion of exclusion of
a pattern that is unchanged by interchanging its two parts. If `ε` has one sign different
from all the others, at `j₀`, and `X` holds for the pattern with signs `ε` whichever
coordinate is omitted, then `X` gives the two exclusions of the incomparable vectors with two distinguished coordinates with
`i = j₀`, `j = j₀ + 1`. When `ε j₀ = +` all signs are reversed first. -/
public theorem twoCoordinateExclusions_of_common
    (X : Finset (Fin (n + 1)) → Finset (Fin (n + 1)) → Prop)
    (hX : ∀ P Q, X P Q → X Q P) {ε : Fin n → Bool} {j₀ : Fin n}
    (hone : OneDifferentSign ε j₀)
    (h : ∀ l, X (omittedPatternPos ε l) (omittedPatternNeg ε l)) :
    X (twoCoordinateRest j₀.castSucc j₀.succ) {j₀.castSucc} ∧
    X (twoCoordinateRest j₀.castSucc j₀.succ) {j₀.succ} ∧
    ∀ l ∈ twoCoordinateRest j₀.castSucc j₀.succ, ∃ Ppos Pneg : Finset (Fin (n + 1)),
      IsPatternOn (Finset.univ.erase l) Ppos Pneg ∧
      ((j₀.castSucc ∈ Ppos ∧ j₀.succ ∈ Pneg) ∨ (j₀.succ ∈ Ppos ∧ j₀.castSucc ∈ Pneg)) ∧
      X Ppos Pneg := by
  cases hj : ε j₀
  · -- `ε j₀ = -` and all other signs are `+`.
    refine twoCoordinateExclusions_of_common_normalized X (fun k => ⟨fun hk => ?_, ?_⟩) h
    · by_contra hne
      exact hone k hne (hk.trans hj.symm)
    · rintro rfl
      exact hj
  · -- `ε j₀ = +`: reverse all signs, using the symmetry of `X`.
    refine twoCoordinateExclusions_of_common_normalized X (ε := fun k => !ε k)
      (fun k => ⟨fun hk => ?_, ?_⟩) (fun l => ?_)
    · by_contra hne
      apply hone k hne
      rw [hj]
      simpa using hk
    · rintro rfl
      simp [hj]
    · rw [omittedPatternPos_not, omittedPatternNeg_not]
      exact hX _ _ (h l)

/-! ## The common excluded pattern for vectors and for dyadic families -/

/-- **A common excluded pattern** (the common excluded pattern, first assertion), for vectors. -/
public theorem commonPattern : CommonPatternStatement := by
  intro n _ α _ V ε j₀ hone hV
  exact twoCoordinateExclusions_of_common (TuplesExclude V)
    (fun _ _ hPQ => tuplesExclude_comm.1 hPQ) hone hV

/-- **A common excluded pattern** (the common excluded pattern), for a family of dyadic rectangles:
the common exclusion gives the two exclusions of the incomparable vectors with two distinguished coordinates with `i = j₀`,
`j = j₀ + 1`. -/
public theorem familyTwoCoordinateExclusions_of_familyCommonExclusion
    {d : Fin (n + 1) → ℕ} {E : Set (Rectangle d)} {ε : Fin n → Bool} {j₀ : Fin n}
    (hone : OneDifferentSign ε j₀) (hE : FamilyCommonExclusion E ε) :
    FamilyTwoCoordinateExclusions E j₀.castSucc j₀.succ :=
  twoCoordinateExclusions_of_common (FamilyExcludes E)
    (fun _ _ hPQ => familyExcludes_comm.1 hPQ) hone hE

/-! ## The counting consequences -/

/-- **Consequence of the common excluded pattern for vectors**: with `m = n + 1 ≥ 4`, every
incomparable `𝒜 ⊆ V ⊆ {0, …, T}^m` satisfies `|𝒜| ≲_m (1 + T)^{m - 5/2}`, by
the incomparable vectors with two distinguished coordinates with `i = j₀`, `j = j₀ + 1`. -/
public theorem commonPatternCount : CommonPatternCountStatement := by
  intro n hn
  obtain ⟨C, hC, hcount⟩ := soriaCount (n + 1) (by omega)
  refine ⟨C, hC, fun T ε j₀ hone V hV A hAV hA => ?_⟩
  exact hcount T j₀.castSucc j₀.succ Fin.castSucc_lt_succ.ne V
    (commonPattern n hn (Fin (T + 1)) V ε j₀ hone hV) A hAV hA

/-- **Consequence of the common excluded pattern for families**: with `m = n + 1 ≥ 4`, every family
`ℰ` of rectangles of a product of dyadic grids with the common exclusion satisfies
`W_ℰ(T) ≲_m (1 + T)^{m - 5/2}`, by the last assertion of the incomparable vectors with two distinguished coordinates, where the label
vectors inherit the exclusions of `ℰ` (monotonicity of the labels under containment). -/
public theorem commonPatternWidth : CommonPatternWidthStatement := by
  intro n hn
  obtain ⟨C, hC, hcount⟩ := soriaWidthCount (n + 1) (by omega)
  refine ⟨C, hC, fun d D E hE ε j₀ hone hEx T => ?_⟩
  exact hcount d D E hE j₀.castSucc j₀.succ Fin.castSucc_lt_succ.ne
    (familyTwoCoordinateExclusions_of_familyCommonExclusion hone hEx) T

end Zygmund.SuccessiveMonotonicity
