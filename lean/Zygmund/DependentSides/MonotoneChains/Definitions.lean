module

public import Zygmund.DyadicFamilies.Containment

/-!
# Dyadic sign classes, patterns, and coordinate shattering

Containment patterns on linearly ordered tuples and dyadic rectangle families.

A pattern on a coordinate subset `S ⊆ Fin m` is a partition `P₊ ⊔ P₋ = S`, assigning
`+` on `P₊` and `-` on `P₋`. It is *mixed* when both parts are nonempty.

* For tuples `u, v : Fin m → α` in a linear order, the sign in coordinate `i` is `+`
  when `u i < v i`, `-` when `v i < u i`, and `0` when `u i = v i`.
* For intersecting dyadic rectangles `I, J : Rectangle d`, the sign in coordinate `i`
  is `factorSign I J i`: `+` when `Iⁱ ⊊ Jⁱ`, `-` when `Jⁱ ⊊ Iⁱ`, and `0` otherwise.

The definitions here treat both tuples and dyadic rectangle families, covering:

1. weak incomparability with signs `(P₊, P₋)` including both unmixed boundary cases
   (`P₊ = ∅` or `P₋ = ∅`) as well as mixed sign partitions;
2. at most `r` sign changes in a coordinate order `o` (and for `r = 1`, its equivalence
   with excluding `(+, -, +)` on every increasing triple of `o`, for arbitrary length);
3. coordinate shattering and its equivalence with `ExcludesOnSubsets`;
4. preservation of exclusions, sign-change bounds, and non-shattering under coordinatewise
   nondecreasing maps, restriction to subfamilies, and passage from scale tuples to
   `scaleRectangles D Γ`.

-/

namespace Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies

@[expose] public section

/-! ## Patterns and coordinate orders -/

/-- A pattern `(Ppos, Pneg)` on `S ⊆ Fin m` partitions `S` into its `+` and `-` sets:
`Ppos ⊔ Pneg = S`. -/
def IsPatternOn {m : ℕ} (S Ppos Pneg : Finset (Fin m)) : Prop :=
  Disjoint Ppos Pneg ∧ Ppos ∪ Pneg = S

/-- A pattern `(Ppos, Pneg)` is *mixed* when both sign sets are nonempty. -/
def IsMixedPattern {m : ℕ} (Ppos Pneg : Finset (Fin m)) : Prop :=
  Ppos.Nonempty ∧ Pneg.Nonempty

/-- The `SignType` encoding of a pattern with `+` on `Ppos` and `-` off `Ppos`. -/
def patternSign {m : ℕ} (Ppos : Finset (Fin m)) (i : Fin m) : SignType :=
  if i ∈ Ppos then 1 else -1

/-- A complete ordering (permutation) of the `m` coordinates. -/
def IsCoordOrder {m : ℕ} (o : List (Fin m)) : Prop :=
  o.Nodup ∧ ∀ i : Fin m, i ∈ o

/-- The three-parameter coordinate order `(1, 3, 2)` in `Fin 3`. -/
def threeCoordOrder : List (Fin 3) := [0, 2, 1]

/-! ## Tuple-level containment conditions -/

/-- A set of tuples `U` realizes `(Ppos, Pneg)` if some ordered pair `u, v ∈ U` satisfies
`u i < v i` on `Ppos` and `v i < u i` on `Pneg`. -/
def TuplesRealize {m : ℕ} {α : Type*} [LinearOrder α] (U : Set (Fin m → α))
    (Ppos Pneg : Finset (Fin m)) : Prop :=
  ∃ u ∈ U, ∃ v ∈ U, (∀ i ∈ Ppos, u i < v i) ∧ (∀ i ∈ Pneg, v i < u i)

/-- A set of tuples `U` excludes `(Ppos, Pneg)` if it does not realize it. -/
def TuplesExclude {m : ℕ} {α : Type*} [LinearOrder α] (U : Set (Fin m → α))
    (Ppos Pneg : Finset (Fin m)) : Prop :=
  ¬ TuplesRealize U Ppos Pneg

/-- `U` shatters a coordinate set `S` if it realizes every pattern `(Ppos, Pneg)` on `S`. -/
def TuplesShatter {m : ℕ} {α : Type*} [LinearOrder α] (U : Set (Fin m → α))
    (S : Finset (Fin m)) : Prop :=
  ∀ Ppos Pneg : Finset (Fin m), IsPatternOn S Ppos Pneg → TuplesRealize U Ppos Pneg

/-- `U` shatters no set of `n` coordinates. -/
def TuplesShatterNo {m : ℕ} {α : Type*} [LinearOrder α] (U : Set (Fin m → α))
    (n : ℕ) : Prop :=
  ∀ S : Finset (Fin m), S.card = n → ¬ TuplesShatter U S

/-- `U` has at most `r` sign changes in the coordinate order `o`: for every `u, v ∈ U`,
the list of comparison signs along `o` has at most `r` sign variations after zeros are
omitted. -/
def TuplesAtMostSignChanges {m : ℕ} {α : Type*} [LinearOrder α] (U : Set (Fin m → α))
    (o : List (Fin m)) (r : ℕ) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, (o.map fun i => cmpSign (u i) (v i)).signVariations ≤ r

/-- `U` excludes `(+, -, +)` on every increasing triple of positions in the order `o`. -/
def TuplesExcludeAlternatingTriples {m : ℕ} {α : Type*} [LinearOrder α]
    (U : Set (Fin m → α)) (o : List (Fin m)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ∀ (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < o.length),
    ¬ (u o[a] < v o[a] ∧ v o[b] < u o[b] ∧ u o[c] < v o[c])

/-! ## Dyadic family classes (the dyadic containment conditions) -/

/-- A family `E` realizes `(Ppos, Pneg)` if some ordered intersecting pair `I, J ∈ E` satisfies
`Iⁱ ⊊ Jⁱ` on `Ppos` and `Jⁱ ⊊ Iⁱ` on `Pneg`. -/
def FamilyRealizes {m : ℕ} {d : Fin m → ℕ} (E : Set (Rectangle d))
    (Ppos Pneg : Finset (Fin m)) : Prop :=
  ∃ I ∈ E, ∃ J ∈ E, RectanglesIntersect I J ∧
    (∀ i ∈ Ppos, FactorSSubset I J i) ∧ (∀ i ∈ Pneg, FactorSSubset J I i)

/-- A family `E` excludes `(Ppos, Pneg)` if it does not realize it. -/
def FamilyExcludes {m : ℕ} {d : Fin m → ℕ} (E : Set (Rectangle d))
    (Ppos Pneg : Finset (Fin m)) : Prop :=
  ¬ FamilyRealizes E Ppos Pneg

/-- Weak incomparability with signs `(Ppos, Pneg)` (the dyadic containment conditions (2)):
`Ppos ⊔ Pneg = Finset.univ` and `E` excludes `(Ppos, Pneg)`. Includes both unmixed boundary cases
(`Ppos = ∅` or `Pneg = ∅`) as well as mixed partitions. -/
def WeaklyIncomparableWithSigns {m : ℕ} {d : Fin m → ℕ} (E : Set (Rectangle d))
    (Ppos Pneg : Finset (Fin m)) : Prop :=
  IsPatternOn Finset.univ Ppos Pneg ∧ FamilyExcludes E Ppos Pneg

/-- Weak incomparability with mixed signs (the dyadic containment conditions (2)): `E` is weakly
incomparable with some partition `(Ppos, Pneg)` in which both sets are nonempty. -/
def WeaklyIncomparableWithMixedSigns {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) : Prop :=
  ∃ Ppos Pneg : Finset (Fin m), IsMixedPattern Ppos Pneg ∧ WeaklyIncomparableWithSigns E Ppos Pneg

/-- `E` has at most `r` sign changes in the coordinate order `o` (the dyadic containment conditions (3)
is the case `r = 1`). -/
def FamilyAtMostSignChanges {m : ℕ} {d : Fin m → ℕ} (E : Set (Rectangle d))
    (o : List (Fin m)) (r : ℕ) : Prop :=
  ∀ I ∈ E, ∀ J ∈ E, RectanglesIntersect I J →
    (o.map (factorSign I J)).signVariations ≤ r

/-- `E` shatters a coordinate set `S` (the dyadic containment conditions (4)) if it realizes every
pattern `(Ppos, Pneg)` on `S`. -/
def FamilyShatters {m : ℕ} {d : Fin m → ℕ} (E : Set (Rectangle d))
    (S : Finset (Fin m)) : Prop :=
  ∀ Ppos Pneg : Finset (Fin m), IsPatternOn S Ppos Pneg → FamilyRealizes E Ppos Pneg

/-- `E` shatters no set of `n` coordinates (the dyadic containment conditions (4)). -/
def FamilyShattersNo {m : ℕ} {d : Fin m → ℕ} (E : Set (Rectangle d)) (n : ℕ) : Prop :=
  ∀ S : Finset (Fin m), S.card = n → ¬ FamilyShatters E S

end

/-! ## Pattern symmetry, monotonicity preservation, and sign variations -/

/-- Reversing the parts of a pattern preserves the partition condition. -/
public theorem isPatternOn_comm {m : ℕ} {S Ppos Pneg : Finset (Fin m)} :
    IsPatternOn S Ppos Pneg ↔ IsPatternOn S Pneg Ppos := by
  simp only [IsPatternOn, disjoint_comm, Finset.union_comm]

/-- Interchanging the ordered pair `(u, v)` reverses all signs. -/
public theorem tuplesRealize_comm {m : ℕ} {α : Type*} [LinearOrder α]
    {U : Set (Fin m → α)} {Ppos Pneg : Finset (Fin m)} :
    TuplesRealize U Ppos Pneg ↔ TuplesRealize U Pneg Ppos := by
  constructor <;> rintro ⟨u, hu, v, hv, h1, h2⟩ <;> exact ⟨v, hv, u, hu, h2, h1⟩

/-- A pattern and its reverse are excluded together on tuples. -/
public theorem tuplesExclude_comm {m : ℕ} {α : Type*} [LinearOrder α]
    {U : Set (Fin m → α)} {Ppos Pneg : Finset (Fin m)} :
    TuplesExclude U Ppos Pneg ↔ TuplesExclude U Pneg Ppos := by
  exact not_congr tuplesRealize_comm

/-- Tuple pattern exclusions pass to subsets. -/
public theorem tuplesExclude_mono {m : ℕ} {α : Type*} [LinearOrder α]
    {U V : Set (Fin m → α)} {Ppos Pneg : Finset (Fin m)} (hVU : V ⊆ U)
    (hU : TuplesExclude U Ppos Pneg) : TuplesExclude V Ppos Pneg := by
  rintro ⟨u, hu, v, hv, h1, h2⟩
  exact hU ⟨u, hVU hu, v, hVU hv, h1, h2⟩

/-- Coordinatewise nondecreasing maps preserve every excluded pattern on tuples
(used for both rounding side lengths and monotone cube labellings). -/
public theorem tuplesExclude_image_monotone {m : ℕ} {α β : Type*}
    [LinearOrder α] [LinearOrder β] {U : Set (Fin m → α)} {g : Fin m → α → β}
    {Ppos Pneg : Finset (Fin m)} (hg : ∀ i, Monotone (g i))
    (hU : TuplesExclude U Ppos Pneg) :
    TuplesExclude ((fun u i => g i (u i)) '' U) Ppos Pneg := by
  rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, h1, h2⟩
  exact hU ⟨u, hu, v, hv,
    fun i hi => lt_of_not_ge fun hle => not_lt_of_ge (hg i hle) (h1 i hi),
    fun i hi => lt_of_not_ge fun hle => not_lt_of_ge (hg i hle) (h2 i hi)⟩

/-- Non-shattering of tuple sets passes to subsets. -/
public theorem tuplesShatterNo_mono {m : ℕ} {α : Type*} [LinearOrder α]
    {U V : Set (Fin m → α)} {n : ℕ} (hVU : V ⊆ U) (hU : TuplesShatterNo U n) :
    TuplesShatterNo V n := by
  intro S hS hsh
  exact hU S hS fun Ppos Pneg hP => by
    obtain ⟨u, hu, v, hv, h1, h2⟩ := hsh Ppos Pneg hP
    exact ⟨u, hVU hu, v, hVU hv, h1, h2⟩

/-- Coordinatewise nondecreasing maps preserve non-shattering of tuple sets. -/
public theorem tuplesShatterNo_image_monotone {m : ℕ} {α β : Type*}
    [LinearOrder α] [LinearOrder β] {U : Set (Fin m → α)} {g : Fin m → α → β} {n : ℕ}
    (hg : ∀ i, Monotone (g i)) (hU : TuplesShatterNo U n) :
    TuplesShatterNo ((fun u i => g i (u i)) '' U) n := by
  intro S hS hsh
  exact hU S hS fun Ppos Pneg hP => by
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, h1, h2⟩ := hsh Ppos Pneg hP
    exact ⟨u, hu, v, hv,
      fun i hi => lt_of_not_ge fun hle => not_lt_of_ge (hg i hle) (h1 i hi),
      fun i hi => lt_of_not_ge fun hle => not_lt_of_ge (hg i hle) (h2 i hi)⟩

/-- Replacing selected entries of a sign list by `0` cannot increase its sign variations. -/
public theorem signVariations_le_of_zero_or_eq {l₁ l₂ : List SignType}
    (h : List.Forall₂ (fun x y : SignType => x = 0 ∨ x = y) l₁ l₂) :
    l₁.signVariations ≤ l₂.signVariations := by
  have hfilt : ∀ l : List SignType,
      (l.filter (fun z : SignType => decide (z ≠ 0))).signVariations = l.signVariations ∧
      ∀ a : SignType, a ≠ 0 →
        (a :: l.filter (fun z : SignType => decide (z ≠ 0))).signVariations = (a :: l).signVariations := by
    intro l
    induction l with
    | nil => exact ⟨rfl, fun _ _ => rfl⟩
    | cons x tl ih =>
      rcases eq_or_ne x 0 with rfl | hx
      · have hf : (0 :: tl).filter (fun z : SignType => decide (z ≠ 0)) =
            tl.filter (fun z : SignType => decide (z ≠ 0)) := by simp
        rw [hf]
        exact ⟨by rw [ih.1, List.signVariations_zero_cons],
          fun a ha => by rw [ih.2 a ha, List.signVariations_cons_zero_cons]⟩
      · have hf : (x :: tl).filter (fun z : SignType => decide (z ≠ 0)) =
            x :: tl.filter (fun z : SignType => decide (z ≠ 0)) := by simp [hx]
        rw [hf]
        refine ⟨ih.2 x hx, fun a ha => ?_⟩
        rw [List.signVariations_cons_cons_of_ne_zero _ ha hx,
          List.signVariations_cons_cons_of_ne_zero _ ha hx, ih.2 x hx]
  have hsub : ∀ {a b : List SignType},
      List.Forall₂ (fun x y : SignType => x = 0 ∨ x = y) a b →
      List.Sublist (a.filter (fun z : SignType => decide (z ≠ 0))) b := by
    intro a b hab
    induction hab with
    | nil => exact List.Sublist.slnil
    | @cons x y a b hxy _ ih =>
      rcases eq_or_ne x 0 with rfl | hx
      · simpa using List.Sublist.cons y ih
      · have hxe : x = y := hxy.resolve_left hx
        subst hxe
        simpa [hx] using List.Sublist.cons_cons x ih
  rw [← (hfilt l₁).1]
  exact (signVariations_le_of_sublist (hsub h)).1

/-- Sign-variation bounds on tuples pass to subsets. -/
public theorem tuplesAtMostSignChanges_mono {m : ℕ} {α : Type*} [LinearOrder α]
    {U V : Set (Fin m → α)} {o : List (Fin m)} {r : ℕ} (hVU : V ⊆ U)
    (hU : TuplesAtMostSignChanges U o r) : TuplesAtMostSignChanges V o r := by
  intro u hu v hv
  exact hU u (hVU hu) v (hVU hv)

/-- Coordinatewise nondecreasing maps preserve sign-variation bounds on tuples. -/
public theorem tuplesAtMostSignChanges_image_monotone {m : ℕ} {α β : Type*}
    [LinearOrder α] [LinearOrder β] {U : Set (Fin m → α)} {g : Fin m → α → β}
    {o : List (Fin m)} {r : ℕ} (hg : ∀ i, Monotone (g i))
    (hU : TuplesAtMostSignChanges U o r) :
    TuplesAtMostSignChanges ((fun u i => g i (u i)) '' U) o r := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have hrel : List.Forall₂ (fun x y : SignType => x = 0 ∨ x = y)
      (o.map fun i => cmpSign (g i (u i)) (g i (v i)))
      (o.map fun i => cmpSign (u i) (v i)) := by
    clear hU
    induction o with
    | nil => exact List.Forall₂.nil
    | cons i tl ih =>
      refine List.Forall₂.cons ?_ ih
      dsimp only
      rcases lt_trichotomy (g i (u i)) (g i (v i)) with hlt | heq | hgt
      · right
        have hlt' : u i < v i := lt_of_not_ge fun hle => not_lt_of_ge (hg i hle) hlt
        rw [cmpSign_eq_one_iff.2 hlt, cmpSign_eq_one_iff.2 hlt']
      · left
        simp [cmpSign, heq]
      · right
        have hgt' : v i < u i := lt_of_not_ge fun hle => not_lt_of_ge (hg i hle) hgt
        rw [cmpSign_eq_neg_one_iff.2 hgt, cmpSign_eq_neg_one_iff.2 hgt']
  exact (signVariations_le_of_zero_or_eq hrel).trans (hU u hu v hv)

/-- A sign list has at most one sign variation if and only if it contains no alternating
nonzero triple `(s, -s, s)` at increasing positions. -/
public theorem signVariations_le_one_iff_no_alternating_triple (l : List SignType) :
    l.signVariations ≤ 1 ↔
      ∀ (a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < l.length),
        ¬ (l[a] ≠ 0 ∧ l[b] = -l[a] ∧ l[c] = l[a]) := by
  constructor
  · intro hle a b c hab hbc hc ⟨h1, h2, h3⟩
    let p : Fin 3 → Fin l.length := ![⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, hc⟩]
    have hp : StrictMono p := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i <;> simp [p, Fin.lt_def] <;> omega
    have hsub := ofFn_get_sublist l p hp
    have hlist : List.ofFn (fun j => l.get (p j)) = [l[a], -l[a], l[a]] := by
      simp [List.ofFn_succ, p, h2, h3]
    have hv := (signVariations_le_of_sublist hsub).1
    rw [hlist] at hv
    have h2' : ([l[a], -l[a], l[a]] : List SignType).signVariations = 2 := by
      generalize l[a] = s at h1
      revert h1
      cases s <;> decide
    omega
  · intro hno
    have step1 : ∀ (l : List SignType) (s : SignType), s ≠ 0 → 1 ≤ (s :: l).signVariations →
        ∃ i : ℕ, ∃ hi : i < l.length, l[i] = -s := by
      intro l
      induction l with
      | nil =>
        intro s _ h
        simp at h
      | cons x tl ih =>
        intro s hs h
        rcases eq_or_ne x 0 with rfl | hx
        · rw [List.signVariations_cons_zero_cons] at h
          obtain ⟨i, hi, hval⟩ := ih s hs h
          exact ⟨i + 1, by simp; omega, by simpa using hval⟩
        · by_cases hxs : x = -s
          · exact ⟨0, by simp, by simpa using hxs⟩
          · have heq : x = s := by
              revert hs hx hxs
              cases s <;> cases x <;> decide
            subst heq
            rw [List.signVariations_cons_cons_of_ne_zero _ hs hs] at h
            simp only [↓reduceIte] at h
            obtain ⟨i, hi, hval⟩ := ih x hs h
            exact ⟨i + 1, by simp; omega, by simpa using hval⟩
    have step2 : ∀ (l : List SignType) (s : SignType), s ≠ 0 → 2 ≤ (s :: l).signVariations →
        ∃ j k : ℕ, ∃ (hjk : j < k) (hk : k < l.length),
          l[j]'(hjk.trans hk) = -s ∧ l[k] = s := by
      intro l
      induction l with
      | nil =>
        intro s _ h
        simp at h
      | cons x tl ih =>
        intro s hs h
        rcases eq_or_ne x 0 with rfl | hx
        · rw [List.signVariations_cons_zero_cons] at h
          obtain ⟨j, k, hjk, hk, hjv, hkv⟩ := ih s hs h
          exact ⟨j + 1, k + 1, by omega, by simp; omega, by simpa using hjv, by simpa using hkv⟩
        · by_cases hxs : x = -s
          · subst hxs
            rw [List.signVariations_cons_cons_of_ne_zero _ hs hx] at h
            have hne : SignType.sign s ≠ SignType.sign (-s) := by
              revert hs
              cases s <;> decide
            simp only [hne, ↓reduceIte] at h
            obtain ⟨i, hi, hval⟩ := step1 tl (-s) hx (by omega)
            have hneg : -(-s) = s := by cases s <;> decide
            rw [hneg] at hval
            exact ⟨0, i + 1, by omega, by simp; omega, by simp, by simpa using hval⟩
          · have heq : x = s := by
              revert hs hx hxs
              cases s <;> cases x <;> decide
            subst heq
            rw [List.signVariations_cons_cons_of_ne_zero _ hs hs] at h
            simp only [↓reduceIte] at h
            obtain ⟨j, k, hjk, hk, hjv, hkv⟩ := ih x hs h
            exact ⟨j + 1, k + 1, by omega, by simp; omega, by simpa using hjv, by simpa using hkv⟩
    have step3 : ∀ (l : List SignType), 2 ≤ l.signVariations →
        ∃ a b c : ℕ, ∃ (hab : a < b) (hbc : b < c) (hc : c < l.length),
          l[a]'(hab.trans (hbc.trans hc)) ≠ 0 ∧
          l[b]'(hbc.trans hc) = -l[a]'(hab.trans (hbc.trans hc)) ∧
          l[c] = l[a]'(hab.trans (hbc.trans hc)) := by
      intro l
      induction l with
      | nil =>
        intro h
        simp at h
      | cons s tl ih =>
        intro h
        rcases eq_or_ne s 0 with rfl | hs
        · rw [List.signVariations_zero_cons] at h
          obtain ⟨a, b, c, hab, hbc, hc, h1, h2, h3⟩ := ih h
          exact ⟨a + 1, b + 1, c + 1, by omega, by omega, by simp; omega,
            by simpa using h1, by simpa using h2, by simpa using h3⟩
        · obtain ⟨j, k, hjk, hk, hjv, hkv⟩ := step2 tl s hs h
          exact ⟨0, j + 1, k + 1, by omega, by omega, by simp; omega,
            by simpa using hs, by simpa using hjv, by simpa using hkv⟩
    by_contra hlt
    obtain ⟨a, b, c, hab, hbc, hc, h1, h2, h3⟩ := step3 l (by omega)
    exact hno a b c hab hbc hc ⟨h1, h2, h3⟩

/-- For tuples, having at most one sign change in an order `o` is equivalent to excluding
`(+, -, +)` on every increasing triple of positions in `o`. -/
public theorem tuplesAtMostSignChanges_one_iff_excludesAlternatingTriples {m : ℕ}
    {α : Type*} [LinearOrder α] {U : Set (Fin m → α)} {o : List (Fin m)} :
    TuplesAtMostSignChanges U o 1 ↔ TuplesExcludeAlternatingTriples U o := by
  constructor
  · intro h u hu v hv a b c hab hbc hc ⟨h1, h2, h3⟩
    have hno := (signVariations_le_one_iff_no_alternating_triple _).1 (h u hu v hv)
    refine hno a b c hab hbc (by simpa using hc) ?_
    simp only [List.getElem_map, cmpSign_eq_one_iff.2 h1, cmpSign_eq_neg_one_iff.2 h2,
      cmpSign_eq_one_iff.2 h3]
    decide
  · intro h u hu v hv
    rw [signVariations_le_one_iff_no_alternating_triple]
    intro a b c hab hbc hc ⟨h1, h2, h3⟩
    simp only [List.length_map, List.getElem_map] at hc h1 h2 h3
    have hs : cmpSign (u o[a]) (v o[a]) = 1 ∨ cmpSign (u o[a]) (v o[a]) = -1 := by
      generalize cmpSign (u o[a]) (v o[a]) = s at h1
      revert h1
      cases s <;> decide
    rcases hs with ha | ha
    · rw [ha] at h2 h3
      exact h u hu v hv a b c hab hbc hc
        ⟨cmpSign_eq_one_iff.1 ha, cmpSign_eq_neg_one_iff.1 h2, cmpSign_eq_one_iff.1 h3⟩
    · rw [ha] at h2 h3
      have h2' : cmpSign (u o[b]) (v o[b]) = 1 := by rw [h2]; decide
      exact h v hv u hu a b c hab hbc hc
        ⟨cmpSign_eq_neg_one_iff.1 ha, cmpSign_eq_one_iff.1 h2', cmpSign_eq_neg_one_iff.1 h3⟩

/-- At most `r` sign changes in a coordinate order `o` prevent shattering any `r + 2`
coordinates on tuples (since the alternating pattern on `r + 2` ordered coordinates has
`r + 1` sign changes). -/
public theorem tuplesShatterNo_of_atMostSignChanges {m : ℕ} {α : Type*} [LinearOrder α]
    {U : Set (Fin m → α)} {o : List (Fin m)} {r : ℕ} (ho : IsCoordOrder o)
    (hU : TuplesAtMostSignChanges U o r) : TuplesShatterNo U (r + 2) := by
  classical
  intro S hS hsh
  have hinj : Function.Injective o.get := List.nodup_iff_injective_get.1 ho.1
  have hsurj : Function.Surjective o.get := fun i => List.mem_iff_get.1 (ho.2 i)
  let e := Equiv.ofBijective o.get ⟨hinj, hsurj⟩
  let B : Finset (Fin o.length) := S.map e.symm.toEmbedding
  have hB : B.card = r + 2 := by simp [B, hS]
  let p := B.orderEmbOfFin hB
  let Ppos : Finset (Fin m) :=
    (Finset.univ.filter fun j : Fin (r + 2) => ¬ Odd (j : ℕ)).image fun j => o.get (p j)
  let Pneg : Finset (Fin m) :=
    (Finset.univ.filter fun j : Fin (r + 2) => Odd (j : ℕ)).image fun j => o.get (p j)
  have hP : IsPatternOn S Ppos Pneg := by
    refine ⟨Finset.disjoint_left.2 fun i h1 h2 => ?_, ?_⟩
    · simp only [Ppos, Pneg, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨j₁, hj₁, rfl⟩ := h1
      obtain ⟨j₂, hj₂, heq⟩ := h2
      have : j₂ = j₁ := p.injective (hinj heq)
      subst this
      exact hj₁ hj₂
    · ext i
      simp only [Ppos, Pneg, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩)
        · have hmem : p j ∈ B := B.orderEmbOfFin_mem hB j
          simp only [B, Finset.mem_map_equiv, Equiv.symm_symm] at hmem
          exact hmem
        · have hmem : p j ∈ B := B.orderEmbOfFin_mem hB j
          simp only [B, Finset.mem_map_equiv, Equiv.symm_symm] at hmem
          exact hmem
      · intro hi
        have hmem : e.symm i ∈ (B : Set (Fin o.length)) :=
          Finset.mem_coe.2 (Finset.mem_map_of_mem _ hi)
        rw [← Finset.range_orderEmbOfFin B hB] at hmem
        obtain ⟨j, hj⟩ := hmem
        have hget : o.get (p j) = i := by
          show e (p j) = i
          rw [hj]
          exact e.apply_symm_apply i
        by_cases hodd : Odd (j : ℕ)
        · exact Or.inr ⟨j, hodd, hget⟩
        · exact Or.inl ⟨j, hodd, hget⟩
  obtain ⟨u, hu, v, hv, hpos, hneg⟩ := hsh Ppos Pneg hP
  have hsign : ∀ j : Fin (r + 2),
      cmpSign (u (o.get (p j))) (v (o.get (p j))) = if Odd (j : ℕ) then -1 else 1 := by
    intro j
    by_cases hodd : Odd (j : ℕ)
    · simp only [hodd, ↓reduceIte]
      have hj : o.get (p j) ∈ Pneg :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, hodd⟩)
      exact cmpSign_eq_neg_one_iff.2 (hneg _ hj)
    · simp only [hodd, ↓reduceIte]
      have hj : o.get (p j) ∈ Ppos :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ j, hodd⟩)
      exact cmpSign_eq_one_iff.2 (hpos _ hj)
  have hsub := (ofFn_get_sublist o p p.strictMono).map (fun i => cmpSign (u i) (v i))
  rw [List.map_ofFn] at hsub
  have hv' := (signVariations_le_of_sublist hsub).1
  rw [signVariations_ofFn_alternating (r + 1) _
    (by simp only [Function.comp_apply, hsign]; split_ifs <;> decide) fun i => ?_] at hv'
  · have := hU u hu v hv
    omega
  · simp only [Function.comp_apply, hsign, Fin.val_succ, Fin.val_castSucc, Nat.odd_add_one]
    by_cases h : Odd (i : ℕ) <;> simp [h]

/-! ## Dyadic family classes and characterizations (the dyadic containment conditions) -/

/-- Interchanging `I, J` reverses all coordinate signs. -/
public theorem familyRealizes_comm {m : ℕ} {d : Fin m → ℕ} {E : Set (Rectangle d)}
    {Ppos Pneg : Finset (Fin m)} : FamilyRealizes E Ppos Pneg ↔ FamilyRealizes E Pneg Ppos := by
  constructor <;> rintro ⟨I, hI, J, hJ, hIJ, h1, h2⟩ <;> exact ⟨J, hJ, I, hI, hIJ.symm, h2, h1⟩

/-- A pattern and its reverse are excluded together on dyadic families. -/
public theorem familyExcludes_comm {m : ℕ} {d : Fin m → ℕ} {E : Set (Rectangle d)}
    {Ppos Pneg : Finset (Fin m)} : FamilyExcludes E Ppos Pneg ↔ FamilyExcludes E Pneg Ppos := by
  exact not_congr familyRealizes_comm

/-- Identification of `FamilyExcludes` on a partition `(Ppos, Pneg)` of `S` with
`ExcludesPattern` from `DyadicClasses`. -/
public theorem familyExcludes_iff_excludesPattern {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} {S Ppos Pneg : Finset (Fin m)} (hP : IsPatternOn S Ppos Pneg) :
    FamilyExcludes E Ppos Pneg ↔ ExcludesPattern E S (patternSign Ppos) := by
  constructor
  · intro h I hI J hJ hIJ hall
    refine h ⟨I, hI, J, hJ, hIJ, fun i hi => ?_, fun i hi => ?_⟩
    · have hiS : i ∈ S := hP.2 ▸ Finset.mem_union_left Pneg hi
      have h1 := hall i hiS
      simp only [patternSign, hi, ↓reduceIte] at h1
      exact factorSSubset_iff.2 (factorSign_eq_one_iff.1 h1)
    · have hiS : i ∈ S := hP.2 ▸ Finset.mem_union_right Ppos hi
      have hnot : i ∉ Ppos := Finset.disjoint_right.1 hP.1 hi
      have h1 := hall i hiS
      simp only [patternSign, hnot, ↓reduceIte] at h1
      exact factorSSubset_iff.2 (factorSign_eq_neg_one_iff.1 h1)
  · rintro h ⟨I, hI, J, hJ, hIJ, h1, h2⟩
    refine h I hI J hJ hIJ fun i hiS => ?_
    rw [← hP.2, Finset.mem_union] at hiS
    rcases hiS with hi | hi
    · simp only [patternSign, hi, ↓reduceIte]
      exact factorSign_eq_one_iff.2 (factorSSubset_iff.1 (h1 i hi))
    · have hnot : i ∉ Ppos := Finset.disjoint_right.1 hP.1 hi
      simp only [patternSign, hnot, ↓reduceIte]
      exact factorSign_eq_neg_one_iff.2 (factorSSubset_iff.1 (h2 i hi))

/-- Direct formulation of the order with the prescribed signs: when `Ppos ⊔ Pneg = Finset.univ`, strict nesting
in every coordinate automatically forces intersection. -/
public theorem weaklyIncomparableWithSigns_iff {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} {Ppos Pneg : Finset (Fin m)} :
    WeaklyIncomparableWithSigns E Ppos Pneg ↔
      IsPatternOn Finset.univ Ppos Pneg ∧
        ∀ I ∈ E, ∀ J ∈ E,
          ¬ ((∀ i ∈ Ppos, FactorSSubset I J i) ∧ ∀ i ∈ Pneg, FactorSSubset J I i) := by
  unfold WeaklyIncomparableWithSigns
  refine and_congr_right fun hP => ?_
  constructor
  · rintro h I hI J hJ ⟨h1, h2⟩
    refine h ⟨I, hI, J, hJ, rectanglesIntersect_of_le_or_le fun i => ?_, h1, h2⟩
    have hi : i ∈ Ppos ∪ Pneg := hP.2.symm ▸ Finset.mem_univ i
    rcases Finset.mem_union.1 hi with hi | hi
    · exact Or.inl (factorSSubset_iff.1 (h1 i hi)).le
    · exact Or.inr (factorSSubset_iff.1 (h2 i hi)).le
  · rintro h ⟨I, hI, J, hJ, _, h1, h2⟩
    exact h I hI J hJ ⟨h1, h2⟩

/-- Exchanging `Ppos` and `Pneg` in weak incomparability with signs. -/
public theorem weaklyIncomparableWithSigns_comm {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} {Ppos Pneg : Finset (Fin m)} :
    WeaklyIncomparableWithSigns E Ppos Pneg ↔ WeaklyIncomparableWithSigns E Pneg Ppos := by
  exact and_congr isPatternOn_comm familyExcludes_comm

/-- Boundary case `P₋ = ∅`: weak incomparability with signs `(Finset.univ, ∅)` is
ordinary weak incomparability. -/
public theorem weaklyIncomparableWithSigns_univ_empty_iff {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) :
    WeaklyIncomparableWithSigns E Finset.univ ∅ ↔ WeaklyIncomparable E := by
  have hP : IsPatternOn (Finset.univ : Finset (Fin m)) Finset.univ ∅ := by
    simp [IsPatternOn]
  have hsig : patternSign (Finset.univ : Finset (Fin m)) = fun _ => 1 := by
    funext i
    simp [patternSign]
  rw [WeaklyIncomparableWithSigns, familyExcludes_iff_excludesPattern hP,
    weaklyIncomparableIffExcludes m d E, hsig]
  exact and_iff_right hP

/-- Boundary case `P₊ = ∅`: weak incomparability with signs `(∅, Finset.univ)` is
ordinary weak incomparability. -/
public theorem weaklyIncomparableWithSigns_empty_univ_iff {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) :
    WeaklyIncomparableWithSigns E ∅ Finset.univ ↔ WeaklyIncomparable E := by
  rw [weaklyIncomparableWithSigns_comm]
  exact weaklyIncomparableWithSigns_univ_empty_iff E

/-- Equivalence with `SignedWeaklyIncomparable` for mixed signs. -/
public theorem signedWeaklyIncomparable_iff_mixed {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) (P : Finset (Fin m)) :
    SignedWeaklyIncomparable E P ↔
      IsMixedPattern P Pᶜ ∧ WeaklyIncomparableWithSigns E P Pᶜ := by
  have hP : IsPatternOn (Finset.univ : Finset (Fin m)) P Pᶜ :=
    ⟨disjoint_compl_right, by ext i; simp⟩
  have hsig : (fun i : Fin m => if i ∈ P then (1 : SignType) else -1) = patternSign P := rfl
  rw [signedIffExcludes m d E P, WeaklyIncomparableWithSigns,
    familyExcludes_iff_excludesPattern hP, hsig]
  simp [IsMixedPattern, hP, and_assoc]

/-- Incomparability implies ordinary weak incomparability (the unmixed boundary case). -/
public theorem weaklyIncomparableWithSigns_of_incomparable {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} (hm : 0 < m) (hE : Incomparable E) :
    WeaklyIncomparableWithSigns E Finset.univ ∅ := by
  exact (weaklyIncomparableWithSigns_univ_empty_iff E).2
    (incomparableWeaklyIncomparable m d E hm hE)

/-- The dyadic containment conditions (3) equivalence for arbitrary length: having at most one sign change in
an order `o` is equivalent to excluding `(+, -, +)` on every increasing triple of `o`. -/
public theorem familyAtMostSignChanges_one_iff_excludesAlternatingTriples {m : ℕ}
    {d : Fin m → ℕ} {E : Set (Rectangle d)} {o : List (Fin m)} (ho : o.Nodup) :
    FamilyAtMostSignChanges E o 1 ↔ ExcludesAlternatingTriples E o := by
  constructor
  · exact excludesAlternatingTriples_of_signVariations ho
  · intro hE I hI J hJ hIJ
    rw [signVariations_le_one_iff_no_alternating_triple]
    intro a b c hab hbc hc ⟨h1, h2, h3⟩
    simp only [List.length_map, List.getElem_map] at hc h1 h2 h3
    exact not_alternating_triple hE ho hab hbc hc hI hJ hIJ h1 rfl h2 h3

/-- In three parameters, at most one sign change in the order `(1, 3, 2)` is exactly weak
incomparability with signs `({1, 2}, {3})`. -/
public theorem familyAtMostSignChanges_three_iff {d : Fin 3 → ℕ}
    (E : Set (Rectangle d)) :
    FamilyAtMostSignChanges E threeCoordOrder 1 ↔
      WeaklyIncomparableWithSigns E {0, 1} {2} := by
  have ho : threeCoordOrder.Nodup := by decide
  have hP : IsPatternOn (Finset.univ : Finset (Fin 3)) {0, 1} {2} :=
    ⟨Finset.disjoint_left.2 (by decide), by decide⟩
  have hset : ({threeCoordOrder[0], threeCoordOrder[1], threeCoordOrder[2]} : Finset (Fin 3)) =
      Finset.univ := by decide
  have hpat : alternatingPattern threeCoordOrder 1 (by decide) =
      patternSign ({0, 1} : Finset (Fin 3)) := by
    funext i
    fin_cases i <;> decide
  rw [familyAtMostSignChanges_one_iff_excludesAlternatingTriples ho,
    WeaklyIncomparableWithSigns, familyExcludes_iff_excludesPattern hP, and_iff_right hP]
  constructor
  · intro h
    have h0 := h 0 1 2 (by norm_num) (by norm_num) (by decide)
    rwa [hset, hpat] at h0
  · intro h a b c hab hbc hc
    have hlen : threeCoordOrder.length = 3 := rfl
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    have hc' : c = 2 := by omega
    subst ha hb hc'
    rwa [hset, hpat]

/-- The dyadic containment conditions (4) equivalence: shattering no `(k + 1)`-element coordinate set is
equivalent to `ExcludesOnSubsets E k`. -/
public theorem familyShattersNo_iff_excludesOnSubsets {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) (k : ℕ) :
    FamilyShattersNo E (k + 1) ↔ ExcludesOnSubsets E k := by
  classical
  constructor
  · intro h S hS
    have hnot := h S hS
    unfold FamilyShatters at hnot
    push Not at hnot
    obtain ⟨Ppos, Pneg, hP, hex⟩ := hnot
    refine ⟨patternSign Ppos, fun i _ => ?_, (familyExcludes_iff_excludesPattern hP).1 hex⟩
    unfold patternSign
    split_ifs <;> decide
  · intro h S hS hsh
    obtain ⟨σ, hσ, hex⟩ := h S hS
    let Ppos := S.filter fun i => σ i = 1
    let Pneg := S.filter fun i => σ i = -1
    have hP : IsPatternOn S Ppos Pneg := by
      refine ⟨Finset.disjoint_left.2 fun i h1 h2 => ?_, ?_⟩
      · simp only [Ppos, Pneg, Finset.mem_filter] at h1 h2
        rw [h1.2] at h2
        exact absurd h2.2 (by decide)
      · ext i
        simp only [Ppos, Pneg, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        · intro hi
          have hne := hσ i hi
          have h12 : σ i = 1 ∨ σ i = -1 := by
            generalize σ i = s at hne
            revert hne
            cases s <;> decide
          rcases h12 with h1 | h1
          · exact Or.inl ⟨hi, h1⟩
          · exact Or.inr ⟨hi, h1⟩
    have hex' : ExcludesPattern E S (patternSign Ppos) := by
      intro I hI J hJ hIJ hall
      refine hex I hI J hJ hIJ fun i hi => ?_
      have hi' := hall i hi
      by_cases h1 : σ i = 1
      · have hmem : i ∈ Ppos := Finset.mem_filter.2 ⟨hi, h1⟩
        simp only [patternSign, hmem, ↓reduceIte] at hi'
        rw [hi', h1]
      · have hneg : σ i = -1 := by
          have hne := hσ i hi
          generalize σ i = s at hne h1
          revert hne h1
          cases s <;> decide
        have hnot : i ∉ Ppos := by simp [Ppos, h1]
        simp only [patternSign, hnot, ↓reduceIte] at hi'
        rw [hi', hneg]
    exact (familyExcludes_iff_excludesPattern hP).2 hex' (hsh Ppos Pneg hP)

/-- At most `r` sign changes in a coordinate order `o` prevent shattering any `r + 2`
coordinates on a dyadic family. -/
public theorem familyShattersNo_of_atMostSignChanges {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} {o : List (Fin m)} {r : ℕ} (ho : IsCoordOrder o)
    (hE : FamilyAtMostSignChanges E o r) : FamilyShattersNo E (r + 2) := by
  rw [familyShattersNo_iff_excludesOnSubsets]
  exact (alternatingExclusion m d E o (r + 1) ho.1 ho.2 (Nat.succ_le_succ (Nat.zero_le r))
    fun I hI J hJ hIJ => by simpa using hE I hI J hJ hIJ).2

/-! ## Hereditary properties and scale-tuple transfer -/

/-- Every containment class condition passes to subfamilies. -/
public theorem familyClasses_hereditary {m : ℕ} {d : Fin m → ℕ}
    {E F : Set (Rectangle d)} (hFE : F ⊆ E) :
    (∀ Ppos Pneg, FamilyExcludes E Ppos Pneg → FamilyExcludes F Ppos Pneg) ∧
    (∀ Ppos Pneg, WeaklyIncomparableWithSigns E Ppos Pneg → WeaklyIncomparableWithSigns F Ppos Pneg) ∧
    (WeaklyIncomparableWithMixedSigns E → WeaklyIncomparableWithMixedSigns F) ∧
    (∀ o r, FamilyAtMostSignChanges E o r → FamilyAtMostSignChanges F o r) ∧
    (∀ n, FamilyShattersNo E n → FamilyShattersNo F n) := by
  have hex : ∀ Ppos Pneg, FamilyExcludes E Ppos Pneg → FamilyExcludes F Ppos Pneg :=
    fun _ _ h ⟨I, hI, J, hJ, hIJ, h1, h2⟩ => h ⟨I, hFE hI, J, hFE hJ, hIJ, h1, h2⟩
  refine ⟨hex,
    fun Ppos Pneg ⟨hP, h⟩ => ⟨hP, hex Ppos Pneg h⟩,
    fun ⟨Ppos, Pneg, hmix, hP, h⟩ => ⟨Ppos, Pneg, hmix, hP, hex Ppos Pneg h⟩,
    fun o r h I hI J hJ hIJ => h I (hFE hI) J (hFE hJ) hIJ,
    fun n h S hS hsh => h S hS fun Ppos Pneg hP => ?_⟩
  obtain ⟨I, hI, J, hJ, hIJ, h1, h2⟩ := hsh Ppos Pneg hP
  exact ⟨I, hFE hI, J, hFE hJ, hIJ, h1, h2⟩

/-- Hereditary scale-tuple transfer of pattern exclusion to `scaleRectangles D Γ` and
all its subfamilies, via any coordinatewise strictly increasing embedding `ℤ → α`. -/
public theorem scaleRectangles_excludes_of_strictMono {m : ℕ} {d : Fin m → ℕ}
    {D : ∀ i, CubeGrid (d i)} {α : Type*} [LinearOrder α] {f : Fin m → ℤ → α}
    {Γ : Set (Fin m → ℤ)} {U : Set (Fin m → α)} {Ppos Pneg : Finset (Fin m)}
    (hd : ∀ i, 0 < d i) (hf : ∀ i, StrictMono (f i))
    (hΓ : ∀ γ ∈ Γ, (fun i => f i (γ i)) ∈ U) (hU : TuplesExclude U Ppos Pneg) :
    ∀ E ⊆ scaleRectangles D Γ, FamilyExcludes E Ppos Pneg := by
  rintro E hE ⟨I, hI, J, hJ, _, h1, h2⟩
  obtain ⟨κ, hκ, hIc⟩ := hE hI
  obtain ⟨κ', hκ', hJc⟩ := hE hJ
  refine hU ⟨fun i => f i (κ i), hΓ κ hκ, fun i => f i (κ' i), hΓ κ' hκ', fun i hi => ?_, fun i hi => ?_⟩
  · exact hf i (exponent_lt_of_lt (hd i) (hIc i) (hJc i) (factorSSubset_iff.1 (h1 i hi)))
  · exact hf i (exponent_lt_of_lt (hd i) (hJc i) (hIc i) (factorSSubset_iff.1 (h2 i hi)))

/-- Hereditary scale-tuple transfer of weak incomparability with signs to
`scaleRectangles D Γ` and all its subfamilies. -/
public theorem scaleRectangles_weaklyIncomparableWithSigns_of_strictMono {m : ℕ}
    {d : Fin m → ℕ} {D : ∀ i, CubeGrid (d i)} {α : Type*} [LinearOrder α]
    {f : Fin m → ℤ → α} {Γ : Set (Fin m → ℤ)} {U : Set (Fin m → α)}
    {Ppos Pneg : Finset (Fin m)} (hd : ∀ i, 0 < d i) (hf : ∀ i, StrictMono (f i))
    (hΓ : ∀ γ ∈ Γ, (fun i => f i (γ i)) ∈ U) (hP : IsPatternOn Finset.univ Ppos Pneg)
    (hU : TuplesExclude U Ppos Pneg) :
    ∀ E ⊆ scaleRectangles D Γ, WeaklyIncomparableWithSigns E Ppos Pneg := by
  intro E hE
  exact ⟨hP, scaleRectangles_excludes_of_strictMono hd hf hΓ hU E hE⟩

/-- Hereditary scale-tuple transfer of bounded sign changes to `scaleRectangles D Γ` and
all its subfamilies. -/
public theorem scaleRectangles_atMostSignChanges_of_strictMono {m : ℕ} {d : Fin m → ℕ}
    {D : ∀ i, CubeGrid (d i)} {α : Type*} [LinearOrder α] {f : Fin m → ℤ → α}
    {Γ : Set (Fin m → ℤ)} {U : Set (Fin m → α)} {o : List (Fin m)} {r : ℕ}
    (hd : ∀ i, 0 < d i) (hf : ∀ i, StrictMono (f i))
    (hΓ : ∀ γ ∈ Γ, (fun i => f i (γ i)) ∈ U) (hU : TuplesAtMostSignChanges U o r) :
    ∀ E ⊆ scaleRectangles D Γ, FamilyAtMostSignChanges E o r := by
  intro E hE I hI J hJ hIJ
  obtain ⟨κ, hκ, hIc⟩ := hE hI
  obtain ⟨κ', hκ', hJc⟩ := hE hJ
  have hs : ∀ i, factorSign I J i = cmpSign (f i (κ i)) (f i (κ' i)) := by
    intro i
    rw [(factorSignScale m d D I J i _ _ (hd i) (hIc i) (hJc i)
      (rectanglesIntersect_iff.1 hIJ i)).1]
    simp only [cmpSign, (hf i).lt_iff_lt]
  rw [List.map_congr_left fun i _ => hs i]
  exact hU _ (hΓ κ hκ) _ (hΓ κ' hκ')

/-- Hereditary scale-tuple transfer of non-shattering to `scaleRectangles D Γ` and all
its subfamilies. -/
public theorem scaleRectangles_shattersNo_of_strictMono {m : ℕ} {d : Fin m → ℕ}
    {D : ∀ i, CubeGrid (d i)} {α : Type*} [LinearOrder α] {f : Fin m → ℤ → α}
    {Γ : Set (Fin m → ℤ)} {U : Set (Fin m → α)} {n : ℕ}
    (hd : ∀ i, 0 < d i) (hf : ∀ i, StrictMono (f i))
    (hΓ : ∀ γ ∈ Γ, (fun i => f i (γ i)) ∈ U) (hU : TuplesShatterNo U n) :
    ∀ E ⊆ scaleRectangles D Γ, FamilyShattersNo E n := by
  intro E hE S hS hsh
  refine hU S hS fun Ppos Pneg hP => ?_
  by_contra hex
  exact scaleRectangles_excludes_of_strictMono hd hf hΓ hex E hE (hsh Ppos Pneg hP)

end Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions
