module

public import Zygmund.Counting.Exclusions.Patterns
public import Zygmund.Counting.FiniteFamilies.ProjectionEstimates

/-!
# Distinct label vectors under restrictions on the numbers of strict containments

This module proves the bounds for `N_ℰ(T)` in the uniform label bounds under coordinate exclusions, the
characterization of intersecting incomparable pairs stated before that lemma, and the binary
reading of excluded patterns before the label count under exclusions on every set of k + 1 coordinates with its Sauer–Shelah case.

For intersecting rectangles `I, J` of one product of dyadic grids the cubes `Iⁱ, Jⁱ` are
nested, so `a(I, J) = #{i : Iⁱ ⊊ Jⁱ}` and `a(J, I)` record the whole comparison of the pair.
The bounds follow the proof of the uniform label bounds under coordinate exclusions:

* restriction on all intersecting pairs, `0 < k < m`: some `(a, b) ∉ Λ` has `a + b = k + 1`;
  the pattern with `a` increases and `b` decreases is excluded on every set of `k + 1`
  coordinates, and the label count under exclusions on every set of k + 1 coordinates gives `N_ℰ(T) ≤ ∑_{j=0}^{k} C(m, j) T^j`;
  for `k = 0` distinct members of a family with a common point cannot occur, and for `k = m`
  the full label grid has `(T + 1)^m = ∑_{j=0}^{m} C(m, j) T^j` points;
* restriction on intersecting incomparable pairs: `Λ' = Λ ∪ {(a, 0), (0, a) : a ≤ m}` allows
  every nested pair, its first maximum is `k_*`, and the preceding bound for `Λ'` gives
  `N_ℰ(T) ≤ ∑_{j=0}^{k_*} C(m, j) T^j`.
-/

open scoped Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Classification

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies Zygmund.DyadicFamilies.LabelCounting

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## Strict containment counts of intersecting rectangles -/

/-- `a(I, J) ≥ 1` exactly when `Iⁱ ⊊ Jⁱ` for some coordinate `i`. -/
theorem one_le_strictCount_iff {I J : Rectangle d} :
    1 ≤ strictCount I J ↔ ∃ i, I i < J i := by
  unfold strictCount
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [factorSSubset_iff]

/-- `a(I, J) = 0` exactly when no cube of `I` lies strictly inside the cube of `J`. -/
theorem strictCount_eq_zero_iff {I J : Rectangle d} :
    strictCount I J = 0 ↔ ∀ i, ¬ I i < J i := by
  rw [← Nat.lt_one_iff, ← not_le, one_le_strictCount_iff, not_exists]

/-- `a(I, J) + a(J, I) ≤ m`: a coordinate cannot carry both strict containments. -/
theorem strictCount_add_strictCount_le (I J : Rectangle d) :
    strictCount I J + strictCount J I ≤ m := by
  have hsub : (Finset.univ.filter fun i => FactorSSubset J I i) ⊆
      Finset.univ.filter fun i => ¬ FactorSSubset I J i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, factorSSubset_iff] at hi ⊢
    exact lt_asymm hi
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => FactorSSubset I J i)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have h' := Finset.card_le_card hsub
  unfold strictCount
  omega

/-- Intersecting rectangles of one product of dyadic grids have nested cubes. -/
theorem le_or_le_of_mem_gridRectangles {D : ∀ i, CubeGrid (d i)} {I J : Rectangle d}
    (hI : I ∈ gridRectangles D) (hJ : J ∈ gridRectangles D) (hIJ : RectanglesIntersect I J)
    (i : Fin m) : I i ≤ J i ∨ J i ≤ I i := by
  obtain ⟨k, hk⟩ := hI i
  obtain ⟨l, hl⟩ := hJ i
  exact le_or_le_of_inter hk hl (rectanglesIntersect_iff.1 hIJ i)

/-- For rectangles with nested cubes, `I ⊆ J` exactly when no cube of `J` lies strictly inside
the cube of `I`. -/
theorem rectangleIco_subset_iff_of_nested {I J : Rectangle d}
    (h : ∀ i, I i ≤ J i ∨ J i ≤ I i) :
    rectangleIco I ⊆ rectangleIco J ↔ ¬ ∃ i, J i < I i := by
  rw [rectangleIco_subset_iff]
  constructor
  · rintro hle ⟨i, hi⟩
    exact lt_irrefl _ (lt_of_lt_of_le hi (hle i))
  · intro hno i
    rcases h i with h' | h'
    · exact h'
    · exact (h'.lt_or_eq.resolve_left fun hlt => hno ⟨i, hlt⟩).ge

/-- **Intersecting incomparable pairs** (paragraph before the uniform label bounds under coordinate exclusions).
Intersecting cubes of one grid are nested, so `I ⊄ J` means `Jⁱ ⊊ Iⁱ` for some `i`, that is
`a(J, I) ≥ 1`; similarly `J ⊄ I` means `a(I, J) ≥ 1`. -/
theorem incomparableIffCountsPos (d : Fin m → ℕ) : IncomparableIffCountsPos d := by
  intro D I J hI hJ hIJ
  have hnest := le_or_le_of_mem_gridRectangles hI hJ hIJ
  have hnest' : ∀ i, J i ≤ I i ∨ I i ≤ J i := fun i => (hnest i).symm
  unfold IncomparablePair
  rw [rectangleIco_subset_iff_of_nested hnest, rectangleIco_subset_iff_of_nested hnest',
    one_le_strictCount_iff, one_le_strictCount_iff, not_not, not_not]
  exact and_comm

/-- Intersecting rectangles of one product of dyadic grids with `a(I, J) = a(J, I) = 0`
coincide: nested cubes with no strict containment are equal. -/
theorem eq_of_strictCount_eq_zero {D : ∀ i, CubeGrid (d i)} {I J : Rectangle d}
    (hI : I ∈ gridRectangles D) (hJ : J ∈ gridRectangles D) (hIJ : RectanglesIntersect I J)
    (h1 : strictCount I J = 0) (h2 : strictCount J I = 0) : I = J := by
  rw [strictCount_eq_zero_iff] at h1 h2
  funext i
  rcases le_or_le_of_mem_gridRectangles hI hJ hIJ i with h | h
  · exact h.lt_or_eq.resolve_left (h1 i)
  · exact (h.lt_or_eq.resolve_left (h2 i)).symm

/-! ## The first maximum `k` -/

section Maxima

variable {Λ : Set (ℕ × ℕ)}

/-- `k ≤ m`. -/
theorem allPairsMax_le (m : ℕ) (Λ : Set (ℕ × ℕ)) : allPairsMax m Λ ≤ m :=
  Nat.findGreatest_le m

/-- `k_* ≤ m`. -/
theorem incomparablePairsMax_le (m : ℕ) (Λ : Set (ℕ × ℕ)) : incomparablePairsMax m Λ ≤ m :=
  Nat.findGreatest_le m

/-- Every `(a, b)` with `a + b ≤ k` lies in `Λ`. -/
theorem mem_of_add_le_allPairsMax (hΛ : IsPairRestriction m Λ) {a b : ℕ}
    (hab : a + b ≤ allPairsMax m Λ) : (a, b) ∈ Λ := by
  have h0 : ∀ a b : ℕ, a + b ≤ 0 → (a, b) ∈ Λ := by
    intro a b h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact hΛ.zero_mem
  exact Nat.findGreatest_spec (P := fun j => ∀ a b : ℕ, a + b ≤ j → (a, b) ∈ Λ)
    (Nat.zero_le m) h0 a b hab

/-- If `k < m`, some `(a, b) ∉ Λ` has `a + b = k + 1`. -/
theorem exists_not_mem_of_allPairsMax_lt (hΛ : IsPairRestriction m Λ)
    (hk : allPairsMax m Λ < m) :
    ∃ a b : ℕ, a + b = allPairsMax m Λ + 1 ∧ (a, b) ∉ Λ := by
  have hnot : ¬ ∀ a b : ℕ, a + b ≤ allPairsMax m Λ + 1 → (a, b) ∈ Λ :=
    Nat.findGreatest_is_greatest (P := fun j => ∀ a b : ℕ, a + b ≤ j → (a, b) ∈ Λ)
      (Nat.lt_succ_self (allPairsMax m Λ)) hk
  push Not at hnot
  obtain ⟨a, b, hab, hnm⟩ := hnot
  refine ⟨a, b, ?_, hnm⟩
  by_contra hne
  exact hnm (mem_of_add_le_allPairsMax hΛ (by omega))

/-- Every `(a, b)` with `a, b ≥ 1` and `a + b ≤ k_*` lies in `Λ`. -/
theorem mem_of_add_le_incomparablePairsMax {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b ≤ incomparablePairsMax m Λ) : (a, b) ∈ Λ :=
  Nat.findGreatest_spec (P := fun j => ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ j → (a, b) ∈ Λ)
    (Nat.zero_le m) (fun a b ha hb h => by omega) a b ha hb hab

/-- If `k = 0 < m`, then `Λ = {(0, 0)}`: `(1, 0) ∉ Λ` by symmetry, and downward closure
forces every member to be `(0, 0)`. -/
theorem eq_zero_of_allPairsMax_eq_zero (hΛ : IsPairRestriction m Λ) (hm : 0 < m)
    (hk : allPairsMax m Λ = 0) {a b : ℕ} (hab : (a, b) ∈ Λ) : a = 0 ∧ b = 0 := by
  obtain ⟨a', b', hsum, hnm⟩ := exists_not_mem_of_allPairsMax_lt hΛ (by omega)
  rw [hk] at hsum
  have h10 : ((1 : ℕ), (0 : ℕ)) ∉ Λ := by
    rcases Nat.eq_zero_or_pos a' with rfl | ha'
    · obtain rfl : b' = 1 := by omega
      exact fun h => hnm (hΛ.symm 1 0 h)
    · obtain ⟨rfl, rfl⟩ : a' = 1 ∧ b' = 0 := by omega
      exact hnm
  constructor
  · by_contra ha
    exact h10 (hΛ.down a b 1 0 hab (by omega) (Nat.zero_le b))
  · by_contra hb
    exact h10 (hΛ.symm 0 1 (hΛ.down a b 0 1 hab (Nat.zero_le a) (by omega)))

end Maxima

/-! ## Forbidden patterns and the bound on all intersecting pairs -/

section AllPairs

variable {Λ : Set (ℕ × ℕ)} {E : Set (Rectangle d)}

/-- **Forbidden patterns** (proof of the uniform label bounds under coordinate exclusions). If `(a, b) ∉ Λ`, then on
any set `A` of `a + b` coordinates the strict pattern with `a` increases and `b` decreases is
excluded: a pair realizing it has `a ≤ a(I, J)` and `b ≤ a(J, I)`, so downward closure would
give `(a, b) ∈ Λ`. -/
theorem exists_excludesPattern_of_not_mem (hΛ : IsPairRestriction m Λ)
    (hE : RestrictedOnIntersecting Λ E) {a b : ℕ} (hab : (a, b) ∉ Λ) (A : Finset (Fin m))
    (hA : A.card = a + b) :
    ∃ σ : Fin m → SignType, (∀ i ∈ A, σ i ≠ 0) ∧ ExcludesPattern E A σ := by
  obtain ⟨P, hPA, hPcard⟩ := Finset.exists_subset_card_eq (s := A) (n := a) (by omega)
  refine ⟨fun i => if i ∈ P then 1 else -1, fun i _ => by dsimp only; split_ifs <;> decide, ?_⟩
  intro I hI J hJ hIJ hsign
  -- The `a` coordinates of `P` carry `Iⁱ ⊊ Jⁱ`.
  have hplus : P ⊆ Finset.univ.filter fun i => FactorSSubset I J i := by
    intro i hi
    have hs := hsign i (hPA hi)
    simp only [hi, ↓reduceIte] at hs
    simpa [factorSSubset_iff] using factorSign_eq_one_iff.1 hs
  -- The `b` coordinates of `A \ P` carry `Jⁱ ⊊ Iⁱ`.
  have hminus : A \ P ⊆ Finset.univ.filter fun i => FactorSSubset J I i := by
    intro i hi
    obtain ⟨hiA, hiP⟩ := Finset.mem_sdiff.1 hi
    have hs := hsign i hiA
    simp only [hiP, ↓reduceIte] at hs
    simpa [factorSSubset_iff] using factorSign_eq_neg_one_iff.1 hs
  have hsd := Finset.card_sdiff_add_card_eq_card hPA
  have ha : a ≤ strictCount I J := by
    have := Finset.card_le_card hplus
    unfold strictCount
    omega
  have hb : b ≤ strictCount J I := by
    have := Finset.card_le_card hminus
    unfold strictCount
    omega
  exact hab (hΛ.down _ _ a b (hE I hI J hJ hIJ) ha hb)

/-- For `k < m` the family excludes a strict pattern on every set of `k + 1` coordinates. -/
theorem excludesOnSubsets_allPairsMax (hΛ : IsPairRestriction m Λ)
    (hE : RestrictedOnIntersecting Λ E) (hk : allPairsMax m Λ < m) :
    _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E (allPairsMax m Λ) := by
  obtain ⟨a, b, hsum, hab⟩ := exists_not_mem_of_allPairsMax_lt hΛ hk
  intro A hA
  exact exists_excludesPattern_of_not_mem hΛ hE hab A (hA.trans hsum.symm)

/-- `∑_{j=0}^{m} C(m, j) T^j = (T + 1)^m`. -/
theorem binomialCount_self (m T : ℕ) : binomialCount m (m + 1) T = (T + 1) ^ m := by
  rw [binomialCount, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, Nat.cast_id, mul_comm]

/-- `∑_{j=0}^{0} C(m, j) T^j = 1`. -/
theorem binomialCount_one (m T : ℕ) : binomialCount m 1 T = 1 := by
  simp [binomialCount]

/-- **`k = 0`.** If `k = 0 < m`, distinct members of an admissible family would intersect at
the common point with `(a(I, J), a(J, I)) ∈ Λ = {(0, 0)}`, hence coincide; so `N_ℰ(T) ≤ 1`. -/
theorem distinctCount_le_one_of_allPairsMax_eq_zero {D : ∀ i, CubeGrid (d i)}
    (hED : E ⊆ gridRectangles D) (hΛ : IsPairRestriction m Λ)
    (hE : RestrictedOnIntersecting Λ E) (hm : 0 < m) (hk : allPairsMax m Λ = 0) (T : ℕ) :
    distinctCount E T ≤ 1 := by
  refine distinctCount_le fun H r hadm => ?_
  obtain ⟨hHE, ⟨x, hx⟩, -⟩ := hadm
  unfold labelImage
  refine Finset.card_image_le.trans (Finset.card_le_one.2 fun I hI J hJ => ?_)
  have hIJ := rectanglesIntersect_of_mem (hx I hI) (hx J hJ)
  have hIE := hHE hI
  have hJE := hHE hJ
  have h1 := eq_zero_of_allPairsMax_eq_zero hΛ hm hk (hE I hIE J hJE hIJ)
  exact eq_of_strictCount_eq_zero (hED hIE) (hED hJE) hIJ h1.1 h1.2

/-- **The bound on all intersecting pairs** (the uniform label bounds under coordinate exclusions, last sentence).
If `(a(I, J), a(J, I)) ∈ Λ` for all intersecting pairs of `ℰ`, then
`N_ℰ(T) ≤ ∑_{j=0}^{k} C(m, j) T^j`. -/
theorem distinctCount_le_of_restrictedOnIntersecting {D : ∀ i, CubeGrid (d i)}
    (hED : E ⊆ gridRectangles D) (hΛ : IsPairRestriction m Λ)
    (hE : RestrictedOnIntersecting Λ E) (T : ℕ) :
    distinctCount E T ≤ binomialCount m (allPairsMax m Λ + 1) T := by
  rcases (allPairsMax_le m Λ).lt_or_eq with hk | hk
  · rcases Nat.eq_zero_or_pos (allPairsMax m Λ) with hk0 | hk0
    · -- `k = 0`: distinct members cannot intersect.
      rw [hk0, zero_add, binomialCount_one]
      exact distinctCount_le_one_of_allPairsMax_eq_zero hED hΛ hE (by omega) hk0 T
    · -- `0 < k < m`: forbidden patterns and the label count under exclusions on every set of k + 1 coordinates.
      exact labelProjections d D E hED (allPairsMax m Λ) hk0 hk.le
        (excludesOnSubsets_allPairsMax hΛ hE hk) T
  · -- `k = m`: the full label grid.
    rw [hk, binomialCount_self]
    exact distinctCount_le fun H r _ => card_labelImage_le r H

end AllPairs

/-! ## The bound on intersecting incomparable pairs -/

section IncomparablePairs

variable {Λ : Set (ℕ × ℕ)} {E : Set (Rectangle d)}

/-- `Λ' = Λ ∪ {(a, 0), (0, a) : a = 0, …, m}`, which allows every nested pair. -/
def withNestedPairs (m : ℕ) (Λ : Set (ℕ × ℕ)) : Set (ℕ × ℕ) :=
  Λ ∪ {p | (p.2 = 0 ∨ p.1 = 0) ∧ p.1 + p.2 ≤ m}

/-- `(a, b) ∈ Λ'` when `(a, b) ∈ Λ`, or when one entry vanishes and `a + b ≤ m`. -/
theorem mem_withNestedPairs {a b : ℕ} :
    (a, b) ∈ withNestedPairs m Λ ↔ (a, b) ∈ Λ ∨ ((b = 0 ∨ a = 0) ∧ a + b ≤ m) :=
  Iff.rfl

/-- `Λ'` is again symmetric, downward closed, contains `(0, 0)` and lies in `a + b ≤ m`. -/
theorem isPairRestriction_withNestedPairs (hΛ : IsPairRestriction m Λ) :
    IsPairRestriction m (withNestedPairs m Λ) where
  sum_le p hp := by
    obtain ⟨a, b⟩ := p
    rcases mem_withNestedPairs.1 hp with hp | hp
    · exact hΛ.sum_le _ hp
    · exact hp.2
  symm a b hab := by
    rw [mem_withNestedPairs] at hab ⊢
    rcases hab with hab | ⟨h0, hle⟩
    · exact Or.inl (hΛ.symm a b hab)
    · exact Or.inr ⟨h0.symm, by omega⟩
  down a b a' b' hab ha hb := by
    rw [mem_withNestedPairs] at hab ⊢
    rcases hab with hab | ⟨h0, hle⟩
    · exact Or.inl (hΛ.down a b a' b' hab ha hb)
    · exact Or.inr ⟨by omega, by omega⟩
  zero_mem := mem_withNestedPairs.2 (Or.inl hΛ.zero_mem)

/-- For `a + b ≤ m`: `(a, b) ∉ Λ'` exactly when `a, b ≥ 1` and `(a, b) ∉ Λ`. Hence the
defining conditions of the first maximum for `Λ'` and of `k_*` for `Λ` agree for `j ≤ m`. -/
theorem allPairs_withNestedPairs_iff {j : ℕ} (hj : j ≤ m) :
    (∀ a b : ℕ, a + b ≤ j → (a, b) ∈ withNestedPairs m Λ) ↔
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ j → (a, b) ∈ Λ := by
  constructor
  · intro h a b ha hb hab
    rcases mem_withNestedPairs.1 (h a b hab) with h' | ⟨h0, -⟩
    · exact h'
    · omega
  · intro h a b hab
    rw [mem_withNestedPairs]
    by_cases h0 : b = 0 ∨ a = 0
    · exact Or.inr ⟨h0, by omega⟩
    · exact Or.inl (h a b (by omega) (by omega) hab)

/-- The first maximum for `Λ'` is `k_*`. -/
theorem allPairsMax_withNestedPairs (hΛ : IsPairRestriction m Λ) :
    allPairsMax m (withNestedPairs m Λ) = incomparablePairsMax m Λ := by
  refine le_antisymm ?_ ?_
  · have h := (allPairs_withNestedPairs_iff (Λ := Λ) (allPairsMax_le m (withNestedPairs m Λ))).1
      fun a b hab => mem_of_add_le_allPairsMax (isPairRestriction_withNestedPairs hΛ) hab
    exact Nat.le_findGreatest (allPairsMax_le m _) h
  · have h := (allPairs_withNestedPairs_iff (Λ := Λ) (incomparablePairsMax_le m Λ)).2
      fun a b ha hb hab => mem_of_add_le_incomparablePairsMax ha hb hab
    exact Nat.le_findGreatest (incomparablePairsMax_le m Λ) h

/-- A restriction on intersecting incomparable pairs is a restriction by `Λ'` on all
intersecting pairs: a pair which is not incomparable has a zero count by
`incomparableIffCountsPos`, and `a(I, J) + a(J, I) ≤ m`. -/
theorem restrictedOnIntersecting_withNestedPairs {D : ∀ i, CubeGrid (d i)}
    (hED : E ⊆ gridRectangles D) (hE : RestrictedOnIncomparable Λ E) :
    RestrictedOnIntersecting (withNestedPairs m Λ) E := by
  intro I hI J hJ hIJ
  by_cases hinc : IncomparablePair I J
  · exact mem_withNestedPairs.2 (Or.inl (hE I hI J hJ hIJ hinc))
  · have hcounts : ¬ (1 ≤ strictCount I J ∧ 1 ≤ strictCount J I) := fun h =>
      hinc ((incomparableIffCountsPos d D I J (hED hI) (hED hJ) hIJ).2 h)
    have hsum := strictCount_add_strictCount_le I J
    exact mem_withNestedPairs.2 (Or.inr ⟨by omega, hsum⟩)

/-- **The bound on intersecting incomparable pairs** (the uniform label bounds under coordinate exclusions, bound for
`N_ℰ`). If `(a(I, J), a(J, I)) ∈ Λ` for all intersecting incomparable pairs of `ℰ`, then
`N_ℰ(T) ≤ ∑_{j=0}^{k_*} C(m, j) T^j`. -/
theorem distinctCount_le_of_restrictedOnIncomparable {D : ∀ i, CubeGrid (d i)}
    (hED : E ⊆ gridRectangles D) (hΛ : IsPairRestriction m Λ)
    (hE : RestrictedOnIncomparable Λ E) (T : ℕ) :
    distinctCount E T ≤ binomialCount m (incomparablePairsMax m Λ + 1) T := by
  rw [← allPairsMax_withNestedPairs hΛ]
  exact distinctCount_le_of_restrictedOnIntersecting hED
    (isPairRestriction_withNestedPairs hΛ) (restrictedOnIntersecting_withNestedPairs hED hE) T

end IncomparablePairs

/-! ## Binary labels -/

/-- For binary labels the strict comparison prescribed by `ε i` (`u i < v i` for `+ = 1`,
`v i < u i` for `- = 0`) means `v i = ε i` and `u i = 1 - ε i`. -/
theorem fin_two_pattern_iff (a b c : Fin 2) :
    (if c = 1 then a < b else b < a) ↔ b = c ∧ a = 1 - c := by
  revert a b c
  decide

/-- **Binary patterns** (before the label count under exclusions on every set of k + 1 coordinates). A set `V ⊆ {0, 1}^m` realizes `ε`
on `S` exactly when its projection onto `S` contains `ε` and `1 - ε`; so `V` shatters `S`
exactly when its projection is `{0, 1}^S`. -/
theorem binaryPatterns : BinaryPatterns := by
  intro m V S
  have hreal : ∀ ε : Fin m → Fin 2,
      (∃ u ∈ V, ∃ v ∈ V, ∀ i ∈ S, if ε i = 1 then u i < v i else v i < u i) ↔
        (∃ v ∈ V, ∀ i ∈ S, v i = ε i) ∧ (∃ u ∈ V, ∀ i ∈ S, u i = 1 - ε i) := by
    intro ε
    simp only [fin_two_pattern_iff]
    constructor
    · rintro ⟨u, hu, v, hv, h⟩
      exact ⟨⟨v, hv, fun i hi => (h i hi).1⟩, ⟨u, hu, fun i hi => (h i hi).2⟩⟩
    · rintro ⟨⟨v, hv, hve⟩, ⟨u, hu, hue⟩⟩
      exact ⟨u, hu, v, hv, fun i hi => ⟨hve i hi, hue i hi⟩⟩
  refine ⟨hreal, ⟨fun h ε => ((hreal ε).1 (h ε)).1, fun h ε => (hreal ε).2 ⟨h ε, ?_⟩⟩⟩
  obtain ⟨u, hu, hue⟩ := h (fun i => 1 - ε i)
  exact ⟨u, hu, hue⟩

/-- **The Sauer–Shelah bound** (the label count under exclusions on every set of k + 1 coordinates for `T = 1`). A point `ε` missing
from the projection onto `S` gives an excluded pattern on `S`: by `binaryPatterns` a pair
realizing `ε` would put `ε` in the projection. The count of the label count under exclusions on every set of k + 1 coordinates
(`card_le_projectionCount`) with `T = 1` is `∑_{j=0}^{k} C(m, j)`. -/
theorem binarySauerShelah : BinarySauerShelah := by
  intro m k V hV
  have hex : LabelCounting.ExcludesOnSubsets k (V : Set (Fin m → Fin (1 + 1))) := by
    intro S hS
    obtain ⟨ε, hε⟩ := hV S hS
    refine ⟨fun i => decide (ε i = 1), fun u hu v hv huv => ?_⟩
    obtain ⟨⟨w, hw, hwε⟩, -⟩ := ((binaryPatterns m (V : Set (Fin m → Fin 2)) S).1 ε).1
      ⟨u, hu, v, hv, fun i hi => by simpa [RealizesSigns, StrictSign] using huv i hi⟩
    obtain ⟨i, hi, hne⟩ := hε w hw
    exact hne (hwε i hi)
  simpa [projectionCount] using card_le_projectionCount (T := 1) k V hex

end Zygmund.DyadicFamilies.HalfOpen.Classification
