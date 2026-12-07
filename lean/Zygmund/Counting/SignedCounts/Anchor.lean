module

public import Mathlib.Data.Int.Interval
public import Zygmund.Counting.SignedCounts.Intersection
public import Zygmund.DyadicFamilies.SignedEstimates.Counting

/-!
# Label differences for weak incomparability

The distinct count uses differences from one fixed coordinate. The width count
for mixed signs uses differences from one fixed coordinate in each sign group.

* **Weak incomparability** (the weak incomparability with signs): fixing the last coordinate `m` as
  anchor, the difference map `u ↦ (uᵢ - uₘ)_{i < m} ∈ {-T, …, T}^{m - 1}` is injective
  on the label image `r(H)`, yielding `N_E(T) ≤ (2T + 1)^{m - 1}` for every weakly
  incomparable dyadic family `E ⊆ 𝒟`;
* **Weak incomparability with mixed signs**: fixing one anchor in
  each nonempty sign group `(P, Pᶜ)`, the signed difference map into `{-T, …, T}^{m - 2}`
  is injective on every incomparable subset `A ⊆ r(H)`, yielding
  `W_E(T) ≤ (2T + 1)^{m - 2}` for every mixed-sign weakly incomparable dyadic family
  `E ⊆ 𝒟`.
-/

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
  Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open scoped Classical

namespace Zygmund.DyadicFamilies.HalfOpen.Counts.Anchor

variable {m : ℕ} {d : Fin m → ℕ}

@[expose] public section

/-! ## Differences from the last coordinate -/

/-- The box `{-T, …, T}^n` of integer differences from the anchor coordinate. -/
def anchorDifferenceBox (n T : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(T : ℤ)) T

/-- The differences `u ↦ (uᵢ - uₘ)_{i < m}` from the label in the last coordinate. -/
def anchorDifference {n T : ℕ} (u : Fin (n + 1) → Fin (T + 1)) : Fin n → ℤ :=
  fun i => ((u i.castSucc : ℕ) : ℤ) - ((u (Fin.last n) : ℕ) : ℤ)

end

/-! ## Label-vector bound for weak incomparability (the weak incomparability with signs) -/

/-- The integer difference box `{-T, …, T}^n` has cardinality `(2T + 1)^n`. -/
public theorem card_anchorDifferenceBox (n T : ℕ) :
    (anchorDifferenceBox n T).card = (2 * T + 1) ^ n := by
  have hIcc : (Finset.Icc (-(T : ℤ)) T).card = 2 * T + 1 := by
    rw [Int.card_Icc]
    omega
  rw [anchorDifferenceBox, Fintype.card_piFinset]
  simp [hIcc]

/-- Every label vector in `{0, …, T}^{n + 1}` maps into `{-T, …, T}^n` under the
one-anchor difference map. -/
public theorem anchorDifference_mem_box {n T : ℕ} (u : Fin (n + 1) → Fin (T + 1)) :
    anchorDifference u ∈ anchorDifferenceBox n T := by
  simp only [anchorDifferenceBox, Fintype.mem_piFinset, anchorDifference, Finset.mem_Icc]
  intro i
  have hi := (u i.castSucc).isLt
  have hl := (u (Fin.last n)).isLt
  omega

/-- Equal anchor differences force a constant coordinatewise shift:
`(uᵢ - uₘ)_{i < m} = (vᵢ - vₘ)_{i < m}` implies `vᵢ - uᵢ = vₘ - uₘ` for all `i`. -/
public theorem sub_eq_last_of_anchorDifference_eq {n T : ℕ}
    {u v : Fin (n + 1) → Fin (T + 1)}
    (h : anchorDifference u = anchorDifference v) (i : Fin (n + 1)) :
    ((v i : ℕ) : ℤ) - ((u i : ℕ) : ℤ) =
      ((v (Fin.last n) : ℕ) : ℤ) - ((u (Fin.last n) : ℕ) : ℤ) := by
  refine Fin.lastCases rfl (fun j => ?_) i
  have hj := congrFun h j
  simp only [anchorDifference] at hj
  omega

/-- On a set of label vectors excluding the all-`+` strict pattern, the one-anchor
difference map `u ↦ (uᵢ - uₘ)_{i < m}` is injective. -/
public theorem injOn_anchorDifference_of_excludesAllPos {n T : ℕ}
    {V : Finset (Fin (n + 1) → Fin (T + 1))}
    (hex : LabelCounting.ExcludesSigns (V : Set (Fin (n + 1) → Fin (T + 1)))
      Finset.univ (fun _ => true)) :
    Set.InjOn (anchorDifference (n := n) (T := T))
      (V : Set (Fin (n + 1) → Fin (T + 1))) := by
  intro u hu v hv huv
  by_contra hne
  have hshift : ∀ i : Fin (n + 1),
      ((v i : ℕ) : ℤ) - ((u i : ℕ) : ℤ) =
        ((v (Fin.last n) : ℕ) : ℤ) - ((u (Fin.last n) : ℕ) : ℤ) :=
    sub_eq_last_of_anchorDifference_eq huv
  rcases lt_trichotomy ((v (Fin.last n) : ℕ) : ℤ) ((u (Fin.last n) : ℕ) : ℤ) with hlt | heq | hgt
  · refine hex v hv u hu fun i _ => ?_
    have hi := hshift i
    simp only [LabelCounting.StrictSign, ↓reduceIte, Fin.lt_def]
    omega
  · apply hne
    funext i
    have hi := hshift i
    exact Fin.ext (by omega)
  · refine hex u hu v hv fun i _ => ?_
    have hi := hshift i
    simp only [LabelCounting.StrictSign, ↓reduceIte, Fin.lt_def]
    omega

/-- Label-vector core of the weak incomparability with signs: any `V ⊆ {0, …, T}^m` excluding the
all-`+` strict pattern has at most `(2T + 1)^{m - 1}` elements. -/
public theorem card_le_of_excludesAllPos {T : ℕ}
    {V : Finset (Fin m → Fin (T + 1))}
    (hex : LabelCounting.ExcludesSigns (V : Set (Fin m → Fin (T + 1)))
      Finset.univ (fun _ => true)) :
    V.card ≤ (2 * T + 1) ^ (m - 1) := by
  cases m with
  | zero =>
    calc V.card ≤ Fintype.card (Fin 0 → Fin (T + 1)) := Finset.card_le_univ V
      _ = (2 * T + 1) ^ (0 - 1) := by simp
  | succ n =>
    calc V.card ≤ (anchorDifferenceBox n T).card :=
          Finset.card_le_card_of_injOn (anchorDifference (n := n) (T := T))
            (fun u _ => Finset.mem_coe.2 (anchorDifference_mem_box u))
            (injOn_anchorDifference_of_excludesAllPos hex)
      _ = (2 * T + 1) ^ (n + 1 - 1) := by
          rw [card_anchorDifferenceBox]; simp

/-- For a weakly incomparable dyadic family `E ⊆ 𝒟`, the label image of every admissible
pairwise labelling excludes the all-`+` strict pattern. -/
public theorem excludesAllPos_labelImage_of_weaklyIncomparable {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    (hweak : WeaklyIncomparable E) {T : ℕ}
    {H : Finset (Rectangle d)} {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}
    (hadm : AdmissiblePairwiseLabels E T H r) :
    LabelCounting.ExcludesSigns (LabelCounting.labelImage r H : Set (Fin m → Fin (T + 1)))
      Finset.univ (fun _ => true) := by
  have hex : ExcludesPattern E Finset.univ (fun _ => (1 : SignType)) :=
    (weaklyIncomparableIffExcludes m d E).1 hweak
  have hres := excludesSigns_labelImage_of_pairwise hE hadm
    (fun _ _ => one_ne_zero) hex
  simpa using hres

/-- **Weak incomparability** (the weak incomparability with signs): if `E ⊆ 𝒟` is weakly incomparable,
then `N_E(T) ≤ (2T + 1)^{m - 1}` for every integer `T ≥ 0`. -/
public theorem pairwiseDistinctCount_le_of_weaklyIncomparable {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    (hweak : WeaklyIncomparable E) (T : ℕ) :
    pairwiseDistinctCount E T ≤ (2 * T + 1) ^ (m - 1) := by
  exact pairwiseDistinctCount_le fun H r hadm =>
    card_le_of_excludesAllPos
      (excludesAllPos_labelImage_of_weaklyIncomparable hE hweak hadm)

/-- Distinct-label count bound of the weak incomparability with signs in the
`LabelCounting.distinctCount` convention. -/
public theorem distinctCount_le_of_weaklyIncomparable {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    (hweak : WeaklyIncomparable E) (T : ℕ) :
    LabelCounting.distinctCount E T ≤ (2 * T + 1) ^ (m - 1) := by
  rw [← pairwiseDistinctCount_eq_distinctCount hE T]
  exact pairwiseDistinctCount_le_of_weaklyIncomparable hE hweak T

/-- Polynomial growth form of the weak incomparability with signs:
`N_E(T) ≤ 2^{m - 1} (T + 1)^{m - 1}` for every `T ≥ 0`. -/
public theorem pairwiseDistinctCount_real_le_of_weaklyIncomparable {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    (hweak : WeaklyIncomparable E) (T : ℕ) :
    (pairwiseDistinctCount E T : ℝ) ≤
      (2 : ℝ) ^ (m - 1) * ((T : ℝ) + 1) ^ ((m - 1 : ℕ) : ℝ) := by
  have hnat : pairwiseDistinctCount E T ≤ (2 * (T + 1)) ^ (m - 1) :=
    (pairwiseDistinctCount_le_of_weaklyIncomparable hE hweak T).trans
      (Nat.pow_le_pow_left (by omega) (m - 1))
  have hreal : (pairwiseDistinctCount E T : ℝ) ≤ (((2 * (T + 1)) ^ (m - 1) : ℕ) : ℝ) :=
    Nat.cast_le.2 hnat
  rw [Real.rpow_natCast]
  calc (pairwiseDistinctCount E T : ℝ)
      ≤ (((2 * (T + 1)) ^ (m - 1) : ℕ) : ℝ) := hreal
    _ = (2 : ℝ) ^ (m - 1) * ((T : ℝ) + 1) ^ (m - 1) := by
        push_cast
        rw [mul_pow]

/-! ## Mixed-sign weak incomparability (the weak incomparability with mixed signs) -/

/-- For a dyadic family `E ⊆ 𝒟` weakly incomparable with mixed signs `(P, Pᶜ)`, the label
image of every admissible pairwise labelling excludes `+` on `P` and `-` on `Pᶜ`. -/
public theorem excludesSigns_labelImage_of_signedWeaklyIncomparable {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) {P : Finset (Fin m)}
    (hP : SignedWeaklyIncomparable E P) {T : ℕ}
    {H : Finset (Rectangle d)} {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}
    (hadm : AdmissiblePairwiseLabels E T H r) :
    LabelCounting.ExcludesSigns (LabelCounting.labelImage r H : Set (Fin m → Fin (T + 1)))
      Finset.univ (fun i => decide (i ∈ P)) := by
  have hex : ExcludesPattern E Finset.univ (fun i => if i ∈ P then (1 : SignType) else -1) :=
    ((signedIffExcludes m d E P).1 hP).2.2
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (if i ∈ P then (1 : SignType) else -1) ≠ 0 := by
    intro i _
    by_cases hi : i ∈ P
    · simp [hi]
    · rw [ite_eq_right hi]; decide
  have hres := excludesSigns_labelImage_of_pairwise hE hadm hne hex
  have hfun : (fun i : Fin m => decide ((if i ∈ P then (1 : SignType) else -1) = 1)) =
      (fun i : Fin m => decide (i ∈ P)) := by
    funext i
    by_cases hi : i ∈ P
    · simp [hi]
    · rw [ite_eq_right hi, decide_eq_false hi]; decide
  rwa [hfun] at hres

/-- Every incomparable subset of the label image of an admissible pairwise labelling on a
mixed-sign weakly incomparable dyadic family has cardinality at most `(2T + 1)^{m - 2}`. -/
public theorem card_incomparable_le_of_signedWeaklyIncomparable {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) {P : Finset (Fin m)}
    (hP : SignedWeaklyIncomparable E P) {T : ℕ}
    {H : Finset (Rectangle d)} {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}
    (hadm : AdmissiblePairwiseLabels E T H r)
    {A : Finset (Fin m → Fin (T + 1))} (hAV : A ⊆ LabelCounting.labelImage r H)
    (hA : IsIncomparable A) :
    A.card ≤ (2 * T + 1) ^ (m - 2) := by
  have hex : LabelCounting.ExcludesSigns (A : Set (Fin m → Fin (T + 1)))
      Finset.univ (fun i => decide (i ∈ P)) :=
    (excludesSigns_labelImage_of_signedWeaklyIncomparable hE hP hadm).mono
      (Finset.coe_subset.2 hAV)
  obtain ⟨ip, hip⟩ := hP.1
  obtain ⟨im, him⟩ := hP.2.1
  exact Signed.card_le_of_signedExclusion (fun i => decide (i ∈ P))
    ⟨ip, by simpa using hip⟩ ⟨im, by simpa using Finset.mem_compl.1 him⟩ A hA hex

/-- **Weak incomparability with mixed signs**: if `E ⊆ 𝒟` is weakly
incomparable with mixed signs `(P, Pᶜ)`, then `W_E(T) ≤ (2T + 1)^{m - 2}` for every
integer `T ≥ 0`. -/
public theorem pairwiseWidthCount_le_of_signedWeaklyIncomparable {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) {P : Finset (Fin m)}
    (hP : SignedWeaklyIncomparable E P) (T : ℕ) :
    pairwiseWidthCount E T ≤ (2 * T + 1) ^ (m - 2) := by
  exact pairwiseWidthCount_le fun H r hadm =>
    ambientWidth_le fun A hAV hA =>
      card_incomparable_le_of_signedWeaklyIncomparable hE hP hadm hAV hA

/-- Width count bound of the weak incomparability with mixed signs in the `LabelCounting.widthCount` convention. -/
public theorem widthCount_le_of_signedWeaklyIncomparable {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) {P : Finset (Fin m)}
    (hP : SignedWeaklyIncomparable E P) (T : ℕ) :
    LabelCounting.widthCount E T ≤ (2 * T + 1) ^ (m - 2) := by
  rw [← pairwiseWidthCount_eq_widthCount hE T]
  exact pairwiseWidthCount_le_of_signedWeaklyIncomparable hE hP T

/-- Polynomial growth form of the weak incomparability with mixed signs:
`W_E(T) ≤ 2^{m - 2} (T + 1)^{m - 2}` for every `T ≥ 0`. -/
public theorem pairwiseWidthCount_real_le_of_signedWeaklyIncomparable {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) {P : Finset (Fin m)}
    (hP : SignedWeaklyIncomparable E P) (T : ℕ) :
    (pairwiseWidthCount E T : ℝ) ≤
      (2 : ℝ) ^ (m - 2) * ((T : ℝ) + 1) ^ ((m - 2 : ℕ) : ℝ) := by
  have hnat : pairwiseWidthCount E T ≤ (2 * (T + 1)) ^ (m - 2) :=
    (pairwiseWidthCount_le_of_signedWeaklyIncomparable hE hP T).trans
      (Nat.pow_le_pow_left (by omega) (m - 2))
  have hreal : (pairwiseWidthCount E T : ℝ) ≤ (((2 * (T + 1)) ^ (m - 2) : ℕ) : ℝ) :=
    Nat.cast_le.2 hnat
  rw [Real.rpow_natCast]
  calc (pairwiseWidthCount E T : ℝ)
      ≤ (((2 * (T + 1)) ^ (m - 2) : ℕ) : ℝ) := hreal
    _ = (2 : ℝ) ^ (m - 2) * ((T : ℝ) + 1) ^ (m - 2) := by
        push_cast
        rw [mul_pow]

end Zygmund.DyadicFamilies.HalfOpen.Counts.Anchor
