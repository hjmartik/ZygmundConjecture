module

public import Mathlib.Data.Int.Interval
public import Zygmund.Counting.FiniteFamilies.Projections

/-!
# Counting incomparable labels under a signed exclusion

The coordinates are split into two nonempty sign groups, encoded by
`P : Fin m → Bool`: the plus group `P_+ = {i | P i = true}` and the minus group
`P_- = {i | P i = false}`. The signed condition excludes the full pattern with
`+` on `P_+` and `-` on `P_-`, that is, no ordered pair of label vectors
increases strictly on `P_+` and decreases strictly on `P_-`.

This module proves the width bound for mixed-sign label vectors: a
coordinatewise antichain of label vectors in `{0, …, T}^m` satisfying this
exclusion has at most `(2T + 1)^(m - 2)` members. The proof fixes one coordinate
in each group and maps a vector to the differences of its other labels from the
fixed label of the same group.

The estimate counts rectangles. Passing from rectangles to their labels is a
separate step: at a common point, labels that are monotone under inclusion carry
the signed exclusion to the label image, and the number of rectangles equals the
size of that image when the labels are pairwise incomparable.
-/

@[expose] public section

namespace Zygmund.DyadicFamilies.Signed

open Zygmund.DyadicFamilies.LabelCounting

variable {m T : ℕ}

/-- The box of difference vectors: entry `0` at the two fixed coordinates
`i₊, i₋` and entries in `{-T, …, T}` elsewhere. -/
def differenceBox (T : ℕ) (ip im : Fin m) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun i => if i = ip ∨ i = im then {0} else Finset.Icc (-(T : ℤ)) T

/-- For distinct fixed coordinates the difference box has `(2T + 1)^(m - 2)` points. -/
theorem card_differenceBox (T : ℕ) {ip im : Fin m} (hne : ip ≠ im) :
    (differenceBox T ip im).card = (2 * T + 1) ^ (m - 2) := by
  classical
  have hIcc : (Finset.Icc (-(T : ℤ)) T).card = 2 * T + 1 := by
    rw [Int.card_Icc]
    omega
  rw [differenceBox, Fintype.card_piFinset]
  have hterm : ∀ i : Fin m,
      ((if i = ip ∨ i = im then ({0} : Finset ℤ) else Finset.Icc (-(T : ℤ)) T)).card =
        if i = ip ∨ i = im then 1 else 2 * T + 1 := by
    intro i
    split_ifs <;> simp [hIcc]
  simp only [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have hpair : (Finset.univ.filter fun i : Fin m => i = ip ∨ i = im) = {ip, im} := by
    ext i
    simp
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => i = ip ∨ i = im)
  rw [hpair, Finset.card_pair hne, Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- The difference map of the weak incomparability with mixed signs: each label is replaced by its
difference from the label at the fixed coordinate `i₊` or `i₋` of its sign group. -/
def signedDifference (P : Fin m → Bool) (ip im : Fin m) (v : Fin m → Fin (T + 1)) :
    Fin m → ℤ :=
  fun i => ((v i : ℕ) : ℤ) - ((v (if P i then ip else im) : ℕ) : ℤ)

/-- Finite core of the weak incomparability with mixed signs. -/
theorem card_le_of_signedExclusion (P : Fin m → Bool)
    (hplus : ∃ i, P i = true) (hminus : ∃ i, P i = false)
    (V : Finset (Fin m → Fin (T + 1)))
    (hanti : IsAntichain (· ≤ ·) (V : Set (Fin m → Fin (T + 1))))
    (hsigned : ExcludesSigns (V : Set (Fin m → Fin (T + 1))) Finset.univ P) :
    V.card ≤ (2 * T + 1) ^ (m - 2) := by
  obtain ⟨ip, hip⟩ := hplus
  obtain ⟨im, him⟩ := hminus
  have hne : ip ≠ im := by
    rintro rfl
    rw [hip] at him
    exact Bool.noConfusion him
  rw [← card_differenceBox T hne]
  refine Finset.card_le_card_of_injOn (signedDifference P ip im) ?_ ?_
  · -- The `m - 2` free entries are differences of labels in `{0, …, T}`.
    intro v _
    simp only [Finset.mem_coe, differenceBox, Fintype.mem_piFinset]
    intro i
    have hvi := (v i).isLt
    split_ifs with h
    · rcases h with rfl | rfl <;> simp [signedDifference, hip, him]
    · have hvr := (v (if P i then ip else im)).isLt
      simp only [signedDifference, Finset.mem_Icc]
      omega
  · -- Injectivity: equal images make `v - u` constant on each sign group.
    intro u hu v hv huv
    by_contra hne'
    have hc : ∀ i, ((v i : ℕ) : ℤ) - (u i : ℕ) =
        ((v (if P i then ip else im) : ℕ) : ℤ) - (u (if P i then ip else im) : ℕ) := by
      intro i
      have := congrFun huv i
      simp only [signedDifference] at this
      omega
    have hcp : ∀ i, P i = true → ((v i : ℕ) : ℤ) - (u i : ℕ) = ((v ip : ℕ) : ℤ) - (u ip : ℕ) :=
      fun i hi => by simpa [hi] using hc i
    have hcm : ∀ i, P i = false → ((v i : ℕ) : ℤ) - (u i : ℕ) = ((v im : ℕ) : ℤ) - (u im : ℕ) :=
      fun i hi => by simpa [hi] using hc i
    -- Both group constants of one weak sign would make the labels comparable.
    have hle : ∀ a b : Fin m → Fin (T + 1), a ∈ V → b ∈ V → a ≠ b →
        (∀ i, ((a i : ℕ) : ℤ) ≤ (b i : ℕ)) → False := fun a b ha hb hab h =>
      hanti ha hb hab fun i => by
        rw [Fin.le_iff_val_le_val]
        exact_mod_cast h i
    -- A strict increase on `P₊` with a strict decrease on `P₋` is the excluded pattern.
    have hreal : ∀ a b : Fin m → Fin (T + 1), a ∈ V → b ∈ V →
        (∀ i, P i = true → ((a i : ℕ) : ℤ) < (b i : ℕ)) →
        (∀ i, P i = false → ((b i : ℕ) : ℤ) < (a i : ℕ)) → False :=
      fun a b ha hb hpl hmi => hsigned a ha b hb fun i _ => by
        cases hPi : P i
        · simp only [StrictSign, Bool.false_eq_true, ↓reduceIte, Fin.lt_def]
          exact_mod_cast hmi i hPi
        · simp only [StrictSign, ↓reduceIte, Fin.lt_def]
          exact_mod_cast hpl i hPi
    have hgroup : ∀ i, (P i = true ∨ P i = false) := fun i => by cases P i <;> simp
    rcases le_or_gt 0 (((v ip : ℕ) : ℤ) - (u ip : ℕ)) with hpl | hpl <;>
      rcases le_or_gt 0 (((v im : ℕ) : ℤ) - (u im : ℕ)) with hmi | hmi
    · refine hle u v hu hv hne' fun i => ?_
      rcases hgroup i with hi | hi
      · have := hcp i hi; omega
      · have := hcm i hi; omega
    · by_cases hz : ((v ip : ℕ) : ℤ) - (u ip : ℕ) = 0
      · refine hle v u hv hu (Ne.symm hne') fun i => ?_
        rcases hgroup i with hi | hi
        · have := hcp i hi; omega
        · have := hcm i hi; omega
      · refine hreal u v hu hv (fun i hi => ?_) (fun i hi => ?_)
        · have := hcp i hi; omega
        · have := hcm i hi; omega
    · by_cases hz : ((v im : ℕ) : ℤ) - (u im : ℕ) = 0
      · refine hle v u hv hu (Ne.symm hne') fun i => ?_
        rcases hgroup i with hi | hi
        · have := hcp i hi; omega
        · have := hcm i hi; omega
      · refine hreal v u hv hu (fun i hi => ?_) (fun i hi => ?_)
        · have := hcp i hi; omega
        · have := hcm i hi; omega
    · refine hle v u hv hu (Ne.symm hne') fun i => ?_
      rcases hgroup i with hi | hi
      · have := hcp i hi; omega
      · have := hcm i hi; omega

end Zygmund.DyadicFamilies.Signed
