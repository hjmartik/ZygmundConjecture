module

public import Zygmund.Counting.SignedCounts.Intersection

/-!
# Bounds for label counts

The coordinate-sum partition compares the number of labels with the width.
Coordinate projection gives the uniform upper width bound. Nested cube chains
realize prescribed coordinate orders in a dyadic grid.
-/

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
  Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open scoped Classical

namespace Zygmund.DyadicFamilies.HalfOpen.Counts.FullGrid

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## General comparison of the two counts -/

/-- For every family `E` and integer `T ≥ 0`, `W_E(T) ≤ N_E(T)`. -/
public theorem pairwiseWidthCount_le_pairwiseDistinctCount
    (E : Set (Rectangle d)) (T : ℕ) :
    pairwiseWidthCount E T ≤ pairwiseDistinctCount E T := by
  obtain ⟨H, r, hadm, hw⟩ := exists_ambientWidth_eq_pairwiseWidthCount E T
  rw [← hw]
  exact (ambientWidth_le_card _).trans (card_labelImage_le_pairwiseDistinctCount hadm)

/-- For every family `E` and integer `T ≥ 0`, `N_E(T) ≤ (mT + 1) W_E(T)`, by grouping
label vectors according to their coordinate sum. -/
public theorem pairwiseDistinctCount_le_mul_pairwiseWidthCount
    (E : Set (Rectangle d)) (T : ℕ) :
    pairwiseDistinctCount E T ≤ (m * T + 1) * pairwiseWidthCount E T := by
  obtain ⟨H, r, hadm, hN⟩ := exists_card_eq_pairwiseDistinctCount E T
  rw [← hN]
  calc (LabelCounting.labelImage r H).card
      ≤ (m * T + 1) * Zygmund.IncomparableLabelVectors.width (LabelCounting.labelImage r H) :=
        Zygmund.IncomparableLabelVectors.card_le_mul_width _
    _ = (m * T + 1) * ambientWidth (LabelCounting.labelImage r H) := by
        rw [← ambientWidth_eq_width]
    _ ≤ (m * T + 1) * pairwiseWidthCount E T :=
        Nat.mul_le_mul_left _ (ambientWidth_labelImage_le_pairwiseWidthCount hadm)

/-- Combined count comparison: `W_E(T) ≤ N_E(T) ≤ (mT + 1) W_E(T)` for every family `E`
and integer `T ≥ 0`. -/
public theorem count_comparison (E : Set (Rectangle d)) (T : ℕ) :
    pairwiseWidthCount E T ≤ pairwiseDistinctCount E T ∧
      pairwiseDistinctCount E T ≤ (m * T + 1) * pairwiseWidthCount E T := by
  exact ⟨pairwiseWidthCount_le_pairwiseDistinctCount E T,
    pairwiseDistinctCount_le_mul_pairwiseWidthCount E T⟩

/-! ## Universal upper bounds -/

/-- Every family `E` satisfies `N_E(T) ≤ (T + 1)^m`. -/
public theorem pairwiseDistinctCount_le_pow (E : Set (Rectangle d)) (T : ℕ) :
    pairwiseDistinctCount E T ≤ (T + 1) ^ m := by
  exact pairwiseDistinctCount_le fun H r _ => LabelCounting.card_labelImage_le r H

/-- Every incomparable subset of `{0, …, T}^m` has cardinality at most `(T + 1)^{m - 1}`:
projection onto the first `m - 1` coordinates is injective on any incomparable subset. -/
public theorem card_incomparable_le_pow_pred {T : ℕ}
    (A : Finset (Fin m → Fin (T + 1))) (hA : IsIncomparable A) :
    A.card ≤ (T + 1) ^ (m - 1) := by
  cases m with
  | zero =>
    calc A.card ≤ Fintype.card (Fin 0 → Fin (T + 1)) := Finset.card_le_univ A
      _ = (T + 1) ^ (0 - 1) := by simp
  | succ n =>
    have hinj : Set.InjOn (fun v : Fin (n + 1) → Fin (T + 1) => Fin.init v)
        (A : Set (Fin (n + 1) → Fin (T + 1))) := by
      intro u hu v hv huv
      by_contra hne
      have hcoord : ∀ i : Fin n, u i.castSucc = v i.castSucc := fun i => congrFun huv i
      rcases le_total (u (Fin.last n)) (v (Fin.last n)) with hlast | hlast
      · refine hA hu hv hne fun i => ?_
        exact Fin.lastCases hlast (fun j => le_of_eq (hcoord j)) i
      · refine hA hv hu (Ne.symm hne) fun i => ?_
        exact Fin.lastCases hlast (fun j => le_of_eq (hcoord j).symm) i
    calc A.card = (A.image (fun v : Fin (n + 1) → Fin (T + 1) => Fin.init v)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin n → Fin (T + 1)) := Finset.card_le_univ _
      _ = (T + 1) ^ (n + 1 - 1) := by simp

/-- The largest incomparable subset of any `V ⊆ {0, …, T}^m` has size at most
`(T + 1)^{m - 1}`. -/
public theorem ambientWidth_le_pow_pred {T : ℕ} (V : Finset (Fin m → Fin (T + 1))) :
    ambientWidth V ≤ (T + 1) ^ (m - 1) := by
  exact ambientWidth_le fun A _ hA => card_incomparable_le_pow_pred A hA

/-- Every family `E` satisfies `W_E(T) ≤ (T + 1)^{m - 1}`. -/
public theorem pairwiseWidthCount_le_pow_pred (E : Set (Rectangle d)) (T : ℕ) :
    pairwiseWidthCount E T ≤ (T + 1) ^ (m - 1) := by
  exact pairwiseWidthCount_le fun H r _ => ambientWidth_le_pow_pred (LabelCounting.labelImage r H)

/-! ## Nested-cube lower witnesses on the full dyadic grid -/

/-- In a dyadic cube grid of positive dimension, there is a strictly nested chain of
`T + 1` pairwise intersecting cubes indexed by `0, …, T`. -/
public theorem exists_nested_cube_chain {n : ℕ} (hn : 0 < n) (D : CubeGrid n) (T : ℕ) :
    ∃ Q : Fin (T + 1) → BoxIntegral.Box (Fin n),
      (∀ a : Fin (T + 1), Q a ∈ D.cubes (a.val : ℤ)) ∧
      (∀ a b, a ≤ b ↔ cubeIco (Q a) ⊆ cubeIco (Q b)) ∧
      (∀ a b, (cubeIco (Q a) ∩ cubeIco (Q b)).Nonempty) := by
  choose Q hQmem hQ0 using fun a : Fin (T + 1) => D.covers (a.val : ℤ) 0
  have hinter : ∀ a b : Fin (T + 1), (cubeIco (Q a) ∩ cubeIco (Q b)).Nonempty := fun a b =>
    cubeIco_inter_nonempty_iff_coe.2
      ⟨0, (BoxIntegral.Box.mem_coe (Q a)).2 (hQ0 a), (BoxIntegral.Box.mem_coe (Q b)).2 (hQ0 b)⟩
  refine ⟨Q, hQmem, fun a b => ⟨fun hab => ?_, fun hsub => ?_⟩, hinter⟩
  · rcases le_or_le_of_inter (hQmem a) (hQmem b) (hinter a b) with h | h
    · exact cubeIco_subset_iff.2 h
    · have hba : (b.val : ℤ) ≤ (a.val : ℤ) := exponent_le_of_le hn (hQmem b) (hQmem a) h
      have hab' : a.val ≤ b.val := Fin.le_def.1 hab
      have heq : a = b := Fin.ext (by omega)
      rw [heq]
  · have hle : (a.val : ℤ) ≤ (b.val : ℤ) :=
      exponent_le_of_le hn (hQmem a) (hQmem b) (cubeIco_subset_iff.1 hsub)
    exact Fin.le_def.2 (by omega)

end Zygmund.DyadicFamilies.HalfOpen.Counts.FullGrid
