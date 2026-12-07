module

public import Zygmund.Proofs.IntegerPowers.FiniteBlocksIntervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Coarsening and localization in the finite missing-label count -/

open scoped BigOperators

namespace Zygmund.Statements.IntegerPowers

noncomputable section

variable {m q k t b : ℕ}

@[expose] public def InNaturalBox (V : Finset (Fin m → ℕ)) (n : ℕ) : Prop :=
  ∀ v ∈ V, ∀ i, v i < n

@[expose] public def MissingNaturalLabels (V : Finset (Fin m → ℕ)) (k q : ℕ) : Prop :=
  ∀ A : Finset (Fin m), A.card = k + 1 → ¬ NaturalRealizesLabels V A q

@[expose] public def blockIndex (t : ℕ) (v : Fin m → ℕ) : Fin m → ℕ :=
  fun i => v i / t

@[expose] public def occupiedBlocks (V : Finset (Fin m → ℕ)) (t : ℕ) : Finset (Fin m → ℕ) := by
  classical
  exact V.image (blockIndex t)

@[expose] public def blockFibre (V : Finset (Fin m → ℕ)) (t : ℕ) (a : Fin m → ℕ) :
    Finset (Fin m → ℕ) := by
  classical
  exact V.filter (fun v => blockIndex t v = a)

public theorem mem_blockFibre {V : Finset (Fin m → ℕ)} {a v : Fin m → ℕ} :
    v ∈ blockFibre V t a ↔ v ∈ V ∧ blockIndex t v = a := by
  classical
  exact Finset.mem_filter

public theorem blockOffset_eq_sub {a v : Fin m → ℕ} (h : blockIndex t v = a) (i : Fin m) :
    v i % t = v i - t * a i := by
  have heq : v i / t = a i := congrFun h i
  have hsplit := Nat.mod_add_div (v i) t
  rw [heq] at hsplit
  omega

/-- Composing a label with integer division transfers the missing-vector
hypothesis to the occupied block indices. -/
public theorem missing_occupiedBlocks {V : Finset (Fin m → ℕ)} (h : MissingNaturalLabels V k q) :
    MissingNaturalLabels (occupiedBlocks V t) k q := by
  classical
  intro A hA ⟨labels, hl⟩
  let divMap : ℕ →o ℕ := ⟨fun v => v / t, fun _ _ huv => Nat.div_le_div_right huv⟩
  apply h A hA
  refine ⟨fun i => (labels i).comp divMap, fun w => ?_⟩
  obtain ⟨a, ha, haw⟩ := hl w
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
  exact ⟨v, hv, haw⟩

public theorem occupiedBlocks_inBox {V : Finset (Fin m → ℕ)} (ht : 0 < t)
    (h : InNaturalBox V (t * b)) : InNaturalBox (occupiedBlocks V t) b := by
  classical
  intro a ha i
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
  exact (Nat.div_lt_iff_lt_mul ht).mpr (by simpa only [mul_comm] using h v hv i)

private theorem image_blockRemainders_card (V : Finset (Fin m → ℕ)) (a : Fin m → ℕ) :
    ((blockFibre V t a).image (fun v i => v i % t)).card = (blockFibre V t a).card := by
  classical
  apply Finset.card_image_of_injOn
  intro u hu v hv huv
  apply funext
  intro i
  have hu' : u i / t = a i := congrFun (mem_blockFibre.mp hu).2 i
  have hv' : v i / t = a i := congrFun (mem_blockFibre.mp hv).2 i
  have hmod : u i % t = v i % t := congrFun huv i
  calc
    u i = u i % t + t * (u i / t) := (Nat.mod_add_div _ _).symm
    _ = v i % t + t * (v i / t) := by rw [hu', hv', hmod]
    _ = v i := Nat.mod_add_div _ _

/-- Translation to the `t`-box preserves the block fibre's cardinality.
Missing-coordinate hypotheses are preserved by the translate as well. -/
public theorem blockFibre_localBound {V : Finset (Fin m → ℕ)} (a : Fin m → ℕ) (ht : 0 < t)
    (h : MissingNaturalLabels (blockFibre V t a) k q)
    (count : ∀ U : Finset (Fin m → ℕ), InNaturalBox U t → MissingNaturalLabels U k q → U.card ≤ b) :
    (blockFibre V t a).card ≤ b := by
  classical
  rw [← image_blockRemainders_card V a]
  apply count
  · intro y hy i
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    exact Nat.mod_lt _ ht
  · intro A hA ⟨labels, hl⟩
    apply h A hA
    refine ⟨fun i => (labels i).comp ⟨fun x => x - t * a i,
      fun _ _ hxy => Nat.sub_le_sub_right hxy _⟩, fun w => ?_⟩
    obtain ⟨y, hy, hyw⟩ := hl w
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨v, hv, fun i => ?_⟩
    change labels i (v i - t * a i) = w i
    rw [← blockOffset_eq_sub (mem_blockFibre.mp hv).2]
    exact hyw i

/-- The cardinality bound for the full `n`-box. -/
public theorem card_le_naturalBox {V : Finset (Fin m → ℕ)} {n : ℕ} (h : InNaturalBox V n) :
    V.card ≤ n ^ m := by
  classical
  have hp := card_le_prod_of_coordinate_card V (fun _ => n) (fun i => by
    calc
      (V.image fun v => v i).card ≤ (Finset.range n).card := by
        apply Finset.card_le_card
        rintro x hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr (h v hv i)
      _ = n := Finset.card_range n)
  simpa using hp

/-- A block of side `t` has at most `t^m` points. -/
public theorem blockFibre_card_le {V : Finset (Fin m → ℕ)} (a : Fin m → ℕ) (ht : 0 < t) :
    (blockFibre V t a).card ≤ t ^ m := by
  classical
  rw [← image_blockRemainders_card V a]
  apply card_le_naturalBox
  intro y hy i
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
  exact Nat.mod_lt _ ht

/-- With no coordinate realizing all labels, each projection has at most
`q-1` values. -/
public theorem missing_zero_card {V : Finset (Fin m → ℕ)} (hq : 0 < q)
    (h : MissingNaturalLabels V 0 q) : V.card ≤ (q - 1) ^ m := by
  classical
  have hcoord (i : Fin m) : (V.image (fun v => v i)).card ≤ q - 1 := by
    by_contra! hc
    have hcount : q ≤ (V.image (fun v => v i)).card := by omega
    obtain ⟨a, ha, hmono⟩ := exists_orderedValues V (fun v => v i) hcount
    obtain ⟨label, hl⟩ := orderedIntervalLabels hq (fun r => a r i) (fun r => a r i)
      (fun r s hrs => hmono hrs)
    apply h {i} (by simp)
    refine ⟨fun _ => label, fun w => ?_⟩
    let j : ({i} : Finset (Fin m)) := ⟨i, Finset.mem_singleton_self _⟩
    refine ⟨a (w j), ha _, fun j' => ?_⟩
    have e : j' = j := Subtype.ext (Finset.mem_singleton.mp j'.2)
    subst j'
    exact hl (w j) (a (w j) i) le_rfl le_rfl
  simpa using card_le_prod_of_coordinate_card V (fun _ => q - 1) hcoord

end

end Zygmund.Statements.IntegerPowers
