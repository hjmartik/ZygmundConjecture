module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Monotone labels for ordered intervals -/

open scoped BigOperators

namespace Zygmund.Statements.IntegerPowers

/-- A nondecreasing label can be made constant with value `r` on the `r`-th
of any finite list of disjoint ordered intervals. -/
public theorem orderedIntervalLabels {α : Type*} [LinearOrder α] {q : ℕ} (hq : 0 < q)
    (lo hi : Fin q → α) (hsep : ∀ i j, i < j → hi i < lo j) :
    ∃ l : α →o Fin q, ∀ r x, lo r ≤ x → x ≤ hi r → l x = r := by
  classical
  let indices (x : α) := Finset.univ.filter (fun r : Fin q => lo r ≤ x)
  let label (x : α) : Fin q := ⟨(indices x).sup Fin.val, by
    apply Finset.sup_lt_iff hq |>.2
    exact fun i _ => i.isLt⟩
  refine ⟨⟨label, fun x y hxy => ?_⟩, ?_⟩
  · apply Fin.le_def.mpr
    change (indices x).sup Fin.val ≤ (indices y).sup Fin.val
    apply Finset.sup_mono
    intro r hr
    have hrx : lo r ≤ x := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrx.trans hxy⟩
  · intro r x hlo hhi
    apply Fin.ext
    change (indices x).sup Fin.val = r.val
    refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup ?_)
    · intro i hi'
      by_contra! hir
      exact (not_lt_of_ge ((Finset.mem_filter.mp hi').2.trans hhi)) (hsep r i hir)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩

/-- Monotone labels on the chosen coordinates realize all `q`-vectors of the box. -/
@[expose] public def NaturalRealizesLabels {m : ℕ} (V : Finset (Fin m → ℕ))
    (A : Finset (Fin m)) (q : ℕ) : Prop :=
  ∃ labels : A → (ℕ →o Fin q), ∀ w : A → Fin q, ∃ v ∈ V, ∀ i : A, labels i (v i) = w i

/-- More than `q-1` coordinate values give `q` points in strictly increasing
order in that coordinate. -/
public theorem exists_orderedValues {β : Type*} {q : ℕ} (H : Finset β) (value : β → ℕ)
    (h : q ≤ (H.image value).card) :
    ∃ a : Fin q → β, (∀ r, a r ∈ H) ∧ StrictMono (fun r => value (a r)) := by
  classical
  let e := (H.image value).orderEmbOfFin rfl
  have witness (r : Fin q) : ∃ a ∈ H, value a = e (Fin.castLE h r) :=
    Finset.mem_image.mp ((H.image value).orderEmbOfFin_mem rfl (Fin.castLE h r))
  choose a ha ha' using witness
  exact ⟨a, ha, fun i j hij => by
    change value (a i) < value (a j)
    rw [ha' i, ha' j]
    exact e.strictMono hij⟩

/-- Adding a coordinate realizes the larger box if the labels in the existing coordinates realize
every vector in every fibre of the label of the added coordinate. -/
public theorem realizes_insert_of_fibres {m q : ℕ} {V : Finset (Fin m → ℕ)}
    (A : Finset (Fin m)) {j : Fin m} (_hj : j ∉ A)
    (labels : A → (ℕ →o Fin q)) (last : ℕ →o Fin q)
    (h : ∀ (w : A → Fin q) (r : Fin q), ∃ v ∈ V,
      (∀ i : A, labels i (v i) = w i) ∧ last (v j) = r) :
    NaturalRealizesLabels V (insert j A) q := by
  classical
  let incl (i : A) : (insert j A : Finset (Fin m)) := ⟨i, Finset.mem_insert_of_mem i.2⟩
  let idx : (insert j A : Finset (Fin m)) := ⟨j, Finset.mem_insert_self _ _⟩
  let combined (i : (insert j A : Finset (Fin m))) : ℕ →o Fin q :=
    if hi : (i : Fin m) = j then last
    else labels ⟨i, (Finset.mem_insert.mp i.2).resolve_left hi⟩
  refine ⟨combined, fun w => ?_⟩
  obtain ⟨v, hv, hAtIncludedIndices, hAtAddedIndex⟩ := h (fun i => w (incl i)) (w idx)
  refine ⟨v, hv, fun i => ?_⟩
  by_cases hi : (i : Fin m) = j
  · have heq : i = idx := Subtype.ext hi
    simpa [combined, heq, idx] using hAtAddedIndex
  · let a : A := ⟨i, (Finset.mem_insert.mp i.2).resolve_left hi⟩
    have heq : incl a = i := Subtype.ext rfl
    dsimp only [combined]
    rw [dite_eq_right hi]
    exact (hAtIncludedIndices a).trans (congrArg w heq)

/-- The cardinality of a finite set of tuples is bounded by the product of
the cardinalities of its coordinate projections. -/
public theorem card_le_prod_of_coordinate_card {m : ℕ} (V : Finset (Fin m → ℕ))
    (bound : Fin m → ℕ) (hbound : ∀ i, (V.image (fun v => v i)).card ≤ bound i) :
    V.card ≤ ∏ i, bound i := by
  classical
  let store : V → (∀ i : Fin m, (V.image (fun v => v i) : Finset ℕ)) :=
    fun v i => ⟨v.val i, Finset.mem_image_of_mem _ v.2⟩
  have inj : Function.Injective store := by
    intro u v huv
    apply Subtype.ext
    exact funext fun i => congrArg Subtype.val (congrFun huv i)
  calc
    V.card = Fintype.card V := (Fintype.card_coe V).symm
    _ ≤ Fintype.card (∀ i : Fin m, (V.image (fun v => v i) : Finset ℕ)) :=
      Fintype.card_le_of_injective store inj
    _ = ∏ i : Fin m, (V.image (fun v => v i)).card := by simp [Fintype.card_pi]
    _ ≤ _ := Finset.prod_le_prod fun i _ => hbound i

end Zygmund.Statements.IntegerPowers
