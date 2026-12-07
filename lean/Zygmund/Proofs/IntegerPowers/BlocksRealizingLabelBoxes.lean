module

public import Zygmund.Proofs.IntegerPowers.FiniteBlocks
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Powerset

/-! # Counting the blocks that realize a full label box -/

open scoped BigOperators

namespace Zygmund.Statements.IntegerPowers

noncomputable section

variable {m q k t b : ℕ}

@[expose] public def heavyBlocks (V : Finset (Fin m → ℕ)) (t k q : ℕ) : Finset (Fin m → ℕ) := by
  classical
  exact (occupiedBlocks V t).filter (fun a =>
    ∃ A : Finset (Fin m), A.card = k ∧ NaturalRealizesLabels (blockFibre V t a) A q)

public theorem mem_heavyBlocks {V : Finset (Fin m → ℕ)} {a : Fin m → ℕ} :
    a ∈ heavyBlocks V t k q ↔ a ∈ occupiedBlocks V t ∧
      ∃ A : Finset (Fin m), A.card = k ∧ NaturalRealizesLabels (blockFibre V t a) A q := by
  classical
  exact Finset.mem_filter

/-- With fixed block coordinates and fixed realizing labels on `A`, at most
`(q-1)^(m-|A|)` blocks can share those data. -/
public theorem fixedHeavyGroup_card {V H : Finset (Fin m → ℕ)} (hq : 0 < q)
    (A : Finset (Fin m)) (u : A → ℕ) (labels : A → (ℕ →o Fin q))
    (hV : MissingNaturalLabels V A.card q)
    (hH : ∀ a ∈ H, (∀ i : A, a i = u i) ∧
      (∀ w : A → Fin q, ∃ v ∈ blockFibre V t a, ∀ i : A, labels i (v i) = w i)) :
    H.card ≤ (q - 1) ^ (m - A.card) := by
  classical
  have hcard (j : Fin m) : (H.image (fun a => a j)).card ≤ if j ∈ A then 1 else q - 1 := by
    by_cases hj : j ∈ A
    · rw [ite_eq_left hj]
      refine (Finset.card_le_card (show H.image (fun a => a j) ⊆ {u ⟨j, hj⟩} from ?_)).trans ?_
      · intro z hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_singleton.mpr ((hH a ha).1 ⟨j, hj⟩)
      · simp
    · rw [ite_eq_right hj]
      by_contra! hlarge
      have hqj : q ≤ (H.image (fun a => a j)).card := by omega
      obtain ⟨a, ha, hmono⟩ := exists_orderedValues H (fun u => u j) hqj
      obtain ⟨r, hr⟩ := orderedIntervalLabels hq (fun l => a l j) (fun l => a l j)
        (fun _ _ h => hmono h)
      let divMap : ℕ →o ℕ := ⟨fun x => x / t, fun _ _ hxy => Nat.div_le_div_right hxy⟩
      apply hV (insert j A) (Finset.card_insert_of_notMem hj)
      refine realizes_insert_of_fibres A hj labels (r.comp divMap) (fun w l => ?_)
      obtain ⟨v, hv, hvw⟩ := (hH (a l) (ha l)).2 w
      obtain ⟨hvV, hvA⟩ := mem_blockFibre.mp hv
      refine ⟨v, hvV, hvw, ?_⟩
      change r (v j / t) = l
      have heq : v j / t = a l j := congrFun hvA j
      rw [heq]
      exact hr l _ le_rfl le_rfl
  calc
    _ ≤ ∏ j, (if j ∈ A then 1 else q - 1) := card_le_prod_of_coordinate_card H _ hcard
    _ = (q - 1) ^ (m - A.card) := by
      have hf : (Finset.univ.filter (fun i : Fin m => i ∉ A)) = Aᶜ := by ext; simp
      rw [Finset.prod_ite, hf]
      simp [Finset.card_compl]

private def offsetInBlock (ht : 0 < t) (u : ℕ) : ℕ →o Fin t :=
  ⟨fun x => ⟨min (x - t * u) (t - 1),
      (min_le_right _ _).trans_lt (by omega)⟩,
    fun _ _ h => Fin.le_def.mpr (min_le_min_right _ (Nat.sub_le_sub_right h _))⟩

private theorem offsetInBlock_apply (ht : 0 < t) {a v : Fin m → ℕ}
    (h : blockIndex t v = a) (i : Fin m) :
    offsetInBlock ht (a i) (v i) = ⟨v i % t, Nat.mod_lt _ ht⟩ := by
  apply Fin.ext
  change min (v i - t * a i) (t - 1) = v i % t
  rw [← blockOffset_eq_sub h i, min_eq_left (by have := Nat.mod_lt (v i) ht; omega)]

private abbrev GroupChoices (A : Finset (Fin m)) (b t q : ℕ) :=
  (A → Fin b) × (A → Fin t → Fin q)

private def heavyGroup (V : Finset (Fin m → ℕ)) (A : Finset (Fin m)) (ht : 0 < t)
    (data : GroupChoices A b t q) : Finset (Fin m → ℕ) := by
  classical
  exact (occupiedBlocks V t).filter fun a =>
    (∀ i : A, a i = (data.1 i).val) ∧ (∀ i : A, Monotone (data.2 i)) ∧
    ∀ w : A → Fin q, ∃ v ∈ blockFibre V t a,
      ∀ i : A, data.2 i ⟨v i % t, Nat.mod_lt _ ht⟩ = w i

private theorem heavyGroup_card {V : Finset (Fin m → ℕ)} (hq : 0 < q) (A : Finset (Fin m))
    (ht : 0 < t) (data : GroupChoices A b t q) (hV : MissingNaturalLabels V A.card q) :
    (heavyGroup V A ht data).card ≤ (q - 1) ^ (m - A.card) := by
  classical
  by_cases hmono : ∀ i : A, Monotone (data.2 i)
  · let label (i : A) : ℕ →o Fin q :=
      (⟨data.2 i, hmono i⟩ : Fin t →o Fin q).comp (offsetInBlock ht (data.1 i).val)
    refine fixedHeavyGroup_card (t := t) hq A (fun i => (data.1 i).val) label hV (fun a ha => ?_)
    have hd := (Finset.mem_filter.mp ha).2
    refine ⟨hd.1, fun w => ?_⟩
    obtain ⟨v, hv, hw⟩ := hd.2.2 w
    refine ⟨v, hv, fun i => ?_⟩
    change data.2 i (offsetInBlock ht _ _) = _
    rw [← hd.1 i, offsetInBlock_apply ht (mem_blockFibre.mp hv).2]
    exact hw i
  · have hempty : heavyGroup V A ht data = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hmono (Finset.mem_filter.mp ha).2.2.1
    simp [hempty]

private theorem heavyGroup_cover {V : Finset (Fin m → ℕ)} {a : Fin m → ℕ}
    (A : Finset (Fin m)) (ht : 0 < t) (hbox : InNaturalBox (occupiedBlocks V t) b)
    (ha : a ∈ occupiedBlocks V t) (hlabels : NaturalRealizesLabels (blockFibre V t a) A q) :
    ∃ data : GroupChoices A b t q, a ∈ heavyGroup V A ht data := by
  classical
  obtain ⟨labels, hl⟩ := hlabels
  let u (i : A) : Fin b := ⟨a i, hbox a ha i⟩
  let g (i : A) (x : Fin t) : Fin q := labels i (t * a i + x.val)
  refine ⟨(u, g), Finset.mem_filter.mpr ⟨ha, fun _ => rfl, ?_, fun w => ?_⟩⟩
  · intro i x y hxy
    exact (labels i).monotone (Nat.add_le_add_left (Fin.le_def.mp hxy) _)
  · obtain ⟨v, hv, hw⟩ := hl w
    refine ⟨v, hv, fun i => ?_⟩
    change labels i (t * a i + v i % t) = w i
    have hd : v i / t = a i := congrFun (mem_blockFibre.mp hv).2 i
    rw [← hd, Nat.add_comm, Nat.mod_add_div]
    exact hw i

private theorem allGroups_card {V : Finset (Fin m → ℕ)} (hq : 0 < q) (A : Finset (Fin m))
    (ht : 0 < t) (hV : MissingNaturalLabels V A.card q) :
    ((Finset.univ : Finset (GroupChoices A b t q)).biUnion (heavyGroup V A ht)).card ≤
      b ^ A.card * ((q ^ t) ^ A.card * (q - 1) ^ (m - A.card)) := by
  classical
  calc
    _ ≤ ∑ data : GroupChoices A b t q, (heavyGroup V A ht data).card := Finset.card_biUnion_le
    _ ≤ ∑ _data : GroupChoices A b t q, (q - 1) ^ (m - A.card) :=
      Finset.sum_le_sum fun data _ => heavyGroup_card hq A ht data hV
    _ = _ := by simp [GroupChoices, mul_assoc]

/-- The heavy blocks cost a constant times `b^k`. The constant counts all
label restrictions on a block, which also bounds the number of monotone
surjections used in the proof. -/
public theorem heavyBlocks_card_le {V : Finset (Fin m → ℕ)} (hq : 0 < q) (ht : 0 < t)
    (hbox : InNaturalBox V (t * b)) (hV : MissingNaturalLabels V k q) :
    (heavyBlocks V t k q).card ≤
      (Fintype.card (Finset (Fin m)) * ((q ^ t) ^ k * (q - 1) ^ (m - k))) * b ^ k := by
  classical
  let subsets := Finset.univ.filter (fun A : Finset (Fin m) => A.card = k)
  let groups (A : Finset (Fin m)) :=
    (Finset.univ : Finset (GroupChoices A b t q)).biUnion (heavyGroup V A ht)
  have hcover : heavyBlocks V t k q ⊆ subsets.biUnion groups := by
    intro a ha
    obtain ⟨haG, A, hA, hl⟩ := mem_heavyBlocks.mp ha
    obtain ⟨data, hdata⟩ := heavyGroup_cover A ht (occupiedBlocks_inBox ht hbox) haG hl
    exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩,
      Finset.mem_biUnion.mpr ⟨data, Finset.mem_univ _, hdata⟩⟩
  calc
    _ ≤ (subsets.biUnion groups).card := Finset.card_le_card hcover
    _ ≤ ∑ A ∈ subsets, (groups A).card := Finset.card_biUnion_le
    _ ≤ ∑ _A ∈ subsets, b ^ k * ((q ^ t) ^ k * (q - 1) ^ (m - k)) := by
      apply Finset.sum_le_sum
      intro A hA
      have hk : A.card = k := (Finset.mem_filter.mp hA).2
      have hlabel : MissingNaturalLabels V A.card q := hk.symm ▸ hV
      simpa only [groups, hk] using allGroups_card hq A ht hlabel (b := b)
    _ = subsets.card * (b ^ k * ((q ^ t) ^ k * (q - 1) ^ (m - k))) := by simp
    _ ≤ Fintype.card (Finset (Fin m)) * (b ^ k * ((q ^ t) ^ k * (q - 1) ^ (m - k))) :=
      Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    _ = _ := by ac_rfl

end

end Zygmund.Statements.IntegerPowers
