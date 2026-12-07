module

public import Zygmund.Statements.FiniteLabels

/-! # The minimum-coordinate injection in the second proof of Rey’s conjecture and the associated estimates -/

namespace Zygmund.Proofs.Supporting
open _root_.Zygmund.Specification _root_.Zygmund.Statements
public theorem minimumCoordinateLabelBound : MinimumCoordinateLabelBound := by
  classical
  intro m T hm V hV
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let least (u : Fin m → Fin (T + 1)) := Finset.univ.inf' Finset.univ_nonempty u
  let w (u : Fin m → Fin (T + 1)) (i : Fin m) : Fin (T + 1) :=
    ⟨(u i).val - (least u).val, lt_of_le_of_lt (Nat.sub_le _ _) (u i).isLt⟩
  let boundary := Finset.univ.filter (fun u : Fin m → Fin (T + 1) => ∃ i, u i = 0)
  have inj : Set.InjOn w V := by
    intro u hu v hv huv
    have same (i : Fin m) : (u i).val + (least v).val = (v i).val + (least u).val := by
      have h := congrArg Fin.val (congrFun huv i)
      change (u i).val - (least u).val = (v i).val - (least v).val at h
      have hu' : (least u).val ≤ (u i).val := Finset.inf'_le u (Finset.mem_univ i)
      have hv' : (least v).val ≤ (v i).val := Finset.inf'_le v (Finset.mem_univ i)
      omega
    rcases lt_trichotomy (least u).val (least v).val with h | h | h
    · exact (hV u hu v hv (fun i => Fin.lt_def.mpr (by have := same i; omega))).elim
    · exact funext fun i => Fin.ext (by have := same i; omega)
    · exact (hV v hv u hu (fun i => Fin.lt_def.mpr (by have := same i; omega))).elim
  have maps (u : Fin m → Fin (T + 1)) : w u ∈ boundary := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty u
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext (by
      change (u i).val - (least u).val = 0
      change least u = u i at hi
      rw [hi, Nat.sub_self])⟩
  refine ⟨inj, fun u _ => maps u, Finset.card_le_card_of_injOn w (fun u _ => maps u) inj, ?_⟩
  let shift : (Fin m → Fin T) ↪ (Fin m → Fin (T + 1)) :=
    ⟨fun v i => (v i).succ, fun _ _ h => funext fun i => Fin.succ_injective _ (congrFun h i)⟩
  have complement : boundary = Finset.univ \ Finset.univ.map shift := by
    ext u
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_map]
    constructor
    · rintro ⟨i, hi⟩ ⟨v, hv⟩
      have h := congrFun hv i
      exact (Fin.succ_ne_zero _ (h.trans hi))
    · intro h
      by_contra! hpos
      exact h ⟨fun i => (u i).pred (hpos i), funext fun i => Fin.succ_pred _ (hpos i)⟩
  change boundary.card = _
  rw [complement, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

end Zygmund.Proofs.Supporting
