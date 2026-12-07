module

public import Zygmund.Statements.IntegerPowers
public import Zygmund.Proofs.IntegerPowers.BlocksRealizingLabelBoxes
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! # The finite missing-label estimate -/

open scoped BigOperators

namespace Zygmund.Statements.IntegerPowers
open _root_.Zygmund.Specification
noncomputable section

variable {m q k t b : ℕ}

private theorem lightAndHeavy_sum {V : Finset (Fin m → ℕ)} {L : ℕ}
    (hk : 0 < k) (ht : 0 < t)
    (lightBound : ∀ U : Finset (Fin m → ℕ), InNaturalBox U t →
      MissingNaturalLabels U (k - 1) q → U.card ≤ L) :
    V.card ≤ L * (occupiedBlocks V t).card + t ^ m * (heavyBlocks V t k q).card := by
  classical
  let G := occupiedBlocks V t
  let H := heavyBlocks V t k q
  let count (a : Fin m → ℕ) := (blockFibre V t a).card
  have hsub : H ⊆ G := fun _ ha => (mem_heavyBlocks.mp ha).1
  have hlight (a : Fin m → ℕ) (ha : a ∈ G \ H) : count a ≤ L := by
    obtain ⟨haG, haH⟩ := Finset.mem_sdiff.mp ha
    refine blockFibre_localBound a ht (fun A hA hreal => haH ?_) lightBound
    exact mem_heavyBlocks.mpr ⟨haG, A, by omega, hreal⟩
  have hpart : (G \ H) ∪ H = G := Finset.sdiff_union_of_subset hsub
  have hdis : Disjoint (G \ H) H :=
    Finset.disjoint_left.mpr fun _ ha hh => (Finset.mem_sdiff.mp ha).2 hh
  calc
    V.card = ∑ a ∈ G, count a := Finset.card_eq_sum_card_image (blockIndex t) V
    _ = (∑ a ∈ (G \ H), count a) + ∑ a ∈ H, count a := by
      rw [← Finset.sum_union hdis, hpart]
    _ ≤ (∑ _a ∈ (G \ H), L) + ∑ _a ∈ H, t ^ m :=
      Nat.add_le_add (Finset.sum_le_sum hlight)
        (Finset.sum_le_sum fun a _ => blockFibre_card_le a ht)
    _ = (G \ H).card * L + H.card * t ^ m := by simp
    _ ≤ _ := by
      rw [Nat.mul_comm L, Nat.mul_comm (t ^ m)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)) _

private theorem missing_card_for_k (m q : ℕ) (hq : 2 ≤ q) (k : ℕ) (hk : k < m) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ V : Finset (Fin m → ℕ),
      InNaturalBox V n → MissingNaturalLabels V k q → V.card ≤ C * n ^ k := by
  induction k with
  | zero =>
      refine ⟨max 1 ((q - 1) ^ m), by omega, fun n _ V _ hV => ?_⟩
      simpa using (missing_zero_card (q := q) (by omega) hV).trans (le_max_right _ _)
  | succ k ih =>
      obtain ⟨C, hC, hsmaller⟩ := ih (by omega)
      let t := max q (2 * C)
      let K := Fintype.card (Finset (Fin m)) * ((q ^ t) ^ (k + 1) * (q - 1) ^ (m - (k + 1)))
      let D := 2 * (1 + t ^ m * K)
      have htq : q ≤ t := le_max_left _ _
      have htC : 2 * C ≤ t := le_max_right _ _
      have ht : 0 < t := by omega
      have hD : 0 < D := by dsimp only [D]; omega
      have hscale : C * t ^ k * D + t ^ m * K ≤ D * t ^ (k + 1) := by
        have hfirst : 2 * (C * t ^ k * D) ≤ D * t ^ (k + 1) := by
          calc
            _ = (2 * C) * t ^ k * D := by ac_rfl
            _ ≤ t * t ^ k * D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ htC)
            _ = _ := by rw [pow_succ']; ac_rfl
        have hsecond : 2 * (t ^ m * K) ≤ D * t ^ (k + 1) := by
          have hDK : 2 * (t ^ m * K) ≤ D := by dsimp only [D]; omega
          exact hDK.trans (Nat.le_mul_of_pos_right D (pow_pos ht _))
        omega
      have onPowers (h : ℕ) (V : Finset (Fin m → ℕ)) (hbox : InNaturalBox V (t ^ h))
          (hV : MissingNaturalLabels V (k + 1) q) : V.card ≤ D * (t ^ h) ^ (k + 1) := by
        induction h generalizing V with
        | zero =>
            have hc := card_le_naturalBox hbox
            simp only [pow_zero, one_pow, mul_one] at hc ⊢
            exact hc.trans (by omega)
        | succ h ihPowers =>
            let b := t ^ h
            rw [show t ^ (h + 1) = t * t ^ h by rw [pow_succ']] at hbox ⊢
            have hG := ihPowers (occupiedBlocks V t) (occupiedBlocks_inBox ht hbox)
              (missing_occupiedBlocks hV)
            have hH : (heavyBlocks V t (k + 1) q).card ≤ K * b ^ (k + 1) :=
              heavyBlocks_card_le (by omega : 0 < q) ht hbox hV
            have hpart : V.card ≤ C * t ^ k * (occupiedBlocks V t).card +
                t ^ m * (heavyBlocks V t (k + 1) q).card := by
              apply lightAndHeavy_sum (by omega) ht
              intro U hU hmissing
              exact hsmaller t ht U hU hmissing
            calc
              V.card ≤ _ := hpart
              _ ≤ C * t ^ k * (D * b ^ (k + 1)) + t ^ m * (K * b ^ (k + 1)) :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hG) (Nat.mul_le_mul_left _ hH)
              _ = (C * t ^ k * D + t ^ m * K) * b ^ (k + 1) := by ring
              _ ≤ D * t ^ (k + 1) * b ^ (k + 1) := Nat.mul_le_mul_right _ hscale
              _ = _ := by rw [mul_pow]; ac_rfl
      refine ⟨D * t ^ (k + 1), Nat.mul_pos hD (pow_pos ht _), fun n hn V hbox hV => ?_⟩
      let h := Nat.log t n + 1
      have hnhi : n ≤ t ^ h := (Nat.lt_pow_succ_log_self (show 1 < t by omega) n).le
      have htlo : t ^ h ≤ t * n := by
        dsimp only [h]
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')
      calc
        V.card ≤ D * (t ^ h) ^ (k + 1) := onPowers h V (fun v hv i => (hbox v hv i).trans_le hnhi) hV
        _ ≤ D * (t * n) ^ (k + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htlo _)
        _ = D * (t ^ (k + 1) * n ^ (k + 1)) := congrArg (D * ·) (mul_pow t n _)
        _ = _ := (Nat.mul_assoc D _ _).symm

/-- The missing-label count on a natural lattice box. Taking the maximum of
the finitely many constants makes it uniform in `k < m`. -/
public theorem missingNaturalLabelBound (m q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℕ, 0 < C ∧ ∀ k < m, ∀ n : ℕ, 0 < n → ∀ V : Finset (Fin m → ℕ),
      InNaturalBox V n → MissingNaturalLabels V k q → V.card ≤ C * n ^ k := by
  classical
  have bounds (k : Fin m) := missing_card_for_k m q hq k.val k.isLt
  let C (k : Fin m) := (bounds k).choose
  let Cmax := max 1 (Finset.univ.sup C)
  refine ⟨Cmax, by dsimp [Cmax]; omega, fun k hk n hn V hbox hV => ?_⟩
  let j : Fin m := ⟨k, hk⟩
  have hj : C j ≤ Cmax := (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
  exact ((bounds j).choose_spec.2 n hn V hbox hV).trans (Nat.mul_le_mul_right _ hj)

/-- The separate integer-power proof's finite missing-label estimate for the public integer-scale
statement. A natural label extends to the integers by clamping at zero. -/
public theorem missingLabelBound : MissingLabelBound := by
  classical
  intro m q hq
  obtain ⟨C, hC, hbound⟩ := missingNaturalLabelBound m q hq
  refine ⟨C, hC, fun k hk n hn V hV => ?_⟩
  let natVector (v : Fin m → Fin n) : Fin m → ℕ := fun i => (v i).val
  let U := V.image natVector
  have hinj : Function.Injective natVector := fun v w hvw =>
    funext fun i => Fin.ext (congrFun hvw i)
  have hbox : InNaturalBox U n := by
    intro u hu i
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    exact (v i).isLt
  have hmissing : MissingNaturalLabels U k q := by
    intro A hA ⟨labels, hl⟩
    apply hV A hA
    let clamp : ℤ →o ℕ := ⟨Int.toNat, fun _ _ h => Int.toNat_le_toNat h⟩
    refine ⟨fun i => (labels i).comp clamp, fun w => ?_⟩
    obtain ⟨u, hu, huw⟩ := hl w
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨fun i => (v i : ℤ), Set.mem_image_of_mem _ hv, fun i => ?_⟩
    change labels i ((v i : ℤ).toNat) = w i
    rw [Int.toNat_natCast]
    exact huw i
  have hU := hbound k hk n hn U hbox hmissing
  simpa only [U, Finset.card_image_of_injective _ hinj] using hU

end

end Zygmund.Statements.IntegerPowers
