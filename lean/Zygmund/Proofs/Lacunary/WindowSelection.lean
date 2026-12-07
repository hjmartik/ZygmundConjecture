module

public import Zygmund.Specification.LacunaryCounting
import Mathlib.Tactic

/-! # Selecting lacunary windows and separating interval cells -/

open Zygmund.Specification
open scoped Classical

namespace Zygmund.Proofs

/-- The preimage of an interval in a finite increasing sequence is an interval of indices. -/
private theorem indexInterval {n : ℕ} (y : Fin n ↪o ℝ) (a b : ℝ)
    (S : Finset (Fin n)) (hS : S = Finset.univ.filter (fun i => y i ∈ Set.Ioo a b))
    (h : S.Nonempty) : S = Finset.Icc (S.min' h) (S.max' h) := by
  ext i
  constructor
  · exact fun hi => Finset.mem_Icc.mpr ⟨S.min'_le _ hi, S.le_max' _ hi⟩
  · intro hi
    obtain ⟨lo, hi'⟩ := Finset.mem_Icc.mp hi
    have mem (k : Fin n) (hk : k ∈ S) : y k ∈ Set.Ioo a b := by
      rw [hS] at hk
      exact (Finset.mem_filter.mp hk).2
    have hf := mem _ (S.min'_mem h)
    have hl := mem _ (S.max'_mem h)
    rw [hS]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hf.1.trans_le (y.monotone lo),
      (y.monotone hi').trans_lt hl.2⟩

public theorem lacunaryWindowSelection : LacunaryWindowSelection := by
  classical
  constructor
  · intro n q y a b S enough _
    have K : 0 < 2 ^ q := Nat.pow_pos (by decide)
    have hS := Finset.card_pos.mp (K.trans_le enough)
    let l := S.min' hS
    let r := S.max' hS
    have eqS : S = Finset.Icc l r := indexInterval y a b S rfl hS
    have len : S.card = r.val + 1 - l.val := by rw [eqS, Fin.card_Icc]
    let t := (r.val + 1) / 2 ^ q * 2 ^ q
    have ht : (r.val + 1) % 2 ^ q + t = r.val + 1 := by
      simpa only [t, Nat.mul_comm] using Nat.mod_add_div (r.val + 1) (2 ^ q)
    have modlt := Nat.mod_lt (r.val + 1) K
    have lower : l.val < t := by omega
    let j : Fin n := ⟨t - 1, by have := r.isLt; omega⟩
    refine ⟨j, ?_, ?_⟩
    · rw [eqS]
      exact Finset.mem_Icc.mpr ⟨show l.val ≤ t-1 by omega, show t-1 ≤ r.val by omega⟩
    · have hj : j.val + 1 = t := by change t - 1 + 1 = t; omega
      rw [hj]
      exact dvd_mul_left _ _
  · intro n q y a b S few h hh j hj
    have hS : S.Nonempty := ⟨h, hh⟩
    let l := S.min' hS
    let r := S.max' hS
    have eqS : S = Finset.Icc l r := indexInterval y a b S rfl hS
    have len : S.card = r.val + 1 - l.val := by rw [eqS, Fin.card_Icc]
    have bounds (i : Fin n) (hi : i ∈ S) : l.val ≤ i.val ∧ i.val ≤ r.val :=
      ⟨S.min'_le _ hi, S.le_max' _ hi⟩
    have := bounds h hh
    have := bounds j hj
    have size : (2 : ℤ) ^ (q+1) = (2 ^ (q+1) : ℕ) := by norm_cast
    rw [size]
    omega

/-- A cut immediately to the left of a finite group's minimum separates that
minimum from every smaller attained value in all coordinates. -/
private theorem cutBelow (X : Finset ℝ) (b : ℝ) :
    ∃ y < b, y ∉ X ∧ ∀ a ∈ X, a < b → a < y := by
  classical
  let L := X.filter (· < b)
  by_cases h : L.Nonempty
  · let a := L.max' h
    have hab : a < b := (Finset.mem_filter.mp (L.max'_mem h)).2
    obtain ⟨y, hay, hyb⟩ := exists_between hab
    have cut (x : ℝ) (hx : x ∈ X) (hxb : x < b) : x < y :=
      (L.le_max' x (Finset.mem_filter.mpr ⟨hx, hxb⟩)).trans_lt hay
    exact ⟨y, hyb, fun hy => (cut y hy hyb).false, cut⟩
  · have empty (x : ℝ) (hx : x ∈ X) (hxb : x < b) : False :=
      h ⟨x, Finset.mem_filter.mpr ⟨hx, hxb⟩⟩
    exact ⟨b-1, by linarith, fun hx => empty _ hx (by linarith),
      fun x hx hxb => (empty x hx hxb).elim⟩

public theorem finiteCoordinateSeparators : FiniteCoordinateSeparators := by
  classical
  intro T S order
  let J := (Finset.univ : Finset (Fin 3 × Fin (T+1)))
  let X := J.biUnion fun p => S p.1 p.2
  have inX (i : Fin 3) (j : Fin (T+1)) {x : ℝ} (hx : x ∈ S i j) : x ∈ X :=
    Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _, hx⟩
  let active := J.filter fun p => (S p.1 p.2).Nonempty
  have hm (p : active) : (S p.val.1 p.val.2).Nonempty := (Finset.mem_filter.mp p.property).2
  let low (p : active) := (S p.val.1 p.val.2).min' (hm p)
  choose cut hlt hout hsep using fun p : active => cutBelow X (low p)
  let Y := active.attach.image cut
  refine ⟨Y, ?_, ?_, ?_⟩
  · calc
      Y.card ≤ active.attach.card := Finset.card_image_le
      _ = active.card := Finset.card_attach
      _ ≤ J.card := Finset.card_filter_le _ _
      _ = 3 * (T+1) := by simp [J]
  · intro i j
    apply Finset.disjoint_left.mpr
    rintro x hx hs
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    exact hout p (inX i j hs)
  · have sep (i : Fin 3) (j : Fin (T+1)) (a b : ℝ) (ha : a ∈ X)
        (hb : b ∈ S i j) (less : ∀ t ∈ S i j, a < t) : ∃ y ∈ Y, a < y ∧ y < b := by
      let p : active := ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b,hb⟩⟩⟩
      have al : a < low p := less _ ((S i j).min'_mem (hm p))
      exact ⟨cut p, Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩,
        hsep p _ ha al, (hlt p).trans_le ((S i j).min'_le b hb)⟩
    intro i j k hjk a ha b hb
    rcases order i with inc | dec
    · have ab := inc j k hjk a ha b hb
      rw [min_eq_left ab.le, max_eq_right ab.le]
      exact sep i k a b (inX i j ha) hb (inc j k hjk a ha)
    · have ba := dec j k hjk a ha b hb
      rw [min_eq_right ba.le, max_eq_left ba.le]
      exact sep i j b a (inX i k hb) ha (fun t ht => dec j k hjk t ht b hb)

end Zygmund.Proofs
