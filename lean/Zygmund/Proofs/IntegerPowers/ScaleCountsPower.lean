module

public import Zygmund.Proofs.IntegerPowers.ScaleCounts
import Mathlib.Tactic

/-! # Growth of the number of scale labels

Realization on a maximal coordinate set supplies the lower bound. For the
upper bound, compose any purported realization on an image of the label maps
with those maps, then truncate to the first missing label range.
-/

open scoped Classical

namespace Zygmund.Statements.IntegerPowers
open _root_.Zygmund.Specification
open _root_.Zygmund.Specification.LabelCounts

private def intLabel (n : ℕ) : Fin n →o ℤ :=
  ⟨fun i => (i.val : ℤ), by
    intro i j hij
    change (i.val : ℤ) ≤ (j.val : ℤ)
    exact_mod_cast (Fin.le_def.1 hij)⟩

private def truncateLabels {q p : ℕ} (hp : 0 < p) : Fin q →o Fin p :=
  ⟨fun i => ⟨min i.val (p - 1), (min_le_right _ _).trans_lt (Nat.pred_lt hp.ne')⟩,
    fun _ _ h => Fin.le_def.2 (min_le_min_right _ (Fin.le_def.1 h))⟩

private theorem realizesLabels_smaller {m q p : ℕ} {Γ : Set (Fin m → ℤ)}
    {A : Finset (Fin m)} (hp : 0 < p) (hpq : p ≤ q) :
    RealizesLabels Γ A q → RealizesLabels Γ A p := by
  rintro ⟨labels, h⟩
  refine ⟨fun i => (truncateLabels hp).comp (labels i), fun w => ?_⟩
  obtain ⟨g, hg, hlabels⟩ := h (fun i => (w i).castLE hpq)
  refine ⟨g, hg, fun i => ?_⟩
  change truncateLabels hp (labels i (g i)) = w i
  rw [hlabels i]
  apply Fin.ext
  change min (w i).val (p - 1) = (w i).val
  exact min_eq_left (by have := (w i).isLt; omega)

private theorem realizesLabels_pullback {m n q : ℕ} {Γ : Set (Fin m → ℤ)}
    {A : Finset (Fin m)} (labels : Fin m → (ℤ →o Fin n)) :
    RealizesLabels ((fun (v : Fin m → Fin n) i => (v i : ℤ)) ''
      (scaleLabelImage Γ labels : Set (Fin m → Fin n))) A q →
    RealizesLabels Γ A q := by
  rintro ⟨outer, h⟩
  refine ⟨fun i => (outer i).comp ((intLabel n).comp (labels i)), fun w => ?_⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, hlabels⟩ := h w
  have hv' : v ∈ scaleLabelImage Γ labels := hv
  obtain ⟨g, hg, rfl⟩ := Set.mem_toFinset.1 hv'
  exact ⟨g, hg, hlabels⟩

private theorem scaleLabelImage_nonempty {m n : ℕ} {Γ : Set (Fin m → ℤ)} (hΓ : Γ.Nonempty)
    (labels : Fin m → (ℤ →o Fin n)) : (scaleLabelImage Γ labels).Nonempty := by
  obtain ⟨g, hg⟩ := hΓ
  refine ⟨fun i => labels i (g i), ?_⟩
  apply Set.mem_toFinset.2
  exact ⟨g, hg, rfl⟩

private theorem scaleLabelImage_card_le_dimension {m n : ℕ} (Γ : Set (Fin m → ℤ))
    (labels : Fin m → (ℤ →o Fin n)) : (scaleLabelImage Γ labels).card ≤ n ^ m := by
  calc
    _ ≤ Fintype.card (Fin m → Fin n) := Finset.card_le_univ _
    _ = _ := by simp

private theorem scaleLabels_lower {m T : ℕ} (Γ : Set (Fin m → ℤ)) (hΓ : Γ.Nonempty) :
    ∃ labels : Fin m → (ℤ →o Fin (T + 1)),
      (T + 1) ^ scalePower Γ ≤ (scaleLabelImage Γ labels).card := by
  classical
  let zeros : Fin m → (ℤ →o Fin (T + 1)) := fun _ => ⟨fun _ => 0, monotone_const⟩
  by_cases hfin : Γ.Finite
  · refine ⟨zeros, ?_⟩
    rw [scalePower, ite_eq_left hfin, pow_zero]
    exact (scaleLabelImage_nonempty hΓ zeros).card_pos
  by_cases hn : 2 ≤ T + 1
  · let Aset := Finset.univ.filter (fun A : Finset (Fin m) =>
        A.Nonempty ∧ ∀ q : ℕ, 2 ≤ q → RealizesLabels Γ A q)
    have hpower : scalePower Γ = Aset.sup Finset.card := by rw [scalePower, ite_eq_right hfin]
    by_cases hemp : Aset.Nonempty
    · obtain ⟨A, hA, hcard⟩ := Finset.exists_mem_eq_sup Aset hemp Finset.card
      obtain ⟨labelsA, hreal⟩ := (Finset.mem_filter.1 hA).2.2 (T + 1) hn
      let labels (i : Fin m) : ℤ →o Fin (T + 1) :=
        if hi : i ∈ A then labelsA ⟨i, hi⟩ else zeros i
      refine ⟨labels, ?_⟩
      let restrict (v : Fin m → Fin (T + 1)) (i : A) := v i.val
      have hfull : (scaleLabelImage Γ labels).image restrict = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro w
        obtain ⟨g, hg, h⟩ := hreal w
        refine Finset.mem_image.2 ⟨fun i => labels i (g i), ?_, ?_⟩
        · apply Set.mem_toFinset.2
          exact ⟨g, hg, rfl⟩
        · funext i
          simpa only [restrict, labels, dite_eq_left i.2] using h i
      calc
        (T + 1) ^ scalePower Γ = (Finset.univ : Finset (A → Fin (T + 1))).card := by
          rw [hpower, hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        _ = ((scaleLabelImage Γ labels).image restrict).card := by rw [hfull]
        _ ≤ _ := Finset.card_image_le
    · refine ⟨zeros, ?_⟩
      rw [Finset.not_nonempty_iff_eq_empty.1 hemp] at hpower
      rw [hpower, Finset.sup_empty, bot_eq_zero, pow_zero]
      exact (scaleLabelImage_nonempty hΓ zeros).card_pos
  · have hT : T = 0 := by omega
    subst T
    exact ⟨zeros, by simpa using (scaleLabelImage_nonempty hΓ zeros).card_pos⟩

private theorem scaleLabels_upper {m : ℕ} (bounds : MissingLabelBound) (Γ : Set (Fin m → ℤ))
    (hΓ : Γ.Nonempty) :
    ∃ C : ℕ, 0 < C ∧ ∀ T : ℕ, ∀ labels : Fin m → (ℤ →o Fin (T + 1)),
      (scaleLabelImage Γ labels).card ≤ C * (T + 1) ^ scalePower Γ := by
  classical
  by_cases hfin : Γ.Finite
  · refine ⟨hfin.toFinset.card, ⟨?_, ?_⟩⟩
    · exact Finset.card_pos.2 (by simpa using hΓ)
    · intro T labels
      have hEq : scaleLabelImage Γ labels = hfin.toFinset.image (fun g i => labels i (g i)) := by
        ext v
        simp [scaleLabelImage]
      rw [scalePower, ite_eq_left hfin, pow_zero, mul_one, hEq]
      exact Finset.card_image_le
  let Aset := Finset.univ.filter (fun A : Finset (Fin m) =>
      A.Nonempty ∧ ∀ q : ℕ, 2 ≤ q → RealizesLabels Γ A q)
  let k := scalePower Γ
  have hpower : k = Aset.sup Finset.card := by
    change scalePower Γ = _
    rw [scalePower, ite_eq_right hfin]
  have hkm : k ≤ m := by
    rw [hpower]
    apply Finset.sup_le
    intro A _
    simpa using Finset.card_le_univ A
  by_cases heq : k = m
  · exact ⟨1, one_pos, fun T labels => by
      rw [one_mul, show scalePower Γ = m from heq]
      exact scaleLabelImage_card_le_dimension Γ labels⟩
  let S := { A : Finset (Fin m) // A.card = k + 1 }
  have hmissing (A : S) : ∃ q : ℕ, 2 ≤ q ∧ ¬ RealizesLabels Γ A.val q := by
    by_contra h
    push Not at h
    have hmem : A.val ∈ Aset := Finset.mem_filter.2
      ⟨Finset.mem_univ _, Finset.card_pos.1 (by rw [A.2]; omega), h⟩
    have hle : A.val.card ≤ k :=
      (Finset.le_sup (f := Finset.card) hmem).trans (le_of_eq hpower.symm)
    rw [A.2] at hle
    omega
  choose q hq hqmiss using hmissing
  let Q := max 2 ((Finset.univ : Finset S).sup q)
  have hQ (A : S) : q A ≤ Q :=
    (Finset.le_sup (f := q) (Finset.mem_univ A)).trans (le_max_right _ _)
  obtain ⟨C, hC, hbound⟩ := bounds m Q (le_max_left _ _)
  refine ⟨C, hC, fun T labels => hbound k (lt_of_le_of_ne hkm heq) (T + 1) (by omega) _ ?_⟩
  intro A hA hbad
  let a : S := ⟨A, hA⟩
  exact hqmiss a (realizesLabels_smaller (by have := hq a; omega) (hQ a)
    (realizesLabels_pullback labels hbad))

/-- Distinct dyadic labels grow as a power of the integer label range. -/
public theorem dyadicDistinctCount_scalePower_nat (bounds : MissingLabelBound) {m : ℕ}
    (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (Γ : Set (Fin m → ℤ)) (hΓ : Γ.Nonempty) :
    ∃ C : ℕ, 0 < C ∧ ∀ (D : ∀ i, HalfOpenGrid (d i)) (T : ℕ),
      (T + 1) ^ scalePower Γ ≤ pairwiseDistinctCount (dyadicScaleRectangles D Γ) T ∧
      pairwiseDistinctCount (dyadicScaleRectangles D Γ) T ≤ C * (T + 1) ^ scalePower Γ := by
  obtain ⟨C, hC, hupper⟩ := scaleLabels_upper bounds Γ hΓ
  refine ⟨C, hC, fun D T => ?_⟩
  rw [dyadicDistinctCount_eq_scaleLabelCount hd D Γ]
  have hbdd : BddAbove {N | ∃ labels : Fin m → (ℤ →o Fin (T + 1)),
      (scaleLabelImage Γ labels).card = N} :=
    ⟨_, by rintro n ⟨labels, rfl⟩; exact hupper T labels⟩
  constructor
  · obtain ⟨labels, hlower⟩ := scaleLabels_lower (T := T) Γ hΓ
    exact hlower.trans (le_csSup hbdd ⟨labels, rfl⟩)
  · apply csSup_le'
    rintro n ⟨labels, rfl⟩
    exact hupper T labels

/-- The count part of the separate integer-power proof, given the finite bound for a missing
vector of labels. -/
public theorem dyadicCount_of_missingLabelBound (bounds : MissingLabelBound) :
    ∀ {m : ℕ}, 0 < m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ Γ : Set (Fin m → ℤ), Γ.Nonempty → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (T : ℝ), 0 ≤ T →
      let N : ℝ := distinctCount (dyadicScaleRectangles D Γ) T
      c * (1 + T) ^ scalePower Γ ≤ N ∧ N ≤ C * (1 + T) ^ scalePower Γ := by
  intro m _ d hd Γ hΓ
  obtain ⟨C, hC, hcount⟩ := dyadicDistinctCount_scalePower_nat bounds d hd Γ hΓ
  refine ⟨(1 / 2 : ℝ) ^ scalePower Γ, (C : ℝ), by positivity, by exact_mod_cast hC, ?_⟩
  intro D T hT
  dsimp only [distinctCount]
  obtain ⟨hlower, hupper⟩ := hcount D ⌊T⌋₊
  have hfloor := Nat.floor_le hT
  have hceil := Nat.lt_floor_add_one T
  have hn : (0 : ℝ) ≤ ⌊T⌋₊ := Nat.cast_nonneg _
  constructor
  · rw [← mul_pow]
    refine (pow_le_pow_left₀ (by positivity) (show (1 / 2 : ℝ) * (1 + T) ≤ (⌊T⌋₊ : ℝ) + 1 by
      linarith) _).trans ?_
    exact_mod_cast hlower
  · refine (show _ ≤ (C : ℝ) * ((⌊T⌋₊ : ℝ) + 1) ^ scalePower Γ by
      exact_mod_cast hupper).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (Nat.cast_nonneg _)

end Zygmund.Statements.IntegerPowers
