module

public import Zygmund.Proofs.ReverseCountRetention
import Mathlib.Data.Finset.Max

/-! # One coordinate of the product test in the counting principle for geometric maximal operators -/

open BoxIntegral MeasureTheory
open scoped Classical ENNReal

namespace Zygmund.Statements
open _root_.Zygmund.Specification
noncomputable section

private theorem exists_coordinateSchedule {α : Type*} (A : Finset α) (hA : A.Nonempty)
    (n : ℕ) (r : α → ℕ) (s : α → ℤ)
    (hr : ∀ a ∈ A, r a ≤ n) (hon : ∀ j ≤ n, ∃ a ∈ A, r a = j)
    (hord : ∀ a ∈ A, ∀ b ∈ A, r a < r b → s a < s b) :
    ∃ a₀ ∈ A, ∃ g : ℕ → ℤ,
      g 0 = -s a₀ ∧ (∀ t, g t < g (t + 1)) ∧
      ∀ a ∈ A, g (n - r a) ≤ -s a ∧
        (0 < r a → -s a < g (n - r a + 1)) := by
  let K := A.image s
  have hK : K.Nonempty := hA.image s
  obtain ⟨a₀, ha₀, hs₀⟩ := Finset.mem_image.mp (Finset.max'_mem K hK)
  let S (j : ℕ) := (A.filter (fun a => r a = j)).image s
  have hS (j : ℕ) (hj : j ≤ n) : (S j).Nonempty := by
    obtain ⟨a, ha, heq⟩ := hon j hj
    exact ⟨s a, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, heq⟩)⟩
  let f (j : ℕ) : ℤ := if hj : j ≤ n then (S j).min' (hS j hj) else s a₀
  have hmin (j : ℕ) (hj : j ≤ n) : ∃ a ∈ A, r a = j ∧ s a = f j := by
    simp only [f, dite_eq_left hj]
    obtain ⟨a, ha, hsa⟩ := Finset.mem_image.mp (Finset.min'_mem (S j) (hS j hj))
    exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hsa⟩
  -- After the stages used by the labels, extend by successive generations.
  let g (t : ℕ) : ℤ :=
    if t = 0 then -s a₀
    else if t ≤ n then 1 - f (n + 1 - t)
    else (t : ℤ) - n + (1 - f 1)
  refine ⟨a₀, ha₀, g, by simp [g], ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · subst t
      by_cases hn : 0 < n
      · simp [g, show 1 ≤ n by omega]
        obtain ⟨a, ha, _, he⟩ := hmin n le_rfl
        have hle := Finset.le_max' K (s a) (Finset.mem_image_of_mem _ ha)
        omega
      · have hn0 : n = 0 := by omega
        simp [g, f, hn0]
        omega
    · by_cases htn : t + 1 ≤ n
      · simp only [g, ite_eq_right ht, ite_eq_left (by omega : t ≤ n),
          ite_eq_right (by omega : t + 1 ≠ 0), ite_eq_left htn]
        obtain ⟨a, ha, hra, hea⟩ := hmin (n + 1 - (t + 1)) (by omega)
        obtain ⟨b, hb, hrb, heb⟩ := hmin (n + 1 - t) (by omega)
        have hlt := hord a ha b hb (by omega)
        omega
      · by_cases htn' : t ≤ n
        · have heq : t = n := by omega
          subst t
          simp [g, ht, htn, Nat.ne_of_gt (Nat.zero_lt_succ _)]
        · simp only [g, ite_eq_right ht, ite_eq_right htn',
            ite_eq_right (by omega : t + 1 ≠ 0), ite_eq_right htn]
          omega
  · intro a ha
    constructor
    · by_cases h : n - r a = 0
      · simp only [g, h, ite_eq_left rfl, neg_le_neg_iff]
        rw [hs₀]
        exact Finset.le_max' K (s a) (Finset.mem_image_of_mem _ ha)
      · have hstep : n - r a ≤ n := Nat.sub_le _ _
        simp only [g, ite_eq_right h, ite_eq_left hstep]
        obtain ⟨b, hb, hrb, heb⟩ := hmin (n + 1 - (n - r a)) (by omega)
        have hlt := hord a ha b hb (by omega)
        omega
    · intro hpos
      have hra := hr a ha
      have hstep : n - r a + 1 ≤ n := by omega
      have heq : n + 1 - (n - r a + 1) = r a := by omega
      simp only [g, ite_eq_right (by omega : n - r a + 1 ≠ 0), ite_eq_left hstep, heq]
      have hle : f (r a) ≤ s a := by
        simp only [f, dite_eq_left hra]
        apply Finset.min'_le
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, rfl⟩)
      omega

/-- Choose the smallest side at each positive label and start with the
largest cube. The fraction of each cube occupied by the base set is
two to the negative power of its label. -/
public theorem existsReverseCountCoordinate {α : Type*} {e : ℕ} (he : 0 < e)
    (D : HalfOpenGrid e) (A : Finset α) (hA : A.Nonempty)
    (n : ℕ) (r : α → ℕ) (s : α → ℤ) (Q : α → Box (Fin e))
    (hr : ∀ a ∈ A, r a ≤ n) (hon : ∀ j ≤ n, ∃ a ∈ A, r a = j)
    (hord : ∀ a ∈ A, ∀ b ∈ A, r a < r b → s a < s b)
    (hQ : ∀ a ∈ A, Q a ∈ D.cubes (s a)) :
    ∃ U : ℕ → Set (Fin e → ℝ),
      (∀ t, MeasurableSet (U t) ∧ 0 < volume (U t) ∧ volume (U t) < ⊤) ∧
      (∀ t, U (t + 1) ⊆ U t) ∧
      (∀ t, volume.real (U (t + 1)) = (1 / 2 : ℝ) * volume.real (U t)) ∧
      ∀ a ∈ A, ∀ x ∈ U (n - r a), ∃ R ∈ D.cubes (s a),
        x ∈ cubeIco R ∧
        volume.real (cubeIco R ∩ U n) = (1 / 2 : ℝ) ^ r a * volume.real (cubeIco R) := by
  obtain ⟨a₀, ha₀, g, hg₀, hg, hlabel⟩ := exists_coordinateSchedule A hA n r s hr hon hord
  have hinit : Q a₀ ∈ D.cubes (-g 0) := by rw [hg₀, neg_neg]; exact hQ a₀ ha₀
  obtain ⟨U, _, hU, hUcover, hUstep⟩ := existsHalfOpenRetention he D g hg (Q a₀) hinit
  refine ⟨U, hU, fun t => (hUstep t).1, fun t => (hUstep t).2.1, ?_⟩
  intro a ha x hx
  obtain ⟨R, hR, hxR⟩ := D.covers (s a) x
  obtain ⟨W, hW, hxW, hWU⟩ := hUcover (n - r a) x hx
  have hWscale : s a ≤ -g (n - r a) := le_neg.mp (hlabel a ha).1
  have hRW : cubeIco R ⊆ cubeIco W := cubeIco_subset_of_scale_le D hR hW hWscale hxR hxW
  have hsub := hRW.trans hWU
  have hanti : Monotone g := monotone_nat_of_le_succ fun t => (hg t).le
  have hmass (j : ℕ) (hj : j ≤ r a) :
      volume.real (cubeIco R ∩ U (n - r a + j)) =
        (1 / 2 : ℝ) ^ j * volume.real (cubeIco R) := by
    induction j with
    | zero => simp [Set.inter_eq_left.mpr hsub]
    | succ j ih =>
      have hstep : -s a < g (n - r a + j + 1) :=
        ((hlabel a ha).2 (by omega)).trans_le (hanti (by omega))
      have hr' : R ∈ D.cubes (- -s a) := by rwa [neg_neg]
      rw [← Nat.add_assoc, (hUstep (n - r a + j)).2.2 (-s a) hstep R hr', ih (by omega),
        pow_succ', mul_assoc]
  exact ⟨R, hR, hxR, by simpa [Nat.sub_add_cancel (hr a ha)] using hmass (r a) le_rfl⟩

end

end Zygmund.Statements
