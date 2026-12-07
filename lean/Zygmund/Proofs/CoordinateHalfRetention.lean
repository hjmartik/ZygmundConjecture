module

public import Zygmund.Statements.FiniteLabelConstructions
public import Zygmund.Proofs.DyadicRetentionSchedule
import Mathlib.Data.Finset.Max

/-! # One coordinate of the product test in the counting principle for geometric maximal operators

Read the compressed labels from largest to smallest. Before proceeding from
one label to the next, refine into cubes at the minimum side of the current
label and retain half of their children.
-/

open BoxIntegral MeasureTheory
open scoped Classical ENNReal

namespace Zygmund.Statements
open _root_.Zygmund.Specification
noncomputable section

private theorem scheduleWithMinima {α : Type*} (A : Finset α) (hA : A.Nonempty)
    (n : ℕ) (r : α → ℕ) (s : α → ℤ)
    (hr : ∀ a ∈ A, r a ≤ n) (hon : ∀ j ≤ n, ∃ a ∈ A, r a = j)
    (hord : ∀ a ∈ A, ∀ b ∈ A, r a < r b → s a < s b) :
    ∃ a₀ ∈ A, (∀ a ∈ A, s a ≤ s a₀) ∧ ∃ g : ℕ → ℤ,
      g 0 = -s a₀ ∧ (∀ t, g t < g (t + 1)) ∧
      (∀ a ∈ A, g (n - r a) ≤ -s a ∧ (0 < r a → -s a < g (n - r a + 1))) ∧
      ∀ j < n, ∃ a ∈ A, r a = j + 1 ∧ g (n - j) = 1 - s a ∧
        ∀ p ∈ A, r p = j + 1 → s a ≤ s p := by
  let K := A.image s
  have hK : K.Nonempty := hA.image s
  obtain ⟨a₀, ha₀, hs₀⟩ := Finset.mem_image.mp (Finset.max'_mem K hK)
  have hmax (a : α) (ha : a ∈ A) : s a ≤ s a₀ := hs₀ ▸
    Finset.le_max' K (s a) (Finset.mem_image_of_mem _ ha)
  let S (j : ℕ) := (A.filter (fun a => r a = j)).image s
  have hS (j : ℕ) (hj : j ≤ n) : (S j).Nonempty := by
    obtain ⟨a, ha, heq⟩ := hon j hj
    exact ⟨s a, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, heq⟩)⟩
  let minimum (j : ℕ) : ℤ := if hj : j ≤ n then (S j).min' (hS j hj) else s a₀
  have hmin (j : ℕ) (hj : j ≤ n) : ∃ a ∈ A, r a = j ∧ s a = minimum j := by
    simp only [minimum, dite_eq_left hj]
    obtain ⟨a, ha, hsa⟩ := Finset.mem_image.mp (Finset.min'_mem (S j) (hS j hj))
    exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2, hsa⟩
  have hle_minimum (a : α) (ha : a ∈ A) : minimum (r a) ≤ s a := by
    simp only [minimum, dite_eq_left (hr a ha)]
    apply Finset.min'_le
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, rfl⟩)
  let g (t : ℕ) : ℤ :=
    if t = 0 then -s a₀
    else if t ≤ n then 1 - minimum (n + 1 - t)
    else (t : ℤ) - n + (1 - minimum 1)
  refine ⟨a₀, ha₀, hmax, g, by simp [g], ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · subst t
      by_cases hn : 0 < n
      · simp [g, show 1 ≤ n by omega]
        obtain ⟨a, ha, _, he⟩ := hmin n le_rfl
        have := hmax a ha
        omega
      · have hn0 : n = 0 := by omega
        simp [g, minimum, hn0]
        omega
    · by_cases htn : t + 1 ≤ n
      · simp only [g, ite_eq_right ht, ite_eq_left (by omega : t ≤ n),
          ite_eq_right (by omega : t + 1 ≠ 0), ite_eq_left htn]
        obtain ⟨a, ha, hra, hea⟩ := hmin (n + 1 - (t + 1)) (by omega)
        obtain ⟨b, hb, hrb, heb⟩ := hmin (n + 1 - t) (by omega)
        have := hord a ha b hb (by omega)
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
      · simpa only [g, h, ite_eq_left rfl, neg_le_neg_iff] using hmax a ha
      · simp only [g, ite_eq_right h, ite_eq_left (Nat.sub_le _ _)]
        obtain ⟨b, hb, hrb, heb⟩ := hmin (n + 1 - (n - r a)) (by omega)
        have := hord a ha b hb (by omega)
        omega
    · intro hpos
      have hra := hr a ha
      have hstep : n - r a + 1 ≤ n := by omega
      have heq : n + 1 - (n - r a + 1) = r a := by omega
      simp only [g, ite_eq_right (by omega : n - r a + 1 ≠ 0), ite_eq_left hstep, heq]
      have := hle_minimum a ha
      omega
  · intro j hj
    obtain ⟨a, ha, hrj, hs⟩ := hmin (j + 1) (by omega)
    refine ⟨a, ha, hrj, ?_, fun p hp hrp => ?_⟩
    · simp only [g, ite_eq_right (by omega : n - j ≠ 0), ite_eq_left (Nat.sub_le _ _),
        show n + 1 - (n - j) = j + 1 by omega, ← hs]
    · have h := hle_minimum p hp
      rwa [hrp, ← hs] at h

/-- Coordinate retention with the top cube, the chosen children in each
partition cube, and the exact final fraction at every prescribed scale. -/
public theorem coordinateHalfRetention : CoordinateHalfRetention := by
  classical
  intro d hd D H n r hH hgrid hinter hmono himage
  let s (Q : Box (Fin d)) : ℤ := if h : Q ∈ H then (hgrid Q h).choose else 0
  have hs (Q : Box (Fin d)) (hQ : Q ∈ H) : Q ∈ D.cubes (s Q) := by
    dsimp only [s]
    rw [dite_eq_left hQ]
    exact (hgrid Q hQ).choose_spec
  have unique (Q : Box (Fin d)) (hQ : Q ∈ H) (k : ℤ) (hk : Q ∈ D.cubes k) : s Q = k := by
    let i : Fin d := ⟨0, hd⟩
    have heq := (D.side_length _ _ (hs Q hQ) i).symm.trans (D.side_length _ _ hk i)
    have htwo : (1 : ℝ) < 2 := by norm_num
    exact le_antisymm ((zpow_le_zpow_iff_right₀ htwo).mp heq.le)
      ((zpow_le_zpow_iff_right₀ htwo).mp heq.ge)
  have hr (P : Box (Fin d)) : (r P).val ≤ n := Nat.lt_succ_iff.mp (r P).isLt
  have hon (j : ℕ) (hj : j ≤ n) : ∃ P ∈ H, (r P).val = j := by
    have hm : (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n + 1)) ∈ H.image r :=
      himage.symm ▸ Finset.mem_univ _
    obtain ⟨P, hP, heq⟩ := Finset.mem_image.mp hm
    exact ⟨P, hP, congrArg Fin.val heq⟩
  have hord (P : Box (Fin d)) (hP : P ∈ H) (Q : Box (Fin d)) (hQ : Q ∈ H)
      (hpq : (r P).val < (r Q).val) : s P < s Q := by
    by_contra! hQP
    obtain ⟨x, hxP, hxQ⟩ := hinter P hP Q hQ
    have hsub := cubeIco_subset_of_scale_le D (hs Q hQ) (hs P hP) hQP hxQ hxP
    exact (not_le_of_gt hpq) (hmono Q hQ P hP hsub)
  obtain ⟨top, htop, hmax, g, hg0, hg, hlabel, hmin⟩ :=
    scheduleWithMinima H hH n (fun P => (r P).val) s (fun P _ => hr P) hon hord
  have htopGrid : top ∈ D.cubes (-(g 0)) := by rw [hg0, neg_neg]; exact hs top htop
  obtain ⟨U, hU0, hU, hcover, hstep⟩ := existsHalfOpenRetentionWithChildren hd D g hg top htopGrid
  let E (j : ℕ) := U (n - j)
  have hrefine (t : ℕ) (k : ℤ) (hk : k ≤ -g t) (x : Fin d → ℝ) (hx : x ∈ U t) :
      ∃ R ∈ D.cubes k, x ∈ cubeIco R ∧ cubeIco R ⊆ U t := by
    obtain ⟨R, hR, hxR⟩ := D.covers k x
    obtain ⟨S, hS, hxS, hSU⟩ := hcover t x hx
    exact ⟨R, hR, hxR, (cubeIco_subset_of_scale_le D hR hS hk hxR hxS).trans hSU⟩
  have grow (j : ℕ) (hj : j ≤ n) : volume.real (E j) = (2 : ℝ) ^ j * volume.real (E 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := (hstep (n - (j + 1))).2.1
      rw [show n - (j + 1) + 1 = n - j by omega] at h
      change volume.real (E j) = (1 / 2 : ℝ) * volume.real (E (j + 1)) at h
      rw [ih (by omega), pow_succ'] at *
      linarith
  have stageMass (t : ℕ) (R : Box (Fin d)) (k : ℤ) (hR : R ∈ D.cubes k)
      (hsub : cubeIco R ⊆ U t) (hk : -k < g (t + 1)) (a : ℕ) :
      volume.real (cubeIco R ∩ U (t + a)) =
        (1 / 2 : ℝ) ^ a * volume.real (cubeIco R) := by
    induction a with
    | zero => simp [Set.inter_eq_left.mpr hsub]
    | succ a ih =>
      have hmonoG : Monotone g := monotone_nat_of_le_succ fun w => (hg w).le
      have hlt := hk.trans_le (hmonoG (show t + 1 ≤ t + a + 1 by omega))
      have hR' : R ∈ D.cubes (- -k) := by rwa [neg_neg]
      rw [← Nat.add_assoc, (hstep (t + a)).2.2.1 (-k) hlt R hR', ih, pow_succ', mul_assoc]
  refine ⟨E, ?_, (hU (n - 0)).2.1, (hU (n - 0)).2.2, ?_, ?_, ?_, ?_⟩
  · refine ⟨top, htop, by simpa only [E, Nat.sub_self] using hU0, ?_⟩
    intro P hP
    obtain ⟨x, hxP, hxTop⟩ := hinter P hP top htop
    exact cubeIco_subset_of_scale_le D (hs P hP) (hs top htop) (hmax P hP) hxP hxTop
  · intro j hj
    refine ⟨(hU (n - j)).1, ?_⟩
    have hrhs : (2 : ℝ≥0∞) ^ j * volume (E 0) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (hU (n - 0)).2.2.ne
    apply (ENNReal.toReal_eq_toReal_iff' (hU (n - j)).2.2.ne hrhs).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
    simpa [measureReal_def] using grow j hj
  · intro j hj
    have h := (hstep (n - (j + 1))).1
    rw [show n - (j + 1) + 1 = n - j by omega] at h
    exact h
  · intro j hj
    obtain ⟨P, hP, hrj, hgj, hminj⟩ := hmin j hj
    let t := n - (j + 1)
    have ht : t + 1 = n - j := by omega
    have hk : s P = 1 - g (t + 1) := by rw [ht, hgj]; omega
    have hcoarse : s P ≤ -g t := by have := hg t; omega
    refine ⟨s P, ⟨P, hP, hrj, hs P hP⟩, ?_, hrefine t (s P) hcoarse, ?_⟩
    · intro P' hP' hr' l hl
      rw [← unique P' hP' l hl]
      exact hminj P' hP' hr'
    · intro R hR hsub
      have hR' : R ∈ D.cubes (1 - g (t + 1)) := hk ▸ hR
      obtain ⟨C, hC, hCcard, hCe⟩ := (hstep t).2.2.2 _ hR' hsub
      rw [ht] at hCe
      exact ⟨C, hC, hCcard, hCe⟩
  · intro P hP k hk
    have hl := hlabel P hP
    have heq : s P = k := unique P hP k hk
    have hcoarse : k ≤ -g (n - (r P).val) := by rw [← heq]; omega
    refine ⟨hrefine (n - (r P).val) k hcoarse, fun R hR hsub => ?_⟩
    have hfrac : volume.real (cubeIco R ∩ E 0) =
        (1 / 2 : ℝ) ^ (r P).val * volume.real (cubeIco R) := by
      by_cases r0 : (r P).val = 0
      · have hsub0 : cubeIco R ⊆ E 0 := by simpa only [r0] using hsub
        rw [r0, pow_zero, one_mul, Set.inter_eq_left.mpr hsub0]
      · have hsmall : -k < g (n - (r P).val + 1) := by
          rw [← heq]
          exact hl.2 (by omega)
        simpa only [Nat.sub_add_cancel (hr P), E, Nat.sub_zero] using
          stageMass (n - (r P).val) R k hR hsub hsmall (r P).val
    have hRfin : volume (cubeIco R) ≠ ⊤ :=
      ((measure_mono hsub).trans_lt (hU _).2.2).ne
    have hleft : volume (E 0 ∩ cubeIco R) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_left).trans_lt (hU (n - 0)).2.2).ne
    have hright : volume (cubeIco R) / (2 : ℝ≥0∞) ^ (r P).val ≠ ⊤ :=
      ENNReal.div_ne_top hRfin (pow_ne_zero _ (by norm_num))
    apply (ENNReal.toReal_eq_toReal_iff' hleft hright).mp
    rw [← measureReal_def, Set.inter_comm, hfrac, ENNReal.toReal_div, ENNReal.toReal_pow]
    simp [measureReal_def, div_eq_mul_inv, inv_pow, mul_comm]

end

end Zygmund.Statements
