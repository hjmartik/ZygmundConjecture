module

public import Zygmund.Statements.FiniteLabelConstructions

/-! # Label vectors for the lacunary strong norm lower bound -/

open BoxIntegral MeasureTheory
open scoped Classical

namespace Zygmund.Statements
open _root_.Zygmund.Specification
open _root_.Zygmund.Specification.LabelCounts

noncomputable section

private def originCube (s : ℤ) : Box (Fin 1) :=
  ⟨0, fun _ => (2 : ℝ) ^ s, fun _ => by simp; positivity⟩

private theorem originCube_mem (s : ℤ) : originCube s ∈ standardDyadicCubes 1 s := by
  refine ⟨0, fun i => ⟨?_, ?_⟩⟩ <;> simp [originCube]

private theorem originCube_scale_le {s t : ℤ}
    (h : cubeIco (originCube s) ⊆ cubeIco (originCube t)) : s ≤ t := by
  have hI : Set.Ico 0 ((2 : ℝ) ^ s) ⊆ Set.Ico 0 ((2 : ℝ) ^ t) := by
    intro x hx
    exact h (fun _ => hx) (0 : Fin 1)
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    ((Set.Ico_subset_Ico_iff (by positivity)).mp hI).2

private def rectangleScales {T : ℕ} (δ : Fin (T + 1) → ℤ)
    (a j : Fin (T + 1)) : Fin 3 → ℤ :=
  ![(a.val : ℤ) + δ j, (a.val : ℤ) - δ j, -2 * (a.val : ℤ)]

private theorem separatedGaps (T : ℕ) :
    ∃ k : Fin (T + 1) → ℕ, (∀ j, 1 ≤ k j) ∧
      ∀ i j, i < j → (2 : ℤ) ^ k i + T < (2 : ℤ) ^ k j := by
  let k (j : Fin (T + 1)) := T + 1 + j.val
  refine ⟨k, fun j => by dsimp [k]; omega, ?_⟩
  intro i j hij
  have hlarge : ∀ b : ℕ, (b : ℤ) < (2 : ℤ) ^ (b + 1) := by
    intro b
    induction b with
    | zero => norm_num
    | succ b ih =>
      rw [pow_succ]
      omega
  have h₁ : (2 : ℤ) ^ (T + 1) ≤ (2 : ℤ) ^ k i :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [k]; omega)
  have hij' : i.val < j.val := hij
  have h₂ : (2 : ℤ) ^ (k i + 1) ≤ (2 : ℤ) ^ k j :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [k]; omega)
  rw [pow_succ] at h₂
  linarith [hlarge T]

private theorem lacunaryRectangle_mem {T : ℕ} (k : Fin (T + 1) → ℕ)
    (hk : ∀ j, 1 ≤ k j) (a j : Fin (T + 1)) :
    (fun i => originCube (rectangleScales (fun j => (2 : ℤ) ^ k j) a j i)) ∈ lacunaryFamily := by
  let s := (2 : ℝ) ^ (a.val : ℤ)
  refine ⟨lacunarySideLengths s (k j), ⟨s, by positivity, k j, hk j, rfl⟩, ?_⟩
  intro i coordinate
  have hδ : ((2 : ℤ) ^ k j) = (((2 : ℕ) ^ k j : ℕ) : ℤ) := by norm_cast
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  fin_cases i
  · change (2 : ℝ) ^ ((a.val : ℤ) + (2 : ℤ) ^ k j) - 0 = 2 ^ ((2 : ℕ) ^ k j) * s
    rw [sub_zero, hδ, zpow_add₀ htwo, zpow_natCast]
    exact mul_comm _ _
  · change (2 : ℝ) ^ ((a.val : ℤ) - (2 : ℤ) ^ k j) - 0 = s / 2 ^ ((2 : ℕ) ^ k j)
    simp only [sub_zero, hδ, zpow_sub₀ htwo, zpow_natCast, s]
  · change (2 : ℝ) ^ (-2 * (a.val : ℤ)) - 0 = (s ^ 2)⁻¹
    rw [sub_zero, show (-2 * (a.val : ℤ)) = -((a.val : ℤ) * (2 : ℤ)) by ring,
      zpow_neg, zpow_mul, zpow_ofNat]

/-- At separated powers of two, the first-coordinate labels are the gap indices,
and the third-coordinate labels reverse the centre indices. -/
public theorem lacunaryLabelConstruction : LacunaryLabelConstruction := by
  classical
  intro T _
  obtain ⟨k, hk, hsep⟩ := separatedGaps T
  let δ (j : Fin (T + 1)) := (2 : ℤ) ^ k j
  let R (a j : Fin (T + 1)) : Rectangle (fun _ : Fin 3 => 1) :=
    fun i => originCube (rectangleScales δ a j i)
  let pairs := (Finset.univ : Finset (Fin (T + 1) × Fin (T + 1)))
  let H := pairs.image fun p => R p.1 p.2
  let labels (p : Fin (T + 1) × Fin (T + 1)) : Fin 3 → Fin (T + 1) :=
    ![p.2, 0, p.1.rev]
  have hR0 (a j : Fin (T + 1)) : 0 ∈ rectangleIco (R a j) := by
    intro i coord
    exact ⟨le_rfl, by change 0 < (2 : ℝ) ^ rectangleScales δ a j i; positivity⟩
  have label_mono (p q : Fin (T + 1) × Fin (T + 1)) (i : Fin 3)
      (h : cubeIco (R p.1 p.2 i) ⊆ cubeIco (R q.1 q.2 i)) : labels p i ≤ labels q i := by
    have hs := originCube_scale_le h
    fin_cases i
    · change p.2 ≤ q.2
      by_contra! hn
      have hd := hsep q.2 p.2 hn
      change (p.1.val : ℤ) + δ p.2 ≤ (q.1.val : ℤ) + δ q.2 at hs
      change δ q.2 + T < δ p.2 at hd
      have hq := q.1.isLt
      omega
    · exact le_rfl
    · change p.1.rev ≤ q.1.rev
      change -2 * (p.1.val : ℤ) ≤ -2 * (q.1.val : ℤ) at hs
      rw [Fin.le_def, Fin.val_rev, Fin.val_rev]
      omega
  let r (i : Fin 3) (Q : Box (Fin 1)) : Fin (T + 1) :=
    if h : ∃ p : Fin (T + 1) × Fin (T + 1), R p.1 p.2 i = Q
      then labels h.choose i else 0
  have hr (p : Fin (T + 1) × Fin (T + 1)) (i : Fin 3) : r i (R p.1 p.2 i) = labels p i := by
    have h : ∃ q : Fin (T + 1) × Fin (T + 1), R q.1 q.2 i = R p.1 p.2 i := ⟨p, rfl⟩
    dsimp only [r]
    rw [dite_eq_left h]
    apply le_antisymm
    · apply label_mono
      rw [Exists.choose_spec h]
    · apply label_mono
      rw [Exists.choose_spec h]
  have hi : Function.Injective labels := by
    intro p q h
    apply Prod.ext
    · have h0 : p.1.rev = q.1.rev := congrFun h (2 : Fin 3)
      simpa using congrArg Fin.rev h0
    · exact congrFun h (0 : Fin 3)
  have hcoord (i : Fin 3) (Q : Box (Fin 1)) (hQ : Q ∈ coordCubes H i) :
      ∃ p : Fin (T + 1) × Fin (T + 1), R p.1 p.2 i = Q := by
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hI
    exact ⟨p, rfl⟩
  refine ⟨k, hk, hsep, R, fun a j => ⟨hR0 a j, fun i => originCube_mem _⟩, r, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro I hI
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hI
      exact ⟨fun i => ⟨_, originCube_mem _⟩, lacunaryRectangle_mem k hk p.1 p.2⟩
    · intro I hI J hJ
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hI
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hJ
      exact ⟨0, hR0 p.1 p.2, hR0 q.1 q.2⟩
    · intro i Q hQ P hP hsub
      obtain ⟨p, rfl⟩ := hcoord i Q hQ
      obtain ⟨q, rfl⟩ := hcoord i P hP
      rw [hr, hr]
      exact label_mono p q i hsub
  · intro a j
    exact funext (hr (a,j))
  · have himage : labelImage r H = pairs.image labels := by
      rw [labelImage, Finset.image_image]
      apply congrArg (fun f => pairs.image f)
      exact funext fun p => funext (hr p)
    rw [himage, Finset.card_image_of_injective _ hi]
    simp [pairs, pow_two]

/-- The separated scales yield `(T + 1)^2` distinct vectors. -/
public theorem lacunaryQuadraticLabelCount : LacunaryQuadraticLabelCount := by
  intro T hT
  obtain ⟨_, _, _, _, _, _, hlabels, _, hcard⟩ := lacunaryLabelConstruction T hT
  exact ⟨_, _, hlabels, le_of_eq hcard.symm⟩

end

end Zygmund.Statements
