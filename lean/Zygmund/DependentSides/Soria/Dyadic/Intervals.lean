module

public import Zygmund.DependentSides.Soria.Dyadic.GenerationStatements

namespace Zygmund.HalfOpen.Soria

/-- The pointwise relation between the translated intervals and the retained-interval recursion. -/
public theorem retainedIntervalNormalization : TableGenerations → RetainedIntervalNormalization := by
  intro hGen b N hb hN i
  set s : ℕ := generationShift b i
  set f : ℝ → ℝ := fun x => x / (2 : ℝ) ^ s
  have hs : (0 : ℝ) < 2 ^ s := Zygmund.DyadicFamilies.Soria.two_pow_pos' s
  have hf : Function.Injective f := fun x y hxy => by
    have h : (2 : ℝ) ^ s * f x = (2 : ℝ) ^ s * f y := congrArg ((2 : ℝ) ^ s * ·) hxy
    have h1 : (2 : ℝ) ^ s * f x = x := by
      dsimp [f]
      field_simp [hs.ne']
    have h2 : (2 : ℝ) ^ s * f y = y := by
      dsimp [f]
      field_simp [hs.ne']
    rwa [h1, h2] at h
  -- Scaling by `2⁻ˢ` sends each half-open dyadic cell of generation `n` to generation `n + s`.
  have hcell : ∀ (n : ℕ) (q : ℤ),
      f '' Zygmund.DyadicFamilies.Soria.leftCell n q =
        Zygmund.DyadicFamilies.Soria.leftCell (n + s) q := by
    intro n q
    ext y
    simp only [Set.mem_image, Zygmund.DyadicFamilies.Soria.mem_leftCell_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hmul : (2 : ℝ) ^ (n + s) * f x = 2 ^ n * x := by
        dsimp [f]
        rw [pow_add]
        field_simp [hs.ne']
      rw [hmul, hx]
    · intro hy
      refine ⟨(2 : ℝ) ^ s * y, ?_, mul_div_cancel_left₀ y hs.ne'⟩
      rw [← mul_assoc, ← pow_add]
      exact hy
  refine ⟨hcell, ?_⟩
  have hGroup := (hGen b N hb hN i).2.1
  intro k hk
  induction k with
  | zero =>
    have htab : tableRetained b N i 0 = Zygmund.DyadicFamilies.Soria.leftCell 0 0 := by
      simp [tableRetained, Zygmund.DyadicFamilies.Soria.leftCell]
    have hsub :
        Zygmund.DyadicFamilies.Soria.leftCell s 0 ⊆
          Zygmund.DyadicFamilies.Soria.leftCell 0 0 := by
      simpa using Zygmund.DyadicFamilies.Soria.leftCell_child_subset 0 s 0
    rw [Zygmund.DyadicFamilies.Soria.retainedSet_zero, Set.inter_eq_right.2 hsub, htab, hcell 0 0,
      zero_add]
  | succ k ih =>
    have ihk :
        Zygmund.DyadicFamilies.Soria.retainedSet b N i k ∩
            Zygmund.DyadicFamilies.Soria.leftCell s 0 =
          f '' tableRetained b N i k :=
      ih (Nat.le_of_succ_le hk)
    obtain ⟨hbF, hF⟩ := hGroup (k + 1) (Nat.succ_pos k) hk
    set t : ℕ := tableGroupFirst b N i (k + 1)
    set m : ℕ := t - b
    have hF' : Zygmund.DyadicFamilies.Soria.groupFirst b N i (k + 1) = t + s := hF
    have hsub_eq : Zygmund.DyadicFamilies.Soria.groupFirst b N i (k + 1) - b = m + s := by
      rw [hF', Nat.sub_add_comm hbF]
    have hmsb : m + s + b = t + s := by omega
    have hchild : ∀ q : ℤ,
        Zygmund.DyadicFamilies.Soria.leftCell (t + s) (2 ^ b * q) ⊆
          Zygmund.DyadicFamilies.Soria.leftCell (m + s) q := fun q => by
      rw [← hmsb]
      exact Zygmund.DyadicFamilies.Soria.leftCell_child_subset (m + s) b q
    have hdet :
        Zygmund.DyadicFamilies.Soria.LeftDeterminedAt (m + s)
          (Zygmund.DyadicFamilies.Soria.leftCell s 0) :=
      Zygmund.DyadicFamilies.Soria.leftDeterminedAt_leftCell (Nat.le_add_left s m) 0
    -- Intersecting the `(k + 1)`-st shifted retained set with `leftCell s 0` restricts the
    -- eligible parent cells of generation `m + s` to those lying in `retainedSet k ∩ leftCell s 0`.
    have hinter :
        Zygmund.DyadicFamilies.Soria.retainedSet b N i (k + 1) ∩
            Zygmund.DyadicFamilies.Soria.leftCell s 0 =
          ⋃ q ∈ {q : ℤ | Zygmund.DyadicFamilies.Soria.leftCell (m + s) q ⊆
              Zygmund.DyadicFamilies.Soria.retainedSet b N i k ∩
                Zygmund.DyadicFamilies.Soria.leftCell s 0},
            Zygmund.DyadicFamilies.Soria.leftCell (t + s) (2 ^ b * q) := by
      rw [Zygmund.DyadicFamilies.Soria.retainedSet_succ, hsub_eq, hF']
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨⟨q, hq, hx⟩, hx0⟩
        have hxq : x ∈ Zygmund.DyadicFamilies.Soria.leftCell (m + s) q := hchild q hx
        exact ⟨q, Set.subset_inter hq (hdet.leftCell_subset hxq hx0), hx⟩
      · rintro ⟨q, hq, hx⟩
        have hxq : x ∈ Zygmund.DyadicFamilies.Soria.leftCell (m + s) q := hchild q hx
        exact ⟨⟨q, fun y hy => (hq hy).1, hx⟩, (hq hxq).2⟩
    rw [hinter, ihk]
    simp only [← hcell m, ← hcell t, Set.image_subset_image_iff hf]
    rw [← Set.image_iUnion₂]
    rfl

end Zygmund.HalfOpen.Soria
