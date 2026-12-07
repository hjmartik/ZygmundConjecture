module

public import Zygmund.DependentSides.Soria.Dyadic.GenerationStatements

namespace Zygmund.HalfOpen.Soria

/-- The retention and density identities on the intervals at the prescribed generations. -/
public theorem tableRetainedDensity : TableGenerations → RetainedIntervalNormalization → TableRetainedDensity := by
  intro hGen hNorm b N hb hN i
  obtain ⟨hGenZ, hGenFirst, _⟩ := hGen b N hb hN i
  obtain ⟨hCellImg, hRetImg⟩ := hNorm b N hb hN i
  set s := generationShift b i
  set f : ℝ → ℝ := fun x => x / (2 : ℝ) ^ s
  have hpos : (0 : ℝ) < (2 : ℝ) ^ s := Zygmund.DyadicFamilies.Soria.two_pow_pos' s
  have hf : Function.Injective f := fun x y h => by
    have := congrArg (· * (2 : ℝ) ^ s) h
    simpa [f, div_mul_cancel₀ _ hpos.ne'] using this
  -- Scaling by `2^{-s}` multiplies Lebesgue measure on `ℝ` by `2^{-s}`.
  have hvol : ∀ A : Set ℝ, MeasureTheory.volume (f '' A) = (2⁻¹ : ENNReal) ^ s * MeasureTheory.volume A := by
    intro A
    have himg : f '' A = ((2 : ℝ) ^ s * ·) ⁻¹' A := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [f, mul_div_cancel₀ _ hpos.ne'] using hx
      · intro hy
        exact ⟨(2 : ℝ) ^ s * y, hy, by simp [f, mul_div_cancel_left₀ y hpos.ne']⟩
    rw [himg, Real.volume_preimage_mul_left hpos.ne', abs_of_pos (inv_pos.2 hpos),
      ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  have hs0 : (2⁻¹ : ENNReal) ^ s ≠ 0 :=
    pow_ne_zero s (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  have hsTop : (2⁻¹ : ENNReal) ^ s ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by norm_num))
  refine ⟨fun k hk => ?_, fun z q hQ => ?_⟩
  · -- One-step retention: restrict the shifted step to `leftCell s 0` and cancel `2^{-s}`.
    obtain ⟨hbFirst, hFirstEq⟩ := hGenFirst (k + 1) (by omega) (by omega)
    have hS : Zygmund.DyadicFamilies.Soria.LeftDeterminedAt
        (Zygmund.DyadicFamilies.Soria.groupFirst b N i (k + 1) - b)
        (Zygmund.DyadicFamilies.Soria.leftCell s 0) :=
      Zygmund.DyadicFamilies.Soria.leftDeterminedAt_leftCell (by omega) 0
    have hstep := Zygmund.DyadicFamilies.Soria.volume_inter_retainedSet_succ
      (b := b) (N := N) (i := i) hN hk hS
    rw [Set.inter_comm (Zygmund.DyadicFamilies.Soria.leftCell s 0),
      Set.inter_comm (Zygmund.DyadicFamilies.Soria.leftCell s 0),
      hRetImg (k + 1) (by omega), hRetImg k (by omega)] at hstep
    change MeasureTheory.volume (f '' tableRetained b N i (k + 1)) =
      (2⁻¹ : ENNReal) ^ b * MeasureTheory.volume (f '' tableRetained b N i k) at hstep
    rw [hvol, hvol, mul_left_comm] at hstep
    exact (ENNReal.mul_right_inj hs0 hsTop).1 hstep
  · -- Containment and density (the density lower bound for the Soria example) for `Q` of prescribed generation.
    set Q := Zygmund.DyadicFamilies.Soria.leftCell (tableGeneration b N z i).toNat q
    set Q' := Zygmund.DyadicFamilies.Soria.leftCell (Zygmund.DyadicFamilies.Soria.gen b N z i) q
    have hgen_eq : Zygmund.DyadicFamilies.Soria.gen b N z i = (tableGeneration b N z i).toNat + s :=
      (hGenZ z).2.2
    have hQimg : f '' Q = Q' := by
      simpa only [Q, Q', f, s, hgen_eq] using hCellImg (tableGeneration b N z i).toNat q
    have hQinter_raw : ∀ l ≤ N ^ 2,
        f '' (Q ∩ tableRetained b N i l) =
          Q' ∩ (Zygmund.DyadicFamilies.Soria.retainedSet b N i l ∩
            Zygmund.DyadicFamilies.Soria.leftCell s 0) := by
      intro l hl
      rw [Set.image_inter hf, hQimg]
      congr 1
      exact (hRetImg l hl).symm
    have hQ'_mem : (Q' ∩ (Zygmund.DyadicFamilies.Soria.retainedSet b N i (N ^ 2) ∩
        Zygmund.DyadicFamilies.Soria.leftCell s 0)).Nonempty := by
      rw [← hQinter_raw (N ^ 2) le_rfl]
      exact hQ.image f
    obtain ⟨x₀, hx₀Q', hx₀Ret, hx₀Cell⟩ := hQ'_mem
    have hQ'_sub_cell : Q' ⊆ Zygmund.DyadicFamilies.Soria.leftCell s 0 :=
      (Zygmund.DyadicFamilies.Soria.leftDeterminedAt_leftCell (by omega) 0).leftCell_subset
        hx₀Q' hx₀Cell
    have hQinter : ∀ l ≤ N ^ 2,
        f '' (Q ∩ tableRetained b N i l) =
          Q' ∩ Zygmund.DyadicFamilies.Soria.retainedSet b N i l := by
      intro l hl
      rw [hQinter_raw l hl]
      ext x
      exact ⟨fun ⟨hxQ', hxR, _⟩ => ⟨hxQ', hxR⟩,
        fun ⟨hxQ', hxR⟩ => ⟨hxQ', hxR, hQ'_sub_cell hxQ'⟩⟩
    obtain ⟨hQ'_sub_ret, hQ'_dens⟩ :=
      (Zygmund.DyadicFamilies.Soria.soriaRetainedDensity b N hb hN i).2 z q ⟨x₀, hx₀Q', hx₀Ret⟩
    have hsub : Q ⊆ tableRetained b N i (Zygmund.DyadicFamilies.Soria.soriaGroup N z i) := by
      rw [← Set.image_subset_image_iff hf, hQimg]
      have hRet := hRetImg (Zygmund.DyadicFamilies.Soria.soriaGroup N z i)
        (Zygmund.DyadicFamilies.Soria.soriaGroup_mem_Icc z i).2
      change Q' ⊆ f '' tableRetained b N i (Zygmund.DyadicFamilies.Soria.soriaGroup N z i)
      rw [← hRet]
      exact Set.subset_inter hQ'_sub_ret hQ'_sub_cell
    refine ⟨hsub, fun l hkl hl => ?_⟩
    have hd : MeasureTheory.volume (Q' ∩ Zygmund.DyadicFamilies.Soria.retainedSet b N i l) =
        (2⁻¹ : ENNReal) ^ (b * (l - Zygmund.DyadicFamilies.Soria.soriaGroup N z i)) *
          MeasureTheory.volume Q' := hQ'_dens l hkl hl
    rw [← hQinter l hl, ← hQimg, hvol, hvol, mul_left_comm] at hd
    exact (ENNReal.mul_right_inj hs0 hsTop).1 hd

end Zygmund.HalfOpen.Soria
