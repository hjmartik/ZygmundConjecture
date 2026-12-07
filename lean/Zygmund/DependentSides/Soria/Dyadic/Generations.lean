module

public import Zygmund.DependentSides.Soria.Dyadic.GenerationStatements

namespace Zygmund.HalfOpen.Soria

/-- The generation translation and the order comparison for the Soria scales. -/
public theorem tableGenerations : TableGenerations := by
  intro b N _hb hN i
  -- Step 1: Every generation index `nᵢ(z)` is at least `b`.
  -- Before scaling by `b`, the first two entries are at least `1`, and the last two are
  -- `c₁ + c₂` and `c₁ + 2c₂` (the sharpness of the incomparable count for (s,t,st,st^2)).
  have hle_table : ∀ z : Zygmund.DyadicFamilies.Soria.ScaleIndex N,
      (b : ℤ) ≤ tableGeneration b N z i := by
    intro z
    obtain ⟨hu0, hu1⟩ := Zygmund.DyadicFamilies.Soria.fin_cast_bounds z.1
    obtain ⟨hv0, hv1⟩ := Zygmund.DyadicFamilies.Soria.fin_cast_bounds z.2.1
    obtain ⟨hj0, hj1⟩ := Zygmund.DyadicFamilies.Soria.fin_cast_bounds z.2.2
    have hn : (2 : ℤ) ≤ N := by exact_mod_cast hN
    have hn0 : (0 : ℤ) ≤ N := by linarith
    have hn1 : (0 : ℤ) ≤ N - 1 := by linarith
    have hn2 : (0 : ℤ) ≤ N - 2 := by linarith
    have hb0 : (0 : ℤ) ≤ b := by positivity
    let L : ℤ := 4 * (N : ℤ)
    let u : ℤ := z.1.val
    let v : ℤ := z.2.1.val
    let j : ℤ := z.2.2.val
    have hc0 : 1 ≤ ((N : ℤ) + 2 * u) * L ^ 2 - L * v + 3 * j := by
      dsimp only [L, u, v, j]
      nlinarith [mul_nonneg (mul_nonneg hn0 hn0) hu0,
        mul_nonneg hn0 (sub_nonneg.2 hv1),
        mul_nonneg (mul_nonneg hn0 hn0) hn1,
        mul_nonneg hn0 hn2]
    have hc1 : 1 ≤ ((N : ℤ) - u) * L ^ 2 + L * v - 2 * j := by
      dsimp only [L, u, v, j]
      nlinarith [mul_nonneg (mul_nonneg hn0 hn0) (sub_nonneg.2 hu1),
        mul_nonneg hn0 hv0,
        mul_nonneg hn0 hn2]
    have key : ∀ c : ℤ, 1 ≤ c → (b : ℤ) ≤ b * c := fun c hc => by nlinarith
    fin_cases i
    · exact key _ hc0
    · exact key _ hc1
    · exact key ((2 * (N : ℤ) + u) * L ^ 2 + j) (by
        have hsum : (2 * (N : ℤ) + u) * L ^ 2 + j =
            (((N : ℤ) + 2 * u) * L ^ 2 - L * v + 3 * j) +
              (((N : ℤ) - u) * L ^ 2 + L * v - 2 * j) := by ring
        linarith)
    · exact key (3 * (N : ℤ) * L ^ 2 + L * v - j) (by
        have hsum : 3 * (N : ℤ) * L ^ 2 + L * v - j =
            (((N : ℤ) + 2 * u) * L ^ 2 - L * v + 3 * j) +
              2 * (((N : ℤ) - u) * L ^ 2 + L * v - 2 * j) := by ring
        linarith)
  -- Step 2: The integer generation `soriaGen` shifts the original generation indices by
  -- `generationShift b i = b · (1, 1, 2, 3)ᵢ`.
  have hshift_int : ∀ z : Zygmund.DyadicFamilies.Soria.ScaleIndex N,
      Zygmund.DyadicFamilies.Soria.soriaGen b N z i =
        tableGeneration b N z i + (generationShift b i : ℤ) := by
    intro z
    fin_cases i <;>
      · unfold Zygmund.DyadicFamilies.Soria.soriaGen Zygmund.DyadicFamilies.Soria.soriaA₁
          Zygmund.DyadicFamilies.Soria.soriaA₂ Zygmund.DyadicFamilies.Soria.soriaA
          Zygmund.DyadicFamilies.Soria.soriaL tableGeneration generationShift
        dsimp
        ring
  -- Step 3: Natural-number generations shift by `generationShift b i`.
  have hshift_nat : ∀ z : Zygmund.DyadicFamilies.Soria.ScaleIndex N,
      Zygmund.DyadicFamilies.Soria.gen b N z i =
        (tableGeneration b N z i).toNat + generationShift b i := by
    intro z
    have hnonneg : (0 : ℤ) ≤ tableGeneration b N z i :=
      (Int.natCast_nonneg b).trans (hle_table z)
    have hcast :
        (Zygmund.DyadicFamilies.Soria.gen b N z i : ℤ) =
          ((tableGeneration b N z i).toNat + generationShift b i : ℕ) := by
      rw [Zygmund.DyadicFamilies.Soria.gen_cast hN z i, hshift_int z]
      push_cast
      rw [Int.toNat_of_nonneg hnonneg]
    exact_mod_cast hcast
  refine ⟨?_, ?_, ?_⟩
  · intro z
    exact ⟨hle_table z, hshift_int z, hshift_nat z⟩
  · -- Step 4: Group minima `g_{i,g}` (proof of the local overlap lower-bound construction) are at least `b` and shift by
    -- `generationShift b i` to `groupFirst`.
    intro g hg1 hg2
    obtain ⟨z₀, hz₀⟩ :=
      Zygmund.DyadicFamilies.Soria.soriaGroup_surjective N (by omega) i g hg1 hg2
    have hmin_spec : ∃ z : Zygmund.DyadicFamilies.Soria.ScaleIndex N,
        Zygmund.DyadicFamilies.Soria.soriaGroup N z i = g ∧
          (tableGeneration b N z i).toNat = tableGroupFirst b N i g :=
      Nat.sInf_mem
        (s := {n : ℕ | ∃ z : Zygmund.DyadicFamilies.Soria.ScaleIndex N,
          Zygmund.DyadicFamilies.Soria.soriaGroup N z i = g ∧
            (tableGeneration b N z i).toNat = n})
        ⟨(tableGeneration b N z₀ i).toNat, z₀, hz₀, rfl⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨z, -, hz⟩ := hmin_spec
      rw [← hz]
      have hle := hle_table z
      have hnonneg : (0 : ℤ) ≤ tableGeneration b N z i := (Int.natCast_nonneg b).trans hle
      rw [← Int.toNat_of_nonneg hnonneg] at hle
      exact_mod_cast hle
    · apply le_antisymm
      · obtain ⟨z, hz, hmin⟩ := hmin_spec
        calc
          Zygmund.DyadicFamilies.Soria.groupFirst b N i g
              = Zygmund.DyadicFamilies.Soria.groupFirst b N i
                  (Zygmund.DyadicFamilies.Soria.soriaGroup N z i) := by rw [hz]
          _ ≤ Zygmund.DyadicFamilies.Soria.gen b N z i :=
            Zygmund.DyadicFamilies.Soria.groupFirst_le z i
          _ = (tableGeneration b N z i).toNat + generationShift b i := hshift_nat z
          _ = tableGroupFirst b N i g + generationShift b i := by rw [hmin]
      · obtain ⟨z, hz, hmin⟩ :=
          Zygmund.DyadicFamilies.Soria.groupFirst_spec (b := b) hN i hg1 hg2
        have hle : tableGroupFirst b N i g ≤ (tableGeneration b N z i).toNat :=
          Nat.sInf_le ⟨z, hz, rfl⟩
        calc
          tableGroupFirst b N i g + generationShift b i
              ≤ (tableGeneration b N z i).toNat + generationShift b i :=
            Nat.add_le_add_right hle _
          _ = Zygmund.DyadicFamilies.Soria.gen b N z i := (hshift_nat z).symm
          _ = Zygmund.DyadicFamilies.Soria.groupFirst b N i g := hmin
  · -- Step 5: Strictly ordered groups separate generation indices by at least `b` and shrink
    -- dyadic side lengths by at least `2^{-b}` (the scale order of the Soria example).
    intro z z' hlt
    have hsep_shift := Zygmund.DyadicFamilies.Soria.soriaGen_add_le_of_soriaGroup_lt b hN z z' i hlt
    rw [hshift_int z, hshift_int z'] at hsep_shift
    have hsep : tableGeneration b N z i + b ≤ tableGeneration b N z' i := by linarith
    refine ⟨hsep, ?_⟩
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact (zpow_le_zpow_iff_right₀ (by norm_num)).2 (by linarith)

end Zygmund.HalfOpen.Soria
