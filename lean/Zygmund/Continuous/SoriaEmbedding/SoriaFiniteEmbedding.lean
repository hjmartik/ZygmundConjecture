module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace Zygmund.DyadicFamilies.SoriaEmbedding

/-- The simultaneous dilations, volume comparison and common auxiliary cube
in the finite rectangle test for the fixed pair in the continuous estimates. -/
public theorem soria_finite_dilation_embedding
    {ι : Type*} (F : Finset ι) (a b c : ι → ℝ)
    (hpos : ∀ i ∈ F, 0 < a i ∧ 0 < b i ∧ 0 < c i)
    (φ ψ : ℝ → ℝ → ℝ)
    (hscales : ∀ {x y z : ℝ}, 0 < x → x < z → z < y → y < 1 →
      ∃ s ∈ Set.Icc x (2 * x), ∃ t ∈ Set.Icc (1 / x) (6 / x),
        φ s t = y ∧ ψ s t = z)
    (d₁ d₂ : ℕ) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L > (0 : ℝ),
      ∀ i ∈ F,
        let x := A * a i
        let y := B * b i
        let z := C * c i
        0 < x ∧ x < z ∧ z < y ∧ y < 1 ∧
        (∃ s ∈ Set.Icc x (2 * x), ∃ t ∈ Set.Icc (1 / x) (6 / x),
          φ s t = y ∧ ψ s t = z ∧
          s ^ d₁ * t ^ d₂ ≤ (2 : ℝ) ^ d₁ * 6 ^ d₂ * (x ^ d₁ * (1 / x) ^ d₂)) ∧
        2 / x ≤ L ∧
        (∀ v w : Fin d₂ → ℝ, (∀ j, |v j| < L / 4) →
          (∀ j, |w j - v j| < 1 / (2 * x)) → ∀ j, |w j| < L / 2) := by
  -- Handle the empty family directly without taking finite extrema over an empty set.
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, by simp⟩
  -- For a nonempty finite family, extract positive finite extrema of `a`, `b`, `c`.
  obtain ⟨ibMax, hibMax, hbMax⟩ := F.exists_max_image b hF
  obtain ⟨ibMin, hibMin, hbMin⟩ := F.exists_min_image b hF
  obtain ⟨icMax, hicMax, hcMax⟩ := F.exists_max_image c hF
  obtain ⟨icMin, hicMin, hcMin⟩ := F.exists_min_image c hF
  obtain ⟨iaMax, hiaMax, haMax⟩ := F.exists_max_image a hF
  obtain ⟨iaMin, hiaMin, haMin⟩ := F.exists_min_image a hF
  have hbMax_pos : 0 < b ibMax := (hpos ibMax hibMax).2.1
  have hbMin_pos : 0 < b ibMin := (hpos ibMin hibMin).2.1
  have hcMax_pos : 0 < c icMax := (hpos icMax hicMax).2.2
  have hcMin_pos : 0 < c icMin := (hpos icMin hicMin).2.2
  have haMax_pos : 0 < a iaMax := (hpos iaMax hiaMax).1
  have haMin_pos : 0 < a iaMin := (hpos iaMin hiaMin).1
  -- Choose one common triple of dilations `(A, B, C)` and common cube side `L` for all of `F`:
  -- first make every `B * b i < 1`, then every `C * c i < B * b i`, then every `A * a i < C * c i`,
  -- and finally choose `L = 2 / (A * a iaMin) ≥ 2 / (A * a i)`.
  let B : ℝ := 1 / (2 * b ibMax)
  have hB_pos : 0 < B := div_pos zero_lt_one (mul_pos zero_lt_two hbMax_pos)
  let C : ℝ := (B * b ibMin) / (2 * c icMax)
  have hC_pos : 0 < C := div_pos (mul_pos hB_pos hbMin_pos) (mul_pos zero_lt_two hcMax_pos)
  let A : ℝ := (C * c icMin) / (2 * a iaMax)
  have hA_pos : 0 < A := div_pos (mul_pos hC_pos hcMin_pos) (mul_pos zero_lt_two haMax_pos)
  let L : ℝ := 2 / (A * a iaMin)
  have hL_pos : 0 < L := div_pos zero_lt_two (mul_pos hA_pos haMin_pos)
  have hB_mul : B * (2 * b ibMax) = 1 :=
    div_mul_cancel₀ (1 : ℝ) (mul_pos zero_lt_two hbMax_pos).ne'
  have hC_mul : C * (2 * c icMax) = B * b ibMin :=
    div_mul_cancel₀ (B * b ibMin) (mul_pos zero_lt_two hcMax_pos).ne'
  have hA_mul : A * (2 * a iaMax) = C * c icMin :=
    div_mul_cancel₀ (C * c icMin) (mul_pos zero_lt_two haMax_pos).ne'
  refine ⟨A, hA_pos, B, hB_pos, C, hC_pos, L, hL_pos, ?_⟩
  intro i hi
  dsimp only
  have ha_pos : 0 < a i := (hpos i hi).1
  have hx_pos : 0 < A * a i := mul_pos hA_pos ha_pos
  have hy1 : B * b i < 1 := by
    calc
      B * b i ≤ B * b ibMax := mul_le_mul_of_nonneg_left (hbMax i hi) hB_pos.le
      _ < B * (2 * b ibMax) := mul_lt_mul_of_pos_left (by linarith) hB_pos
      _ = 1 := hB_mul
  have hzy : C * c i < B * b i := by
    calc
      C * c i ≤ C * c icMax := mul_le_mul_of_nonneg_left (hcMax i hi) hC_pos.le
      _ < C * (2 * c icMax) := mul_lt_mul_of_pos_left (by linarith) hC_pos
      _ = B * b ibMin := hC_mul
      _ ≤ B * b i := mul_le_mul_of_nonneg_left (hbMin i hi) hB_pos.le
  have hxz : A * a i < C * c i := by
    calc
      A * a i ≤ A * a iaMax := mul_le_mul_of_nonneg_left (haMax i hi) hA_pos.le
      _ < A * (2 * a iaMax) := mul_lt_mul_of_pos_left (by linarith) hA_pos
      _ = C * c icMin := hA_mul
      _ ≤ C * c i := mul_le_mul_of_nonneg_left (hcMin i hi) hC_pos.le
  -- Apply the scale realization in Soria’s Proposition 6 and compare the volumes in the first two factors.
  obtain ⟨s, hs, t, ht, hφ, hψ⟩ := hscales hx_pos hxz hzy hy1
  have hvol :
      s ^ d₁ * t ^ d₂ ≤
        (2 : ℝ) ^ d₁ * 6 ^ d₂ * ((A * a i) ^ d₁ * (1 / (A * a i)) ^ d₂) := by
    have hs_nonneg : 0 ≤ s := hx_pos.le.trans hs.1
    have ht_nonneg : 0 ≤ t := (div_pos zero_lt_one hx_pos).le.trans ht.1
    calc
      s ^ d₁ * t ^ d₂
          ≤ (2 * (A * a i)) ^ d₁ * (6 / (A * a i)) ^ d₂ := by
            gcongr
            · exact hs.2
            · exact ht.2
      _ = (2 : ℝ) ^ d₁ * 6 ^ d₂ * ((A * a i) ^ d₁ * (1 / (A * a i)) ^ d₂) := by
            rw [div_eq_mul_one_div (6 : ℝ), mul_pow, mul_pow]
            ring
  -- Bound `2 / x ≤ L` and deduce coordinatewise containment of the cube centered at `v ∈ (1/2) Q`.
  have hL_bound : 2 / (A * a i) ≤ L :=
    div_le_div_of_nonneg_left zero_lt_two.le (mul_pos hA_pos haMin_pos)
      (mul_le_mul_of_nonneg_left (haMin i hi) hA_pos.le)
  have hLx : 2 ≤ L * (A * a i) := (div_le_iff₀ hx_pos).mp hL_bound
  have hhalf : 1 / (2 * (A * a i)) ≤ L / 4 := by
    rw [div_le_iff₀ (mul_pos zero_lt_two hx_pos)]
    calc
      (1 : ℝ) ≤ (L * (A * a i)) / 2 := by linarith
      _ = L / 4 * (2 * (A * a i)) := by ring
  refine ⟨hx_pos, hxz, hzy, hy1, ⟨s, hs, t, ht, hφ, hψ, hvol⟩, hL_bound, ?_⟩
  intro v w hv hw j
  have htri : |w j| ≤ |w j - v j| + |v j| := by
    calc
      |w j| = |(w j - v j) + v j| := by rw [sub_add_cancel]
      _ ≤ |w j - v j| + |v j| := abs_add_le (w j - v j) (v j)
  linarith [hv j, hw j, hhalf]

end Zygmund.DyadicFamilies.SoriaEmbedding
