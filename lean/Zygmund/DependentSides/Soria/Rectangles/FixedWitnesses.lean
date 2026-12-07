module

public import Zygmund.DependentSides.Soria.DigitConstruction.LocalSharpness
public import Zygmund.FixedFamily.Definitions

/-!
# The fixed witnesses of the local overlap lower bound for the Soria example

For `0 < ρ < 1`, fix the number of marked digits
`b = ⌈log₂(4/ρ)⌉` and the density threshold `K_N = 4bN²`. The witnesses are
then chosen once for every `N ≥ 2`, before the exponent `ξ` and the constant `c` of the
exponential means. Here the witnesses are the kept family `𝒢_N = keptFamily b N` and the
marked set `markedSet b N` of `Zygmund.DependentSides.Soria.DigitConstruction.LocalSharpness`, for this fixed `b`.

The generations of the kept family exceed the initial generation indices `nᵢ(z)`
by `b (1, 1, 2, 3)`; these offsets preserve the relations `n₃ = n₁ + n₂`, `n₄ = n₂ + n₃`, the
group order and the separation between scale groups.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

open Zygmund.RectangleGeometry LabelCounting

noncomputable section

/-- The number of marked digits `b = ⌈log₂(4/ρ)⌉` fixed in the local overlap lower bound for the Soria example. -/
def soriaMarkCount (ρ : ℝ) : ℕ :=
  ⌈Real.logb 2 (4 / ρ)⌉₊

/-- The density threshold `K_N = 4bN²` with `b = ⌈log₂(4/ρ)⌉`. -/
def soriaThreshold (ρ : ℝ) (N : ℕ) : ℝ :=
  4 * (soriaMarkCount ρ : ℝ) * (N : ℝ) ^ 2

/-- The half-open unit cube `[0,1)⁴`. -/
def unitCubeIco : Set (Point scalarDims) :=
  scalarProd fun _ => Set.Ico 0 1

/-- For `0 < ρ < 1` the prescribed count satisfies `b ≥ 1` and `4 · 2^{-b} ≤ ρ`. -/
def SoriaMarkCountBounds : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    1 ≤ soriaMarkCount ρ ∧ 4 * (2 : ℝ)⁻¹ ^ soriaMarkCount ρ ≤ ρ

/-- **The estimates for each fixed `N`** for the witnesses with the prescribed
`b = ⌈log₂(4/ρ)⌉`: for every `N ≥ 2`, the kept family lies in Soria's standard family and
consists of rectangles with corners in `[0,1]`, it satisfies the small mutual overlap condition with `ρ`,
the marked set is measurable of positive measure, and
`∑_{I ∈ (𝒢_N)_{K_N}(E_N)} |E_N ∩ I| ≥ (4b)^{-3/2} K_N^{3/2} |E_N|`, with one constant
`(4b)^{-3/2}` for all `N`. -/
def SoriaFixedWitnessEstimates : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∀ N : ℕ, 2 ≤ N →
    (keptFamily (soriaMarkCount ρ) N : Set (Rectangle scalarDims)) ⊆ soriaStandardFamily ∧
    (∀ I ∈ keptFamily (soriaMarkCount ρ) N, InUnitCube I) ∧
    SmallOverlap ρ (keptFamily (soriaMarkCount ρ) N : Set (Rectangle scalarDims)) ∧
    MeasurableSet (markedSet (soriaMarkCount ρ) N) ∧
    0 < volume (markedSet (soriaMarkCount ρ) N) ∧
    ENNReal.ofReal (((4 * (soriaMarkCount ρ : ℝ)) ^ (3 / 2 : ℝ))⁻¹ *
        soriaThreshold ρ N ^ (3 / 2 : ℝ)) * volume (markedSet (soriaMarkCount ρ) N) ≤
      ∑ I ∈ densityFamily volume (markedSet (soriaMarkCount ρ) N) (soriaThreshold ρ N)
          (keptFamily (soriaMarkCount ρ) N),
        volume (markedSet (soriaMarkCount ρ) N ∩ rectangle I)

/-! ## The prescribed number of marked digits -/

/-- For `0 < ρ < 1`, `b = ⌈log₂(4/ρ)⌉` satisfies `b ≥ 1` and `4 · 2^{-b} ≤ ρ`: since
`4/ρ > 4`, `log₂(4/ρ) > 2`, and `2^b ≥ 2^{log₂(4/ρ)} = 4/ρ`. -/
theorem soriaMarkCountBounds : SoriaMarkCountBounds := by
  intro ρ hρ hρ1
  have h4 : 4 < 4 / ρ := by
    rw [lt_div_iff₀ hρ]
    linarith
  have hlog : 2 < Real.logb 2 (4 / ρ) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)]
    norm_num
    linarith
  have hb : Real.logb 2 (4 / ρ) ≤ soriaMarkCount ρ := Nat.le_ceil _
  refine ⟨Nat.lt_ceil.2 (by push_cast; linarith), ?_⟩
  have hpow : 4 / ρ ≤ (2 : ℝ) ^ soriaMarkCount ρ := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hb
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at this
  rw [div_le_iff₀ hρ] at hpow
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith [mul_comm ρ ((2 : ℝ) ^ soriaMarkCount ρ)]

/-! ## The estimates for each fixed `N` -/

/-- **The estimates for each fixed `N`**, for the kept family and the marked
set with `b = ⌈log₂(4/ρ)⌉`. With `K_N = 4bN²` every kept rectangle has density at least
`2^{-K_N}` in the marked set, so `(𝒢_N)_{K_N}(E_N) = 𝒢_N`, and
`∑_{I ∈ 𝒢_N} |E_N ∩ I| = ∫_{E_N} h_{𝒢_N} = N³ |E_N| = (4b)^{-3/2} K_N^{3/2} |E_N|`. -/
theorem soriaFixedWitnessEstimates : SoriaFixedWitnessEstimates := by
  intro ρ hρ hρ1 N hN
  obtain ⟨hb, hbρ⟩ := soriaMarkCountBounds ρ hρ hρ1
  set b := soriaMarkCount ρ with hbdef
  have hE := measurableSet_markedSet b N
  have hK : soriaThreshold ρ N = ((4 * b * N ^ 2 : ℕ) : ℝ) := by
    rw [soriaThreshold, ← hbdef]
    push_cast
    ring
  refine ⟨keptFamily_subset hN, fun I hI => inUnitCube_of_mem_keptFamily hI,
    smallOverlap_keptFamily hN hb hbρ, hE, volume_markedSet_pos hN hb, ?_⟩
  rw [hK]
  refine le_of_eq ?_
  rw [densityFamily_keptFamily hN hb, sum_volume_inter_eq_lintegral _ hE,
    setLIntegral_congr_fun hE fun x hx => overlap_eq_on_markedSet hN hb hx,
    setLIntegral_const, three_halves_identity hb, ← Nat.cast_pow, ENNReal.ofReal_natCast]

/-! ## Inclusion in the half-open unit cube

Both the marked set and the half-open shadow of the kept family lie in `[0,1)⁴`. For the
marked set this needs one argument: in the `(lower, upper]` convention the point `1` has all
binary digits equal to `1`, so it is excluded by any marked digit. -/

open Zygmund.DyadicFamilies.FixedFamily

/-- The half-open rectangle with corners in `[0,1]` lies in `[0,1)⁴`. -/
theorem rectangleIco_subset_unitCubeIco {I : Rectangle scalarDims} (hI : InUnitCube I) :
    rectangleIco I ⊆ unitCubeIco := by
  intro x hx
  simp only [rectangleIco, Set.mem_ofPred_eq] at hx
  simp only [unitCubeIco, scalarProd, Set.mem_ofPred_eq]
  intro i
  obtain ⟨h1, h2⟩ := hx i 0
  exact ⟨(hI i 0).1.trans h1, h2.trans_le (hI i 0).2⟩

/-- The half-open shadow of a family of rectangles with corners in `[0,1]` lies in `[0,1)⁴`. -/
theorem setShadow_rectangleIco_subset_unitCubeIco {G : Set (Rectangle scalarDims)}
    (hG : ∀ I ∈ G, InUnitCube I) : setShadow rectangleIco G ⊆ unitCubeIco := by
  intro x hx
  obtain ⟨⟨I, hI⟩, hxI⟩ := Set.mem_iUnion.1 hx
  exact rectangleIco_subset_unitCubeIco (hG I hI) hxI

/-- At every position `p ≥ 1`, the binary digit of `1` is `1`: the cell of generation `p`
containing `1` has index `2^p - 1`. Hence `1` is not in the marked set of a coordinate. -/
theorem one_not_mem_digitZeroSet_marks {b N : ℕ} (hN : 2 ≤ N) (hb : 1 ≤ b) (i : Fin 4) :
    (1 : ℝ) ∉ digitZeroSet (marks b N i) := by
  intro h
  obtain ⟨p, hp⟩ : (marks b N i).Nonempty := by
    rw [← Finset.card_pos, card_marks hN hb]
    exact Nat.mul_pos hb (by positivity)
  have hp1 := one_le_of_mem_marks hN hb hp
  have hd := h p hp
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hc : ⌈(2 : ℝ) ^ (k + 1) * 1⌉ = 2 ^ (k + 1) := by
    rw [mul_one, show (2 : ℝ) ^ (k + 1) = ((2 ^ (k + 1) : ℤ) : ℝ) by push_cast; rfl,
      Int.ceil_intCast]
  rw [digit, cellIndex, hc, pow_succ] at hd
  omega

/-- The marked set lies in `[0,1)⁴`. -/
theorem markedSet_subset_unitCubeIco {b N : ℕ} (hN : 2 ≤ N) (hb : 1 ≤ b) :
    markedSet b N ⊆ unitCubeIco := by
  intro x hx
  simp only [markedSet, scalarProd, Set.mem_ofPred_eq] at hx
  simp only [unitCubeIco, scalarProd, Set.mem_ofPred_eq]
  intro i
  obtain ⟨h, hd⟩ := hx i
  rw [dyadicCell_zero_zero] at h
  exact ⟨h.1.le, lt_of_le_of_ne h.2 fun he =>
    one_not_mem_digitZeroSet_marks hN hb i (he ▸ hd)⟩

end

end Zygmund.DyadicFamilies.Soria
