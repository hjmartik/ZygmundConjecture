module

public import Zygmund.DependentSides.Soria.Rectangles.FixedWitnesses

/-!
# The exponential means along one sequence of witnesses (the local overlap lower bound for the Soria example)

For the kept families `𝒢_N` with a fixed number `b ≥ 1` of marked digits, the normalized
exponential means `|sh 𝒢_N|^{-1} ∫_{sh 𝒢_N} exp(c h_{𝒢_N}^ξ)` tend to infinity as `N → ∞`,
for every `ξ > 2/3` and `c > 0`. The same families serve for all
`ξ` and `c`. Shadows and overlaps are those of `Zygmund.Counting.FiniteFamilies.Definitions`, and the
exponential is the exponential on `[0, ∞]` of `Zygmund.RectangleGeometry`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

open Zygmund.RectangleGeometry LabelCounting Zygmund.DyadicFamilies.FixedFamily

noncomputable section

/-- **The same-sequence limit** for a fixed `b ≥ 1`: for every `ξ > 2/3` and `c > 0`,
`|sh 𝒢_N|^{-1} ∫_{sh 𝒢_N} exp(c h_{𝒢_N}^ξ) dx → ∞` along the kept families
`𝒢_N = keptFamily b N`. -/
def SoriaKeptExponentialLimit : Prop :=
  ∀ b : ℕ, 1 ≤ b → ∀ ξ : ℝ, 2 / 3 < ξ → ∀ c : ℝ, 0 < c →
    Tendsto (fun N : ℕ =>
        (volume (shadow (keptFamily b N : Set (Rectangle scalarDims))))⁻¹ *
          ∫⁻ x in shadow (keptFamily b N : Set (Rectangle scalarDims)),
            exp (ENNReal.ofReal c * overlap (keptFamily b N : Set (Rectangle scalarDims)) x ^ ξ))
      atTop (𝓝 ∞)

/-- **One sequence of witnesses** (the local overlap lower bound for the Soria example, in its quantifier order). For
`0 < ρ < 1`, with `b = ⌈log₂(4/ρ)⌉` and `K_N = 4bN²`, there are finite families
`𝒢_N ⊆ ℰ` and sets `E_N`, chosen for all `N ≥ 2` at once, such that
`E_N ∪ sh(𝒢_N) ⊆ [0,1)⁴` for the half-open rectangles, each `𝒢_N`
satisfies the small mutual overlap condition with `ρ`, each `E_N` is measurable of positive measure,
`∑_{I ∈ (𝒢_N)_{K_N}(E_N)} |E_N ∩ I| ≥ C K_N^{3/2} |E_N|`
with one `C > 0`, and for every `ξ > 2/3` and `c > 0` these same families have normalized
exponential means tending to infinity. -/
def SoriaSameSequence : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∃ G : ℕ → Finset (Rectangle scalarDims), ∃ E : ℕ → Set (Point scalarDims),
      (∀ N : ℕ, 2 ≤ N →
        (G N : Set (Rectangle scalarDims)) ⊆ soriaStandardFamily ∧
        E N ∪ setShadow rectangleIco (G N : Set (Rectangle scalarDims)) ⊆ unitCubeIco ∧
        SmallOverlap ρ (G N : Set (Rectangle scalarDims)) ∧
        MeasurableSet (E N) ∧ 0 < volume (E N)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        ENNReal.ofReal (C * soriaThreshold ρ N ^ (3 / 2 : ℝ)) * volume (E N) ≤
          ∑ I ∈ densityFamily volume (E N) (soriaThreshold ρ N) (G N),
            volume (E N ∩ rectangle I)) ∧
      ∀ ξ : ℝ, 2 / 3 < ξ → ∀ c : ℝ, 0 < c →
        Tendsto (fun N : ℕ =>
            (volume (shadow (G N : Set (Rectangle scalarDims))))⁻¹ *
              ∫⁻ x in shadow (G N : Set (Rectangle scalarDims)),
                exp (ENNReal.ofReal c * overlap (G N : Set (Rectangle scalarDims)) x ^ ξ))
          atTop (𝓝 ∞)

/-! ## Growth of `2^{-4bN²} exp(c N^η)` for `η > 2` -/

/-- For `c > 0` and `η > 2`, `exp(c N^η) 2^{-4bN²} → ∞` in `[0, ∞]` since
the exponent `c N^η - 4bN² log 2` tends to infinity. The application takes `η = 3ξ`. -/
theorem tendsto_ofReal_exp_mul_inv_two_pow (b : ℕ) {c η : ℝ} (hc : 0 < c) (hη : 2 < η) :
    Tendsto (fun N : ℕ =>
        ENNReal.ofReal (Real.exp (c * (N : ℝ) ^ η)) * (2⁻¹ : ℝ≥0∞) ^ (4 * (b * N ^ 2)))
      atTop (𝓝 ∞) := by
  have hlim := tendsto_mul_rpow_sub_mul_sq (a := 4 * b * Real.log 2) hc hη
  refine (ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp hlim)).congr fun N => ?_
  simp only [Function.comp_apply]
  rw [← ofReal_two_rpow_neg, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    Real.rpow_def_of_pos two_pos, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-! ## The normalized exponential means of the kept families -/

/-- **Lower bound for one `N`**. Since `|sh 𝒢_N| ≤ 1`, `E_N ⊆ sh 𝒢_N` and
`h_{𝒢_N} = N³` on `E_N`,
`|sh 𝒢_N|^{-1} ∫_{sh 𝒢_N} exp(c h^ξ) ≥ ∫_{E_N} exp(c N^{3ξ}) = 2^{-4bN²} exp(c N^{3ξ})`. -/
theorem kept_exponential_mean_lower {b N : ℕ} (hb : 1 ≤ b) (hN : 2 ≤ N) {ξ c : ℝ}
    (hξ : 0 < ξ) (hc : 0 < c) :
    ENNReal.ofReal (Real.exp (c * (N : ℝ) ^ (3 * ξ))) * (2⁻¹ : ℝ≥0∞) ^ (4 * (b * N ^ 2)) ≤
      (volume (shadow (keptFamily b N : Set (Rectangle scalarDims))))⁻¹ *
        ∫⁻ x in shadow (keptFamily b N : Set (Rectangle scalarDims)),
          exp (ENNReal.ofReal c * overlap (keptFamily b N : Set (Rectangle scalarDims)) x ^ ξ) := by
  have hE := measurableSet_markedSet b N
  have hEsub := markedSet_subset_shadow hN hb
  have hpow : ((N ^ 3 : ℕ) : ℝ) ^ ξ = (N : ℝ) ^ (3 * ξ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  -- the integrand is constant on `E_N`
  have hEq : ∀ x ∈ markedSet b N,
      exp (ENNReal.ofReal c * overlap (keptFamily b N : Set (Rectangle scalarDims)) x ^ ξ) =
        ENNReal.ofReal (Real.exp (c * (N : ℝ) ^ (3 * ξ))) := fun x hx => by
    rw [overlap_eq_on_markedSet hN hb hx, exp_ofReal_mul_natCast_rpow hc.le hξ, hpow]
  have hint : ENNReal.ofReal (Real.exp (c * (N : ℝ) ^ (3 * ξ))) * volume (markedSet b N) ≤
      ∫⁻ x in shadow (keptFamily b N : Set (Rectangle scalarDims)),
        exp (ENNReal.ofReal c * overlap (keptFamily b N : Set (Rectangle scalarDims)) x ^ ξ) := by
    rw [← setLIntegral_const, ← setLIntegral_congr_fun hE hEq]
    exact lintegral_mono_set hEsub
  rw [← volume_markedSet hN hb]
  exact hint.trans (le_mul_of_one_le_left zero_le
    (ENNReal.one_le_inv.2 (volume_shadow_keptFamily_le_one b N)))

/-- **The same-sequence limit**: for `ξ > 2/3` the lower bound
`2^{-4bN²} exp(c N^{3ξ})` tends to infinity, since `3ξ > 2`. -/
theorem soriaKeptExponentialLimit : SoriaKeptExponentialLimit := by
  intro b hb ξ hξ c hc
  refine tendsto_nhds_top_mono
    (tendsto_ofReal_exp_mul_inv_two_pow b hc (by linarith : 2 < 3 * ξ)) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  exact kept_exponential_mean_lower hb hN (by linarith) hc

/-- **One sequence of witnesses** (the local overlap lower bound for the Soria example). Take `b = ⌈log₂(4/ρ)⌉`, the
kept families `𝒢_N = keptFamily b N` and the marked sets `E_N = markedSet b N`, for every `N`
at once. The fixed-`N` assertions are `soriaFixedWitnessEstimates` with `C = (4b)^{-3/2}`, the
inclusion in `[0,1)⁴` holds for the marked set and the half-open shadow, and the limit is
`soriaKeptExponentialLimit` for this `b`. -/
theorem soriaSameSequence : SoriaSameSequence := by
  intro ρ hρ hρ1
  obtain ⟨hb, -⟩ := soriaMarkCountBounds ρ hρ hρ1
  have hb' : (0 : ℝ) < 4 * (soriaMarkCount ρ : ℝ) := by
    have : (1 : ℝ) ≤ soriaMarkCount ρ := by exact_mod_cast hb
    linarith
  refine ⟨fun N => keptFamily (soriaMarkCount ρ) N, fun N => markedSet (soriaMarkCount ρ) N,
    fun N hN => ?_, ⟨_, inv_pos.2 (Real.rpow_pos_of_pos hb' _), fun N hN =>
      (soriaFixedWitnessEstimates ρ hρ hρ1 N hN).2.2.2.2.2⟩,
    fun ξ hξ c hc => soriaKeptExponentialLimit _ hb ξ hξ c hc⟩
  obtain ⟨hsub, hcube, hov, hE, hpos, -⟩ := soriaFixedWitnessEstimates ρ hρ hρ1 N hN
  exact ⟨hsub, Set.union_subset (markedSet_subset_unitCubeIco hN hb)
    (setShadow_rectangleIco_subset_unitCubeIco fun I hI => hcube I hI), hov, hE, hpos⟩

end

end Zygmund.DyadicFamilies.Soria
