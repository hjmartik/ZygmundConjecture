module

public import Zygmund.DependentSides.Soria.Rectangles.ExponentialLimit
public import Zygmund.DependentSides.Soria.Rectangles.LeftClosedWitnesses

/-!
# Sharpness on the family `(s, t, st, st²)` (the local overlap lower bound for the Soria example)

The local overlap lower bound for the Soria example and its numerical consequence, for
Lebesgue measure on `ℝ⁴` and Soria's standard dyadic family `ℰ` with side lengths
`(s, t, st, st²)`:

* `W_ℰ(N² - 1) ≥ N³` for every `N ≥ 2`;
* for `0 < ρ < 1`, with `b = ⌈log₂(4/ρ)⌉` and `K_N = 4bN²`, one sequence of finite families
  `𝒢_N ⊆ ℰ` and measurable sets `E_N` of positive measure, with `E_N ∪ sh(𝒢_N) ⊆ [0,1)⁴`,
  satisfies the small mutual overlap condition with `ρ` and
  `∑_{I ∈ (𝒢_N)_{K_N}(E_N)} |E_N ∩ I| ≳_ρ K_N^{3/2} |E_N|`, and for every `ξ > 2/3` and
  `c > 0` the same families have normalized exponential means tending to infinity;
* consequently `W_ℰ(T) ≲ (T + 1)^α` forces `α ≥ 3/2`.

The inclusion in `[0,1)⁴` uses the half-open rectangles `rectangleIco I`.
The measured quantities use `rectangle`, `shadow`, `overlap`, `SmallOverlap` and
`densityFamily` of `Zygmund.Counting.FiniteFamilies.Definitions`, as in the endpoint with two distinguished coordinates; for Lebesgue
measure the two boundary conventions give the same values.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

open Zygmund.RectangleGeometry LabelCounting Zygmund.DyadicFamilies.FixedFamily

noncomputable section

/-- **Sharpness on the family `(s, t, st, st²)`** (the local overlap lower bound for the Soria example). The width
bound `W_ℰ(N² - 1) ≥ N³` holds for every `N ≥ 2`. For `0 < ρ < 1`, with
`b = ⌈log₂(4/ρ)⌉` and `K_N = 4bN²` (`soriaThreshold ρ N`), there are finite families
`𝒢_N ⊆ ℰ` and sets `E_N`, chosen for all `N ≥ 2` at once, such that `E_N` is measurable of
positive measure, `E_N ∪ sh(𝒢_N) ⊆ [0,1)⁴`, `|I ∩ sh(𝒢_N ∖ {I})| ≤ ρ |I|` for `I ∈ 𝒢_N`,
`∑_{I ∈ (𝒢_N)_{K_N}(E_N)} |E_N ∩ I| ≥ C K_N^{3/2} |E_N|` with one `C > 0`, and for every
`ξ > 2/3` and `c > 0`,
`lim_{N → ∞} |sh 𝒢_N|^{-1} ∫_{sh 𝒢_N} exp(c h_{𝒢_N}^ξ) dx = ∞`. -/
def SoriaLocalSharpness : Prop :=
  (∀ N : ℕ, 2 ≤ N → N ^ 3 ≤ widthCount soriaStandardFamily (N ^ 2 - 1)) ∧
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∃ G : ℕ → Finset (Rectangle scalarDims), ∃ E : ℕ → Set (Point scalarDims),
      (∀ N : ℕ, 2 ≤ N →
        (G N : Set (Rectangle scalarDims)) ⊆ soriaStandardFamily ∧
        MeasurableSet (E N) ∧ 0 < volume (E N) ∧
        E N ∪ setShadow rectangleIco (G N : Set (Rectangle scalarDims)) ⊆ unitCubeIco ∧
        SmallOverlap ρ (G N : Set (Rectangle scalarDims))) ∧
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

/-- **The power `3/2` in the width bound is necessary**: if
`W_ℰ(T) ≤ C (T + 1)^α` for all integers `T ≥ 0`, then `α ≥ 3/2`. -/
def SoriaWidthPowerLower : Prop :=
  ∀ α C : ℝ, (∀ T : ℕ, (widthCount soriaStandardFamily T : ℝ) ≤ C * ((T : ℝ) + 1) ^ α) →
    3 / 2 ≤ α

/-! ## The numerical consequence  -/

/-- **The power `3/2` is necessary**. Test the bound at `T = N² - 1`: the width
lower bound gives `N³ ≤ W_ℰ(N² - 1) ≤ C (N²)^α = C N^{2α}`. If `α < 3/2`, then
`N^{3 - 2α} ≤ C` for every `N ≥ 2`, which fails since `N^{3 - 2α} → ∞`. -/
theorem soriaWidthPowerLower : SoriaWidthPowerLower := by
  intro α C h
  refine not_lt.1 fun hα => ?_
  have hε : 0 < 3 - 2 * α := by linarith
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ (3 - 2 * α)) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN2, hNC⟩ :=
    ((Filter.eventually_ge_atTop 2).and (htend.eventually_gt_atTop C)).exists
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- `N³ ≤ W_ℰ(N² - 1)`
  have hW : (N : ℝ) ^ 3 ≤ (widthCount soriaStandardFamily (N ^ 2 - 1) : ℝ) := by
    exact_mod_cast soriaWidthLower N hN2
  -- `W_ℰ(N² - 1) ≤ C (N²)^α = C N^{2α}`
  have hT := h (N ^ 2 - 1)
  have hcast : ((N ^ 2 - 1 : ℕ) : ℝ) + 1 = (N : ℝ) ^ 2 := by
    have : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (by omega)
    rw [Nat.cast_sub this]
    push_cast
    ring
  have hpow : ((N : ℝ) ^ 2) ^ α = (N : ℝ) ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  rw [hcast, hpow] at hT
  -- `N^{3 - 2α} N^{2α} = N³`
  have hprod : (N : ℝ) ^ (3 - 2 * α) * (N : ℝ) ^ (2 * α) = (N : ℝ) ^ 3 := by
    rw [← Real.rpow_add hNpos, show 3 - 2 * α + 2 * α = ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hlt := mul_lt_mul_of_pos_right hNC (Real.rpow_pos_of_pos hNpos (2 * α))
  rw [hprod] at hlt
  linarith

/-! ## The local overlap lower bound for the Soria example -/

/-- **Sharpness on the family `(s, t, st, st²)`.** The width lower bound is
`soriaWidthLower`. For `0 < ρ < 1` and `b = ⌈log₂(4/ρ)⌉`, the
witnesses are chosen for all `N ≥ 2` at once. They are the retained set
`E_N = ∏ᵢ E^{N²}_i` (`retainedProduct`) and the family `𝒢_N` of rectangles of `ℰ` in `[0,1)⁴`
with the scale tuples of the construction meeting `E_N`. As corner data `𝒢_N` is the kept family
(`soriaLeftClosedWitnesses`); the generations are those of the translated table
`nᵢ(z) + cᵢ b`, `c = (1, 1, 2, 3)`. The inclusion `E_N ∪ sh(𝒢_N) ⊆ [0,1)⁴` and measurability are
`soriaLeftClosedWitnesses`; `|E_N| > 0` and the local lower bound with `C = (4b)^{-3/2}` are
transferred from the marked set (`soriaLeftClosedTransfer`); the mutual-overlap bound is
`soriaFixedWitnessEstimates`; the normalized limit, which involves only `𝒢_N`, is
`soriaKeptExponentialLimit`. -/
theorem soriaLocalSharpness : SoriaLocalSharpness := by
  refine ⟨soriaWidthLower, fun ρ hρ hρ1 => ?_⟩
  obtain ⟨hb, -⟩ := soriaMarkCountBounds ρ hρ hρ1
  have hb' : (0 : ℝ) < 4 * (soriaMarkCount ρ : ℝ) := by
    have : (1 : ℝ) ≤ soriaMarkCount ρ := by exact_mod_cast hb
    linarith
  refine ⟨fun N => keptFamily (soriaMarkCount ρ) N, fun N => retainedProduct (soriaMarkCount ρ) N,
    fun N hN => ?_, ⟨_, inv_pos.2 (Real.rpow_pos_of_pos hb' _), fun N hN =>
      (soriaLeftClosedTransfer ρ hρ hρ1 N hN).2.2.2⟩,
    fun ξ hξ c hc => soriaKeptExponentialLimit _ hb ξ hξ c hc⟩
  obtain ⟨hsub, -, hov, -⟩ := soriaFixedWitnessEstimates ρ hρ hρ1 N hN
  obtain ⟨hmeas, hcube, hsh, -, -⟩ := soriaLeftClosedWitnesses _ N hb hN
  exact ⟨hsub, hmeas, (soriaLeftClosedTransfer ρ hρ hρ1 N hN).1, Set.union_subset hcube hsh, hov⟩

/-!
## The half-open rectangles

The boundary convention preserves the measured quantities through equality almost everywhere.
-/

/-- **The local overlap lower bound for the Soria example with half-open measured quantities** (the local overlap lower bound for the Soria example). With the
witnesses of `soriaLocalSharpness` (the retained set `E_N` and the kept family), every measured
assertion holds for the half-open rectangles `rectangleIco I`, their shadow and
overlap: the mutual-overlap bound, the local lower bound over
`{I ∈ 𝒢_N : |E_N ∩ I| ≥ 2^{-K_N} |I|}`, and the normalized limit.

The width conjunct `W_ℰ(N² - 1) ≥ N³` is stated with the count `widthCount`. Its admissible
families use the `(lower, upper]` rectangles, both for the common point and for the inclusions of
cube factors. The common-point condition is the same for half-open rectangles
(`exists_common_mem_rectangle_iff_rectangleIco`). The inclusion relation is the same as well,
because inclusion of nonempty boxes is the comparison of corners in either convention. -/
theorem soriaLocalSharpness_rectangleIco :
    (∀ N : ℕ, 2 ≤ N → N ^ 3 ≤ widthCount soriaStandardFamily (N ^ 2 - 1)) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    ∃ G : ℕ → Finset (Rectangle scalarDims), ∃ E : ℕ → Set (Point scalarDims),
      (∀ N : ℕ, 2 ≤ N →
        (G N : Set (Rectangle scalarDims)) ⊆ soriaStandardFamily ∧
        MeasurableSet (E N) ∧ 0 < volume (E N) ∧
        E N ∪ setShadow rectangleIco (G N : Set (Rectangle scalarDims)) ⊆ unitCubeIco ∧
        ∀ I ∈ G N, volume (rectangleIco I ∩
            setShadow rectangleIco ((G N : Set (Rectangle scalarDims)) \ {I})) ≤
          ENNReal.ofReal ρ * volume (rectangleIco I)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        ENNReal.ofReal (C * soriaThreshold ρ N ^ (3 / 2 : ℝ)) * volume (E N) ≤
          ∑ I ∈ (G N).filter (fun I => ENNReal.ofReal ((2 : ℝ) ^ (-soriaThreshold ρ N)) *
              volume (rectangleIco I) ≤ volume (E N ∩ rectangleIco I)),
            volume (E N ∩ rectangleIco I)) ∧
      ∀ ξ : ℝ, 2 / 3 < ξ → ∀ c : ℝ, 0 < c →
        Tendsto (fun N : ℕ =>
            (volume (setShadow rectangleIco (G N : Set (Rectangle scalarDims))))⁻¹ *
              ∫⁻ x in setShadow rectangleIco (G N : Set (Rectangle scalarDims)),
                exp (ENNReal.ofReal c *
                  setOverlap rectangleIco (G N : Set (Rectangle scalarDims)) x ^ ξ))
          atTop (𝓝 ∞) := by
  refine ⟨soriaLocalSharpness.1, fun ρ hρ hρ1 => ?_⟩
  obtain ⟨G, E, hfam, ⟨C, hC, hloc⟩, hlim⟩ := soriaLocalSharpness.2 ρ hρ hρ1
  have hcount : ∀ N, (G N : Set (Rectangle scalarDims)).Countable :=
    fun N => (G N).countable_toSet
  refine ⟨G, E, fun N hN => ?_, ⟨C, hC, fun N hN => ?_⟩, fun ξ hξ c hc => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hfam N hN
    refine ⟨h1, h2, h3, h4, fun I hI => ?_⟩
    rw [volume_rectangleIco_eq, volume_rectangleIco_inter_setShadow (hcount N)]
    exact h5 I hI
  · have hfilter : (G N).filter (fun I => ENNReal.ofReal ((2 : ℝ) ^ (-soriaThreshold ρ N)) *
        volume (rectangleIco I) ≤ volume (E N ∩ rectangleIco I)) =
        densityFamily volume (E N) (soriaThreshold ρ N) (G N) := by
      unfold densityFamily
      exact Finset.filter_congr fun I _ => by
        rw [volume_rectangleIco_eq, volume_inter_rectangleIco]
    rw [hfilter, Finset.sum_congr rfl fun I _ => volume_inter_rectangleIco (E N) I]
    exact hloc N hN
  · refine (hlim ξ hξ c hc).congr fun N => ?_
    rw [volume_setShadow_rectangleIco (hcount N), lintegral_exp_setShadow_rectangleIco (hcount N)]

/-! ## Common points under the two boundary conventions

The width count `W_ℰ(T)` (`widthCount`) uses admissible families whose rectangles
`rectangle I` have a common point. For the half-open rectangles this common-point
condition is the same: in each scalar coordinate, both say that the largest lower corner lies
below the smallest upper corner. -/

/-- **Common points under both boundary conventions.** A finite family of rectangles has a common
point of the sets `rectangle I = ∏ (lower, upper]` exactly when it has a common point of the
half-open sets `rectangleIco I = ∏ [lower, upper)`. From a common point `x` of the former, the
point whose coordinates are the largest lower corners lies in every half-open rectangle; from a
common point of the latter, the point whose coordinates are the smallest upper corners lies in
every `rectangle I`. The theorem `admissibleLabelsIco_iff` in `HalfOpenWidth`
uses this equivalence and the cube inclusion criterion to identify the two
admissibility conditions. -/
theorem exists_common_mem_rectangle_iff_rectangleIco {m : ℕ} {d : Fin m → ℕ}
    (H : Finset (Rectangle d)) :
    (∃ x, ∀ I ∈ H, x ∈ rectangle I) ↔ (∃ x, ∀ I ∈ H, x ∈ rectangleIco I) := by
  rcases H.eq_empty_or_nonempty with rfl | hne
  · simp
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun p => H.sup' hne fun J =>
      (J (finSigmaFinEquiv.symm p).1).lower (finSigmaFinEquiv.symm p).2, fun I hI => ?_⟩
    simp only [rectangleIco, Set.mem_ofPred_eq]
    intro i j
    rw [Equiv.symm_apply_apply]
    refine ⟨Finset.le_sup' (fun J => (J i).lower j) hI, ?_⟩
    rw [Finset.sup'_lt_iff]
    intro J hJ
    exact ((hx J hJ) i j).1.trans_le ((hx I hI) i j).2
  · rintro ⟨x, hx⟩
    refine ⟨fun p => H.inf' hne fun J =>
      (J (finSigmaFinEquiv.symm p).1).upper (finSigmaFinEquiv.symm p).2, fun I hI => ?_⟩
    simp only [rectangle, Set.mem_ofPred_eq]
    intro i j
    rw [Equiv.symm_apply_apply]
    refine ⟨?_, Finset.inf'_le (fun J => (J i).upper j) hI⟩
    rw [Finset.lt_inf'_iff]
    intro J hJ
    exact ((hx I hI) i j).1.trans_lt ((hx J hJ) i j).2

end

end Zygmund.DyadicFamilies.Soria
