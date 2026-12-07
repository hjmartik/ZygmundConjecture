module

public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.FixedFamily.Implications.LowerWitnesses

/-!
# The sparse examples in the table

Sparse examples attain the strong and overlap powers of weakly incomparable families under the additional relation
`ℓ(I^m) = ∏_{i<m} ℓ(I^i)`. The families `G_N` of sharpness of sparse overlap under weak incomparability lie in the dyadic
`Φ`-Zygmund rectangles `𝒵_Φ` for `Φ(k) = k₁ + ⋯ + k_{m-1}`, are incomparable and
`η`-sparse for every `0 < η < 1`, have shadows of measure one, and satisfy
`∫_{sh(G_N)} exp(c h^ξ) → ∞` for `ξ > 1/(m-1)`.

The class used here consists of the incomparable families of rectangles whose side lengths
`(2^{k₁}, …, 2^{k_{m-1}}, 2^{k₁ + ⋯ + k_{m-1}})` satisfy this relation, in some product of
dyadic cube grids.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Witnesses

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies

noncomputable section

/-- Incomparable families of dyadic rectangles with the product scale relation
`ℓ(I^m) = ∏_{i<m} ℓ(I^i)`: subfamilies of `𝒵_Φ`, `Φ(k) = k₁ + ⋯ + k_{m-1}`, for some product
of dyadic cube grids. -/
def phiSumIncomparableClass {n : ℕ} (d : Fin (n + 1) → ℕ) : FamilyClass d :=
  fun E => Incomparable E ∧
    ∃ D : ∀ i, CubeGrid (d i), E ⊆ dyadicZygmundRectangles D (fun k : Fin n → ℤ => ∑ i, k i)

/-- **The sparse-overlap sharpness argument in the table** (after the estimates for the dyadic classes, with
sharpness of sparse overlap under weak incomparability). For `m = n + 1 ≥ 3` and positive block dimensions, incomparable
families with the product scale relation admit no uniform strong power below `m - 1` and no
uniform exponential power `1/γ` with `γ < m - 1`. -/
def PhiSumIncomparableSharpness : Prop :=
  ∀ (n : ℕ) (d : Fin (n + 1) → ℕ), 2 ≤ n → (∀ i, 0 < d i) →
    (∀ β : ℝ, β < n → ¬ UniformStrong (phiSumIncomparableClass d) β) ∧
    (∀ γ : ℝ, 0 < γ → γ < n → ¬ UniformExponential (phiSumIncomparableClass d) γ)

end

end Zygmund.DyadicFamilies.HalfOpen.Witnesses

/-!
## Proofs

The exponential clause is sharpness of sparse overlap under weak incomparability (`Zygmund.DyadicFamilies.SparseOverlapSharpness.phiSparseSharpness`) in the
standard half-open grid with `η = 1/2`. Its families lie in `𝒵_Φ` for the cube grids of that
grid, so they belong to the class; their shadows have measure one and
`∫_{sh G_N} [exp(c h_{G_N}^{1/γ}) - 1] → ∞` because `1/γ > 1/(m - 1)`, which contradicts a
uniform bound `∫_{sh G} exp(c h_G^{1/γ}) ≤ K |sh G|`.

The strong clause follows from the exponential one by the passage from strong L^p to sparse overlap: a strong
power `β > 0` would give the sparse exponential power `1/β`, for `1 < p ≤ 2`. Powers `β ≤ 0`
are excluded by monotonicity: since `p' ≥ 1` for `1 < p ≤ 2`, a strong power `β` gives every
larger power, in particular `1 < m - 1`.
-/

namespace Zygmund.DyadicFamilies.HalfOpen.Witnesses

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies Zygmund.DyadicFamilies.FixedFamily
  Zygmund.DyadicFamilies.EstimateImplications Zygmund.Endpoint.Specification Filter Topology

/-- **Divergent sparse families exclude an exponential power.** Let `γ > 0`. Suppose that a
class contains, for every `N ≥ 2`, a finite `1/2`-sparse family `F N` of rectangles of a product
of half-open grids whose `(lower, upper]` shadow has measure `1`, and that
`∫_{sh(F N)} [exp(c h_{F N}^{1/γ}) - 1] → ∞` for every `c > 0`. Then the class has no uniform
exponential power `1/γ`. The boundaries of the rectangles are null, so the half-open shadow,
overlap and sparse witnesses agree with the `(lower, upper]` ones up to null sets. -/
theorem not_uniformExponential_of_divergentFamilies {m : ℕ} {d : Fin m → ℕ}
    {C : FamilyClass d} {γ : ℝ} (hγ0 : 0 < γ) (G : ∀ i, HalfOpenGrid (d i))
    (F : ℕ → Finset (Rectangle d))
    (hF : ∀ N : ℕ, 2 ≤ N →
      (F N : Set (Rectangle d)) ⊆ halfOpenGridRectangles G ∧ C (F N : Set (Rectangle d)) ∧
        Sparse (1 / 2) (F N : Set (Rectangle d)) ∧
        volume (shadow (F N : Set (Rectangle d))) = 1)
    (hlim : ∀ c : ℝ, 0 < c →
      Tendsto (fun N : ℕ =>
        ∫ x in shadow (F N : Set (Rectangle d)),
          (Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ))
            - 1)) atTop atTop) :
    ¬ UniformExponential C γ := by
  rintro ⟨c, K, hc, hK⟩
  obtain ⟨N, hN2, hNK⟩ := ((eventually_ge_atTop 2).and
    ((hlim c hc).eventually_gt_atTop (max K 0))).exists
  obtain ⟨hEG, hFC, hFsp, hFvol⟩ := hF N hN2
  have hNK' : max K 0 < ∫ x in shadow (F N : Set (Rectangle d)),
      (Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ))
        - 1) := hNK
  have hcount : (F N : Set (Rectangle d)).Countable := (F N).countable_toSet
  -- The uniform estimate for the family itself, read with the `(lower, upper]` shadow.
  have hest := hK _ _ hEG hFC _ le_rfl (F N).finite_toSet (setSparse_rectangleIco_of_sparse hFsp)
  rw [measure_congr (setShadow_rectangleIco_ae_eq hcount), hFvol, mul_one,
    setLIntegral_congr (setShadow_rectangleIco_ae_eq hcount)] at hest
  -- The real overlap and its exponential integrand.
  have hh0 : ∀ x, 0 ≤ ∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x := fun x =>
    Finset.sum_nonneg fun R _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hpos : ∀ x, 0 ≤ c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ) :=
    fun x => mul_nonneg hc.le (Real.rpow_nonneg (hh0 x) _)
  have hint : ∫⁻ x in shadow (F N : Set (Rectangle d)),
      exp (ENNReal.ofReal c * setOverlap rectangleIco (F N : Set (Rectangle d)) x ^ (1 / γ)) =
      ∫⁻ x in shadow (F N : Set (Rectangle d)), ENNReal.ofReal
        (Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ))) := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [setOverlap_rectangleIco_ae_eq (F N)] with x hx
    rw [hx, ENNReal.ofReal_rpow_of_nonneg (hh0 x) (by positivity), ← ENNReal.ofReal_mul hc.le,
      Zygmund.RectangleGeometry.exp, EReal.coe_ennreal_ofReal, max_eq_left (hpos x),
      EReal.exp_coe]
  have hmeas : Measurable fun x : Point d =>
      Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ)) - 1 := by
    have hsum : Measurable fun x : Point d =>
        ∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x :=
      Finset.measurable_sum _ fun R _ =>
        measurable_const.indicator (Weighted.measurableSet_rectangle R)
    exact (Real.measurable_exp.comp (measurable_const.mul (hsum.pow_const _))).sub_const 1
  have hnn : ∀ x : Point d, 0 ≤
      Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ)) - 1 :=
    fun x => by
      have h1 := Real.add_one_le_exp (c * (∑ R ∈ F N, (rectangle R).indicator
        (fun _ => (1 : ℝ)) x) ^ (1 / γ))
      linarith [hpos x]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
    hmeas.aestronglyMeasurable] at hNK'
  have hle : ∫⁻ x in shadow (F N : Set (Rectangle d)), ENNReal.ofReal
      (Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ))
        - 1) ≤ ENNReal.ofReal K :=
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by linarith)).trans (hint ▸ hest)
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal'] at h2
  linarith

/-- The families of sharpness of sparse overlap under weak incomparability for the cube grids of a product of half-open
grids are families of rectangles of these half-open grids. -/
theorem subset_halfOpenGridRectangles_of_subset_dyadicZygmund {n : ℕ} {d : Fin (n + 1) → ℕ}
    {G : ∀ i, HalfOpenGrid (d i)} {E : Set (Rectangle d)}
    (hE : E ⊆ dyadicZygmundRectangles (fun i => (G i).toCubeGrid)
      (fun k : Fin n → ℤ => ∑ i, k i)) :
    E ⊆ halfOpenGridRectangles G := by
  intro R hR i
  obtain ⟨k, hk⟩ := hE hR
  exact ⟨_, hk i⟩

/-- **The sparse-overlap sharpness argument in the table** (`PhiSumIncomparableSharpness`). The exponential clause is
sharpness of sparse overlap under weak incomparability in the standard half-open grid with `η = 1/2`
(`not_uniformExponential_of_divergentFamilies`). The positive strong powers below `m - 1` are
excluded by the third item of `LowerBoundTransfers`, which is the passage from strong L^p to sparse overlap
(`uniformExponential_of_uniformStrong`, through `halfSparseExponential_of_strongEstimate`)
read contrapositively; a power `β ≤ 0` would give the power `1 < m - 1` by monotonicity in
the power (`UniformStrong.mono`, since `p' ≥ 1` for `1 < p ≤ 2`). -/
theorem phiSumIncomparableSharpness : PhiSumIncomparableSharpness := by
  intro n d hn hd
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : ∀ γ : ℝ, 0 < γ → γ < n → ¬ UniformExponential (phiSumIncomparableClass d) γ := by
    intro γ hγ0 hγn
    obtain ⟨F, hF, hlim⟩ := _root_.Zygmund.DyadicFamilies.SparseOverlapSharpness.phiSparseSharpness n hn d hd
      (fun i => (standardHalfOpenGrid (d i)).toCubeGrid) (1 / 2) (by norm_num) (by norm_num)
    have hβ : 1 / (n : ℝ) < 1 / γ := one_div_lt_one_div_of_lt hγ0 hγn
    refine not_uniformExponential_of_divergentFamilies hγ0 (fun i => standardHalfOpenGrid (d i))
      F (fun N hN => ?_) fun c hc => hlim c (1 / γ) hc hβ
    obtain ⟨hFZ, hFinc, hFsp, hFvol⟩ := hF N hN
    exact ⟨subset_halfOpenGridRectangles_of_subset_dyadicZygmund hFZ, ⟨hFinc, _, hFZ⟩, hFsp,
      hFvol⟩
  -- The passage from strong L^p to sparse overlap, contrapositively: no positive strong power below `m - 1`.
  have hpos : ∀ β : ℝ, 0 < β → β < n → ¬ UniformStrong (phiSumIncomparableClass d) β :=
    (lowerBoundTransfers (n + 1) d (by omega) hd (phiSumIncomparableClass d)).2.2 n hexp
  refine ⟨fun β hβ hS => ?_, hexp⟩
  by_cases hβ0 : 0 < β
  · exact hpos β hβ0 hβ hS
  · -- monotonicity in the power: `β ≤ 0 ≤ 1` and `1 < m - 1`
    exact hpos 1 one_pos (by linarith) (hS.mono (by linarith))

end Zygmund.DyadicFamilies.HalfOpen.Witnesses
