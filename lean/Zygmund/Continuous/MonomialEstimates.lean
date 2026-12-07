module

public import Zygmund.Continuous.Monomial
public import Zygmund.Continuous.SoriaEstimates

/-!
# Sparse overlap for monomial families

The fixed-family implications for open rectangles relate strong maximal estimates
and sparse overlap. Here the upper estimates assume `ShiftedGridProjectionStrongBound`,
the strong dyadic bound from the label count under coordinate exclusions.
-/

open MeasureTheory

public section

namespace Zygmund.DyadicFamilies.Continuous

open Zygmund.RectangleGeometry Zygmund.Weighted

/-- Monomial families, given the projection estimate on the shifted grids: for
`1 ≤ k < m`, `s > 1` and `A` there are `c > 0` and `C`, chosen before the real exponents
`a`, the weight and the subfamily, such that every finite `η`-sparse subfamily `H` of the open
family with free sides `s₁, …, s_k` and `s_j = ∏_{i≤k} sᵢ^{a_{ji}}` satisfies
`∫_{sh H} exp(c (η h_H)^{1/k}) dμ ≤ C μ(sh H)` for `dμ = ϱ dx`, `[ϱ]_{A_s} ≤ A`. Here
`IsWeight ϱ` asks for an everywhere positive locally integrable representative of the density.
The constants `c, C` depend on `m, d, k, s, A` and on the constant `C₀` (through the
strong constant of the monomial families with k free sides). The only remaining premise is
`ShiftedGridProjectionStrongBound`. -/
theorem monomialSparse_of_projection (m : ℕ) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k < m) (s A C₀ : ℝ) (hs : 1 < s)
    (hsup : ShiftedGridProjectionStrongBound d k s A C₀) :
    ∃ c C : ℝ, 0 < c ∧ ∀ (a : Fin m → Fin m → ℝ) (w : Point d → ℝ), IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ H ⊆ scaleRectangles (monomialScales k a), H.Finite → ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
        OpenSparse (weightedMeasure w) eta H →
        ExponentialOverlap (weightedMeasure w) H (k : ℝ) c C eta :=
  monomialSparseFromProjectionBounds m d hd k hk1 hkm s A C₀ hs hsup (openStrongImpliesSparseOverlap d)

/-- Monomial families, given the projection estimate on the shifted grids for the
weight bound `A = 1` (it supplies the `L²` bound for Lebesgue measure): for Lebesgue measure
and sparsity `1/2`, no exponential power `1/γ` with `γ < k` holds with constants `c > 0`, `C`
on all finite sparse subfamilies of a full monomial family. The only remaining premise is
`ShiftedGridProjectionStrongBound`. -/
theorem monomialSparseSharp_of_projection (m : ℕ) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k < m) (s C₀ : ℝ) (hs : 1 < s)
    (hsup : ShiftedGridProjectionStrongBound d k s 1 C₀) (a : Fin m → Fin m → ℝ) (γ c C : ℝ)
    (hγ : 0 < γ) (hγk : γ < k) (hc : 0 < c) :
    ¬ ∀ H ⊆ scaleRectangles (d := d) (monomialScales k a), H.Finite →
        OpenSparse volume (1 / 2) H →
        ExponentialOverlap volume H γ c C (1 / 2) :=
  monomialSparseSharpFromStrongGrowth m d hd k hk1 hkm s C₀ hs hsup (openExponentialOverlapImpliesMoments d)
    (openOverlapImpliesStrong d) a γ c C hγ hγk hc

/-! ## The rectangle-level count consumed by the label count under exclusions on every set of k + 1 coordinates

`ShiftedGridProjectionStrongBound` follows from the counting principle for geometric maximal operators (`LabelCounting.labelCountStrong`)
once the distinct label vectors of the family are counted (the label count under exclusions on every set of k + 1 coordinates). The
rectangle-to-label passage at a common point is supplied with the counting principle; the statement below
fixes this exact interface. -/

/-- The distinct-label count of the label count under exclusions on every set of k + 1 coordinates: for every product of dyadic grids and
every family `E` of its rectangles excluding some strict sign pattern on each set of `k + 1`
coordinates, `N_E(T) ≤ ∑_{j=0}^{k} binom(m, j) T^j` for every integer `T ≥ 0`. -/
@[expose] def ProjectionRectangleCount {m : ℕ} (d : Fin m → ℕ) (k : ℕ) : Prop :=
  (∀ i, 0 < d i) → ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)),
    E ⊆ gridRectangles D → _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k → ∀ T : ℕ,
      (LabelCounting.distinctCount E T : ℝ) ≤
        ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) * (T : ℝ) ^ j

/-- The distinct-label bound `B (T + 1)^k` under exclusions on every set of `k + 1` coordinates:
`∑_{j=0}^{k} binom(m, j) T^j ≤ (k + 1) 2^m (T + 1)^k`. -/
theorem projectionCount_le_rpow (m k T : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) * (T : ℝ) ^ j ≤
      ((k : ℝ) + 1) * 2 ^ m * ((T : ℝ) + 1) ^ (k : ℝ) := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  rw [Real.rpow_natCast]
  calc ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) * (T : ℝ) ^ j
      ≤ ∑ _j ∈ Finset.range (k + 1), (2 : ℝ) ^ m * ((T : ℝ) + 1) ^ k := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have h1 : (m.choose j : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.choose_le_two_pow m j
        have h2 : (T : ℝ) ^ j ≤ ((T : ℝ) + 1) ^ k :=
          (pow_le_pow_left₀ hT (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj')
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ((k : ℝ) + 1) * 2 ^ m * ((T : ℝ) + 1) ^ k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-! ## The monomial families with k free sides from the label count

The label count under exclusions on every set of k + 1 coordinates bounds `N_E(T)` by a polynomial of degree `k`, and the counting principle for geometric maximal operators (2)
gives strong power `k`. In the shifted grids this is `ShiftedGridProjectionStrongBound`; on an arbitrary
product grid it is `DyadicProjectionStrongBound`. Every result below is conditional on
`ProjectionRectangleCount`. -/

/-- The label count under exclusions on every set of k + 1 coordinates with the counting principle for geometric maximal operators on the shifted grids, from the label count: one
constant, depending only on `d, k, s, A`, serves every shift, every family excluding a strict
pattern on each set of `k + 1` coordinates and every weight with `[ϱ]_{A_s} ≤ A`. -/
theorem shiftedGridProjectionStrongBound_of_counts {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k < m) (hcount : ProjectionRectangleCount d k) (s A : ℝ)
    (hs : 1 < s) : ∃ C₀ : ℝ, ShiftedGridProjectionStrongBound d k s A C₀ := by
  obtain ⟨C, hC⟩ := LabelCounting.labelCountStrong d (by omega) hd s hs A
    (((k : ℝ) + 1) * 2 ^ m) k (Nat.cast_nonneg k)
  refine ⟨C, fun tau G hG hex w hw hA => ?_⟩
  have hG' : G ⊆ gridRectangles fun i => Endpoint.shiftedGrid (tau i) := by
    rwa [← shiftedRectangles_eq_gridRectangles]
  rw [strongBound_rectangleIco_iff_of_grid hG' w, strongBound_rectangle_iff_maximalBound]
  exact hC w hw hA _ G hG' fun T =>
    (hcount hd _ G hG' (excludesOnSubsets_of_excludesOnEverySubset hex) T).trans
      (projectionCount_le_rpow m k T)

/-- The same strong estimate on an arbitrary product of dyadic grids, with the exclusion stated for the
`(lower, upper]` rectangles, as used for the integer-exponent monomial families. -/
theorem dyadicProjectionStrongBound_of_counts {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (k : ℕ) (hk1 : 1 ≤ k) (hkm : k < m) (hcount : ProjectionRectangleCount d k) (s A : ℝ)
    (hs : 1 < s) : ∃ C₀ : ℝ, DyadicProjectionStrongBound d k s A C₀ := by
  obtain ⟨C, hC⟩ := LabelCounting.labelCountStrong d (by omega) hd s hs A
    (((k : ℝ) + 1) * 2 ^ m) k (Nat.cast_nonneg k)
  refine ⟨C, fun D G hG hex w hw hA => ?_⟩
  rw [strongBound_rectangle_iff_maximalBound]
  exact hC w hw hA D G hG fun T =>
    (hcount hd D G hG (excludesOnSubsets_of_excludesOnEverySubset
      (excludesOnEverySubset_iff_rectangle.2 hex)) T).trans (projectionCount_le_rpow m k T)

/-- The monomial families with k free sides for the continuous families, conditional on the label count: the
weighted strong bound with power `k`, uniform in the real exponents, and the Lebesgue lower
bound `≳ (p')^k`. -/
theorem monomialStrong_of_counts
    (hcount : ∀ (m : ℕ) (d : Fin m → ℕ) (k : ℕ), ProjectionRectangleCount d k) :
    MonomialStrong :=
  monomialStrong_of_projectionBounds fun m d hd k hk1 hkm s A hs =>
    shiftedGridProjectionStrongBound_of_counts d hd k hk1 hkm (hcount m d k) s A hs

/-- The monomial families with k free sides for the full dyadic families with integer exponents in any product grid,
conditional on the label count. -/
theorem monomialStrongDyadic_of_counts
    (hcount : ∀ (m : ℕ) (d : Fin m → ℕ) (k : ℕ), ProjectionRectangleCount d k) :
    MonomialStrongDyadic :=
  monomialStrongDyadic_of_projectionBounds fun m d hd k hk1 hkm s A hs =>
    dyadicProjectionStrongBound_of_counts d hd k hk1 hkm (hcount m d k) s A hs

/-- Monomial families, conditional on the label count: the exponential estimate with
power `1/k` on finite `η`-sparse subfamilies, uniformly in the real exponents. -/
theorem monomialSparse_of_counts (m : ℕ) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k < m) (hcount : ProjectionRectangleCount d k) (s A : ℝ)
    (hs : 1 < s) :
    ∃ c C : ℝ, 0 < c ∧ ∀ (a : Fin m → Fin m → ℝ) (w : Point d → ℝ), IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ H ⊆ scaleRectangles (monomialScales k a), H.Finite → ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
        OpenSparse (weightedMeasure w) eta H →
        ExponentialOverlap (weightedMeasure w) H (k : ℝ) c C eta := by
  obtain ⟨C₀, hC₀⟩ := shiftedGridProjectionStrongBound_of_counts d hd k hk1 hkm hcount s A hs
  exact monomialSparse_of_projection m d hd k hk1 hkm s A C₀ hs hC₀

/-- Monomial families, conditional on the label count: for Lebesgue measure and
sparsity `1/2`, no exponential power `1/γ` with `γ < k` holds on all finite sparse subfamilies of
a full monomial family. -/
theorem monomialSparseSharp_of_counts (m : ℕ) (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k < m) (hcount : ProjectionRectangleCount d k)
    (a : Fin m → Fin m → ℝ) (γ c C : ℝ) (hγ : 0 < γ) (hγk : γ < k) (hc : 0 < c) :
    ¬ ∀ H ⊆ scaleRectangles (d := d) (monomialScales k a), H.Finite →
        OpenSparse volume (1 / 2) H →
        ExponentialOverlap volume H γ c C (1 / 2) := by
  obtain ⟨C₀, hC₀⟩ := shiftedGridProjectionStrongBound_of_counts d hd k hk1 hkm hcount 2 1 one_lt_two
  exact monomialSparseSharp_of_projection m d hd k hk1 hkm 2 C₀ one_lt_two hC₀ a γ c C hγ hγk hc

end Zygmund.DyadicFamilies.Continuous
