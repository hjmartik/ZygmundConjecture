module

public import Zygmund.Continuous.PrescribedCover
public import Zygmund.Continuous.Comparison
public import Zygmund.Continuous.FreeScaleLower
public import Zygmund.Continuous.Zygmund

/-!
# Continuous Soria families (the endpoint with two distinguished side lengths)

Let `φ, χ` be nondecreasing in each of two positive scales, and let `S` be the set of side-length
tuples `(s, t, φ (s, t), χ (φ (s, t), t))` (`soriaScales φ χ`). The proof of the endpoint with two distinguished side lengths
has three steps.

* The monotonicity argument of the common exclusion for successive monotone dependence, on real scales: indexing coordinates from `0`,
  the one-based order `(1,3,4,2)` is `[0, 2, 3, 1]`, and on every ordered triple taken from
  this order no two tuples of `S` realize the alternating pattern `(+,-,+)`. Here coordinate `k`
  realizes `+` from `x` to `y` if `x k < y k` and `-` if `y k < x k`.
* By `roundedStrictOrder`, every strict sign pattern of an intersecting pair of a rounded family
  `𝓔^τ(S)` is realized by two tuples of `S`. Hence every rounded family is coupled weakly
  incomparable.
* The dyadic estimates with two distinguished coordinates and adjacent-grid comparison give the endpoint with power `3/2` and the strong estimate with power `2` for `𝓡(S)`. The strong
  lower bound for Lebesgue measure is the lower bound from the free sides with `k = 2`, using the completions
  `(2^{a₀}, 2^{a₁}, φ, χ)` of the dyadic free scales.

The product `Set.Ioi 0 × Set.Ioi 0` carries the componentwise order, so `Monotone φ`
means that `φ` is nondecreasing in each variable.
-/

open MeasureTheory

public section

namespace Zygmund.DyadicFamilies.Continuous

open Zygmund.RectangleGeometry Zygmund.Weighted

/-- The four side lengths `(s, t, φ (s, t), χ (φ (s, t), t))` of a nonlinear Soria
rectangle, as a real tuple; `soriaScales φ χ` is the set of these tuples. -/
abbrev soriaTuple (φ χ : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ))
    (st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) : Fin 4 → ℝ :=
  ![(st.1 : ℝ), (st.2 : ℝ), (φ st : ℝ), (χ (φ st, st.2) : ℝ)]

/-- The side-length set of the endpoint with two distinguished side lengths is the range of `soriaTuple`. -/
theorem soriaScales_eq_range (φ χ : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) :
    soriaScales φ χ = Set.range (soriaTuple φ χ) :=
  rfl

variable {φ χ : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}

/-- The Soria side lengths are positive. -/
theorem soriaTuple_pos (st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) (i : Fin 4) :
    0 < soriaTuple φ χ st i := by
  fin_cases i
  · exact st.1.2
  · exact st.2.2
  · exact (φ st).2
  · exact (χ (φ st, st.2)).2

/-- Every tuple of `soriaScales φ χ` is positive. -/
theorem soriaScales_pos : ∀ u ∈ soriaScales φ χ, ∀ i, 0 < u i := by
  rintro _ ⟨st, rfl⟩ i
  exact soriaTuple_pos st i

/-! ## The coupled exclusion on real scales -/

/-- If both inputs weakly increase, so does the output of a monotone map of two
positive scales. -/
lemma monotone_pair_le {f : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)}
    (hf : Monotone f) {a b a' b' : Set.Ioi (0 : ℝ)} (ha : a ≤ a') (hb : b ≤ b') :
    f (a, b) ≤ f (a', b') :=
  hf (Prod.mk_le_mk.mpr ⟨ha, hb⟩)

/-- The triple `(1,3,2)` (coordinates `0, 2, 1`): if `s` and `t` increase strictly,
`φ (s, t)` cannot decrease. -/
theorem soria_not_alternating_021 (hφ : Monotone φ) (st st' : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) :
    ¬ (soriaTuple φ χ st 0 < soriaTuple φ χ st' 0 ∧
      soriaTuple φ χ st' 2 < soriaTuple φ χ st 2 ∧
      soriaTuple φ χ st 1 < soriaTuple φ χ st' 1) := by
  obtain ⟨s, t⟩ := st
  obtain ⟨s', t'⟩ := st'
  rintro ⟨h0, h2, h1⟩
  simp only [soriaTuple, Matrix.cons_val] at h0 h2 h1
  have := monotone_pair_le hφ (le_of_lt (Subtype.coe_lt_coe.mp h0))
    (le_of_lt (Subtype.coe_lt_coe.mp h1))
  exact absurd (Subtype.coe_le_coe.mpr this) (not_le.mpr h2)

/-- The triple `(1,3,4)` (coordinates `0, 2, 3`). If `t` weakly increases, then
`φ (s, t)` cannot decrease; otherwise both inputs `(φ, t)` of `χ` decrease. -/
theorem soria_not_alternating_023 (hφ : Monotone φ) (hχ : Monotone χ)
    (st st' : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) :
    ¬ (soriaTuple φ χ st 0 < soriaTuple φ χ st' 0 ∧
      soriaTuple φ χ st' 2 < soriaTuple φ χ st 2 ∧
      soriaTuple φ χ st 3 < soriaTuple φ χ st' 3) := by
  obtain ⟨s, t⟩ := st
  obtain ⟨s', t'⟩ := st'
  rintro ⟨h0, h2, h3⟩
  simp only [soriaTuple, Matrix.cons_val] at h0 h2 h3
  by_cases ht : t ≤ t'
  · have := monotone_pair_le hφ (le_of_lt (Subtype.coe_lt_coe.mp h0)) ht
    exact absurd (Subtype.coe_le_coe.mpr this) (not_le.mpr h2)
  · have := monotone_pair_le hχ (le_of_lt (Subtype.coe_lt_coe.mp h2)) (le_of_lt (not_le.mp ht))
    exact absurd (Subtype.coe_le_coe.mpr this) (not_le.mpr h3)

/-- The triple `(1,4,2)` (coordinates `0, 3, 1`): if `s` and `t` increase strictly,
then so do both inputs `(φ, t)` of `χ`, so `χ` cannot decrease. -/
theorem soria_not_alternating_031 (hφ : Monotone φ) (hχ : Monotone χ)
    (st st' : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) :
    ¬ (soriaTuple φ χ st 0 < soriaTuple φ χ st' 0 ∧
      soriaTuple φ χ st' 3 < soriaTuple φ χ st 3 ∧
      soriaTuple φ χ st 1 < soriaTuple φ χ st' 1) := by
  obtain ⟨s, t⟩ := st
  obtain ⟨s', t'⟩ := st'
  rintro ⟨h0, h3, h1⟩
  simp only [soriaTuple, Matrix.cons_val] at h0 h3 h1
  have ht : t ≤ t' := le_of_lt (Subtype.coe_lt_coe.mp h1)
  have hc := monotone_pair_le hφ (le_of_lt (Subtype.coe_lt_coe.mp h0)) ht
  have := monotone_pair_le hχ hc ht
  exact absurd (Subtype.coe_le_coe.mpr this) (not_le.mpr h3)

/-- The triple `(3,4,2)` (coordinates `2, 3, 1`): if both inputs `(φ, t)` of `χ`
increase strictly, `χ` cannot decrease. -/
theorem soria_not_alternating_231 (hχ : Monotone χ)
    (st st' : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) :
    ¬ (soriaTuple φ χ st 2 < soriaTuple φ χ st' 2 ∧
      soriaTuple φ χ st' 3 < soriaTuple φ χ st 3 ∧
      soriaTuple φ χ st 1 < soriaTuple φ χ st' 1) := by
  obtain ⟨s, t⟩ := st
  obtain ⟨s', t'⟩ := st'
  rintro ⟨h2, h3, h1⟩
  simp only [soriaTuple, Matrix.cons_val] at h2 h3 h1
  have := monotone_pair_le hχ (le_of_lt (Subtype.coe_lt_coe.mp h2))
    (le_of_lt (Subtype.coe_lt_coe.mp h1))
  exact absurd (Subtype.coe_le_coe.mpr this) (not_le.mpr h3)

/-- Coupled exclusion for nonlinear Soria families on real scales (the argument of
the common exclusion for successive monotone dependence used in the endpoint with two distinguished side lengths). For every ordered triple `(a, b, c)`
taken in order from `[0, 2, 3, 1]` (the order `(1,3,4,2)`), no two tuples
`(s, t, φ (s, t), χ (φ (s, t), t))` realize the alternating pattern `(+,-,+)` on
`(a, b, c)`. -/
theorem soria_not_alternating (hφ : Monotone φ) (hχ : Monotone χ) (a b c : Fin 4)
    (habc : [a, b, c].Sublist [0, 2, 3, 1]) (st st' : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) :
    ¬ (soriaTuple φ χ st a < soriaTuple φ χ st' a ∧
      soriaTuple φ χ st' b < soriaTuple φ χ st b ∧
      soriaTuple φ χ st c < soriaTuple φ χ st' c) := by
  -- The ordered triples taken from `[0, 2, 3, 1]` are exactly the four treated above.
  have htriples : (a, b, c) = (0, 2, 3) ∨ (a, b, c) = (0, 2, 1) ∨
      (a, b, c) = (0, 3, 1) ∨ (a, b, c) = (2, 3, 1) := by
    revert habc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  rcases htriples with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h
  · exact soria_not_alternating_023 hφ hχ st st'
  · exact soria_not_alternating_021 hφ st st'
  · exact soria_not_alternating_031 hφ hχ st st'
  · exact soria_not_alternating_231 hχ st st'

/-- Soria's family `(s, t, s t, s t²)`: the maps `(s, t) ↦ s t` and `(c, t) ↦ c t` are
nondecreasing in each positive variable, so the coupled exclusion applies. -/
theorem soria_product_not_alternating (a b c : Fin 4)
    (habc : [a, b, c].Sublist [0, 2, 3, 1]) (st st' : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)) :
    let mul : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) :=
      fun p => ⟨(p.1 : ℝ) * p.2, mul_pos p.1.2 p.2.2⟩
    ¬ (soriaTuple mul mul st a < soriaTuple mul mul st' a ∧
      soriaTuple mul mul st' b < soriaTuple mul mul st b ∧
      soriaTuple mul mul st c < soriaTuple mul mul st' c) := by
  intro mul
  have hmul : Monotone mul := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    obtain ⟨hx, hy⟩ := Prod.mk_le_mk.mp h
    show (x : ℝ) * y ≤ x' * y'
    exact mul_le_mul hx hy (le_of_lt y.2) (le_of_lt x'.2)
  exact soria_not_alternating hmul hmul a b c habc st st'

/-! ## The rounded families -/

/-- The rounded Soria families are coupled weakly incomparable. An intersecting pair of
`𝓔^τ(S)` realizing `(+,-,+)` on an ordered triple of `(1,3,4,2)` would give, by
`roundedStrictOrder`, two tuples of `S` realizing the same strict pattern, which
`soria_not_alternating` excludes. -/
theorem coupledWeaklyIncomparable_roundedFamily_soria {d : Fin 4 → ℕ} (hφ : Monotone φ)
    (hχ : Monotone χ) (tau : ∀ i, Fin (d i) → Fin 3) :
    CoupledWeaklyIncomparable (roundedFamily (d := d) tau (soriaScales φ χ)) := by
  intro a b c habc I ⟨_, ⟨st, rfl⟩, hI⟩ J ⟨_, ⟨st', rfl⟩, hJ⟩ hIJ hsign
  -- In an ordered triple the middle coordinate differs from the two outer ones.
  have hne : a ≠ b ∧ c ≠ b := by
    revert habc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  have hspos := soriaTuple_pos (φ := φ) (χ := χ) st
  have htpos := soriaTuple_pos (φ := φ) (χ := χ) st'
  have ha : RealizesSign I J a true := by
    have := hsign a (by simp)
    simpa [hne.1] using this
  have hb : RealizesSign I J b false := by
    have := hsign b (by simp)
    simpa using this
  have hc : RealizesSign I J c true := by
    have := hsign c (by simp)
    simpa [hne.2] using this
  simp only [RealizesSign, Bool.false_eq_true, ↓reduceIte] at ha hb hc
  refine soria_not_alternating hφ hχ a b c habc st st' ⟨?_, ?_, ?_⟩
  · exact roundedStrictOrder 4 d tau I J _ _ hspos htpos hI hJ hIJ a ha
  · exact roundedStrictOrder 4 d tau J I _ _ htpos hspos hJ hI (by rwa [Set.inter_comm]) b hb
  · exact roundedStrictOrder 4 d tau I J _ _ hspos htpos hI hJ hIJ c hc

/-! ## The endpoint with two distinguished side lengths -/

/-- The endpoint with two distinguished side lengths, upper bounds, from the endpoint with two distinguished coordinates: the coupled dyadic estimate on
every rounded family `𝓔^τ(S)` and the `A_s` transfer, with one constant for the endpoint
(`α = 3/2`) and the strong estimate (`β = 2`). -/
theorem nonlinearSoriaFromDyadicBounds : NonlinearSoriaFromDyadicBounds := by
  intro d hd s A C₀ hs hsup
  obtain ⟨C, hC⟩ := continuousTransferAp 4 d hd s A (3 / 2) 2 C₀ hs (by norm_num)
  refine ⟨C, fun phi chi hphi hchi w hw hA => ?_⟩
  have hdy : ∀ tau : ∀ i, Fin (d i) → Fin 3,
      EndpointBound (weightedMeasure w) rectangleIco (roundedFamily tau (soriaScales phi chi))
          (3 / 2) C₀ ∧
        StrongBound (weightedMeasure w) rectangleIco (roundedFamily tau (soriaScales phi chi))
          2 C₀ := fun tau =>
    hsup tau _ (roundedFamily_subset_shiftedRectangles tau _)
      (coupledWeaklyIncomparable_roundedFamily_soria hphi hchi tau) w hw hA
  have hT := hC w hw hA (soriaScales phi chi) soriaScales_pos
  exact ⟨hT.1 fun tau => (hdy tau).1, hT.2 fun tau => (hdy tau).2⟩

/-- The endpoint with two distinguished side lengths, sharpness of the strong power for Lebesgue measure, from
the lower bound from the free sides with `k = 2`: every dyadic pair `(2^{a₀}, 2^{a₁})` of free scales has the
completion `(2^{a₀}, 2^{a₁}, φ, χ)`. -/
theorem nonlinearSoriaStrongLower_of (h : FreeScaleLower) : NonlinearSoriaStrongLower := by
  intro d hd
  obtain ⟨c, hc, hlow⟩ := h 4 d hd 2 (by norm_num) (by norm_num)
  refine ⟨c, hc, fun phi chi p hp1 hp2 => ?_⟩
  have hcomp : ∀ a : Fin 4 → ℤ, ∃ u ∈ soriaScales phi chi,
      ∀ i : Fin 4, (i : ℕ) < 2 → u i = (2 : ℝ) ^ a i := by
    intro a
    let st : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) :=
      (⟨(2 : ℝ) ^ a 0, zpow_pos two_pos _⟩, ⟨(2 : ℝ) ^ a 1, zpow_pos two_pos _⟩)
    refine ⟨soriaTuple phi chi st, ⟨st, rfl⟩, fun i hi => ?_⟩
    fin_cases i
    · rfl
    · rfl
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  exact hlow (soriaScales phi chi) soriaScales_pos hcomp p hp1 hp2

/-- The endpoint with two distinguished side lengths, sharpness of the strong power for Lebesgue measure. -/
theorem nonlinearSoriaStrongLower : NonlinearSoriaStrongLower :=
  nonlinearSoriaStrongLower_of freeScaleLower

/-- The endpoint with two distinguished side lengths, upper bounds, given the endpoint with two distinguished coordinates on the shifted grids for every
`s > 1` and `A`. -/
theorem nonlinearSoria_of_dyadicBounds
    (hsup : ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
      ∃ C₀ : ℝ, CoupledShiftedGridEstimates d s A C₀) :
    NonlinearSoria := by
  intro d hd s A hs
  obtain ⟨C₀, hC₀⟩ := hsup d hd s A hs
  exact nonlinearSoriaFromDyadicBounds d hd s A C₀ hs hC₀

/-! ## Lower bounds for the dyadic graphs and the endpoint power -/

/-- The proof of the endpoint with two distinguished side lengths, dyadic graphs of the common exclusion for successive monotone dependence: for Lebesgue measure,
the full dyadic family with scale tuples `(2^a, 2^b, 2^{Φ(a,b)}, 2^{Ψ(Φ(a,b),b)})` in any product
grid has strong maximal norm at least `c (p')^2`. This is the lower bound from the free sides, dyadic case, with
`k = 2`: every pair `(2^{a₀}, 2^{a₁})` of dyadic free scales has the dyadic completion
`(a₀, a₁, Φ(a₀,a₁), Ψ(Φ(a₀,a₁), a₁))`. -/
theorem coupledDyadicGraphStrongLower : CoupledDyadicGraphStrongLower := by
  intro d hd
  obtain ⟨c, hc, hlow⟩ := freeScaleLowerDyadic 4 d hd 2 (by norm_num) (by norm_num)
  refine ⟨c, hc, fun Phi Psi D p hp1 hp2 => ?_⟩
  have hcomp : ∀ a : Fin 4 → ℤ, ∃ b : Fin 4 → ℤ, (∀ i : Fin 4, (i : ℕ) < 2 → b i = a i) ∧
      (fun i => (2 : ℝ) ^ b i) ∈ coupledDyadicScales Phi Psi := by
    intro a
    refine ⟨![a 0, a 1, Phi (a 0, a 1), Psi (Phi (a 0, a 1), a 1)], fun i hi => ?_,
      ⟨(a 0, a 1), ?_⟩⟩
    · fin_cases i
      · rfl
      · rfl
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
    · funext i
      fin_cases i <;> rfl
  exact hlow (coupledDyadicScales Phi Psi) hcomp D p hp1 hp2

/-- The endpoint lower bound for the nonlinear Soria families (by
the passage from the endpoint to strong L^p): for Lebesgue measure the two free scales force strong power at least `2`
(`nonlinearSoriaStrongLower`), so by the passage from the endpoint to strong L^p an endpoint estimate with power
`α` needs `α + 1 ≥ 2`, that is `α ≥ 1`. -/
theorem nonlinearSoriaEndpointLowerFromStrongGrowth : NonlinearSoriaEndpointLowerFromStrongGrowth := by
  intro d hd hsup phi chi α C hα hE
  obtain ⟨C', hC'⟩ := hsup α C hα
  have hS := hC' MeasureTheory.volume inferInstance _ hE
  obtain ⟨c, hc, hlow⟩ := nonlinearSoriaStrongLower d hd
  have hk := le_of_strongBound_of_normLowerBound (k := ((2 : ℕ) : ℝ)) hc hS fun p hp1 hp2 => by
    have h := hlow phi chi p hp1 hp2
    rwa [← Real.rpow_natCast] at h
  norm_num at hk
  linarith

/-! ## Sparse overlap for the Soria families  -/

/-- Soria families: by the endpoint with two distinguished side lengths the strong estimate with power `2` holds
with one constant for all `φ, χ` and all `ϱ` with `[ϱ]_{A_s} ≤ A`; the passage from strong L^p to sparse overlap with
`β = 2` then gives the exponential overlap estimate with power `1/2` for every finite `η`-sparse
subfamily, with constants depending only on that strong constant. -/
theorem nonlinearSoriaSparseFromDyadicBounds : NonlinearSoriaSparseFromDyadicBounds := by
  intro d hd s A C₀ hs hsup hSS
  obtain ⟨C, hC⟩ := nonlinearSoriaFromDyadicBounds d hd s A C₀ hs hsup
  obtain ⟨c, C', hc, hcC⟩ := hSS 2 C (by norm_num)
  refine ⟨c, C', hc, fun phi chi hphi hchi w hw hA H hH hfin eta heta heta1 hsp => ?_⟩
  exact hcC (weightedMeasure w) (isLocallyFiniteMeasure_weightedMeasure hw.2) _
    (hC phi chi hphi hchi w hw hA).2 H hH hfin eta heta heta1 hsp

/-- Soria families: for Lebesgue measure and sparsity `1/2`, no exponential power
`1/γ` with `γ < 2` holds on all finite sparse subfamilies of a nonlinear Soria family. The
strong estimate of the endpoint with two distinguished side lengths for the constant weight `ϱ = 1` gives the `L²` bound, the
two free scales give the lower bound `c (p')^2` (`nonlinearSoriaStrongLower`), and
`not_exponentialOverlap_of_normLowerBound` first converts exponential overlap to moments
using their equivalence and then applies sparse-to-strong duality. -/
theorem nonlinearSoriaSparseSharpFromStrongGrowth : NonlinearSoriaSparseSharpFromStrongGrowth := by
  intro d hd s C₀ hs hsup hEM hOS phi chi hphi hchi γ c C hγ hγ2 hc
  obtain ⟨C₁, hC₁⟩ := nonlinearSoriaFromDyadicBounds d hd s 1 C₀ hs hsup
  -- The strong estimate for Lebesgue measure, as the weighted measure of `ϱ = 1`.
  have hstrong := (hC₁ phi chi hphi hchi (fun _ => 1) isWeight_one
    ((rectangularCharacteristic_one_le s).trans_eq ENNReal.ofReal_one.symm)).2
  rw [weightedMeasure_one] at hstrong
  -- Its case `p = 2` is the `L²` bound.
  have hL2 : ∀ f : Point d → ℝ, AEMeasurable f volume →
      eLpNorm (Zygmund.Endpoint.Specification.setAverageMaximal volume openRectangle
          (scaleRectangles (soriaScales phi chi)) f) 2 volume ≤
        ENNReal.ofReal (C₁ * ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ)) * eLpNorm f 2 volume := by
    intro f hf
    have h := hstrong 2 (by norm_num) le_rfl f hf
    rwa [ENNReal.ofReal_ofNat] at h
  obtain ⟨c₀, hc₀, hlow⟩ := nonlinearSoriaStrongLower d hd
  exact not_exponentialOverlap_of_normLowerBound (k := ((2 : ℕ) : ℝ)) hγ (by exact_mod_cast hγ2)
    hc hc₀ hEM hOS hL2 fun p hp1 hp2 => by
      have h := hlow phi chi p hp1 hp2
      rwa [← Real.rpow_natCast] at h

end Zygmund.DyadicFamilies.Continuous
