module

public import Zygmund.DyadicFamilies.Estimates.WeightedImplications
public import Zygmund.DyadicFamilies.Estimates.Selection
public import Zygmund.DyadicFamilies.Estimates.CountableLocal
public import Zygmund.DependentSides.Soria.Estimates
public import Zygmund.DependentSides.Soria.DigitConstruction.SmallOverlap
public import Zygmund.DependentSides.Soria.Rectangles.GraphEstimates
public import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaStatements
public import Zygmund.DyadicFamilies.SignedEstimates.RectangleEstimates
public import Zygmund.DyadicFamilies.SignedEstimates.VolumeOne
public import Zygmund.Slicing.Endpoint
public import Zygmund.Continuous.SliceTransport
public import Zygmund.Continuous.BoundsFromDyadicCounts
public import Zygmund.Rey.Maximal
public import Zygmund.Weights.RectangularWeights

/-!
# Bounds for the dyadic classes and applications to continuous families

The fixed-family inequalities give maximal estimates from local overlap.
The label counts for signed and successive families then give dyadic bounds,
which transfer to open rectangles with prescribed side lengths. The statements
here also record the additional estimates needed for the separate examples.

-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies
  Zygmund.DyadicFamilies.LabelCounting Zygmund.DyadicFamilies.Soria

noncomputable section

/-- **Maximal and overlap estimates** (the endpoint with two distinguished coordinates, the bounds for families with two distinguished coordinates) for every
`1 < p < ∞` and arbitrary subfamilies, from the local overlap estimate (for
finite and for arbitrary subfamilies) and the passage from sparse overlap to strong L^p. -/
theorem dyadicSoriaAllExponents_of (hLO : ∀ d : Fin 4 → ℕ, LabelCounting.LocalOverlap d)
    (hCLO : ∀ d : Fin 4 → ℕ, CountableLocalOverlap d) (hFOS : FixedOverlapStrongAllExponents) :
    DyadicSoriaAllExponents := by
  intro d hd s hs A
  obtain ⟨hEnd, hStr, hExp⟩ := labelCounts_of (hLO d) hFOS
  obtain ⟨Ce, hCe⟩ := hEnd (by norm_num) hd s hs A 4 (3 / 2) (by norm_num)
  obtain ⟨Cs, hCs⟩ := hStr (by norm_num) hd s hs A 6 2 (by norm_num)
  obtain ⟨c₁, Cx, hc₁, hCx⟩ := hExp (by norm_num) hd s hs A 6 2 (by norm_num)
  obtain ⟨ρ, hρ0, hρ12, Cμ, C₁, hloc⟩ := hCLO d (by norm_num) hd s hs A
  obtain ⟨CV, hCV⟩ := countableTotalMass d hd s hs A ρ hρ0 (by linarith)
  set B₁ : ℝ := max C₁ 0 * 4 * (max Cμ 0 + 1) ^ (3 / 2 : ℝ) + 1 with hB₁
  have hB₁0 : 0 < B₁ := by rw [hB₁]; positivity
  set C₀ : ℝ := max CV 1 with hC₀
  have hC₀0 : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨a, c₂, C₂, _ha, hc₂, _hC₂, hT⟩ :=
    countableLabelTail (3 / 2) B₁ C₀ (by norm_num) hB₁0 hC₀0
  refine ⟨ρ, hρ0, hρ12, min c₁ c₂, max Ce (max Cs (max Cx C₂)), lt_min hc₁ hc₂,
    fun w hw hchar D E hE hC => ⟨?_, ?_, ?_, ?_⟩⟩
  · -- The endpoint estimate with power `3/2`, from the width count.
    intro f hf lam hlam
    refine (hCe w hw hchar D E hE (fun T => ?_) f hf lam hlam).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
    exact (soriaCount d D E hE hC T).trans (soria_width_le T)
  · -- The strong estimate with power `2` for every `p`, from the distinct-label count.
    intro p hp f hf
    refine (hCs w hw hchar D E hE (fun T => ?_) p hp f hf).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    · exact (Nat.cast_le.2 (soriaDistinctCount d D E hE hC T)).trans (soria_distinct_le T)
    · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _)
  · -- Sparse exponential integrability with power `1/2`.
    intro eta G hGE heta heta1 hsp
    refine le_trans ?_ ((hCx w hw hchar D E hE (fun T => ?_) eta G hGE heta heta1 hsp).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) le_rfl))
    · exact lintegral_mono fun x => exp_monotone_ennreal
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl)
    · exact (Nat.cast_le.2 (soriaDistinctCount d D E hE hC T)).trans (soria_distinct_le T)
  · -- Small mutual overlap: local bound with `σ = 3/2`, total mass, and the tail lemma.
    intro G hGE hov
    have hGD : G ⊆ gridRectangles D := hGE.trans hE
    have hlocal : ∀ S : Set (Point d), MeasurableSet S → weightedMeasure w S < ⊤ →
        ∀ K : ℝ, 0 ≤ K →
          ∑' I : densitySubfamily (weightedMeasure w) S K G,
              weightedMeasure w (S ∩ rectangle I.1) ≤
            ENNReal.ofReal (B₁ * (K + 1) ^ (3 / 2 : ℝ)) * weightedMeasure w S := by
      intro S hS hSf K hK
      refine ((hloc w hw hchar D E hE G hGE S hS hSf K hK).1 hov).trans (mul_le_mul' ?_ le_rfl)
      have hW : (widthCount E ⌊Cμ * (K + 1)⌋₊ : ℝ) ≤
          4 * ((⌊Cμ * (K + 1)⌋₊ : ℝ) + 1) ^ (3 / 2 : ℝ) :=
        (soriaCount d D E hE hC _).trans (soria_width_le _)
      have hK1 : (0 : ℝ) ≤ (K + 1) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
      calc ENNReal.ofReal C₁ * (widthCount E ⌊Cμ * (K + 1)⌋₊ : ℝ≥0∞)
          ≤ ENNReal.ofReal (max C₁ 0) *
              ENNReal.ofReal (widthCount E ⌊Cμ * (K + 1)⌋₊ : ℝ) := by
            rw [ENNReal.ofReal_natCast]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
        _ = ENNReal.ofReal (max C₁ 0 * (widthCount E ⌊Cμ * (K + 1)⌋₊ : ℝ)) :=
            (ENNReal.ofReal_mul (le_max_right _ _)).symm
        _ ≤ ENNReal.ofReal (B₁ * (K + 1) ^ (3 / 2 : ℝ)) := by
            apply ENNReal.ofReal_le_ofReal
            calc max C₁ 0 * (widthCount E ⌊Cμ * (K + 1)⌋₊ : ℝ)
                ≤ max C₁ 0 * (4 * ((⌊Cμ * (K + 1)⌋₊ : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hW (le_max_right _ _)
              _ ≤ max C₁ 0 * (4 * ((max Cμ 0 + 1) ^ (3 / 2 : ℝ) * (K + 1) ^ (3 / 2 : ℝ))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (floor_add_one_rpow_le hK) (by norm_num))
                    (le_max_right _ _)
              _ ≤ B₁ * (K + 1) ^ (3 / 2 : ℝ) := by
                  rw [hB₁]; nlinarith
    have hmass : ∑' I : G, weightedMeasure w (rectangle I.1) ≤
        ENNReal.ofReal C₀ * weightedMeasure w (shadow G) :=
      (hCV w hw hchar D G hGD (Or.inl hov)).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
    have hAinf : RectangularAInfty w :=
      ⟨s, hs, hw, hchar.trans_lt ENNReal.ofReal_lt_top⟩
    have hint := ((hT 4 d w hAinf D G hGD hmass hlocal).1 (by norm_num)).2
    rw [show (1 / (3 / 2) : ℝ) = 2 / 3 by norm_num] at hint
    refine le_trans ?_ (hint.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) le_rfl))
    exact lintegral_mono fun x => exp_monotone_ennreal
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) le_rfl)

/-- **The graph families on their domains** (the endpoint with two distinguished coordinates, last sentence): the
rectangles with scale tuples among `(a, b, Φ(a, b), Ψ(Φ(a, b), b))`, `Φ, Ψ` nondecreasing on
their domains, form a coupled weakly incomparable family of the grid
(`scaleRectangles_coupled`), so `dyadicSoriaAllExponents_of` applies. -/
theorem dyadicSoriaRestrictedGraphsAllExponents_of
    (hLO : ∀ d : Fin 4 → ℕ, LabelCounting.LocalOverlap d)
    (hCLO : ∀ d : Fin 4 → ℕ, CountableLocalOverlap d) (hFOS : FixedOverlapStrongAllExponents) :
    DyadicSoriaRestrictedGraphsAllExponents := by
  intro d hd s hs A
  obtain ⟨ρ, hρ0, hρ12, c, C, hc, h⟩ := dyadicSoriaAllExponents_of hLO hCLO hFOS d hd s hs A
  exact ⟨ρ, hρ0, hρ12, c, C, hc, fun w hw hchar D A₁ A₂ Phi Psi hPhi hPsi Γ hΓ =>
    h w hw hchar D _ (scaleRectangles_subset_gridRectangles D Γ)
      (scaleRectangles_coupled D hd hPhi hPsi hΓ)⟩

/-! ## Maximal estimates from local overlap

-/

/-- **Dyadic label counts** (the counting principle for geometric maximal operators, the counting principle), given
the passage from sparse overlap to strong L^p for every exponent. -/
theorem labelCounts_of_fixedOverlapStrong (hFOS : FixedOverlapStrongAllExponents) {m : ℕ}
    (d : Fin m → ℕ) : LabelCounts d :=
  labelCounts_of (localOverlap_for_finiteFamilies d) hFOS

/-- **Maximal estimates from dyadic label counts** (the counting principle for geometric maximal operators, the counting principle),
given the passage from sparse overlap to strong L^p for every exponent. -/
theorem lebesgueCountGrowthMaximalEstimates_of_fixedOverlapStrong (hFOS : FixedOverlapStrongAllExponents)
    {m : ℕ} (d : Fin m → ℕ) : LebesgueCountGrowthMaximalEstimates d :=
  lebesgueCountGrowthMaximalEstimates_of_localOverlap (localOverlap_for_finiteFamilies d) hFOS

/-- **Maximal and overlap estimates** (the endpoint with two distinguished coordinates, the bounds for families with two distinguished coordinates), given
the passage from sparse overlap to strong L^p for every exponent. -/
theorem dyadicSoriaAllExponents_of_fixedOverlapStrong (hFOS : FixedOverlapStrongAllExponents) :
    DyadicSoriaAllExponents :=
  dyadicSoriaAllExponents_of (fun d => localOverlap_for_finiteFamilies d) (fun d => countableLocalOverlap d) hFOS

/-- **The graph families on their domains** (the endpoint with two distinguished coordinates, last sentence), given
the passage from sparse overlap to strong L^p for every exponent. -/
theorem dyadicSoriaRestrictedGraphsAllExponents_of_fixedOverlapStrong
    (hFOS : FixedOverlapStrongAllExponents) : DyadicSoriaRestrictedGraphsAllExponents :=
  dyadicSoriaRestrictedGraphsAllExponents_of (fun d => localOverlap_for_finiteFamilies d)
    (fun d => countableLocalOverlap d) hFOS

/-! ## Dyadic maximal and overlap estimates

Lebesgue measure is `w dx` with the constant density `w = 1` (`weightedMeasure_one`), and
`[1]_{A_2} ≤ 1`; the weighted statements specialize at `s = 2`, `A = 1`.

* **Weakly incomparable families** (Rey’s conjecture and the associated maximal and sparse overlap estimates). The maximal estimate is the maximal estimate for weakly incomparable families
  (`Zygmund.Dyadic.Specification.weakly_incomparable_maximal_estimate`, for every `1 < p < ∞`). The
  sparse overlap estimate is the sparse overlap with `η = 1/2`, applied for `w = 1`; the factor
  `η^{1/(m-1)}` is absorbed into `c`.
* **The two singleton-sign cases** (the dyadic endpoint by slicing, the dyadic Zygmund endpoint with the last sign distinguished). Slicing in the
  singleton coordinate `j`: the weighted dyadic Zygmund endpoint (`Slicing.slicingEndpoint`), whose slice
  hypothesis holds for `w = 1`. The dyadic Zygmund endpoint is the case `P₋ = {m}`.
* **Weak incomparability with signs, parts (1) and (2)** (the maximal estimates under weak incomparability with signs). For mixed signs, label counting
  gives the endpoint (the dyadic endpoint under weak incomparability with mixed signs) and then the strong estimate
  (the maximal and sparse overlap estimates for signed families); under ordinary weak incomparability the strong estimate is
  Weakly incomparable families.
* **Measures, dyadic theorems.** The same estimates for `dμ = w dx`, with
  the change of measure in the weakly incomparable case, and
  the weighted dyadic Zygmund endpoint under the uniform rectangular weight condition on complementary slices. -/

section DyadicLebesgueMaximalAndOverlapEstimates

variable {m : ℕ} {d : Fin m → ℕ}

/-- `[1]_{A_2} ≤ 1`, in the form of the uniform weighted hypotheses with `s = 2`, `A = 1`. -/
theorem rectangularCharacteristic_one_le_ofReal_one :
    rectangularCharacteristic 2 (fun _ : Point d => (1 : ℝ)) ≤ ENNReal.ofReal 1 := by
  rw [ENNReal.ofReal_one]
  exact rectangularCharacteristic_one_le one_lt_two

/-- A norm inequality persists when its constant increases. -/
theorem maximalBound_of_le {μ : Measure (Point d)} {G : Set (Rectangle d)} {p B B' : ℝ}
    (h : MaximalBound μ G p B) (hB : B ≤ B') : MaximalBound μ G p B' :=
  fun f hf => (h f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl)

/-- An endpoint estimate persists when its constant increases. -/
theorem endpointEstimate_of_le {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {E : Set (Rectangle d)} {α C C' : ℝ} (h : FixedFamily.EndpointEstimate μ S E α C)
    (hC : C ≤ C') : FixedFamily.EndpointEstimate μ S E α C' :=
  fun f hf lam hlam => (h f hf lam hlam).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl)

/-- `(p')^β ≥ 0` for `p > 1`. -/
theorem conjExponent_rpow_nonneg {p : ℝ} (hp : 1 < p) (β : ℝ) : 0 ≤ (p / (p - 1)) ^ β :=
  Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _

/-- The sparse exponential integrand with `η = 1/2`: `exp(c (h/2)^r) = exp(c 2^{-r} h^r)`. -/
theorem exp_half_rpow_eq {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (h : ℝ≥0∞) :
    exp (ENNReal.ofReal (c * (1 / 2) ^ r) * h ^ r) =
      exp (ENNReal.ofReal c * (ENNReal.ofReal (1 / 2) * h) ^ r) := by
  congr 1
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hr]
  ring

/-- For `m = n + 1` factors with `n ≥ 1`, the weighted dyadic endpoint inequality with the
natural power `m - 2 = n - 1` is the logarithmic endpoint inequality with the real power `n - 1`. -/
theorem endpointEstimate_of_logEndpointBound {n : ℕ} {d : Fin (n + 1) → ℕ} (hn : 1 ≤ n)
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)} {C : ℝ}
    (h : Endpoint.Specification.LogEndpointBound μ S E C) :
    FixedFamily.EndpointEstimate μ S E ((n : ℝ) - 1) C := by
  have hcast : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hfun : ∀ u : ℝ, FixedFamily.logPowerOrlicz ((n : ℝ) - 1) u =
      Endpoint.Specification.logOrlicz (n - 1) u := by
    intro u
    rw [FixedFamily.logPowerOrlicz, hcast, Real.rpow_natCast]
    rfl
  intro f hf lam hlam
  simp only [hfun]
  exact h f hf lam hlam

/-- The two formulations of weak incomparability with signs `(P, Pᶜ)`: the class predicate of
the dyadic containment conditions on the half-open cubes and the slicing statement on the boxes. Strict
inclusion of the cubes depends only on their corners (`halfOpenBoxRelations`). -/
theorem slicing_signedWeaklyIncomparable {E : Set (Rectangle d)} {P : Finset (Fin m)}
    (h : SignedWeaklyIncomparable E P) :
    Slicing.SignedWeaklyIncomparable (↑P : Set (Fin m)) E := by
  obtain ⟨hP, hPc, hE⟩ := h
  refine ⟨Finset.coe_nonempty.2 hP, ?_, fun R hR S hS hRS => hE R hR S hS ⟨fun i hi => ?_,
    fun i hi => ?_⟩⟩
  · rw [← Finset.coe_compl]
    exact Finset.coe_nonempty.2 hPc
  · exact ((halfOpenBoxRelations m d R S).2 i).2 (hRS.1 i (Finset.mem_coe.2 hi))
  · exact ((halfOpenBoxRelations m d S R).2 i).2 (hRS.2 i (by simpa using hi))

/-- A singleton sign group `{j}`, in either position, in the slicing formulation. -/
theorem slicing_signed_of_singleton {E : Set (Rectangle d)} {j : Fin m}
    (h : SignedWeaklyIncomparable E ({j} : Finset (Fin m)) ∨
      SignedWeaklyIncomparable E ({j}ᶜ : Finset (Fin m))) :
    Slicing.SignedWeaklyIncomparable {j} E ∨ Slicing.SignedWeaklyIncomparable ({j}ᶜ) E := by
  rcases h with h | h
  · left
    simpa using slicing_signedWeaklyIncomparable h
  · right
    simpa using slicing_signedWeaklyIncomparable h

/-- **The maximal estimate for weakly incomparable families**, for every
`1 < p < ∞` and every measurable `f`: `‖M_𝒢 f‖_p ≤ C (p')^{m-1} ‖f‖_p`. For `f ∉ L^p` the right
side is infinite. -/
theorem weaklyIncomparable_maximalBound_volume (d : Fin m → ℕ) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ∀ i, CubeGrid (d i)) (G : Set (Rectangle d)),
      G ⊆ gridRectangles D → WeaklyIncomparable G → ∀ p : ℝ, 1 < p →
        MaximalBound volume G p (C * (p / (p - 1)) ^ ((m : ℝ) - 1)) := by
  obtain ⟨C, hC, hbound⟩ :=
    _root_.Zygmund.Dyadic.Specification.weakly_incomparable_maximal_estimate m (∑ i, d i) hm
  refine ⟨C, hC, fun D G hG hweak p hp f _hf => ?_⟩
  have hpdiv : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  by_cases hnorm : eLpNorm f (ENNReal.ofReal p) volume = ⊤
  · have hcoef : 0 < C * (p / (p - 1)) ^ ((m : ℝ) - 1) :=
      mul_pos hC (Real.rpow_pos_of_pos hpdiv _)
    rw [hnorm, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoef).ne']
    exact le_top
  · have hmem : MemLp f (ENNReal.ofReal p) volume := lt_top_iff_ne_top.mpr hnorm
    have hexp : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      norm_num
    rw [hexp, Real.rpow_natCast]
    exact hbound d hd rfl D G hG hweak p hp f hmem

/-- The range `1 < p ≤ 2` of the maximal estimate for weakly incomparable families used by the change of measure. -/
theorem lebesgueWeaklyIncomparableMaximalBound_of_weaklyIncomparable (d : Fin m → ℕ) :
    LebesgueWeaklyIncomparableMaximalBound d := fun hm hd => by
  obtain ⟨C, -, h⟩ := weaklyIncomparable_maximalBound_volume d hm hd
  exact ⟨C, fun D G hG hw p hp _ => h D G hG hw p hp⟩

/-- **Measures, dyadic theorems** ("Measures"). For `dμ = w dx` with
`[w]_{A_s} ≤ A`: the strong estimate for families weakly incomparable with signs
(the maximal and sparse overlap estimates for signed families) or weakly incomparable (the uniform weighted bounds from the Lebesgue maximal estimate, from
the maximal estimate for weakly incomparable families by the change of measure), with one constant `max(C₁, C₂)`; the
sparse overlap estimate the sparse overlap with `η = 1/2`; and for `m ≥ 3` the mixed-sign endpoint
the dyadic endpoint under weak incomparability with mixed signs. -/
theorem measuresDyadic : MeasuresDyadic := by
  intro m d hm hd s A hs
  have hU := lebesgueWeaklyIncomparableMaximalBound_of_weaklyIncomparable d
  refine ⟨?_, ?_, fun _ => ?_⟩
  · obtain ⟨_, C₁, _, hS⟩ := Signed.signedMaximalOverlap d hm hd s hs A
    obtain ⟨C₂, hW⟩ := weightedWeaklyIncomparableMaximal_of_unweighted d hU hm hd s hs A
    refine ⟨max C₁ C₂, fun w hw hchar D G hG hcls p hp => ?_⟩
    rcases hcls with ⟨P, hP⟩ | hwi
    · exact maximalBound_of_le ((hS w hw hchar D G P hG hP).1 p hp)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (conjExponent_rpow_nonneg hp _))
    · exact maximalBound_of_le (hW w hw hchar D G hG hwi p hp)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (conjExponent_rpow_nonneg hp _))
  · obtain ⟨C, c, hc, hov⟩ := weightedSparseOverlap_of_unweighted d hU hm hd s hs A
    have hr : (0 : ℝ) ≤ 1 / ((m : ℝ) - 1) := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      exact div_nonneg zero_le_one (by linarith)
    refine ⟨c * (1 / 2) ^ (1 / ((m : ℝ) - 1)), C, by positivity,
      fun w hw hchar D G hG hwi hsp => ?_⟩
    have h := (hov w hw hchar D G hG hwi (1 / 2) (by norm_num) (by norm_num) hsp).2
    exact le_trans (le_of_eq (lintegral_congr fun x => exp_half_rpow_eq hc.le hr _)) h
  · obtain ⟨C, hC⟩ := Signed.signed_endpointEstimate d hm hd s hs A
    exact ⟨C, fun w hw hchar D E hE P hP => hC w hw hchar D E P hE hP⟩

/-- **A strengthening of Rey's conjecture** (Rey’s conjecture and the associated maximal and sparse overlap estimates, Rey’s conjecture). The maximal estimate is
the maximal estimate for weakly incomparable families; the sparse overlap estimate is the sparse overlap with `η = 1/2` and `w = 1`. -/
theorem lebesgueReyMaximalAndOverlapEstimates : LebesgueReyMaximalAndOverlapEstimates := by
  intro m d hm hd
  obtain ⟨C, -, hmax⟩ := weaklyIncomparable_maximalBound_volume d hm hd
  obtain ⟨-, ⟨c, C₁, hc, hov⟩, -⟩ := measuresDyadic m d hm hd 2 1 one_lt_two
  refine ⟨⟨C, fun D G hG hw p hp => hmax D G hG hw p hp⟩, c, C₁, hc,
    fun D G hG hw hsp => ?_⟩
  have h := hov _ isWeight_one rectangularCharacteristic_one_le_ofReal_one D G hG hw
    (by rwa [weightedMeasure_one])
  rwa [weightedMeasure_one] at h

/-- **Maximal estimates under weak incomparability with signs**, part (2)
(the maximal estimates under weak incomparability with signs (2)): for mixed signs, `M_ℰ` is of weak type `L(log L)^{m-2}`. Label
counting, the dyadic endpoint under weak incomparability with mixed signs, for `w = 1`. -/
theorem lebesgueSignedDyadicEndpoint (m : ℕ) (d : Fin m → ℕ) (hm : 3 ≤ m) (hd : ∀ i, 0 < d i) :
    ∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      ∀ P : Finset (Fin m), SignedWeaklyIncomparable E P →
        FixedFamily.EndpointEstimate volume rectangle E ((m : ℝ) - 2) C := by
  obtain ⟨C, hC⟩ := Signed.signed_endpointEstimate d (by omega) hd 2 one_lt_two 1
  refine ⟨C, fun D E hE P hP => ?_⟩
  have h := hC _ isWeight_one rectangularCharacteristic_one_le_ofReal_one D E P hE hP
  rwa [weightedMeasure_one] at h

/-- **Maximal estimates under weak incomparability with signs**, part (1)
(the maximal estimates under weak incomparability with signs (1)): `‖M_ℰ f‖_p ≤ C (p')^{m-1} ‖f‖_p` for `1 < p < ∞`. For mixed signs,
the maximal and sparse overlap estimates for signed families (from the endpoint of part (2)) for `w = 1`; under ordinary weak
incomparability, Rey’s conjecture (the maximal estimate for weakly incomparable families). -/
theorem lebesgueSignedDyadicStrongEstimate (m : ℕ) (d : Fin m → ℕ) (hm : 3 ≤ m) (hd : ∀ i, 0 < d i) :
    ∃ C : ℝ, ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
      ((∃ P : Finset (Fin m), SignedWeaklyIncomparable E P) ∨ WeaklyIncomparable E) →
      ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound volume rectangle E p (C * (p / (p - 1)) ^ ((m : ℝ) - 1)) := by
  obtain ⟨_, C₁, _, hS⟩ := Signed.signedMaximalOverlap d (by omega) hd 2 one_lt_two 1
  obtain ⟨C₂, -, hW⟩ := weaklyIncomparable_maximalBound_volume d (by omega) hd
  refine ⟨max C₁ C₂, fun D E hE hcls p hp => ?_⟩
  rcases hcls with ⟨P, hP⟩ | hwi
  · have h := (hS _ isWeight_one rectangularCharacteristic_one_le_ofReal_one D E P hE hP).1 p hp
    rw [weightedMeasure_one] at h
    exact maximalBound_of_le h
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (conjExponent_rpow_nonneg hp _))
  · exact maximalBound_of_le (hW D E hE hwi p hp)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (conjExponent_rpow_nonneg hp _))

/-- For a singleton sign group `{j}`, the weighted dyadic Zygmund endpoint
(`Slicing.slicingEndpoint`) uses the uniform rectangular weight bound
on the slices complementary to `j`. -/
theorem measuresSlicingDyadic : MeasuresSlicingDyadic := by
  intro n hn d hd s A hs
  obtain ⟨C, hC⟩ := Slicing.slicingEndpoint n hn (∑ i, d i) s A hs
  exact ⟨C, fun w hw j hslice D E hE hj => endpointEstimate_of_logEndpointBound (by omega)
    (hC d hd rfl j D w hw (Continuous.sliceCoordinateWeight_of_sliceApBoundAt hslice) E hE
      (slicing_signed_of_singleton hj))⟩

/-- **Dyadic endpoint by slicing**. Slice in the
singleton coordinate `j`: the weighted dyadic Zygmund endpoint for `w = 1`, whose slices are again the
constant density `1`. -/
theorem lebesgueSingletonSignEndpointBySlicing : LebesgueSingletonSignEndpointBySlicing := by
  intro m d hm hd
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C, hC⟩ := measuresSlicingDyadic n (by omega) d hd 2 1 one_lt_two
  refine ⟨C, fun D E hE j hj => ?_⟩
  have hslice : Continuous.SliceApBoundAt j 2 1 (fun _ : Point d => (1 : ℝ)) :=
    Continuous.sliceApBoundAt_iff_sliceCoordinateWeight.2
      (Filter.Eventually.of_forall fun _ => rectangularCharacteristic_one_le_ofReal_one)
  have h := hC _ isWeight_one j hslice D E hE hj
  rw [weightedMeasure_one] at h
  have hexp : (((n + 1 : ℕ) : ℝ) - 2) = (n : ℝ) - 1 := by push_cast; ring
  rwa [hexp]

/-- **Dyadic Zygmund endpoint** (the dyadic Zygmund endpoint with the last sign distinguished, the dyadic Zygmund endpoint): the case `P₋ = {m}` of
the dyadic endpoint by slicing, slicing in the last coordinate. -/
theorem lebesgueLastSignDyadicGraphEndpoint : LebesgueLastSignDyadicGraphEndpoint := by
  intro n hn d hd
  obtain ⟨C, hC⟩ := lebesgueSingletonSignEndpointBySlicing (n + 1) d (by omega) hd
  refine ⟨C, fun D E hE hP => ?_⟩
  have h := hC D E hE (Fin.last n) (Or.inr hP)
  have hexp : (((n + 1 : ℕ) : ℝ) - 2) = (n : ℝ) - 1 := by push_cast; ring
  rwa [hexp] at h

/-- **The volume-one lower bound** (the maximal estimates under weak incomparability with signs (3), the volume-one rectangle example): the dyadic rectangles of volume one in the standard grid form a weakly incomparable
family for which every admissible Lebesgue endpoint power is at least `m - 1`. This is the
lower bound for the third part of the maximal estimates for signed dyadic families, used by `lebesgueSignedDyadicEstimates_of_volumeOneObstruction`.
-/
def VolumeOneDyadicLower : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 3 ≤ m → (∀ i, 0 < d i) →
    WeaklyIncomparable (volumeOneRectangles (standardGrid d)) ∧
      ∀ α C : ℝ, 0 ≤ α →
        FixedFamily.EndpointEstimate volume rectangle (volumeOneRectangles (standardGrid d)) α C →
        (m : ℝ) - 1 ≤ α

/-- **Maximal estimates under weak incomparability with signs** (the maximal estimates under weak incomparability with signs,
the maximal estimates for signed dyadic families): parts (1) and (2) are `lebesgueSignedDyadicStrongEstimate` and `lebesgueSignedDyadicEndpoint`; part (3)
is the volume-one lower bound the volume-one rectangle example, taken as the hypothesis `h3`. -/
theorem lebesgueSignedDyadicEstimates_of_volumeOneObstruction (h3 : VolumeOneDyadicLower) : LebesgueSignedDyadicEstimatesAndObstruction := fun m d hm hd =>
  ⟨lebesgueSignedDyadicStrongEstimate m d hm hd, lebesgueSignedDyadicEndpoint m d hm hd, h3 m d hm hd⟩

end DyadicLebesgueMaximalAndOverlapEstimates

/-!
## Estimates for open families with prescribed side lengths

Transfer from the rounded dyadic families gives the continuous upper bounds.
For the lower bounds the measure is Lebesgue measure. The free-side estimate
gives the lower strong power and the fixed-family endpoint-to-strong implication
gives the corresponding lower endpoint power.

-/

section ContinuousLebesgueMaximalEstimates

variable {m : ℕ} {d : Fin m → ℕ}

/-! ### Strong estimates for every exponent -/

/-- **The strong estimate with power growth in p′.** A strong estimate with power `β ≥ 0` for `1 < p ≤ 2` gives one for every
`1 < p < ∞`: for `p > 2`, `‖M_{E,μ}‖_{L^p(μ)} ≤ ‖M_{E,μ}‖_{L²(μ)}^{2/p}`, and `(p')^β ≥ 1`. -/
theorem strongBound_of_strongEstimate {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {E : Set (Rectangle d)} {β B : ℝ} (hβ : 0 ≤ β) (h : FixedFamily.StrongEstimate μ S E β B)
    {p : ℝ} (hp : 1 < p) :
    FixedFamily.StrongBound μ S E p (max B 1 * 2 ^ β * (p / (p - 1)) ^ β) := by
  have hB1 : 1 ≤ max B 1 := le_max_right _ _
  have h2β : 1 ≤ (2 : ℝ) ^ β := Real.one_le_rpow (by norm_num) hβ
  have hA1 : 1 ≤ max B 1 * 2 ^ β := one_le_mul_of_one_le_of_one_le hB1 h2β
  have hp' : 1 ≤ p / (p - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hpβ : 1 ≤ (p / (p - 1)) ^ β := Real.one_le_rpow hp' hβ
  rcases le_or_gt p 2 with hp2 | hp2
  · refine Signed.strongBound_mono (h p hp hp2)
      (mul_le_mul_of_nonneg_right ?_ (conjExponent_rpow_nonneg hp _))
    exact (le_max_left _ _).trans (le_mul_of_one_le_right (by linarith) h2β)
  · have h2 : FixedFamily.StrongBound μ S E 2 (max B 1 * 2 ^ β) := by
      have h2' := h 2 one_lt_two le_rfl
      rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num] at h2'
      exact Signed.strongBound_mono h2'
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    refine Signed.strongBound_mono
      ((FixedFamily.fixedPower m d μ S E p _ hp2 (by linarith)).2 h2) ?_
    calc (max B 1 * 2 ^ β) ^ (2 / p) ≤ (max B 1 * 2 ^ β) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA1 (by rw [div_le_one (by linarith)]; linarith)
      _ = max B 1 * 2 ^ β := Real.rpow_one _
      _ ≤ max B 1 * 2 ^ β * (p / (p - 1)) ^ β := le_mul_of_one_le_right (by linarith) hpβ

/-- **From the endpoint to strong `L^p`** for every `1 < p < ∞`.
The constant depends only on `α` and `C`. -/
theorem exists_strongBound_of_endpointEstimate {α C : ℝ} (hα : 0 ≤ α) :
    ∃ C' : ℝ, ∀ (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
      (E : Set (Rectangle d)), IsLocallyFiniteMeasure μ →
      (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) → FixedFamily.FiniteExhaustion μ S E →
      FixedFamily.EndpointEstimate μ S E α C →
      ∀ p : ℝ, 1 < p → FixedFamily.StrongBound μ S E p (C' * (p / (p - 1)) ^ (α + 1)) := by
  obtain ⟨C₁, hC₁⟩ := FixedFamily.fixedEndpointStrong α C hα
  exact ⟨max C₁ 1 * 2 ^ (α + 1), fun μ S E hμ hfin hexh hE p hp =>
    strongBound_of_strongEstimate (by linarith) (hC₁ m d μ S E hμ hfin hexh hE) hp⟩

/-- The passage from the endpoint to strong L^p for families of open rectangles and a locally finite measure. -/
theorem exists_strongBound_of_endpointEstimate_open {α C : ℝ} (hα : 0 ≤ α) :
    ∃ C' : ℝ, ∀ (μ : Measure (Point d)) (G : Set (Rectangle d)), IsLocallyFiniteMeasure μ →
      FixedFamily.EndpointEstimate μ Continuous.openRectangle G α C →
      ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound μ Continuous.openRectangle G p (C' * (p / (p - 1)) ^ (α + 1)) := by
  obtain ⟨C', hC'⟩ := exists_strongBound_of_endpointEstimate (d := d) (C := C) hα
  refine ⟨C', fun μ G hμ hE => ?_⟩
  have := hμ
  exact hC' μ _ G hμ (Continuous.openRectangle_measurable_finite μ G)
    (Continuous.finiteExhaustion_openRectangle μ G) hE

/-! ### Lower bounds -/

/-- A norm lower bound persists when the bound decreases. -/
theorem normLowerBound_of_le {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} {p c c' : ℝ} (h : Continuous.NormLowerBound μ S G p c)
    (hc : c' ≤ c) : Continuous.NormLowerBound μ S G p c' :=
  fun B hB => hc.trans (h B hB)

/-- **Testing on one member.** If `R ∈ G` and `0 < μ(S R) < ∞`, the `L^p(μ)` operator norm of
`M_{G,μ}` is at least `1`: `M_{G,μ} 1_{S R} ≥ 1_{S R}`. -/
theorem normLowerBound_one {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} {R : Rectangle d} (hR : R ∈ G) (hmeas : MeasurableSet (S R))
    (hpos : μ (S R) ≠ 0) (hfin : μ (S R) ≠ ⊤) {p : ℝ} (hp : 0 < p) :
    Continuous.NormLowerBound μ S G p 1 := by
  intro B hB
  set f : Point d → ℝ := (S R).indicator fun _ => 1 with hf
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hmem : MemLp f (ENNReal.ofReal p) μ :=
    memLp_indicator_const _ hmeas.nullMeasurableSet 1 (Or.inr hfin)
  have hnorm : eLpNorm f (ENNReal.ofReal p) μ = μ (S R) ^ (1 / p) := by
    rw [hf, eLpNorm_indicator_const hmeas.nullMeasurableSet hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    simp
  -- The average of `|f|` over `S R` is one.
  have havg : (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R) = 1 := by
    have hfun : (fun y => ENNReal.ofReal |f y|) = (S R).indicator fun _ => (1 : ℝ≥0∞) := by
      funext y
      by_cases hy : y ∈ S R <;> simp [hf, hy]
    rw [hfun, lintegral_indicator hmeas, Measure.restrict_restrict hmeas, Set.inter_self,
      setLIntegral_const, one_mul]
    exact ENNReal.div_self hpos hfin
  have hpt : ∀ x, ‖f x‖ₑ ≤ ‖Endpoint.Specification.setAverageMaximal μ S G f x‖ₑ := by
    intro x
    rw [eNorm_eq_self (Endpoint.Specification.setAverageMaximal μ S G f x)]
    by_cases hx : x ∈ S R
    · have h1 : ‖f x‖ₑ = 1 := by simp [hf, hx]
      rw [h1]
      exact havg.symm.le.trans (le_iSup₂_of_le R hR (le_iSup_of_le hx le_rfl))
    · have h0 : ‖f x‖ₑ = 0 := by simp [hf, hx]
      rw [h0]
      exact zero_le
  have hle := (eLpNorm_mono_eNorm
    ((measurable_const.indicator hmeas).aestronglyMeasurable) hpt).trans (hB f hmem)
  rw [hnorm] at hle
  have hX0 : μ (S R) ^ (1 / p) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 hpos) hfin).ne'
  have hXt : μ (S R) ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  -- From `X ≤ B X` with `0 < X < ∞`.
  by_contra hB1
  push Not at hB1
  rcases le_or_gt B 0 with hB0 | hB0
  · rw [ENNReal.ofReal_of_nonpos hB0, zero_mul] at hle
    exact hX0 (nonpos_iff_eq_zero.1 hle)
  · have hle' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hXt) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0.le] at hle'
    have hXpos : 0 < (μ (S R) ^ (1 / p)).toReal := ENNReal.toReal_pos hX0 hXt
    nlinarith

/-- **Lower bounds for every exponent.** A lower bound `c (p')^k` for `1 < p ≤ 2` and a lower
bound `1` for `p > 2` give `min(c, 2^{-k}) (p')^k` for every `1 < p < ∞`, since `p' < 2` for
`p > 2`. -/
theorem normLowerBound_allExponents {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} {c : ℝ} {k : ℕ}
    (hlow : ∀ p : ℝ, 1 < p → p ≤ 2 → Continuous.NormLowerBound μ S G p (c * (p / (p - 1)) ^ k))
    (hone : ∀ p : ℝ, 2 < p → Continuous.NormLowerBound μ S G p 1) {p : ℝ} (hp : 1 < p) :
    Continuous.NormLowerBound μ S G p (min c ((2 : ℝ) ^ k)⁻¹ * (p / (p - 1)) ^ k) := by
  have hpk : 0 ≤ (p / (p - 1)) ^ k := pow_nonneg (div_pos (by linarith) (by linarith)).le _
  rcases le_or_gt p 2 with hp2 | hp2
  · exact normLowerBound_of_le (hlow p hp hp2) (mul_le_mul_of_nonneg_right (min_le_left _ _) hpk)
  · refine normLowerBound_of_le (hone p hp2) ?_
    have hp' : p / (p - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have h2k : (p / (p - 1)) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (div_pos (by linarith) (by linarith)).le hp' k
    calc min c ((2 : ℝ) ^ k)⁻¹ * (p / (p - 1)) ^ k ≤ ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k :=
          mul_le_mul (min_le_right _ _) h2k hpk (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)

/-- The open box `∏ᵢ (0, sᵢ)^{dᵢ}`, a member of `𝓡(S)` when `s ∈ S`. -/
def cornerRectangle (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) : Rectangle d :=
  fun i => ⟨fun _ => 0, fun _ => s i, fun _ => hs i⟩

/-- **Testing on one member of `𝓡(S)`**: for a tuple `s ∈ S` of positive sides, the Lebesgue
`L^p` norm of `M_{𝓡(S)}` is at least `1`. -/
theorem normLowerBound_one_scaleRectangles {S : Set (Fin m → ℝ)} {s : Fin m → ℝ} (hsS : s ∈ S)
    (hs : ∀ i, 0 < s i) {p : ℝ} (hp : 0 < p) :
    Continuous.NormLowerBound volume Continuous.openRectangle
      (Continuous.scaleRectangles (d := d) S) p 1 := by
  set R : Rectangle d := cornerRectangle s hs
  have hR : R ∈ Continuous.scaleRectangles (d := d) S :=
    ⟨s, hsS, fun i j => by simp [R, cornerRectangle]⟩
  have hx : (fun q : Fin (∑ i, d i) => s ((finSigmaFinEquiv (n := d)).symm q).1 / 2) ∈
      Continuous.openRectangle R := by
    intro i j
    simp only [R, cornerRectangle, Equiv.symm_apply_apply]
    constructor <;> linarith [hs i]
  refine normLowerBound_one hR (Continuous.measurableSet_openRectangle R)
    ((Continuous.isOpen_openRectangle R).measure_pos volume ⟨_, hx⟩).ne'
    (Continuous.measure_openRectangle_ne_top volume R) hp

/-- **Testing on one member of a dyadic family**: if the dyadic tuple `(2^{b_i})` lies in `S`,
the Lebesgue `L^p` norm of `M_{𝒟(S)}` is at least `1`. -/
theorem normLowerBound_one_dyadicScaleRectangles (D : ∀ i, CubeGrid (d i))
    {S : Set (Fin m → ℝ)} {b : Fin m → ℤ} (hS : (fun i => (2 : ℝ) ^ b i) ∈ S) {p : ℝ}
    (hp : 0 < p) :
    Continuous.NormLowerBound volume rectangle (Continuous.dyadicScaleRectangles D S) p 1 := by
  choose Q hQ _ using fun i => (D i).covers (b i) 0
  have hR : (Q : Rectangle d) ∈ Continuous.dyadicScaleRectangles D S :=
    ⟨fun i => ⟨b i, hQ i⟩, _, hS, fun i j => (D i).side_length (b i) (Q i) (hQ i) j⟩
  exact normLowerBound_one hR (Weighted.measurableSet_rectangle Q)
    (Weighted.volume_rectangle_ne_zero Q) (Weighted.volume_rectangle_ne_top Q) hp

/-- **Endpoint lower bounds from strong lower bounds** (the passage from the endpoint to strong L^p): if the
`L^p(μ)` norm of `M_{G,μ}` is at least `c (p')^k` for `1 < p ≤ 2`, every admissible endpoint
power `α` satisfies `α ≥ k - 1`. -/
theorem le_of_endpointEstimate_of_normLowerBound {μ : Measure (Point d)}
    [IsLocallyFiniteMeasure μ] {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hfin : ∀ R ∈ G, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) (hexh : FixedFamily.FiniteExhaustion μ S G)
    {α C c k : ℝ} (hα : 0 ≤ α) (hc : 0 < c) (hE : FixedFamily.EndpointEstimate μ S G α C)
    (hL : ∀ p : ℝ, 1 < p → p ≤ 2 →
      Continuous.NormLowerBound μ S G p (c * (p / (p - 1)) ^ k)) :
    k - 1 ≤ α := by
  obtain ⟨C', hC'⟩ := FixedFamily.fixedEndpointStrong α C hα
  have hS := hC' m d μ S G inferInstance hfin hexh hE
  have := Continuous.le_of_strongBound_of_normLowerBound (β := α + 1) (C := C') hc hS hL
  linarith

/-- Natural powers of the conjugate exponent as real powers, for lower bounds. -/
theorem normLowerBound_natCast {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
    {G : Set (Rectangle d)} {p c : ℝ} {k : ℕ}
    (h : Continuous.NormLowerBound μ S G p (c * (p / (p - 1)) ^ k)) :
    Continuous.NormLowerBound μ S G p (c * (p / (p - 1)) ^ (k : ℝ)) := by
  rwa [Real.rpow_natCast]

/-! ### The Zygmund endpoint and the estimates for separately monotone maps -/

/-- `φ` nondecreasing in every variable is separately monotone with `P₊ = {1, …, m-1}`. -/
theorem separatelyMonotone_of_forall_monotoneIn {n : ℕ} (hn : 1 ≤ n)
    {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)} (h : ∀ i, Continuous.MonotoneIn phi i) :
    Continuous.SeparatelyMonotone phi :=
  ⟨Set.univ, ⟨⟨0, by omega⟩, Set.mem_univ _⟩, fun i _ => h i,
    fun i hi => absurd (Set.mem_univ i) hi⟩

/-- A separately monotone `φ` nondecreasing in some variable is separately monotone in the sense
of the maximal estimates for separately monotone maps, with `P₊` the set of nondecreasing variables. -/
theorem separatelyMonotone_of_exists_monotoneIn {n : ℕ}
    {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)}
    (hmono : ∀ i, Continuous.MonotoneIn phi i ∨ Continuous.AntitoneIn phi i)
    (h : ∃ i, Continuous.MonotoneIn phi i) : Continuous.SeparatelyMonotone phi :=
  ⟨{i | Continuous.MonotoneIn phi i}, h, fun _ hi => hi, fun i hi => (hmono i).resolve_left hi⟩

/-- **The Zygmund conjecture**. The upper bound is
the maximal estimates for separately monotone maps for `w = 1` (the second proof, by counting labels); the sharpness is the
endpoint lower bound after the maximal estimates for separately monotone maps (the lower bound from the free sides with
the passage from the endpoint to strong L^p). -/
theorem lebesgueMonotoneGraphEndpointAndSharpness : LebesgueMonotoneGraphEndpointAndSharpness := by
  intro n hn d hd
  obtain ⟨C, hC⟩ := Continuous.continuousZygmund n hn d hd 2 1 one_lt_two
  refine ⟨⟨C, fun phi hphi => ?_⟩, fun phi _ α C' hα hE =>
    Continuous.continuousZygmundEndpointLower n hn d hd phi α C' hα hE⟩
  have h := hC phi (separatelyMonotone_of_forall_monotoneIn (by omega) hphi) _ isWeight_one
    rectangularCharacteristic_one_le_ofReal_one
  rw [weightedMeasure_one] at h
  exact h

/-- **Strong estimates for nonincreasing `φ`** (the strong estimate for separately monotone maps, the case
`A₊ = ∅`): for `m = n + 1 ≥ 3` and `φ` nonincreasing in every variable, the rounded families are
weakly incomparable, and the uniform weighted bounds from the Lebesgue maximal estimate with the transfer of dyadic maximal estimates gives
`‖M_{𝓡_φ,μ}‖_{L^p(μ)} ≤ C (p')^{m-1}` for `1 < p ≤ 2` and `[w]_{A_s} ≤ A`, uniformly in `φ`. -/
def AntitoneZygmundStrong : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), (∀ i, Continuous.AntitoneIn phi i) →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      FixedFamily.StrongEstimate (weightedMeasure w) Continuous.openRectangle
        (zygmundRectangles d phi) (n : ℝ) C

/-- For `φ` nonincreasing in every variable, the rounded families `𝓔^τ_φ` are weakly incomparable
(the one monotone relation with `A₊ = ∅`): a pair strictly nested in every factor intersects, and the
graph tuples exclude the pattern with `-` in every coordinate (`roundedFamily_graph_excludes`
with `P = ∅`). -/
theorem weaklyIncomparable_roundedFamily_antitone {n : ℕ} {d : Fin (n + 1) → ℕ}
    {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)} (hanti : ∀ i, Continuous.AntitoneIn phi i)
    (tau : ∀ i, Fin (d i) → Fin 3) :
    WeaklyIncomparable (Continuous.roundedFamily (d := d) tau (Continuous.graphScales phi)) := by
  have hex := Continuous.roundedFamily_graph_excludes (d := d) (P := ∅)
    (fun i hi => by simp at hi) (fun i _ => hanti i) tau (fun _ => false) (fun k => by simp)
  intro R hR S hS hRS
  have hint : (rectangleIco S ∩ rectangleIco R).Nonempty := by
    rw [Set.inter_comm]
    exact Continuous.rectangleIco_inter_nonempty_of_ssubset (P := Set.univ) (fun i _ => hRS i)
      (fun i hi => absurd (Set.mem_univ i) hi)
  exact hex S hS R hR hint fun i _ => Continuous.cubeIco_ssubset_iff_coe.2 (hRS i)

/-- **Strong estimates for nonincreasing `φ`** (the strong estimate for separately monotone maps, the case
`A₊ = ∅`): each rounded family is weakly incomparable, so the uniform weighted bounds from the Lebesgue maximal estimate (from
the maximal estimate for weakly incomparable families by the change of measure) bounds it on `L^p(μ)` with power `m - 1`, and
the `A_s` transfer of the transfer of dyadic maximal estimates gives the bound for `𝓡_φ`. -/
theorem antitoneZygmundStrong : AntitoneZygmundStrong := by
  intro n hn d hd s A hs
  obtain ⟨C₀, hC₀⟩ := weightedWeaklyIncomparableMaximal_of_unweighted d
    (lebesgueWeaklyIncomparableMaximalBound_of_weaklyIncomparable d) (by omega) hd s hs A
  obtain ⟨C, hC⟩ := Continuous.continuousTransferAp (n + 1) d hd s A 0
    (((n + 1 : ℕ) : ℝ) - 1) C₀ hs le_rfl
  refine ⟨C, fun phi hanti w hw hchar => ?_⟩
  have hdy : ∀ tau : ∀ i, Fin (d i) → Fin 3,
      Continuous.StrongBound (weightedMeasure w) rectangleIco
        (Continuous.roundedFamily tau (Continuous.graphScales phi)) (((n + 1 : ℕ) : ℝ) - 1) C₀ := by
    intro tau
    have hG : Continuous.roundedFamily tau (Continuous.graphScales phi) ⊆
        gridRectangles fun i => Endpoint.shiftedGrid (tau i) :=
      Continuous.roundedFamily_subset_shiftedRectangles tau _
    rw [Continuous.strongBound_rectangleIco_iff_of_grid hG w]
    exact fun p hp _ => hC₀ w hw hchar _ _ hG (weaklyIncomparable_roundedFamily_antitone hanti tau)
      p hp
  have hT := (hC w hw hchar (Continuous.graphScales phi) (Continuous.graphScales_pos phi)).2 hdy
  rw [Continuous.scaleRectangles_graphScales,
    show ((n + 1 : ℕ) : ℝ) - 1 = n by push_cast; ring] at hT
  exact hT

/-- **The endpoint power `m - 1` for nonincreasing `φ`** (the strong estimate for separately monotone maps, last
two sentences): every rounded family lies in the full grid `𝒟_τ`, so the first row of
the estimates for the dyadic classes (the Jessen–Marcinkiewicz–Zygmund endpoint for `A_∞` densities) and
the transfer of dyadic maximal estimates give the logarithmic endpoint inequality with power `m - 1`, uniformly in `φ`. -/
def AntitoneZygmundEndpoint : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ), (∀ i, Continuous.AntitoneIn phi i) →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
        (zygmundRectangles d phi) (n : ℝ) C

/-- **The volume-one family** (the Zygmund estimates for separately monotone maps (3), the volume-one rectangle example and the end of
the proof of the strong estimate for separately monotone maps): for `φ(s) = (∏_{i<m} sᵢ^{dᵢ})^{-1/d_m}`, `𝓡_φ`
contains the interiors of the volume-one dyadic rectangles, and every admissible Lebesgue
endpoint power is at least `m - 1`. -/
def VolumeOneZygmundLower : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) →
    ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      (∀ s, (phi s : ℝ) =
        (∏ i, (s i : ℝ) ^ (d i.castSucc : ℝ)) ^ (-(d (Fin.last n) : ℝ)⁻¹)) →
      ∀ α C : ℝ, 0 ≤ α →
        FixedFamily.EndpointEstimate volume Continuous.openRectangle (zygmundRectangles d phi)
          α C →
        (n : ℝ) ≤ α

/-- **Weighted strong estimates for separately monotone `φ`** (the strong estimate for separately monotone maps):
`‖M_{𝓡_φ,μ}‖_{L^p(μ)} ≤ C (p')^{m-1}` for `1 < p < ∞`, uniformly in `φ`. If `φ` is
nondecreasing in some variable, the maximal estimates for separately monotone maps and the passage from the endpoint to strong L^p; if it is
nonincreasing in every variable, `antitoneZygmundStrong` for `1 < p ≤ 2` with the strong estimate with power growth in p′
for `p > 2`. -/
theorem zygmundStrong (n : ℕ) (hn : 2 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      (∀ i, Continuous.MonotoneIn phi i ∨ Continuous.AntitoneIn phi i) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound (weightedMeasure w) Continuous.openRectangle
          (zygmundRectangles d phi) p (C * (p / (p - 1)) ^ n) := by
  obtain ⟨C₁, hC₁⟩ := Continuous.continuousZygmund n hn d hd s A hs
  have hα : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨C₂, hC₂⟩ := exists_strongBound_of_endpointEstimate_open (d := d) (C := C₁) hα
  obtain ⟨C₃, hC₃⟩ := antitoneZygmundStrong n hn d hd s A hs
  refine ⟨max C₂ (max C₃ 1 * 2 ^ n), fun phi hmono w hw hchar p hp => ?_⟩
  have hloc := Signed.isLocallyFiniteMeasure_weightedMeasure_of hw.2
  have hpn : (0 : ℝ) ≤ (p / (p - 1)) ^ n := pow_nonneg (div_pos (by linarith) (by linarith)).le _
  by_cases hex : ∃ i, Continuous.MonotoneIn phi i
  · have h := hC₂ _ _ hloc (hC₁ phi (separatelyMonotone_of_exists_monotoneIn hmono hex) w hw hchar)
      p hp
    rw [show (n : ℝ) - 1 + 1 = (n : ℕ) by ring, Real.rpow_natCast] at h
    exact Signed.strongBound_mono h (mul_le_mul_of_nonneg_right (le_max_left _ _) hpn)
  · push Not at hex
    have hanti : ∀ i, Continuous.AntitoneIn phi i := fun i => (hmono i).resolve_left (hex i)
    have h := strongBound_of_strongEstimate (Nat.cast_nonneg n) (hC₃ phi hanti w hw hchar) hp
    simp only [Real.rpow_natCast] at h
    exact Signed.strongBound_mono h (mul_le_mul_of_nonneg_right (le_max_right _ _) hpn)

/-- **Zygmund conjecture with separately monotone `φ`**, for
`w = 1`: part (1) is `zygmundStrong`; part (2) is the maximal estimates for separately monotone maps and its endpoint
lower bound; part (3) is the hypothesis `hAE` (endpoint power `m - 1`) and `hV` (the volume-one
family); the lower bound `c (p')^{m-1}` is the lower bound from the free sides
(`Continuous.continuousZygmundStrongLower`). -/
theorem lebesgueSeparateMonotonicityBounds_of_antitone_volumeOne (hAE : AntitoneZygmundEndpoint)
    (hV : VolumeOneZygmundLower) : LebesgueSeparateMonotonicityBounds := by
  intro n hn d hd
  have hw := isWeight_one (d := d)
  have hchar := rectangularCharacteristic_one_le_ofReal_one (d := d)
  refine ⟨?_, ?_, fun phi _ α C hα hE =>
      Continuous.continuousZygmundEndpointLower n hn d hd phi α C hα hE, ?_, hV n hn d hd, ?_⟩
  · obtain ⟨C, hC⟩ := zygmundStrong n hn d hd 2 1 one_lt_two
    refine ⟨C, fun phi hmono p hp => ?_⟩
    have h := hC phi hmono _ hw hchar p hp
    rwa [weightedMeasure_one] at h
  · obtain ⟨C, hC⟩ := Continuous.continuousZygmund n hn d hd 2 1 one_lt_two
    refine ⟨C, fun phi hphi => ?_⟩
    have h := hC phi hphi _ hw hchar
    rw [weightedMeasure_one] at h
    exact h
  · obtain ⟨C, hC⟩ := hAE n hn d hd 2 1 one_lt_two
    refine ⟨C, fun phi hphi => ?_⟩
    have h := hC phi hphi _ hw hchar
    rwa [weightedMeasure_one] at h
  · obtain ⟨c, hc, hlow⟩ := Continuous.continuousZygmundStrongLower n (by omega) d hd
    exact ⟨c, hc, fun phi _ p hp hp2 => hlow phi p hp hp2⟩

/-! ### Slicing with coordinate weights -/

/-- **Slicing with coordinate weights, continuous** ("Measures";
the endpoint under the slice-weight hypothesis): the endpoint is the maximal estimates for separately monotone maps in the singleton case
(`Continuous.continuousZygmundSingleton`), and the passage from the endpoint to strong L^p gives the strong
estimate with power `m - 1` for every `1 < p < ∞`. -/
theorem measuresSlicingContinuous : MeasuresSlicingContinuous := by
  refine ⟨Continuous.continuousZygmundSingleton, fun n hn d hd s A Dc hs => ?_⟩
  obtain ⟨C, hC⟩ := Continuous.continuousZygmundSingleton n hn d hd s A Dc hs
  have hα : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨C', hC'⟩ := exists_strongBound_of_endpointEstimate_open (d := d) (C := C) hα
  refine ⟨C', fun phi j hj w hw hslice hD p hp => ?_⟩
  have h := hC' _ _ (Signed.isLocallyFiniteMeasure_weightedMeasure_of hw.2)
    (hC phi j hj w hw hslice hD) p hp
  rwa [show (n : ℝ) - 1 + 1 = (n : ℕ) by ring, Real.rpow_natCast] at h

/-! ### The estimates for several dependent sides -/

/-- A tuple of positive sides in the coupled family: `(1, 1, φ(1,1), χ(φ(1,1),1))`. -/
theorem exists_mem_soriaScales (phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) :
    ∃ u ∈ Continuous.soriaScales phi chi, ∀ i, 0 < u i :=
  ⟨_, Set.mem_range_self (⟨⟨1, one_pos⟩, ⟨1, one_pos⟩⟩ : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)),
    Continuous.soriaScales_pos _ (Set.mem_range_self _)⟩

/-- **Two coupled dependent sides, weighted** (the endpoint with two distinguished side lengths), for every `1 < p < ∞`: the
endpoint with power `3/2` and the strong estimate with power `2` (`Continuous.nonlinearSoria`,
for `1 < p ≤ 2`, with the strong estimate with power growth in p′ for `p > 2`), uniformly in `φ, χ`. -/
theorem nonlinearSoriaAllExponents (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        (∀ p : ℝ, 1 < p →
          FixedFamily.StrongBound (weightedMeasure w) Continuous.openRectangle
            (Continuous.scaleRectangles (Continuous.soriaScales phi chi)) p
            (C * (p / (p - 1)) ^ 2)) ∧
        FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
          (Continuous.scaleRectangles (Continuous.soriaScales phi chi)) (3 / 2) C := by
  obtain ⟨C, hC⟩ := Continuous.nonlinearSoria d hd s A hs
  refine ⟨max C (max C 1 * 2 ^ 2), fun phi chi hphi hchi w hw hchar =>
    ⟨fun p hp => ?_, endpointEstimate_of_le (hC phi chi hphi hchi w hw hchar).1 (le_max_left _ _)⟩⟩
  have h := strongBound_of_strongEstimate (by norm_num) (hC phi chi hphi hchi w hw hchar).2 hp
  simp only [Real.rpow_two] at h
  exact Signed.strongBound_mono h
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (div_pos (by linarith) (by linarith)).le _))

/-- **Two coupled dependent sides** (the estimates for several dependent sides (1)): the endpoint with two distinguished side lengths for `w = 1`,
with the Lebesgue lower bound `c (p')^2` from the two free sides (the lower bound from the free sides) for
`1 < p ≤ 2` and testing on one member for `p > 2`. -/
theorem lebesgueFourParameterSuccessiveBounds : LebesgueFourParameterSuccessiveBounds := by
  intro d hd
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := nonlinearSoriaAllExponents d hd 2 1 one_lt_two
    refine ⟨C, fun phi chi hphi hchi => ?_⟩
    have h := hC phi chi hphi hchi _ isWeight_one rectangularCharacteristic_one_le_ofReal_one
    rw [weightedMeasure_one] at h
    exact h
  · obtain ⟨c, hc, hlow⟩ := Continuous.nonlinearSoriaStrongLower d hd
    refine ⟨min c ((2 : ℝ) ^ 2)⁻¹, lt_min hc (by positivity), fun phi chi _ _ p hp => ?_⟩
    obtain ⟨u, hu, hupos⟩ := exists_mem_soriaScales phi chi
    exact normLowerBound_allExponents (k := 2) (fun p hp hp2 => hlow phi chi p hp hp2)
      (fun p hp2 => normLowerBound_one_scaleRectangles hu hupos (by linarith)) hp

/-- **An independent side, endpoint** (the k free sides and successive monotone dependence, endpoint): in the first four
factors the endpoint with two distinguished coordinates gives `‖M_{𝓔^{τ'}(S)}‖_{L^p} ≲ (p')^2` for `1 < p ≤ 2`, and
the bound for adjoining an independent side (the estimates after adjoining an independent side in each product grid, then
the transfer of dyadic maximal estimates) gives the logarithmic endpoint inequality with power `2` for `𝓡(S × (0,∞))` and
`[w]_{A_s} ≤ A`, uniformly in `φ, χ`. -/
def SoriaIndependentEndpoint : Prop :=
  ∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
        (Continuous.scaleRectangles (adjoinFreeSide (Continuous.soriaScales phi chi))) 2 C

/-- **An independent side, lower bound** (the k free sides and successive monotone dependence, sharpness): the three free
sides `s, t, u` give `‖M_{𝓡(S × (0,∞))}‖_{L^p} ≥ c (p')^3` for `1 < p ≤ 2`
(the lower bound from the free sides after permuting the factors), uniformly in `φ, χ`. -/
def SoriaIndependentLower : Prop :=
  ∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) → ∃ c : ℝ, 0 < c ∧
    ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi → ∀ p : ℝ, 1 < p → p ≤ 2 →
        Continuous.NormLowerBound volume Continuous.openRectangle
          (Continuous.scaleRectangles (d := d) (adjoinFreeSide (Continuous.soriaScales phi chi)))
          p (c * (p / (p - 1)) ^ 3)

/-- **Two uncoupled dependent sides, endpoint** (the example with two dependent sides sharing one free side, upper endpoint): freeing
the fourth side, `𝓡(S) ⊆ 𝓡_φ` in four factors with `φ` nondecreasing in both free variables, and
the maximal estimates for separately monotone maps gives the logarithmic endpoint inequality with power `2` for `[w]_{A_s} ≤ A`, uniformly in
`φ, ψ`. -/
def SoriaUncoupledEndpoint : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi psi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone psi →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
        (Continuous.scaleRectangles (uncoupledScales phi psi)) 2 C

/-- From a weighted endpoint estimate with power `2`, uniform over a class of open families, the
weighted strong estimate with power `3` for every `1 < p < ∞` (the passage from the endpoint to strong L^p), with
one constant for both. -/
theorem endpointTwo_strongThree {n : ℕ} {d : Fin n → ℕ} {s A C : ℝ} {ι : Type*}
    {F : ι → Set (Rectangle d)}
    (h : ∀ i, ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle (F i) 2 C) :
    ∃ C' : ℝ, ∀ i, ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      (∀ p : ℝ, 1 < p → FixedFamily.StrongBound (weightedMeasure w) Continuous.openRectangle
        (F i) p (C' * (p / (p - 1)) ^ 3)) ∧
      FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle (F i) 2 C' := by
  obtain ⟨C₁, hC₁⟩ := exists_strongBound_of_endpointEstimate_open (d := d) (C := C)
    (α := 2) (by norm_num)
  refine ⟨max C₁ C, fun i w hw hchar => ⟨fun p hp => ?_,
    endpointEstimate_of_le (h i w hw hchar) (le_max_right _ _)⟩⟩
  have hS := hC₁ _ (F i) (Signed.isLocallyFiniteMeasure_weightedMeasure_of hw.2)
    (h i w hw hchar) p hp
  rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hS
  exact Signed.strongBound_mono hS
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (div_pos (by linarith) (by linarith)).le _))

/-- **An independent side** (the estimates for several dependent sides (2)): the endpoint (hypothesis `hE`, for `w = 1`)
gives strong power `3` by the passage from the endpoint to strong L^p; the lower bound `c (p')^3` (hypothesis
`hL` for `1 < p ≤ 2`, testing on one member for `p > 2`) gives the sharpness of both powers. -/
theorem lebesgueSuccessiveBoundsWithIndependentSide_of_endpointAndLower (hE : SoriaIndependentEndpoint) (hL : SoriaIndependentLower) :
    LebesgueSuccessiveBoundsWithIndependentSide := by
  intro d hd
  obtain ⟨c, hc, hlow⟩ := hL d hd
  refine ⟨?_, fun phi chi hphi hchi α C hα hE' => ?_, ?_⟩
  · obtain ⟨C₀, hC₀⟩ := hE d hd 2 1 one_lt_two
    obtain ⟨C, hC⟩ := endpointTwo_strongThree (ι := {pc : (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) →
        Set.Ioi (0 : ℝ)) × (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) //
        Monotone pc.1 ∧ Monotone pc.2})
      (F := fun pc => Continuous.scaleRectangles
        (adjoinFreeSide (Continuous.soriaScales pc.1.1 pc.1.2)))
      fun pc => hC₀ pc.1.1 pc.1.2 pc.2.1 pc.2.2
    refine ⟨C, fun phi chi hphi hchi => ?_⟩
    have h := hC ⟨(phi, chi), hphi, hchi⟩ _ isWeight_one rectangularCharacteristic_one_le_ofReal_one
    rw [weightedMeasure_one] at h
    exact h
  · have h3 : ((3 : ℕ) : ℝ) - 1 ≤ α :=
      le_of_endpointEstimate_of_normLowerBound (Continuous.openRectangle_measurable_finite volume _)
        (Continuous.finiteExhaustion_openRectangle volume _) hα hc hE'
        (fun p hp hp2 => normLowerBound_natCast (hlow phi chi hphi hchi p hp hp2))
    norm_num at h3
    linarith
  · refine ⟨min c ((2 : ℝ) ^ 3)⁻¹, lt_min hc (by positivity), fun phi chi hphi hchi p hp => ?_⟩
    obtain ⟨u, hu, hupos⟩ := exists_mem_soriaScales phi chi
    have hmem : (Fin.snoc (α := fun _ => ℝ) u 1 : Fin 5 → ℝ) ∈
        adjoinFreeSide (Continuous.soriaScales phi chi) :=
      ⟨by rw [Fin.init_snoc]; exact hu, by rw [Fin.snoc_last]; exact one_pos⟩
    have hpos : ∀ i, 0 < (Fin.snoc (α := fun _ => ℝ) u 1 : Fin 5 → ℝ) i := by
      intro i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact one_pos
      | cast i => simpa using hupos i
    exact normLowerBound_allExponents (k := 3) (fun p hp hp2 => hlow phi chi hphi hchi p hp hp2)
      (fun p hp2 => normLowerBound_one_scaleRectangles hmem hpos (by linarith)) hp

/-- **Free-side endpoint for monomial families** (the monomial families with k free sides, last part): if one free
side occurs in no monomial, the family is `𝓡(S') × (0,∞)` after moving that side last, and
the bound for adjoining an independent side (continuous family, real exponents) and the estimates after adjoining an independent side (each
product grid, integer exponents) give the logarithmic endpoint inequality with power `k - 1` for
`[w]_{A_s} ≤ A`, uniformly in the exponents. -/
def MonomialFreeSideEndpoint : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
    (∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ a : Fin m → Fin m → ℝ,
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
          (Continuous.scaleRectangles (Continuous.monomialScales k a)) ((k : ℝ) - 1) C) ∧
    (∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)),
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        FixedFamily.EndpointEstimate (weightedMeasure w) rectangle
          (Continuous.dyadicScaleRectangles D (Continuous.monomialScales k fun j i => (a j i : ℝ)))
          ((k : ℝ) - 1) C)

/-- **Monomial families with `k` free sides** (the monomial families with k free sides). The strong upper bounds are
`Continuous.monomialStrong` and `Continuous.monomialStrongDyadic` (the label count under exclusions on every set of k + 1 coordinates with
the transfer of dyadic maximal estimates, for `1 < p ≤ 2`) with the strong estimate with power growth in p′ for `p > 2`; the lower bounds
are the lower bound from the free sides for `1 < p ≤ 2` and testing on one member for `p > 2`; the sharpness of
the endpoint power follows from the lower bound by the passage from the endpoint to strong L^p. The free-side
endpoint is the hypothesis `hF`. -/
theorem monomialStrongRealAndIntegerExponents_of_freeSideLower (hF : MonomialFreeSideEndpoint) : MonomialStrongRealAndIntegerExponents := by
  intro m d hd k hk1 hkm
  obtain ⟨hup, c, hc, hlow⟩ := Continuous.monomialStrong m d hd k hk1 hkm
  obtain ⟨hupD, cD, hcD, hlowD⟩ := Continuous.monomialStrongDyadic m d hd k hk1 hkm
  obtain ⟨hF₁, hF₂⟩ := hF m d hd k hk1 hkm
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlowAll : ∀ (a : Fin m → Fin m → ℝ) (p : ℝ), 1 < p →
      Continuous.NormLowerBound volume Continuous.openRectangle
        (Continuous.scaleRectangles (d := d) (Continuous.monomialScales k a)) p
        (min c ((2 : ℝ) ^ k)⁻¹ * (p / (p - 1)) ^ k) := fun a p hp => by
    obtain ⟨u, hu, -⟩ := Continuous.monomialScales_completion (k := k) a 0
    exact normLowerBound_allExponents (fun p hp hp2 => hlow a p hp hp2)
      (fun p hp2 => normLowerBound_one_scaleRectangles hu (Continuous.monomialScales_pos a u hu)
        (by linarith)) hp
  have hlowDAll : ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)) (p : ℝ), 1 < p →
      Continuous.NormLowerBound volume rectangle
        (Continuous.dyadicScaleRectangles D (Continuous.monomialScales k fun j i => (a j i : ℝ))) p
        (min cD ((2 : ℝ) ^ k)⁻¹ * (p / (p - 1)) ^ k) := fun a D p hp => by
    obtain ⟨b, -, hb⟩ := Continuous.monomialScales_dyadic_completion (k := k) a 0
    exact normLowerBound_allExponents (fun p hp hp2 => hlowD a D p hp hp2)
      (fun p hp2 => normLowerBound_one_dyadicScaleRectangles D hb (by linarith)) hp
  refine ⟨fun s A hs => ?_, ⟨_, lt_min hc (by positivity), hlowAll⟩, hF₁,
    fun a _ α C hα hE => ?_, fun s A hs => ?_, ⟨_, lt_min hcD (by positivity), hlowDAll⟩, hF₂,
    fun a D _ α C hα hE => ?_⟩
  · obtain ⟨C, hC⟩ := hup s A hs
    refine ⟨max C 1 * 2 ^ k, fun a w hw hchar p hp => ?_⟩
    have h := strongBound_of_strongEstimate hk0 (hC a w hw hchar) hp
    simpa only [Real.rpow_natCast] using h
  · exact le_of_endpointEstimate_of_normLowerBound
      (Continuous.openRectangle_measurable_finite volume _)
      (Continuous.finiteExhaustion_openRectangle volume _) hα hc hE
      (fun p hp hp2 => normLowerBound_natCast (hlow a p hp hp2))
  · obtain ⟨C, hC⟩ := hupD s A hs
    refine ⟨max C 1 * 2 ^ k, fun a D w hw hchar p hp => ?_⟩
    have h := strongBound_of_strongEstimate hk0 (hC a D w hw hchar) hp
    simpa only [Real.rpow_natCast] using h
  · exact le_of_endpointEstimate_of_normLowerBound
      (fun R _ => ⟨Weighted.measurableSet_rectangle R, Weighted.volume_rectangle_ne_top R⟩)
      (FixedFamily.finiteExhaustion_of_countable ((FixedFamily.gridRectangles_countable D).mono
        (Continuous.dyadicScaleRectangles_subset D _))) hα hcD hE
      (fun p hp hp2 => normLowerBound_natCast (hlowD a D p hp hp2))

/-- **Monomial dependent sides** (the estimates for several dependent sides (4)): the monomial families with k free sides for `w = 1`. -/
theorem lebesgueMonomialBoundsAndGridVariants_of_endpoint (hF : MonomialFreeSideEndpoint) : LebesgueMonomialBoundsAndGridVariants := by
  intro m d hd k hk1 hkm
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := monomialStrongRealAndIntegerExponents_of_freeSideLower hF m d hd k hk1 hkm
  have hw := isWeight_one (d := d)
  have hchar := rectangularCharacteristic_one_le_ofReal_one (d := d)
  refine ⟨?_, h₂, ?_, h₄⟩
  · obtain ⟨C, hC⟩ := h₁ 2 1 one_lt_two
    refine ⟨C, fun a p hp => ?_⟩
    have h := hC a _ hw hchar p hp
    rwa [weightedMeasure_one] at h
  · obtain ⟨C, hC⟩ := h₃ 2 1 one_lt_two
    refine ⟨C, fun a ha => ?_⟩
    have h := hC a ha _ hw hchar
    rwa [weightedMeasure_one] at h

/-- **Several dependent sides**: part (1) is proved; parts (2)–(4)
take the hypotheses of `lebesgueSuccessiveBoundsWithIndependentSide_of_endpointAndLower` and `lebesgueMonomialBoundsAndGridVariants_of_endpoint`, and part (3) is the
hypothesis `hU` (Soria's pair, the example with two dependent sides sharing one free side with `[Soria, Proposition 6]`). -/
theorem lebesgueDependentSideEstimates_of_endpointAndLower (hE : SoriaIndependentEndpoint) (hL : SoriaIndependentLower)
    (hU : LebesgueSharedFreeSideCounterexample) (hF : MonomialFreeSideEndpoint) : LebesgueDependentSideEstimates :=
  ⟨lebesgueFourParameterSuccessiveBounds, lebesgueSuccessiveBoundsWithIndependentSide_of_endpointAndLower hE hL, hU, lebesgueMonomialBoundsAndGridVariants_of_endpoint hF⟩

/-! ### Measures, continuous theorems -/

/-- **Rectangular `A_∞` densities, continuous theorems** ("Measures"):
the maximal estimates for separately monotone maps; the strong estimate for separately monotone maps (`zygmundStrong`, with the
hypothesis `hAE` for the endpoint of nonincreasing `φ`); the endpoint with two distinguished side lengths for every exponent; the
uncoupled and independent families from the endpoint hypotheses `hU`, `hI` by
the passage from the endpoint to strong L^p; and the monomial families with k free sides (`monomialStrongRealAndIntegerExponents_of_freeSideLower`). -/
theorem measuresContinuous_of (hAE : AntitoneZygmundEndpoint)
    (hU : SoriaUncoupledEndpoint) (hI : SoriaIndependentEndpoint)
    (hF : MonomialFreeSideEndpoint) : MeasuresContinuous := by
  refine ⟨Continuous.continuousZygmund, fun n hn d hd s A hs => ?_, fun d hd s A hs => ?_,
    fun d hd s A hs => ?_, monomialStrongRealAndIntegerExponents_of_freeSideLower hF⟩
  · obtain ⟨C₁, hC₁⟩ := zygmundStrong n hn d hd s A hs
    obtain ⟨C₂, hC₂⟩ := hAE n hn d hd s A hs
    refine ⟨max C₁ C₂, fun phi w hw hchar => ⟨fun hmono p hp => ?_,
      fun hanti => endpointEstimate_of_le (hC₂ phi hanti w hw hchar) (le_max_right _ _)⟩⟩
    exact Signed.strongBound_mono (hC₁ phi hmono w hw hchar p hp)
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (div_pos (by linarith) (by linarith)).le _))
  · obtain ⟨C₁, hC₁⟩ := nonlinearSoriaAllExponents d hd s A hs
    obtain ⟨C₀, hC₀⟩ := hU d hd s A hs
    obtain ⟨C₂, hC₂⟩ := endpointTwo_strongThree (ι := {pc : (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) →
        Set.Ioi (0 : ℝ)) × (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) //
        Monotone pc.1 ∧ Monotone pc.2})
      (F := fun pc => Continuous.scaleRectangles (uncoupledScales pc.1.1 pc.1.2))
      fun pc => hC₀ pc.1.1 pc.1.2 pc.2.1 pc.2.2
    refine ⟨max C₁ C₂, fun phi chi w hw hchar => ⟨fun hphi hchi => ?_, fun hphi hchi => ?_⟩⟩
    · obtain ⟨hS, hE⟩ := hC₁ phi chi hphi hchi w hw hchar
      exact ⟨fun p hp => Signed.strongBound_mono (hS p hp)
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (pow_nonneg (div_pos (by linarith) (by linarith)).le _)),
        endpointEstimate_of_le hE (le_max_left _ _)⟩
    · obtain ⟨hS, hE⟩ := hC₂ ⟨(phi, chi), hphi, hchi⟩ w hw hchar
      exact ⟨fun p hp => Signed.strongBound_mono (hS p hp)
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (pow_nonneg (div_pos (by linarith) (by linarith)).le _)),
        endpointEstimate_of_le hE (le_max_right _ _)⟩
  · obtain ⟨C₀, hC₀⟩ := hI d hd s A hs
    obtain ⟨C, hC⟩ := endpointTwo_strongThree (ι := {pc : (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) →
        Set.Ioi (0 : ℝ)) × (Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) //
        Monotone pc.1 ∧ Monotone pc.2})
      (F := fun pc => Continuous.scaleRectangles
        (adjoinFreeSide (Continuous.soriaScales pc.1.1 pc.1.2)))
      fun pc => hC₀ pc.1.1 pc.1.2 pc.2.1 pc.2.2
    exact ⟨C, fun phi chi hphi hchi w hw hchar => hC ⟨(phi, chi), hphi, hchi⟩ w hw hchar⟩

end ContinuousLebesgueMaximalEstimates

/-! ## The volume-one rectangles (the volume-one rectangle example)

The proof of the volume-one rectangle example for arbitrary block dimensions. Let `D` be
the least common multiple of the `dᵢ` and `eᵢ = D / dᵢ`. Fix `J ≥ 1`. For `a ∈ ℕ^m` with
`∑ aᵢ = mJ` put `ℓᵢ(a) = 2^{eᵢ (aᵢ - J)} = 2^{D(aᵢ - J)/dᵢ}` and

* `I_a = ∏ᵢ (0, ℓᵢ(a)]^{dᵢ}` (`originBox`), a rectangle of the standard grid of volume
  `2^{∑ᵢ dᵢ eᵢ (aᵢ - J)} = 2^{D (∑ aᵢ - mJ)} = 1`;
* `C_a = ∏ᵢ (ℓᵢ(a)/2, ℓᵢ(a))^{dᵢ}` (`upperCornerBox`), of measure `2^{-d}`; if `aᵢ < a'ᵢ`
  then `ℓᵢ(a) ≤ 2^{-eᵢ} ℓᵢ(a') ≤ ℓᵢ(a')/2`, so the corners of distinct tuples are disjoint;
* `B_J = ∏ᵢ (0, 2^{-eᵢ J})^{dᵢ}` (`originOpenBox`), of measure `2^{-mDJ}`, contained in every
  `I_a`.

For `f = 1_{B_J}` and `λ = |B_J|/2` every average `⟨f⟩_{I_a} = |B_J|` exceeds `λ`, so the level
set `{M f > λ}` contains the `C(mJ + m - 1, m - 1)` disjoint corners, while
`∫ (f/λ) [log(e + f/λ)]^α = 2 [log(e + 2^{mDJ+1})]^α`. Letting `J → ∞` forces `α ≥ m - 1`.

The same construction serves the dyadic family (the sets `rectangle R`) and, through the open
rectangles `(0, ℓᵢ(a))`, the continuous family `𝓡_φ` with
`φ(s) = (∏_{i<m} sᵢ^{dᵢ})^{-1/d_m}`. -/

section VolumeOneLower

/-! ### Products over the scalar coordinates -/

section Blocks

variable {m : ℕ} {d : Fin m → ℕ}

/-- A product over the scalar coordinates of a quantity depending only on the block is the
product over the blocks of its `dᵢ`th powers. -/
theorem prod_blockCoord {M : Type*} [CommMonoid M] (g : Fin m → M) :
    ∏ k : Fin (∑ i, d i), g ((finSigmaFinEquiv (n := d)).symm k).1 = ∏ i, g i ^ d i := by
  refine (Equiv.prod_comp (finSigmaFinEquiv (n := d)).symm (fun p => g p.1)).trans ?_
  rw [Fintype.prod_sigma]
  simp

/-- The volume of a product of half-open intervals `(loᵢ, upᵢ]` depending only on the
block. -/
theorem volume_pi_Ioc_block (lo up : Fin m → ℝ) (h : ∀ i, lo i ≤ up i) :
    volume (Set.univ.pi fun k : Fin (∑ i, d i) =>
      Set.Ioc (lo ((finSigmaFinEquiv (n := d)).symm k).1)
        (up ((finSigmaFinEquiv (n := d)).symm k).1)) =
      ENNReal.ofReal (∏ i, (up i - lo i) ^ d i) := by
  rw [Real.volume_pi_Ioc]
  refine (prod_blockCoord (d := d) fun i => ENNReal.ofReal (up i - lo i)).trans ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (sub_nonneg.2 (h i)) _]
  exact Finset.prod_congr rfl fun i _ => (ENNReal.ofReal_pow (sub_nonneg.2 (h i)) _).symm

/-- The volume of a product of open intervals `(loᵢ, upᵢ)` depending only on the block. -/
theorem volume_pi_Ioo_block (lo up : Fin m → ℝ) (h : ∀ i, lo i ≤ up i) :
    volume (Set.univ.pi fun k : Fin (∑ i, d i) =>
      Set.Ioo (lo ((finSigmaFinEquiv (n := d)).symm k).1)
        (up ((finSigmaFinEquiv (n := d)).symm k).1)) =
      ENNReal.ofReal (∏ i, (up i - lo i) ^ d i) := by
  rw [Real.volume_pi_Ioo]
  refine (prod_blockCoord (d := d) fun i => ENNReal.ofReal (up i - lo i)).trans ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (sub_nonneg.2 (h i)) _]
  exact Finset.prod_congr rfl fun i _ => (ENNReal.ofReal_pow (sub_nonneg.2 (h i)) _).symm

/-- `∏ᵢ (2^{xᵢ})^{dᵢ} = 2^{∑ᵢ dᵢ xᵢ}`. -/
theorem prod_two_zpow_pow (x : Fin m → ℤ) :
    ∏ i, ((2 : ℝ) ^ x i) ^ d i = 2 ^ ∑ i, (d i : ℤ) * x i := by
  calc ∏ i, ((2 : ℝ) ^ x i) ^ d i = ∏ i, (2 : ℝ) ^ ((d i : ℤ) * x i) :=
        Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, ← zpow_mul, mul_comm]
    _ = 2 ^ ∑ i, (d i : ℤ) * x i := Signed.prod_two_zpow _ _

end Blocks

/-! ### The rectangles `I_a`, the corners `C_a` and the small set `B_J` -/

section Boxes

variable {m : ℕ} {d : Fin m → ℕ}

/-- The rectangle `∏ᵢ (0, 2^{xᵢ}]^{dᵢ}` with lower corner at the origin. -/
def originBox (x : Fin m → ℤ) : Rectangle d := fun i =>
  ⟨fun _ => 0, fun _ => (2 : ℝ) ^ x i, fun _ => by positivity⟩

/-- The open box `∏ᵢ (0, 2^{xᵢ})^{dᵢ}`. -/
def originOpenBox (x : Fin m → ℤ) : Set (Point d) :=
  Set.univ.pi fun k => Set.Ioo (0 : ℝ) (2 ^ x ((finSigmaFinEquiv (n := d)).symm k).1)

/-- The open upper corner `∏ᵢ (2^{xᵢ - 1}, 2^{xᵢ})^{dᵢ}` of `originBox x`. -/
def upperCornerBox (x : Fin m → ℤ) : Set (Point d) :=
  Set.univ.pi fun k => Set.Ioo ((2 : ℝ) ^ (x ((finSigmaFinEquiv (n := d)).symm k).1 - 1))
    (2 ^ x ((finSigmaFinEquiv (n := d)).symm k).1)

/-- Each factor of `originBox x` is a cube of the standard grid, at the origin. -/
theorem originBox_mem_gridRectangles (x : Fin m → ℤ) :
    originBox (d := d) x ∈ gridRectangles (standardGrid d) := by
  refine fun i => ⟨x i, ?_⟩
  show originBox x i ∈ shiftedCubes (fun _ => 0) (x i)
  exact ⟨0, fun j => ⟨by simp [originBox], by simp [originBox]⟩⟩

/-- `rectangle (originBox x) = ∏ (0, 2^{xᵢ}]`. -/
theorem rectangle_originBox (x : Fin m → ℤ) :
    rectangle (originBox (d := d) x) = Set.univ.pi fun k =>
      Set.Ioc (0 : ℝ) (2 ^ x ((finSigmaFinEquiv (n := d)).symm k).1) :=
  Signed.rectangle_eq_univ_pi _

/-- The open rectangle of `originBox x` is `originOpenBox x`. -/
theorem openRectangle_originBox (x : Fin m → ℤ) :
    Continuous.openRectangle (originBox (d := d) x) = originOpenBox x :=
  Signed.openRectangle_eq_univ_pi _

theorem measurableSet_originOpenBox (x : Fin m → ℤ) : MeasurableSet (originOpenBox (d := d) x) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

/-- `|originBox x| = 2^{∑ᵢ dᵢ xᵢ}`. -/
theorem volume_rectangle_originBox (x : Fin m → ℤ) :
    volume (rectangle (originBox (d := d) x)) = ENNReal.ofReal (2 ^ ∑ i, (d i : ℤ) * x i) := by
  rw [rectangle_originBox, volume_pi_Ioc_block (fun _ => 0) (fun i => 2 ^ x i)
    fun i => by positivity]
  simp only [sub_zero]
  rw [prod_two_zpow_pow]

/-- `|originOpenBox x| = 2^{∑ᵢ dᵢ xᵢ}`. -/
theorem volume_originOpenBox (x : Fin m → ℤ) :
    volume (originOpenBox (d := d) x) = ENNReal.ofReal (2 ^ ∑ i, (d i : ℤ) * x i) := by
  rw [originOpenBox, volume_pi_Ioo_block (fun _ => 0) (fun i => 2 ^ x i) fun i => by positivity]
  simp only [sub_zero]
  rw [prod_two_zpow_pow]

theorem originOpenBox_subset_rectangle (x : Fin m → ℤ) :
    originOpenBox (d := d) x ⊆ rectangle (originBox x) := by
  rw [rectangle_originBox]
  exact Set.pi_mono fun _ _ => Set.Ioo_subset_Ioc_self

theorem originOpenBox_mono {x y : Fin m → ℤ} (h : ∀ i, y i ≤ x i) :
    originOpenBox (d := d) y ⊆ originOpenBox x :=
  Set.pi_mono fun _ _ =>
    Set.Ioo_subset_Ioo_right ((zpow_le_zpow_iff_right₀ one_lt_two).2 (h _))

theorem upperCornerBox_subset (x : Fin m → ℤ) :
    upperCornerBox (d := d) x ⊆ originOpenBox x :=
  Set.pi_mono fun _ _ => Set.Ioo_subset_Ioo_left (by positivity)

/-- `|upperCornerBox x| = 2^{∑ᵢ dᵢ (xᵢ - 1)}`. -/
theorem volume_upperCornerBox (x : Fin m → ℤ) :
    volume (upperCornerBox (d := d) x) =
      ENNReal.ofReal (2 ^ ∑ i, (d i : ℤ) * (x i - 1)) := by
  rw [upperCornerBox, volume_pi_Ioo_block (fun i => 2 ^ (x i - 1)) (fun i => 2 ^ x i)
    fun i => (zpow_le_zpow_iff_right₀ one_lt_two).2 (by omega)]
  have h : ∀ i, (2 : ℝ) ^ x i - 2 ^ (x i - 1) = 2 ^ (x i - 1) := fun i => by
    rw [zpow_sub_one₀ two_ne_zero]
    ring
  simp only [h]
  rw [prod_two_zpow_pow]

/-- If `xᵢ + 1 ≤ x'ᵢ` in some block of positive dimension, the upper corners are disjoint:
`2^{xᵢ} ≤ 2^{x'ᵢ - 1}`. -/
theorem disjoint_upperCornerBox (hd : ∀ i, 0 < d i) {x x' : Fin m → ℤ} {i : Fin m}
    (h : x i + 1 ≤ x' i) : Disjoint (upperCornerBox (d := d) x) (upperCornerBox x') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  have ha := Set.mem_univ_pi.1 hy (finSigmaFinEquiv (n := d) ⟨i, ⟨0, hd i⟩⟩)
  have hb := Set.mem_univ_pi.1 hy' (finSigmaFinEquiv (n := d) ⟨i, ⟨0, hd i⟩⟩)
  rw [Equiv.symm_apply_apply] at ha hb
  have h' : (2 : ℝ) ^ x i ≤ 2 ^ (x' i - 1) := (zpow_le_zpow_iff_right₀ one_lt_two).2 (by omega)
  exact lt_irrefl _ (ha.2.trans_le (h'.trans hb.1.le))

/-- `∑ᵢ dᵢ (xᵢ - 1) = ∑ᵢ dᵢ xᵢ - d`. -/
theorem sum_mul_sub_one (x : Fin m → ℤ) :
    ∑ i, (d i : ℤ) * (x i - 1) = ∑ i, (d i : ℤ) * x i - ((∑ i, d i : ℕ) : ℤ) := by
  rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Boxes

/-! ### The exponents -/

section Exponents

variable {m : ℕ} {d : Fin m → ℕ}

/-- The side exponents `eᵢ (aᵢ - J)` of `I_a`, `eᵢ = D / dᵢ`. -/
def volumeOneExp (D : ℕ) (d : Fin m → ℕ) (J : ℕ) (a : Fin m → ℕ) : Fin m → ℤ :=
  fun i => ((D / d i : ℕ) : ℤ) * ((a i : ℤ) - J)

/-- The side exponents `-eᵢ J` of `B_J`. -/
def smallExp (D : ℕ) (d : Fin m → ℕ) (J : ℕ) : Fin m → ℤ :=
  fun i => -(((D / d i : ℕ) : ℤ) * J)

theorem natCast_mul_div {D : ℕ} {i : Fin m} (h : d i ∣ D) :
    (d i : ℤ) * ((D / d i : ℕ) : ℤ) = D := by
  exact_mod_cast Nat.mul_div_cancel' h

/-- If `∑ aᵢ = mJ`, then `∑ᵢ dᵢ eᵢ (aᵢ - J) = D (∑ aᵢ - mJ) = 0`: `I_a` has volume one. -/
theorem sum_volumeOneExp {D : ℕ} (hdD : ∀ i, d i ∣ D) {J : ℕ} {a : Fin m → ℕ}
    (ha : ∑ i, a i = m * J) : ∑ i, (d i : ℤ) * volumeOneExp D d J a i = 0 := by
  have h : ∀ i, (d i : ℤ) * volumeOneExp D d J a i = D * ((a i : ℤ) - J) := fun i => by
    simp only [volumeOneExp, ← mul_assoc, natCast_mul_div (hdD i)]
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum, ha]
  push_cast
  ring

/-- `∑ᵢ dᵢ (-eᵢ J) = -mDJ`: `|B_J| = 2^{-mDJ}`. -/
theorem sum_smallExp {D : ℕ} (hdD : ∀ i, d i ∣ D) (J : ℕ) :
    ∑ i, (d i : ℤ) * smallExp D d J i = -((m * D * J : ℕ) : ℤ) := by
  have h : ∀ i, (d i : ℤ) * smallExp D d J i = -((D : ℤ) * J) := fun i => by
    simp only [smallExp, mul_neg, ← mul_assoc, natCast_mul_div (hdD i)]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- `B_J ⊆ I_a`: `-eᵢ J ≤ eᵢ (aᵢ - J)` since `aᵢ ≥ 0`. -/
theorem smallExp_le_volumeOneExp (D J : ℕ) (a : Fin m → ℕ) (i : Fin m) :
    smallExp D d J i ≤ volumeOneExp D d J a i := by
  have h : (0 : ℤ) ≤ ((D / d i : ℕ) : ℤ) * (a i : ℤ) := by positivity
  simp only [smallExp, volumeOneExp]
  linarith [show ((D / d i : ℕ) : ℤ) * ((a i : ℤ) - J) =
    ((D / d i : ℕ) : ℤ) * (a i : ℤ) - ((D / d i : ℕ) : ℤ) * J by ring]

/-- If `aᵢ < bᵢ`, then `eᵢ (aᵢ - J) + 1 ≤ eᵢ (bᵢ - J)`, since `eᵢ ≥ 1`. -/
theorem volumeOneExp_succ_le (hd : ∀ i, 0 < d i) {D : ℕ} (hD : 0 < D) (hdD : ∀ i, d i ∣ D)
    (J : ℕ) {a b : Fin m → ℕ} {i : Fin m} (h : a i < b i) :
    volumeOneExp D d J a i + 1 ≤ volumeOneExp D d J b i := by
  have he : 1 ≤ D / d i := Nat.div_pos (Nat.le_of_dvd hD (hdD i)) (hd i)
  have he' : (1 : ℤ) ≤ ((D / d i : ℕ) : ℤ) := by exact_mod_cast he
  have hab : (a i : ℤ) + 1 ≤ b i := by exact_mod_cast h
  simp only [volumeOneExp]
  nlinarith

end Exponents

/-! ### Counting the corners and the logarithmic integral -/

/-- Counting the corners: if disjoint measurable sets `Q_a ⊆ E` of measure `c` are given for
the `C(N + n, n)` tuples `a ∈ ℕ^{n+1}` with `∑ aᵢ = N`, then `μ(E) ≥ c C(N + n, n)`. -/
theorem le_measure_of_disjoint_family {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {n : ℕ} (N : ℕ) {E : Set X} (Q : (Fin (n + 1) → ℕ) → Set X)
    (hm : ∀ a, MeasurableSet (Q a)) (hdisj : ∀ a b, a ≠ b → Disjoint (Q a) (Q b)) {c : ℝ}
    (hc : 0 ≤ c) (hv : ∀ a, ∑ i, a i = N → μ (Q a) = ENNReal.ofReal c)
    (hE : ∀ a, ∑ i, a i = N → Q a ⊆ E) :
    ENNReal.ofReal (c * (N + n).choose n) ≤ μ E := by
  classical
  let A := {a : Fin (n + 1) → ℕ // ∑ i, a i = N}
  let _ : Fintype A := Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin (n + 1)) N)
  have hcard : Fintype.card A = (N + n).choose n := by
    rw [Fintype.card_eq_nat_card]
    exact Signed.natCard_sum_eq n N
  have hdisj' : Pairwise (Function.onFun Disjoint fun a : A => Q a.1) :=
    fun a b hab => hdisj a.1 b.1 fun h => hab (Subtype.ext h)
  have hsub : (⋃ a : A, Q a.1) ⊆ E := Set.iUnion_subset fun a => hE a.1 a.2
  calc ENNReal.ofReal (c * (N + n).choose n)
      = ∑ a : A, μ (Q a.1) := by
        rw [Finset.sum_congr rfl fun a _ => hv a.1 a.2, Finset.sum_const, Finset.card_univ,
          hcard, nsmul_eq_mul, ENNReal.ofReal_mul hc, ENNReal.ofReal_natCast, mul_comm]
    _ = μ (⋃ a : A, Q a.1) := ((measure_iUnion hdisj' fun a => hm a.1).trans (tsum_fintype _)).symm
    _ ≤ μ E := measure_mono hsub

section LevelSet

variable {m : ℕ} {d : Fin m → ℕ}

/-- An average of `1_U` over a set `S R` of measure one containing `U` is `|U|`; hence every
point of `S R`, `R ∈ F`, lies in `{M_F 1_U > λ}` when `λ < |U|`. -/
theorem lt_setAverageMaximal_of_subset {S : Rectangle d → Set (Point d)}
    {F : Set (Rectangle d)} {U : Set (Point d)} (hU : MeasurableSet U) {R : Rectangle d}
    (hR : R ∈ F) (hvol : volume (S R) = 1) (hUS : U ⊆ S R) {lam : ℝ}
    (hlam : ENNReal.ofReal lam < volume U) {x : Point d} (hx : x ∈ S R) :
    ENNReal.ofReal lam <
      Endpoint.Specification.setAverageMaximal volume S F (U.indicator fun _ => (1 : ℝ)) x := by
  refine hlam.trans_le (le_iSup₂_of_le R hR (le_iSup_of_le hx ?_))
  rw [hvol, div_one]
  have hfun : (fun y => ENNReal.ofReal |U.indicator (fun _ => (1 : ℝ)) y|) = U.indicator 1 := by
    funext y
    by_cases hy : y ∈ U <;> simp [hy]
  rw [hfun, lintegral_indicator_one hU, Measure.restrict_apply hU, Set.inter_eq_left.2 hUS]

/-- The logarithmic integral of an indicator:
`∫ (|1_U|/λ) [log(e + |1_U|/λ)]^α = (1/λ) [log(e + 1/λ)]^α |U|`. -/
theorem lintegral_logPowerOrlicz_indicator {U : Set (Point d)} (hU : MeasurableSet U)
    (α lam : ℝ) :
    ∫⁻ x, ENNReal.ofReal (FixedFamily.logPowerOrlicz α (|U.indicator (fun _ => (1 : ℝ)) x| / lam)) =
      ENNReal.ofReal (FixedFamily.logPowerOrlicz α (1 / lam)) * volume U := by
  have h : (fun x => ENNReal.ofReal
      (FixedFamily.logPowerOrlicz α (|U.indicator (fun _ => (1 : ℝ)) x| / lam))) =
      U.indicator fun _ => ENNReal.ofReal (FixedFamily.logPowerOrlicz α (1 / lam)) := by
    funext x
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx, FixedFamily.logPowerOrlicz]
  rw [h, lintegral_indicator_const hU]

end LevelSet

/-! ### The level-set bound and the endpoint power -/

section EndpointPower

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- **The level set**. Let `F` contain every rectangle `I = originBox x` with
`∑ᵢ dᵢ xᵢ = 0`, and let `S I` have measure one and contain the open box `∏ (0, 2^{xᵢ})`. For
`f = 1_{B_J}` and `λ = |B_J|/2`, the set `{M_F f > λ}` contains the disjoint corners `C_a`,
`∑ aᵢ = mJ`, so its measure is at least `2^{-d} C(mJ + m - 1, m - 1)`. -/
theorem volumeOne_levelSet_lower_blocks (hd : ∀ i, 0 < d i) {D : ℕ} (hD : 0 < D)
    (hdD : ∀ i, d i ∣ D) {S : Rectangle d → Set (Point d)} {F : Set (Rectangle d)}
    (hF : ∀ x : Fin (n + 1) → ℤ, ∑ i, (d i : ℤ) * x i = 0 →
      originBox x ∈ F ∧ volume (S (originBox x)) = 1 ∧ originOpenBox (d := d) x ⊆ S (originBox x))
    (J : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ)) * ((n + 1) * J + n).choose n) ≤
      volume {y | ENNReal.ofReal ((2 : ℝ) ^ (∑ i, (d i : ℤ) * smallExp D d J i) / 2) <
        Endpoint.Specification.setAverageMaximal volume S F
          ((originOpenBox (smallExp D d J)).indicator fun _ => (1 : ℝ)) y} := by
  have hlam : ENNReal.ofReal ((2 : ℝ) ^ (∑ i, (d i : ℤ) * smallExp D d J i) / 2) <
      volume (originOpenBox (d := d) (smallExp D d J)) := by
    rw [volume_originOpenBox, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have : (0 : ℝ) < 2 ^ (∑ i, (d i : ℤ) * smallExp D d J i) := by positivity
    linarith
  refine le_measure_of_disjoint_family volume ((n + 1) * J)
    (fun a => upperCornerBox (d := d) (volumeOneExp D d J a))
    (fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ioo) ?_ (by positivity) ?_ ?_
  · intro a b hab
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
    rcases lt_or_gt_of_ne hi with h | h
    · exact disjoint_upperCornerBox hd (volumeOneExp_succ_le hd hD hdD J h)
    · exact (disjoint_upperCornerBox hd (volumeOneExp_succ_le hd hD hdD J h)).symm
  · intro a ha
    rw [volume_upperCornerBox, sum_mul_sub_one, sum_volumeOneExp hdD ha, zero_sub]
  · intro a ha y hy
    obtain ⟨hmem, hvol, hsub⟩ := hF _ (sum_volumeOneExp hdD ha)
    exact lt_setAverageMaximal_of_subset (measurableSet_originOpenBox _) hmem hvol
      ((originOpenBox_mono fun i => smallExp_le_volumeOneExp D J a i).trans hsub) hlam
      (hsub (upperCornerBox_subset _ hy))

/-- `log(e + 2^N) ≤ N + 2`, using `e < 3` and `log 2 < 1`. -/
theorem log_exp_add_two_pow_le_add_two (N : ℕ) :
    Real.log (Real.exp 1 + 2 ^ N) ≤ N + 2 := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h1 : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ one_le_two
  have h2 : Real.exp 1 + 2 ^ N ≤ 2 ^ (N + 2) := by
    rw [pow_add]
    norm_num
    linarith
  calc Real.log (Real.exp 1 + 2 ^ N) ≤ Real.log (2 ^ (N + 2)) :=
        Real.log_le_log (by positivity) h2
    _ = ((N + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ ((N + 2 : ℕ) : ℝ) * 1 := by
        gcongr
        have := Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)
        linarith
    _ = N + 2 := by push_cast; ring

/-- **Letting `J → ∞`**. If `c > 0`, `1 ≤ L(J) ≤ A J` and
`c C(mJ + m - 1, m - 1) ≤ K L(J)^α` for all `J ≥ 1`, then `α ≥ m - 1 = n`: the left side is at
least `c J^n / n!`, the right side at most `K A^β J^β` with `β = max α 0`. -/
theorem le_of_choose_le_rpow (hn : 1 ≤ n) {c K α A : ℝ} (hc : 0 < c) (L : ℕ → ℝ)
    (hL1 : ∀ J : ℕ, 1 ≤ J → 1 ≤ L J) (hLA : ∀ J : ℕ, 1 ≤ J → L J ≤ A * J)
    (h : ∀ J : ℕ, 1 ≤ J → c * (((n + 1) * J + n).choose n : ℝ) ≤ K * L J ^ α) :
    (n : ℝ) ≤ α := by
  by_contra hα
  replace hα := not_le.1 hα
  set β := max α 0 with hβ
  have hβ0 : 0 ≤ β := le_max_right _ _
  have hαβ : α ≤ β := le_max_left _ _
  have hβn : β < n := max_lt hα (by exact_mod_cast hn)
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hA : 1 ≤ A := by
    have h1 := hL1 1 le_rfl
    have h2 := hLA 1 le_rfl
    rw [Nat.cast_one, mul_one] at h2
    linarith
  have hK : 0 < K := by
    by_contra hK
    replace hK := not_lt.1 hK
    have h1 := h 1 le_rfl
    have hpos : 0 < c * (((n + 1) * 1 + n).choose n : ℝ) :=
      mul_pos hc (by exact_mod_cast Nat.choose_pos (by omega))
    have hnn : 0 ≤ L 1 ^ α := Real.rpow_nonneg (zero_le_one.trans (hL1 1 le_rfl)) _
    nlinarith
  have key : ∀ J : ℕ, 1 ≤ J → (J : ℝ) ^ ((n : ℝ) - β) ≤ K * A ^ β * n.factorial / c := by
    intro J hJ
    have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hJ0 : (0 : ℝ) < J := by linarith
    have hL1' := hL1 J hJ
    have hL2 := hLA J hJ
    have hch : (J : ℝ) ^ n / n.factorial ≤ (((n + 1) * J + n).choose n : ℝ) := by
      have hc' := Nat.pow_le_choose (α := ℝ) n ((n + 1) * J + n)
      have hsub : (n + 1) * J + n + 1 - n = (n + 1) * J + 1 :=
        Nat.sub_eq_of_eq_add (by ring)
      rw [hsub] at hc'
      refine le_trans ?_ hc'
      gcongr
      nlinarith
    have hLpow : L J ^ α ≤ A ^ β * (J : ℝ) ^ β :=
      calc L J ^ α ≤ L J ^ β := Real.rpow_le_rpow_of_exponent_le hL1' hαβ
        _ ≤ (A * J) ^ β := Real.rpow_le_rpow (by linarith) hL2 hβ0
        _ = A ^ β * (J : ℝ) ^ β := Real.mul_rpow (by linarith) hJ0.le
    have h2 : c * ((J : ℝ) ^ n / n.factorial) ≤ K * (A ^ β * (J : ℝ) ^ β) :=
      (mul_le_mul_of_nonneg_left hch hc.le).trans
        ((h J hJ).trans (mul_le_mul_of_nonneg_left hLpow hK.le))
    rw [← mul_div_assoc, div_le_iff₀ hfact] at h2
    rw [Real.rpow_sub hJ0, Real.rpow_natCast,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hJ0 _) hc]
    calc (J : ℝ) ^ n * c = c * (J : ℝ) ^ n := mul_comm _ _
      _ ≤ K * (A ^ β * (J : ℝ) ^ β) * n.factorial := h2
      _ = K * A ^ β * n.factorial * (J : ℝ) ^ β := by ring
  have hT := (tendsto_rpow_atTop (sub_pos.2 hβn)).comp tendsto_natCast_atTop_atTop
  obtain ⟨J, hJ1, hJ2⟩ := ((hT.eventually_gt_atTop
    (K * A ^ β * n.factorial / c)).and (Filter.eventually_ge_atTop 1)).exists
  exact absurd (key J hJ2) (not_le.2 hJ1)

/-- **The endpoint power of the volume-one rectangles**. Under the hypotheses of
`volumeOne_levelSet_lower_blocks`, an endpoint estimate for `M_F` with power `α` forces
`α ≥ m - 1 = n`. -/
theorem le_of_volumeOne_endpointEstimate (hn : 1 ≤ n) (hd : ∀ i, 0 < d i) {D : ℕ} (hD : 0 < D)
    (hdD : ∀ i, d i ∣ D) {S : Rectangle d → Set (Point d)} {F : Set (Rectangle d)}
    (hF : ∀ x : Fin (n + 1) → ℤ, ∑ i, (d i : ℤ) * x i = 0 →
      originBox x ∈ F ∧ volume (S (originBox x)) = 1 ∧ originOpenBox (d := d) x ⊆ S (originBox x))
    {α C : ℝ} (hE : FixedFamily.EndpointEstimate volume S F α C) : (n : ℝ) ≤ α := by
  refine le_of_choose_le_rpow hn (c := (2 : ℝ) ^ (-((∑ i, d i : ℕ) : ℤ))) (K := max C 0 * 2)
    (A := (((n + 1) * D + 3 : ℕ) : ℝ)) (by positivity)
    (fun J => Real.log (Real.exp 1 + 2 ^ ((n + 1) * D * J + 1)))
    (fun J _ => Signed.one_le_log_exp_add (by positivity)) (fun J hJ => ?_) (fun J hJ => ?_)
  · -- `log(e + 2^{mDJ+1}) ≤ mDJ + 3 ≤ (mD + 3) J`
    refine (log_exp_add_two_pow_le_add_two _).trans ?_
    have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    push_cast
    nlinarith
  · set N : ℕ := (n + 1) * D * J with hN
    set u : ℝ := (2 : ℝ) ^ (∑ i, (d i : ℤ) * smallExp D d J i) with hu
    have hu' : u = ((2 : ℝ) ^ N)⁻¹ := by rw [hu, sum_smallExp hdD, zpow_neg, zpow_natCast]
    have hupos : 0 < u := by rw [hu]; positivity
    have hinv : 1 / (u / 2) = (2 : ℝ) ^ (N + 1) := by
      rw [hu', pow_succ]
      field_simp
    have hmul : (2 : ℝ) ^ (N + 1) * u = 2 := by
      rw [hu', pow_succ]
      field_simp
    have hL0 : 0 ≤ Real.log (Real.exp 1 + 2 ^ (N + 1)) ^ α :=
      Real.rpow_nonneg (zero_le_one.trans (Signed.one_le_log_exp_add (by positivity))) _
    have hval : ENNReal.ofReal (FixedFamily.logPowerOrlicz α (1 / (u / 2))) * ENNReal.ofReal u =
        ENNReal.ofReal (2 * Real.log (Real.exp 1 + 2 ^ (N + 1)) ^ α) := by
      rw [FixedFamily.logPowerOrlicz, hinv,
        ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg zero_le_two (N + 1)) hL0)]
      congr 1
      calc (2 : ℝ) ^ (N + 1) * Real.log (Real.exp 1 + 2 ^ (N + 1)) ^ α * u
          = ((2 : ℝ) ^ (N + 1) * u) * Real.log (Real.exp 1 + 2 ^ (N + 1)) ^ α := by ring
        _ = 2 * Real.log (Real.exp 1 + 2 ^ (N + 1)) ^ α := by rw [hmul]
    have h1 := (volumeOne_levelSet_lower_blocks hd hD hdD hF J).trans
      (hE _ ((locallyIntegrable_const 1).indicator (measurableSet_originOpenBox _)) (u / 2)
        (half_pos hupos))
    rw [lintegral_logPowerOrlicz_indicator (measurableSet_originOpenBox _),
      volume_originOpenBox, ← hu, hval] at h1
    exact (Signed.le_max_mul_of_ofReal_le (mul_nonneg zero_le_two hL0) h1).trans_eq (by ring)

end EndpointPower

/-! ### The three applications -/

section Applications

variable {m : ℕ} {d : Fin m → ℕ}

/-- The least common multiple `D` of the block dimensions is positive and divisible by each
`dᵢ`. -/
theorem lcm_blockDims_pos (hd : ∀ i, 0 < d i) : 0 < (Finset.univ : Finset (Fin m)).lcm d := by
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [Finset.lcm_eq_zero_iff] at h
  obtain ⟨i, -, hi⟩ := h
  exact (hd i).ne' hi

theorem dvd_lcm_blockDims (i : Fin m) : d i ∣ (Finset.univ : Finset (Fin m)).lcm d :=
  Finset.dvd_lcm (Finset.mem_univ i)

/-- The rectangles `I_a` are volume-one rectangles of the standard grid, and the open box
`∏ (0, 2^{xᵢ})` lies in `rectangle I_a`. -/
theorem volumeOneRectangles_hyp {n : ℕ} {d : Fin (n + 1) → ℕ} (x : Fin (n + 1) → ℤ)
    (hx : ∑ i, (d i : ℤ) * x i = 0) :
    originBox x ∈ volumeOneRectangles (standardGrid d) ∧
      volume (rectangle (originBox (d := d) x)) = 1 ∧
      originOpenBox (d := d) x ⊆ rectangle (originBox x) := by
  have hv : volume (rectangle (originBox (d := d) x)) = 1 := by
    rw [volume_rectangle_originBox, hx, zpow_zero, ENNReal.ofReal_one]
  exact ⟨⟨originBox_mem_gridRectangles x, hv⟩, hv, originOpenBox_subset_rectangle x⟩

/-- The volume-one rectangle example, dyadic form, for arbitrary block dimensions: an endpoint estimate
with power `α` for the volume-one rectangles of the standard grid forces `α ≥ m - 1`. -/
theorem le_of_endpointEstimate_volumeOneRectangles {n : ℕ} {d : Fin (n + 1) → ℕ} (hn : 1 ≤ n)
    (hd : ∀ i, 0 < d i) {α C : ℝ}
    (hE : FixedFamily.EndpointEstimate volume rectangle (volumeOneRectangles (standardGrid d)) α C) :
    (n : ℝ) ≤ α :=
  le_of_volumeOne_endpointEstimate hn hd (lcm_blockDims_pos hd) dvd_lcm_blockDims
    (fun x hx => volumeOneRectangles_hyp x hx) hE

/-- **The volume-one lower bound** (the volume-one rectangle example): the volume-one
rectangles of the standard grid are weakly incomparable, and every admissible Lebesgue endpoint
power for them is at least `m - 1`. -/
theorem volumeOneDyadicLower : VolumeOneDyadicLower := by
  intro m d hm hd
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨Endpoint.weaklyIncomparable_of_incomparable (by omega)
    (incomparable_volumeOneRectangles (standardGrid d)), fun α C _ hE => ?_⟩
  have h := le_of_endpointEstimate_volumeOneRectangles (by omega) hd hE
  push_cast
  linarith

/-- **Maximal estimates under weak incomparability with signs** (the maximal estimates under weak incomparability with signs,
the maximal estimates for signed dyadic families): parts (1) and (2) are `lebesgueSignedDyadicStrongEstimate` and `lebesgueSignedDyadicEndpoint`, part (3)
is the volume-one lower bound `volumeOneDyadicLower`. -/
theorem lebesgueSignedDyadicEstimatesAndObstruction : LebesgueSignedDyadicEstimatesAndObstruction := lebesgueSignedDyadicEstimates_of_volumeOneObstruction volumeOneDyadicLower

/-- **No endpoint power below `m - 1` for incomparable families of the standard grid**
(the volume-one rectangle example), in the form of the first part of `LebesgueLowerBounds` for the class
of incomparable families: the volume-one rectangles of the standard grid are incomparable. -/
theorem volumeOneEndpointLowerStd (d : Fin m → ℕ) (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) :
    ∀ α' : ℝ, 0 ≤ α' → α' < (m : ℝ) - 1 → ¬ ∃ C : ℝ, ∀ E : Set (Rectangle d),
      E ⊆ gridRectangles (standardGrid d) → Incomparable E → EndpointBound volume E α' C := by
  rintro α' - hα ⟨C, hC⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hE : FixedFamily.EndpointEstimate volume rectangle
      (volumeOneRectangles (standardGrid d)) α' C :=
    hC _ (fun R hR => hR.1) (incomparable_volumeOneRectangles (standardGrid d))
  have h := le_of_endpointEstimate_volumeOneRectangles (by omega) hd hE
  push_cast at hα
  linarith

/-- The rectangle `I_a = originBox x`, `∑ᵢ dᵢ xᵢ = 0`, belongs to `𝓡_φ` for
`φ(s) = (∏_{i<m} sᵢ^{dᵢ})^{-1/d_m}`: its last side is
`2^{x_m} = (2^{∑_{i<m} dᵢ xᵢ})^{-1/d_m}`, since `∑_{i<m} dᵢ xᵢ = -d_m x_m`. -/
theorem originBox_mem_zygmundRectangles {n : ℕ} {d : Fin (n + 1) → ℕ} (hd : ∀ i, 0 < d i)
    {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)}
    (hphi : ∀ s, (phi s : ℝ) =
      (∏ i, (s i : ℝ) ^ (d i.castSucc : ℝ)) ^ (-(d (Fin.last n) : ℝ)⁻¹))
    {x : Fin (n + 1) → ℤ} (hx : ∑ i, (d i : ℤ) * x i = 0) :
    originBox x ∈ zygmundRectangles d phi := by
  refine ⟨fun j => ⟨(2 : ℝ) ^ x j.castSucc, Set.mem_Ioi.2 (by positivity)⟩, fun i j => ?_⟩
  simp only [originBox, sub_zero]
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc]
  · simp only [Fin.snoc_last]
    rw [hphi]
    have hterm : ∀ i : Fin n, ((2 : ℝ) ^ x i.castSucc) ^ (d i.castSucc : ℝ) =
        (2 : ℝ) ^ ((((d i.castSucc : ℤ) * x i.castSucc : ℤ)) : ℝ) := fun i => by
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    rw [Finset.prod_congr rfl fun i _ => hterm i, ← Real.rpow_sum_of_pos two_pos,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast]
    congr 1
    rw [Fin.sum_univ_castSucc] at hx
    have hs : ((∑ i : Fin n, (d i.castSucc : ℤ) * x i.castSucc : ℤ) : ℝ) =
        -((d (Fin.last n) : ℝ) * x (Fin.last n)) := by
      rw [show ∑ i : Fin n, (d i.castSucc : ℤ) * x i.castSucc =
        -((d (Fin.last n) : ℤ) * x (Fin.last n)) by linarith]
      push_cast
      ring
    push_cast at hs ⊢
    rw [hs]
    have hdl : (d (Fin.last n) : ℝ) ≠ 0 := by exact_mod_cast (hd _).ne'
    field_simp

/-- **The volume-one family in `𝓡_φ`** (the Zygmund estimates for separately monotone maps (3), end of the proof of
the strong estimate for separately monotone maps): `𝓡_φ` contains the interiors of the rectangles `I_a`, so
every admissible Lebesgue endpoint power is at least `m - 1`. -/
theorem volumeOneZygmundLower : VolumeOneZygmundLower := by
  intro n hn d hd phi hphi α C _ hE
  have hn1 : 1 ≤ n := by omega
  refine le_of_volumeOne_endpointEstimate hn1 hd (lcm_blockDims_pos hd) dvd_lcm_blockDims
    (S := Continuous.openRectangle) (F := zygmundRectangles d phi) (fun x hx => ?_) hE
  refine ⟨originBox_mem_zygmundRectangles hd hphi hx, ?_, (openRectangle_originBox x).symm.le⟩
  rw [openRectangle_originBox, volume_originOpenBox, hx, zpow_zero, ENNReal.ofReal_one]

/-- **Zygmund conjecture with separately monotone `φ`**, given
the endpoint power `m - 1` for nonincreasing `φ` (`AntitoneZygmundEndpoint`); the volume-one
family is `volumeOneZygmundLower`. -/
theorem lebesgueSeparateMonotonicityBounds_of_antitone (hAE : AntitoneZygmundEndpoint) : LebesgueSeparateMonotonicityBounds :=
  lebesgueSeparateMonotonicityBounds_of_antitone_volumeOne hAE volumeOneZygmundLower

end Applications

end VolumeOneLower

/-! ## Sharpness of the table -/

/-- The volume-one lower bound (the volume-one rectangle example) in the form used by the table:
for `m ≥ 2` and arbitrary block dimensions, an endpoint estimate with power `α` for the
volume-one rectangles of the standard grid forces `α ≥ m - 1`. -/
theorem volumeOneEndpointLowerStd_holds : VolumeOneEndpointLowerStd := by
  intro m d hm hd α C _ hE
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h := le_of_endpointEstimate_volumeOneRectangles (by omega) hd hE
  push_cast
  linarith

/-- The lower bounds for the dyadic classes given Rey’s two-parameter sparse example.
-/
theorem dyadicClassesSharpness_of_rey (hRey : ReyTwoParameterExponentialLowerStd) :
    DyadicClassesSharpness :=
  dyadicClassesSharpness_of_volumeOne volumeOneEndpointLowerStd_holds hRey

end

end Zygmund.DyadicFamilies.HalfOpen
