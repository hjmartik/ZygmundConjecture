module

public import Zygmund.Continuous.Soria
public import Zygmund.FixedFamily.Forward
public import Zygmund.FixedFamily.Coefficients
public import Zygmund.DyadicFamilies.Containment
public import Zygmund.Counting.FiniteFamilies.Definitions
public import Zygmund.Counting.FiniteFamilies.FixedFamily
public import Zygmund.Continuous.GridTransport

/-!
# The fixed-family estimates for open rectangle families, and the Soria consequences

The continuous estimates for families with two distinguished side lengths and for monomial
families use the fixed-family estimates for open rectangles.
In `Zygmund.Continuous.PrescribedCover` they appear as the hypotheses `OpenEndpointImpliesStrong`, `OpenStrongImpliesSparseOverlap`, `OpenExponentialOverlapImpliesMoments` and
`OpenOverlapImpliesStrong`. The fixed-family estimates are proved in `Zygmund.DyadicFamilies.FixedFamily` for an
arbitrary realization `S : Rectangle d → Set (Point d)` of the family; here `S = openRectangle`.

The first part identifies the two formulations:

* `EndpointBound` and `StrongBound` of the continuous estimates are `FixedFamily.EndpointEstimate` and
  `FixedFamily.StrongEstimate` with the same constants (both use the zero average over null
  rectangles of `setAverageMaximal`, and the same real logarithmic power).
* `OpenSparse`, `openOverlap` and `openShadow` are `SetSparse`, `setOverlap` and `setShadow`
  for `S = openRectangle`; `ExponentialOverlap` on all finite sparse subfamilies is
  `SparseExponentialEstimate`, and the moment bounds are `SparseMomentEstimate`.
* Open rectangles are open and bounded, hence measurable and of finite measure for a locally
  finite measure, and families of open sets are exhausted by finite subfamilies
  (`FixedFamily.openFiniteExhaustion`, the countable subcover at every rational level).

The endpoint estimate gives the strong bound, and the strong bound gives sparse overlap.
Exponential integrability gives moments in `openExponentialOverlapImpliesMoments`.
The converse maximal estimate follows in `openOverlapImpliesStrong`.

The second part removes these premises from the Soria consequences of the continuous estimates: the derived
endpoint lower bound `α ≥ 1` (`nonlinearSoriaEndpointLower`), the sparse exponential estimate
with power `1/2` (`nonlinearSoriaSparse_of_coupled`) and its sharpness for Lebesgue measure
(`nonlinearSoriaSparseSharp_of_coupled`). The last two still assume `CoupledShiftedGridEstimates`.

-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.DyadicFamilies.Continuous

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification Zygmund.Weighted

/-! ## Fixed-family estimates for open rectangle families -/

section FixedFamilyOpen

variable {m : ℕ} {d : Fin m → ℕ}

/-! ### Continuous endpoint and strong estimates -/

/-- The logarithmic endpoint estimate of the continuous estimates is the fixed-family endpoint
estimate, with the same power and constant. -/
theorem endpointBound_iff_endpointEstimate (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (α C : ℝ) :
    EndpointBound μ S G α C ↔ FixedFamily.EndpointEstimate μ S G α C :=
  Iff.rfl

/-- The strong estimate with power growth in `p′` of the continuous estimates is the fixed-family strong estimate,
with the same power and constant. -/
theorem strongBound_iff_strongEstimate (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (β C : ℝ) :
    StrongBound μ S G β C ↔ FixedFamily.StrongEstimate μ S G β C :=
  Iff.rfl

/-- The `L²(μ)` bound `‖M_{G,μ} f‖₂ ≤ K ‖f‖₂` of `OpenOverlapImpliesStrong` is the fixed-family
norm inequality at `p = 2`. -/
theorem strongBound_two_iff (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (G : Set (Rectangle d)) (K : ℝ) :
    FixedFamily.StrongBound μ S G 2 K ↔
      ∀ f : Point d → ℝ, AEMeasurable f μ →
        eLpNorm (setAverageMaximal μ S G f) 2 μ ≤ ENNReal.ofReal K * eLpNorm f 2 μ := by
  simp only [FixedFamily.StrongBound, ENNReal.ofReal_ofNat]

/-! ### Shadows, overlaps and sparseness of open rectangles -/

/-- The shadow of a family of open rectangles. -/
theorem openShadow_eq_setShadow (G : Set (Rectangle d)) :
    openShadow G = FixedFamily.setShadow openRectangle G :=
  biUnion_eq_iUnion G fun R _ => openRectangle R

/-- The overlap of a family of open rectangles. -/
theorem openOverlap_eq_setOverlap (G : Set (Rectangle d)) :
    openOverlap G = FixedFamily.setOverlap openRectangle G :=
  rfl

/-- Sparseness of a family of open rectangles. -/
theorem openSparse_iff_setSparse (μ : Measure (Point d)) (eta : ℝ) (G : Set (Rectangle d)) :
    OpenSparse μ eta G ↔ FixedFamily.SetSparse μ openRectangle eta G :=
  Iff.rfl

/-- The exponential overlap estimate for one family of open rectangles. -/
theorem exponentialOverlap_iff (μ : Measure (Point d)) (G : Set (Rectangle d))
    (γ c C eta : ℝ) :
    ExponentialOverlap μ G γ c C eta ↔
      ∫⁻ x in FixedFamily.setShadow openRectangle G,
          exp (ENNReal.ofReal c *
            (ENNReal.ofReal eta * FixedFamily.setOverlap openRectangle G x) ^ (1 / γ)) ∂μ ≤
        ENNReal.ofReal C * μ (FixedFamily.setShadow openRectangle G) := by
  rw [ExponentialOverlap, openShadow_eq_setShadow, openOverlap_eq_setOverlap]

/-- The exponential overlap estimate on every finite `η`-sparse subfamily of `E` is the
fixed-family sparse exponential estimate for `S = openRectangle`. -/
theorem sparseExponentialEstimate_iff (μ : Measure (Point d)) (E : Set (Rectangle d))
    (eta γ c C : ℝ) :
    FixedFamily.SparseExponentialEstimate μ openRectangle E eta γ c C ↔
      ∀ H ⊆ E, H.Finite → OpenSparse μ eta H → ExponentialOverlap μ H γ c C eta := by
  constructor
  · intro h H hH hfin hsp
    exact (exponentialOverlap_iff μ H γ c C eta).2 (h H hH hfin hsp)
  · intro h H hH hfin hsp
    exact (exponentialOverlap_iff μ H γ c C eta).1 (h H hH hfin hsp)

/-- The sparse moment bounds `‖η h_H‖_{L^q(μ)} ≤ B q^β μ(sh H)^{1/q}`, `q ≥ 2`, on every
finite `η`-sparse subfamily of `E` are the fixed-family sparse moment estimate for
`S = openRectangle`. -/
theorem sparseMomentEstimate_iff (μ : Measure (Point d)) (E : Set (Rectangle d))
    (eta β B : ℝ) :
    FixedFamily.SparseMomentEstimate μ openRectangle E eta β B ↔
      ∀ H ⊆ E, H.Finite → OpenSparse μ eta H → ∀ q : ℝ, 2 ≤ q →
        eLpNorm (fun x => ENNReal.ofReal eta * openOverlap H x) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (B * q ^ β) * μ (openShadow H) ^ (1 / q) := by
  constructor
  · intro h H hH hfin hsp q hq
    rw [openShadow_eq_setShadow]
    exact h H hH hfin hsp q hq
  · intro h H hH hfin hsp q hq
    rw [← openShadow_eq_setShadow]
    exact h H hH hfin hsp q hq

/-! ### Measurability, finite measure and finite exhaustion -/

/-- An open rectangle is an open set. -/
theorem isOpen_openRectangle (R : Rectangle d) : IsOpen (openRectangle R) := by
  rw [openRectangle_eq_interior]
  exact isOpen_interior

/-- An open rectangle lies in a compact coordinate box, so it has finite measure for a locally
finite measure. -/
theorem measure_openRectangle_ne_top (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (R : Rectangle d) : μ (openRectangle R) ≠ ⊤ := by
  rw [openRectangle_eq_interior]
  exact ((measure_mono (interior_subset.trans (FixedFamily.rectangle_subset_Icc R))).trans_lt
    isCompact_Icc.measure_lt_top).ne

/-- The members of a family of open rectangles are measurable sets of finite measure, the
standing data of the fixed-family estimates statements. -/
theorem openRectangle_measurable_finite (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
    (G : Set (Rectangle d)) :
    ∀ R ∈ G, MeasurableSet (openRectangle R) ∧ μ (openRectangle R) ≠ ⊤ :=
  fun R _ => ⟨measurableSet_openRectangle R, measure_openRectangle_ne_top μ R⟩

/-- The maximal function of a family of open rectangles is, almost everywhere, the supremum
of those of an increasing sequence of finite subfamilies (the countable subcover at every
rational level, `FixedFamily.openFiniteExhaustion`). -/
theorem finiteExhaustion_openRectangle (μ : Measure (Point d)) (G : Set (Rectangle d)) :
    FixedFamily.FiniteExhaustion μ openRectangle G :=
  FixedFamily.openFiniteExhaustion m d μ openRectangle G fun R _ => isOpen_openRectangle R

end FixedFamilyOpen

/-! ### The passage from the endpoint to strong L^p for open rectangle families -/

/-- The passage from the endpoint to strong L^p for open rectangle families: `FixedFamily.fixedEndpointStrong`
with `S = openRectangle`. The constant `C'` depends only on `α` and `C`, and is chosen before
the measure and the family. -/
theorem openEndpointImpliesStrong {m : ℕ} (d : Fin m → ℕ) : OpenEndpointImpliesStrong d := by
  intro α C hα
  obtain ⟨C', hC'⟩ := FixedFamily.fixedEndpointStrong α C hα
  refine ⟨C', fun μ hμ G hE => ?_⟩
  have := hμ
  exact hC' m d μ openRectangle G hμ (openRectangle_measurable_finite μ G)
    (finiteExhaustion_openRectangle μ G) hE

/-! ### The passage from strong L^p to sparse overlap for open rectangle families -/

/-- The passage from strong L^p to sparse overlap, forward direction, for open rectangle families: the strong
estimate gives the sparse moments `‖η h_H‖_q ≤ B q^β μ(sh H)^{1/q}`
(`FixedFamily.fixedStrongOverlap`), and these give the exponential estimate
(`FixedFamily.sparseMomentsExponential`). The constants `c, C` depend only on `β` and `B`. -/
theorem openStrongImpliesSparseOverlap {m : ℕ} (d : Fin m → ℕ) : OpenStrongImpliesSparseOverlap d := by
  intro β B hβ
  obtain ⟨c, C, hc, hcC⟩ := FixedFamily.sparseMomentsExponential β B hβ
  refine ⟨c, C, hc, fun μ hμ G hS H hH hfin eta heta heta1 hsp => ?_⟩
  have := hμ
  have hmom : FixedFamily.SparseMomentEstimate μ openRectangle G eta β B :=
    FixedFamily.fixedStrongOverlap β B hβ m d μ openRectangle G hμ
      (openRectangle_measurable_finite μ G) (finiteExhaustion_openRectangle μ G) hS eta heta
      heta1
  exact (sparseExponentialEstimate_iff μ G eta β c C).1
    (hcC m d μ openRectangle G (openRectangle_measurable_finite μ G) eta heta hmom) H hH hfin hsp

/-- Exponential integrability gives moment bounds for one finite family `H` of open
rectangles: `∫_{sh H} exp(c (η h_H)^{1/γ}) dμ ≤ C μ(sh H)` gives
`‖η h_H‖_{L^q(μ)} ≤ B q^γ μ(sh H)^{1/q}` for `q ≥ 2`, with `B` depending only on `γ, c, C`.
As in `FixedFamily.sparseExponentialMoments`, the inequality `u^{γq} ≤ (γq/e)^{γq} e^u`
(`FixedFamily.exists_eLpNorm_le_of_lintegral_exp_le`) is applied to `η h_H` for `μ` restricted
to the shadow, and the overlap vanishes off the shadow. -/
theorem openExponentialOverlapImpliesMoments {m : ℕ} (d : Fin m → ℕ) : OpenExponentialOverlapImpliesMoments d := by
  intro γ c C hγ hc
  obtain ⟨B, hB⟩ := FixedFamily.exists_eLpNorm_le_of_lintegral_exp_le.{0} hγ hc C
  refine ⟨B, fun μ hμ H hfin eta _ _ hexp q hq => ?_⟩
  have hH : Measurable fun x => ENNReal.ofReal eta * openOverlap H x :=
    (FixedFamily.measurable_setOverlap hfin fun R _ => measurableSet_openRectangle R).const_mul _
  have huniv : (μ.restrict (openShadow H)) univ = μ (openShadow H) :=
    Measure.restrict_apply_univ _
  have h := hB (μ.restrict (openShadow H)) (fun x => ENNReal.ofReal eta * openOverlap H x)
    hH.aemeasurable (by rw [huniv]; exact hexp) q hq
  have hsupp : (Function.support fun x => ENNReal.ofReal eta * openOverlap H x) ⊆
      openShadow H := by
    intro x hx
    by_contra hxs
    rw [openShadow_eq_setShadow] at hxs
    exact hx (by simp only [openOverlap_eq_setOverlap,
      FixedFamily.setOverlap_eq_zero_of_notMem hxs, mul_zero])
  rw [huniv, eLpNorm_restrict_eq_of_support_subset hH.aestronglyMeasurable hsupp] at h
  exact h

/-! ### The passage from sparse overlap to strong L^p for open rectangle families -/

/-- The passage from sparse overlap to strong L^p for open rectangle families: `FixedFamily.fixedOverlapStrong`
with `S = openRectangle`. That statement takes a positive moment constant; the moment bound
with constant `B` implies the one with `max B 1 > 0`, so `C' = C(β, K) · max B 1`. -/
theorem openOverlapImpliesStrong {m : ℕ} (d : Fin m → ℕ) : OpenOverlapImpliesStrong d := by
  intro β B K hβ
  obtain ⟨C, hC⟩ := FixedFamily.fixedOverlapStrong β K hβ
  refine ⟨C * max B 1, fun μ hμ G hL2 hmom => ?_⟩
  have := hμ
  refine hC m d μ openRectangle G (max B 1) (lt_max_of_lt_right one_pos) hμ
    (openRectangle_measurable_finite μ G) (finiteExhaustion_openRectangle μ G)
    ((strongBound_two_iff μ openRectangle G K).2 hL2) ?_
  intro H hH hfin hsp q hq
  rw [← openShadow_eq_setShadow]
  refine (hmom H hH hfin hsp q hq).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)

/-! ## Sparse overlap for successive monotone families

The fixed-family estimates give the sparse overlap bound once the dyadic estimate is known. The
upper estimates assume `CoupledShiftedGridEstimates`, the dyadic Soria estimate
the endpoint with two distinguished coordinates on the shifted grids, as a hypothesis. -/

/-- For Lebesgue measure the two free scales force strong power at least `2`.
An endpoint estimate with power `α` implies a strong estimate with power
`α + 1`, so `α ≥ 1`.
-/
theorem nonlinearSoriaEndpointLower (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i)
    (phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) (α C : ℝ) (hα : 0 ≤ α)
    (hE : EndpointBound volume openRectangle (scaleRectangles (d := d) (soriaScales phi chi))
      α C) :
    1 ≤ α :=
  nonlinearSoriaEndpointLowerFromStrongGrowth d hd (openEndpointImpliesStrong d) phi chi α C hα hE

/-- Soria families, given the endpoint with two distinguished coordinates on the shifted grids: for every `s > 1`
and `A` there are `c > 0` and `C`, chosen before `φ, χ`, the weight and the subfamily, such
that every finite `η`-sparse subfamily `H` of the open family with sides
`(s, t, φ(s,t), χ(φ(s,t),t))` satisfies `∫_{sh H} exp(c (η h_H)^{1/2}) dμ ≤ C μ(sh H)` for
`dμ = ϱ dx`, `[ϱ]_{A_s} ≤ A`. Here `IsWeight ϱ` asks for an everywhere positive locally
integrable representative of the density. The constants `c, C` depend only on the constant `C₀` (through the strong constant of the endpoint with two distinguished side lengths). The only remaining premise
is `CoupledShiftedGridEstimates`.
-/
theorem nonlinearSoriaSparse_of_coupled (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i) (s A C₀ : ℝ)
    (hs : 1 < s) (hsup : CoupledShiftedGridEstimates d s A C₀) :
    ∃ c C : ℝ, 0 < c ∧ ∀ (phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)),
      Monotone phi → Monotone chi → ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ H ⊆ scaleRectangles (soriaScales phi chi), H.Finite → ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
        OpenSparse (weightedMeasure w) eta H →
        ExponentialOverlap (weightedMeasure w) H 2 c C eta :=
  nonlinearSoriaSparseFromDyadicBounds d hd s A C₀ hs hsup (openStrongImpliesSparseOverlap d)

/-- Soria families, given the endpoint with two distinguished coordinates on the shifted grids for the constant
weight bound `A = 1` (it supplies the `L²` bound for Lebesgue measure): for Lebesgue measure
and sparsity `1/2`, no exponential power `1/γ` with `γ < 2` holds with constants `c > 0`, `C`
on all finite sparse subfamilies of a nonlinear Soria family. The only remaining premise is
`CoupledShiftedGridEstimates`. -/
theorem nonlinearSoriaSparseSharp_of_coupled (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i) (s C₀ : ℝ)
    (hs : 1 < s) (hsup : CoupledShiftedGridEstimates d s 1 C₀)
    (phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) (hphi : Monotone phi)
    (hchi : Monotone chi) (γ c C : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hc : 0 < c) :
    ¬ ∀ H ⊆ scaleRectangles (d := d) (soriaScales phi chi), H.Finite →
        OpenSparse volume (1 / 2) H →
        ExponentialOverlap volume H γ c C (1 / 2) :=
  nonlinearSoriaSparseSharpFromStrongGrowth d hd s C₀ hs hsup (openExponentialOverlapImpliesMoments d)
    (openOverlapImpliesStrong d) phi chi hphi hchi γ c C hγ hγ2 hc

/-! ## The rectangle-level counts consumed by the endpoint with two distinguished coordinates

The counting principle bounds the maximal operator on a coupled weakly incomparable
family `E` in terms of the two label counts below. At a common point, the cubes in
each coordinate are nested, so a strict inequality between their monotone labels
forces strict inclusion of the cubes. -/

/-- The label counts of coupled weakly incomparable dyadic families (the incomparable vectors with two distinguished coordinates and
the label count under exclusions on every set of k + 1 coordinates with `k = 2`, `m = 4`): for every product of dyadic grids and every
coupled weakly incomparable family `E` of its rectangles,
`W_E(T) ≤ 2T + 1 + T √(2T + 1)` and `N_E(T) ≤ 1 + 4T + 6T²` for every integer `T ≥ 0`. -/
@[expose] def CoupledRectangleCounts (d : Fin 4 → ℕ) : Prop :=
  (∀ i, 0 < d i) → ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)),
    E ⊆ gridRectangles D → _root_.Zygmund.DyadicFamilies.CoupledWeaklyIncomparable E → ∀ T : ℕ,
      (LabelCounting.widthCount E T : ℝ) ≤ 2 * T + 1 + T * Real.sqrt (2 * T + 1) ∧
        (LabelCounting.distinctCount E T : ℝ) ≤ 1 + 4 * T + 6 * (T : ℝ) ^ 2

/-- The width bound of the incomparable vectors with two distinguished coordinates in the form `B (T + 1)^{3/2}` of the counting principle for geometric maximal operators:
`2T + 1 + T √(2T + 1) ≤ 4 (T + 1)^{3/2}`, since `2T + 1 ≤ 2 (T + 1)`, `√(2T + 1) ≤ 2 √(T + 1)`
and `√(T + 1) ≥ 1`. -/
theorem coupledWidth_le_rpow (T : ℕ) :
    2 * (T : ℝ) + 1 + T * Real.sqrt (2 * T + 1) ≤ 4 * ((T : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hpow : ((T : ℝ) + 1) ^ ((3 : ℝ) / 2) = ((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by linarith), Real.rpow_one]
  have ha := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * T + 1 by linarith)
  have hb := Real.sq_sqrt (show (0 : ℝ) ≤ T + 1 by linarith)
  have ha0 := Real.sqrt_nonneg (2 * (T : ℝ) + 1)
  have hb0 := Real.sqrt_nonneg ((T : ℝ) + 1)
  have hb1 : 1 ≤ Real.sqrt ((T : ℝ) + 1) := by nlinarith
  have hab : Real.sqrt (2 * (T : ℝ) + 1) ≤ 2 * Real.sqrt ((T : ℝ) + 1) := by nlinarith
  rw [hpow]
  nlinarith [mul_le_mul_of_nonneg_left hab hT]

/-- The distinct-label bound `1 + 4T + 6T²` in the form `B (T + 1)^2` of the counting principle for geometric maximal operators. -/
theorem coupledDistinct_le_rpow (T : ℕ) :
    1 + 4 * (T : ℝ) + 6 * (T : ℝ) ^ 2 ≤ 6 * ((T : ℝ) + 1) ^ (2 : ℝ) := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  nlinarith

/-! ## The endpoint with two distinguished coordinates and the endpoint with two distinguished side lengths from the label counts

The two counts give `W_E(T) ≲ (T+1)^{3/2}` and
`N_E(T) ≲ (T+1)^2`, and the counting principle for geometric maximal operators gives the endpoint with power `3/2` and the strong
estimate with power `2`. Applied in the shifted grids `𝒟_τ`, after identifying the coupled class of
the continuous estimates with that of the dyadic containment conditions and the two boundary conventions, this is `CoupledShiftedGridEstimates`.
Every result below is conditional on `CoupledRectangleCounts`. -/

/-- The endpoint with two distinguished coordinates on the shifted grids, from the label counts: for `[ϱ]_{A_s} ≤ A`, one
constant `C₀`, depending only on `d, s, A`, serves every shift `τ`, every coupled weakly
incomparable family of `𝒟_τ` and every weight. -/
theorem coupledShiftedGridEstimates_of_counts (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i)
    (hcount : CoupledRectangleCounts d) (s A : ℝ) (hs : 1 < s) :
    ∃ C₀ : ℝ, CoupledShiftedGridEstimates d s A C₀ := by
  obtain ⟨C₁, hC₁⟩ :=
    LabelCounting.labelCountEndpoint d (by norm_num) hd s hs A 4 (3 / 2) (by norm_num)
  obtain ⟨C₂, hC₂⟩ := LabelCounting.labelCountStrong d (by norm_num) hd s hs A 6 2 (by norm_num)
  refine ⟨max C₁ C₂, fun tau G hG hcoupled w hw hA => ?_⟩
  -- `𝒟_τ` is the product of the grids `shiftedGrid (τ i)`.
  have hG' : G ⊆ gridRectangles fun i => Endpoint.shiftedGrid (tau i) := by
    rwa [← shiftedRectangles_eq_gridRectangles]
  have hcnt := hcount hd _ G hG' (coupledWeaklyIncomparable_dyadicClasses hcoupled)
  constructor
  · -- The counting principle for geometric maximal operators (1) with `W_E(T) ≤ 4 (T+1)^{3/2}`.
    rw [endpointBound_rectangleIco_iff_of_grid hG' w, endpointBound_rectangle_iff_measureMaximal]
    intro f hf lam hlam
    refine (hC₁ w hw hA _ G hG' (fun T => (hcnt T).1.trans (coupledWidth_le_rpow T)) f hf lam
      hlam).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  · -- The counting principle for geometric maximal operators (2) with `N_E(T) ≤ 6 (T+1)^2`.
    rw [strongBound_rectangleIco_iff_of_grid hG' w, strongBound_rectangle_iff_maximalBound]
    intro p hp1 hp2 f hf
    refine (hC₂ w hw hA _ G hG' (fun T => (hcnt T).2.trans (coupledDistinct_le_rpow T)) p hp1
      hp2 f hf).trans ?_
    have hpp : 0 ≤ (p / (p - 1)) ^ (2 : ℝ) :=
      Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hpp)) _

/-- The endpoint with two distinguished side lengths, upper bounds, conditional on the label counts of coupled weakly
incomparable dyadic families: the endpoint with power `3/2` and the strong estimate with power
`2` for every rectangular `A_s` weight (`IsWeight`: the everywhere positive representative),
uniformly in `φ, χ`. -/
theorem nonlinearSoria_of_counts (hcount : ∀ d : Fin 4 → ℕ, CoupledRectangleCounts d) :
    NonlinearSoria :=
  nonlinearSoria_of_dyadicBounds fun d hd s A hs =>
    coupledShiftedGridEstimates_of_counts d hd (hcount d) s A hs

/-- Soria families, conditional on the label counts: the exponential estimate with
power `1/2` on finite `η`-sparse subfamilies, with `c > 0` and `C` chosen before `φ, χ`, the
weight and the subfamily. -/
theorem nonlinearSoriaSparse_of_counts (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i)
    (hcount : CoupledRectangleCounts d) (s A : ℝ) (hs : 1 < s) :
    ∃ c C : ℝ, 0 < c ∧ ∀ (phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)),
      Monotone phi → Monotone chi → ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ H ⊆ scaleRectangles (soriaScales phi chi), H.Finite → ∀ eta : ℝ, 0 < eta → eta ≤ 1 →
        OpenSparse (weightedMeasure w) eta H →
        ExponentialOverlap (weightedMeasure w) H 2 c C eta := by
  obtain ⟨C₀, hC₀⟩ := coupledShiftedGridEstimates_of_counts d hd hcount s A hs
  exact nonlinearSoriaSparse_of_coupled d hd s A C₀ hs hC₀

/-- Soria families, conditional on the label counts: for Lebesgue measure and
sparsity `1/2`, no exponential power `1/γ` with `γ < 2` holds on all finite sparse subfamilies of
a nonlinear Soria family. -/
theorem nonlinearSoriaSparseSharp_of_counts (d : Fin 4 → ℕ) (hd : ∀ i, 0 < d i)
    (hcount : CoupledRectangleCounts d)
    (phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ)) (hphi : Monotone phi)
    (hchi : Monotone chi) (γ c C : ℝ) (hγ : 0 < γ) (hγ2 : γ < 2) (hc : 0 < c) :
    ¬ ∀ H ⊆ scaleRectangles (d := d) (soriaScales phi chi), H.Finite →
        OpenSparse volume (1 / 2) H →
        ExponentialOverlap volume H γ c C (1 / 2) := by
  obtain ⟨C₀, hC₀⟩ := coupledShiftedGridEstimates_of_counts d hd hcount 2 1 one_lt_two
  exact nonlinearSoriaSparseSharp_of_coupled d hd 2 C₀ one_lt_two hC₀ phi chi hphi hchi γ c C hγ
    hγ2 hc

end Zygmund.DyadicFamilies.Continuous
