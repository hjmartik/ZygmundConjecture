module

public import Zygmund.Slicing.SliceStatements
public import Zygmund.Slicing.Selection
public import Zygmund.Endpoint.Absorption
public import Zygmund.Endpoint.SelectedShadows
public import Zygmund.Endpoint.BoundaryConvention
public import Zygmund.FixedFamily.HalfOpen.Moments
public import Zygmund.FixedFamily.EndpointConverse
public import Zygmund.Continuous.GridTransport
public import Zygmund.Slicing.Endpoint
public import Zygmund.MaximalEstimates.Dyadic.WeightedTransfer
public import Zygmund.ChangeOfMeasure.EndpointRepresentatives

/-!
# Endpoint from overlap on the selected slices

Supporting facts for the proof of the endpoint from overlap on the selected slices, for a family `G` of sets
`S R` (`R ∈ G`) in `ℝ^d` and a measure `μ`; the proof uses `S = rectangleIco`.

* `measure_setShadow_le_setLIntegral_mul_setOverlap`: the selected rectangles satisfy
  `μ(sh G) ≤ ∑_{R ∈ G} μ(R) ≤ ∫_{sh G} g h_G dμ` under the testing
  condition `μ(R) ≤ ∫_R g dμ`.
* `ae_le_of_lintegral_rpow_le`: if `∫ H^q dν ≤ B^q ν(S)` for every `q ≥ 2` and `ν(S) < ∞`,
  then `H ≤ B` almost everywhere (the limit `q → ∞` used for `β = 0`).
* `exists_measure_setShadow_le_of_moments`: the selected-family argument. The moments
  `∫ h_G^q dμ ≤ (B q^β)^q μ(sh G)`, `q ≥ 2`, and the testing condition give
  `μ(sh G) ≤ C ∫ g [log(e + g)]^β dμ` with `C` depending only on `B` and `β`. For `β > 0`,
  the moments give exponential integrability. For `β = 0`, they give `h_G ≤ B` almost everywhere.
  In both cases, pair `g` with `h_G` on the selected shadow.
* `injOn_initialProjection_Ico`: for an incomparable family of half-open grid rectangles, two
  members whose last factors contain `t` and with the same first `m - 1` factors coincide,
  since their last factors are nested.
* `measure_le_of_haloIco`: Chebyshev's inequality and the weighted strong maximal bound,
  for the maximal function over half-open grid rectangles.
* `setSparse_withDensity_of_lowerDensity`: the lower density bound for rectangular weights
  turns Lebesgue `1/2`-sparse half-open pieces into `η`-sparse pieces for `v dx`,
  `η = 2^{-s} A^{-1}`.
* `weightedMeasure_setShadow_eq_lintegral`, `lintegral_setOverlap_rpow_eq`: Fubini's theorem
  on the slices, `μ(sh F) = ∫ μ_t(sh F_t) dt` and, for an incomparable family,
  `∫ h_G^q dμ = ∫ ∫ h_{G_t}^q dμ_t dt`.

The Córdoba–Fefferman selection gives weighted sparse slices (`selectedSliceSparse`).
Integrating their overlap moments gives the endpoint estimate
(`selectedSliceEndpoint_of_selection`).
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.SingletonSlices

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.FixedFamily

noncomputable section

/-! ## Finite families of sets -/

section FiniteFamilies

variable {m : ℕ} {d : Fin m → ℕ}

theorem setShadow_finset (S : Rectangle d → Set (Point d)) (s : Finset (Rectangle d)) :
    setShadow S (↑s : Set (Rectangle d)) = ⋃ R ∈ s, S R := by
  ext x
  simp [setShadow]

theorem setOverlap_finset (S : Rectangle d → Set (Point d)) (s : Finset (Rectangle d))
    (x : Point d) :
    setOverlap S (↑s : Set (Rectangle d)) x =
      ∑ R ∈ s, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x :=
  Finset.tsum_subtype s fun R => (S R).indicator (fun _ => (1 : ℝ≥0∞)) x

theorem setOverlap_finset_ne_top (S : Rectangle d → Set (Point d)) (s : Finset (Rectangle d))
    (x : Point d) : setOverlap S (↑s : Set (Rectangle d)) x ≠ ∞ := by
  rw [setOverlap_finset]
  exact ENNReal.sum_ne_top.mpr fun R _ => by
    by_cases hx : x ∈ S R <;> simp [hx]

theorem measurable_setOverlap_of_finite {S : Rectangle d → Set (Point d)}
    (hS : ∀ R, MeasurableSet (S R)) {G : Set (Rectangle d)} (hG : G.Finite) :
    Measurable (setOverlap S G) := by
  obtain ⟨s, rfl⟩ := hG.exists_finset_coe
  have h : setOverlap S (↑s : Set (Rectangle d)) =
      fun x => ∑ R ∈ s, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x :=
    funext (setOverlap_finset S s)
  rw [h]
  exact Finset.measurable_sum s fun R _ => measurable_const.indicator (hS R)

theorem measurableSet_setShadow_of_finite {S : Rectangle d → Set (Point d)}
    (hS : ∀ R, MeasurableSet (S R)) {G : Set (Rectangle d)} (hG : G.Finite) :
    MeasurableSet (setShadow S G) := by
  obtain ⟨s, rfl⟩ := hG.exists_finset_coe
  rw [setShadow_finset]
  exact Finset.measurableSet_biUnion s fun R _ => hS R

theorem subset_setShadow (S : Rectangle d → Set (Point d)) {G : Set (Rectangle d)}
    {R : Rectangle d} (hR : R ∈ G) : S R ⊆ setShadow S G :=
  fun _ hx => mem_iUnion.2 ⟨⟨R, hR⟩, hx⟩

/-- The overlap vanishes off the shadow. -/
theorem setOverlap_eq_zero_of_notMem (S : Rectangle d → Set (Point d)) {G : Set (Rectangle d)}
    {x : Point d} (hx : x ∉ setShadow S G) : setOverlap S G x = 0 := by
  unfold setOverlap
  refine tsum_eq_zero_iff.2 fun R => indicator_of_notMem (fun h => hx ?_) _
  exact subset_setShadow S R.2 h

/-- Pairing on selected rectangles: under the testing condition
`μ(R) ≤ ∫_R g dμ` for the members of the finite family `G`,
`μ(sh G) ≤ ∑_{R ∈ G} μ(R) ≤ ∑_{R ∈ G} ∫_R g dμ = ∫_{sh G} g h_G dμ`. -/
theorem measure_setShadow_le_setLIntegral_mul_setOverlap (μ : Measure (Point d))
    {S : Rectangle d → Set (Point d)} (hS : ∀ R, MeasurableSet (S R))
    {G : Set (Rectangle d)} (hG : G.Finite) {g : Point d → ℝ} (hg : AEMeasurable g μ)
    (htest : ∀ R ∈ G, μ (S R) ≤ ∫⁻ y in S R, ENNReal.ofReal (g y) ∂μ) :
    μ (setShadow S G) ≤
      ∫⁻ x in setShadow S G, ENNReal.ofReal (g x) * setOverlap S G x ∂μ := by
  obtain ⟨s, rfl⟩ := hG.exists_finset_coe
  have hφ : AEMeasurable (fun y => ENNReal.ofReal (g y)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg
  -- pointwise, `g h_G = ∑_{R ∈ G} 1_R g`
  have hpt : ∀ x, ENNReal.ofReal (g x) * setOverlap S (↑s : Set (Rectangle d)) x =
      ∑ R ∈ s, (S R).indicator (fun y => ENNReal.ofReal (g y)) x := by
    intro x
    rw [setOverlap_finset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    by_cases hx : x ∈ S R <;> simp [hx]
  calc μ (setShadow S (↑s : Set (Rectangle d))) ≤ ∑ R ∈ s, μ (S R) := by
        rw [setShadow_finset]
        exact measure_biUnion_finset_le s _
    _ ≤ ∑ R ∈ s, ∫⁻ y in S R, ENNReal.ofReal (g y) ∂μ :=
        Finset.sum_le_sum fun R hR => htest R (Finset.mem_coe.mpr hR)
    _ = ∫⁻ x in setShadow S (↑s : Set (Rectangle d)),
          ENNReal.ofReal (g x) * setOverlap S (↑s : Set (Rectangle d)) x ∂μ := by
        rw [lintegral_congr hpt, lintegral_finsetSum' s fun R _ => hφ.restrict.indicator (hS R)]
        refine Finset.sum_congr rfl fun R hR => ?_
        rw [lintegral_indicator (hS R), Measure.restrict_restrict (hS R),
          inter_eq_left.mpr (subset_setShadow S (Finset.mem_coe.mpr hR))]

end FiniteFamilies

/-! ## The limit `q → ∞` -/

/-- If `∫ H^q dν ≤ B^q ν(S)` for every `q ≥ 2`, with `ν(S) < ∞` and `B ≥ 0`, then `H ≤ B`
almost everywhere. For `t > B`, Chebyshev's inequality gives
`ν{H > t} ≤ (B/t)^q ν(S)`, which tends to zero as `q → ∞`. -/
theorem ae_le_of_lintegral_rpow_le {X : Type*} [MeasurableSpace X] {ν : Measure X} {S : Set X}
    (hS : ν S ≠ ⊤) {H : X → ℝ≥0∞} (hH : AEMeasurable H ν) {B : ℝ} (hB : 0 ≤ B)
    (hmom : ∀ q : ℝ, 2 ≤ q → ∫⁻ x, H x ^ q ∂ν ≤ ENNReal.ofReal (B ^ q) * ν S) :
    ∀ᵐ x ∂ν, H x ≤ ENNReal.ofReal B := by
  have hzero : ∀ t : ℝ, B < t → ν {x | ENNReal.ofReal t < H x} = 0 := by
    intro t hBt
    have ht : 0 < t := lt_of_le_of_lt hB hBt
    have hle_k : ∀ k : ℕ,
        ν {x | ENNReal.ofReal t < H x} ≤ ENNReal.ofReal ((B / t) ^ (k + 2)) * ν S := by
      intro k
      set q : ℝ := ((k + 2 : ℕ) : ℝ) with hq_def
      have hq2 : 2 ≤ q := by
        rw [hq_def]
        exact_mod_cast Nat.le_add_left 2 k
      have hq0 : 0 < q := by linarith
      have htq0 : ENNReal.ofReal t ^ q ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 ht) ENNReal.ofReal_ne_top).ne'
      have htqt : ENNReal.ofReal t ^ q ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
      have hcheb : ENNReal.ofReal t ^ q * ν {x | ENNReal.ofReal t < H x} ≤
          ENNReal.ofReal (B ^ q) * ν S :=
        calc ENNReal.ofReal t ^ q * ν {x | ENNReal.ofReal t < H x}
            ≤ ENNReal.ofReal t ^ q * ν {x | ENNReal.ofReal t ^ q ≤ H x ^ q} :=
              mul_le_mul' le_rfl (measure_mono fun x hx =>
                ENNReal.rpow_le_rpow (le_of_lt hx) hq0.le)
          _ ≤ ∫⁻ x, H x ^ q ∂ν := mul_meas_ge_le_lintegral₀ (hH.pow_const q) _
          _ ≤ ENNReal.ofReal (B ^ q) * ν S := hmom q hq2
      have hdiv_eq : ENNReal.ofReal (B ^ q) / ENNReal.ofReal t ^ q =
          ENNReal.ofReal ((B / t) ^ (k + 2)) := by
        rw [hq_def, Real.rpow_natCast, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow ht.le,
          ← ENNReal.ofReal_div_of_pos (pow_pos ht _), ← div_pow]
      have h1 : ν {x | ENNReal.ofReal t < H x} ≤
          (ENNReal.ofReal (B ^ q) * ν S) / ENNReal.ofReal t ^ q :=
        (ENNReal.le_div_iff_mul_le (Or.inl htq0) (Or.inl htqt)).2 (by rw [mul_comm]; exact hcheb)
      refine h1.trans (le_of_eq ?_)
      rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, hdiv_eq]
    have hlt1 : B / t < 1 := (div_lt_one ht).2 hBt
    have htend_real : Filter.Tendsto (fun k : ℕ => (B / t) ^ (k + 2) * (ν S).toReal)
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (B / t) ^ (k + 2)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hB ht.le) hlt1).comp
          (Filter.tendsto_add_atTop_nat 2)
      simpa only [zero_mul] using h0.mul_const (ν S).toReal
    have ha_fin : ν {x | ENNReal.ofReal t < H x} ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS) (hle_k 0)
    have hle_real : ∀ k : ℕ, (ν {x | ENNReal.ofReal t < H x}).toReal ≤
        (B / t) ^ (k + 2) * (ν S).toReal := by
      intro k
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS) (hle_k k)
      rwa [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (div_nonneg hB ht.le) _)] at h1
    have hto0 : (ν {x | ENNReal.ofReal t < H x}).toReal = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend_real hle_real)
        ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).1 hto0).resolve_right ha_fin
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_)
    (measure_iUnion_null fun k : ℕ => hzero (B + 1 / ((k : ℝ) + 1))
      (lt_add_of_pos_right B (by positivity)))
  have hlt : ENNReal.ofReal B < H x := not_le.1 hx
  rw [mem_iUnion]
  rcases eq_or_ne (H x) ⊤ with htop | hfin
  · refine ⟨0, ?_⟩
    rw [mem_ofPred_eq, htop]
    exact ENNReal.ofReal_lt_top
  · have hBto : B < (H x).toReal := (ENNReal.ofReal_lt_iff_lt_toReal hB hfin).1 hlt
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hBto)
    refine ⟨k, ?_⟩
    rw [mem_ofPred_eq, ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin]
    linarith

/-! ## From moments of the selected family to the endpoint bound -/

/-- **The selected-family argument** of the endpoint from overlap on the selected slices. Let `G` be a finite
family of measurable sets with `μ(sh G) < ∞`, `g ≥ 0`, and suppose the testing condition
`μ(R) ≤ ∫_R g dμ` (`R ∈ G`) and the moments `∫ h_G^q dμ ≤ (B q^β)^q μ(sh G)` for `q ≥ 2`.
Then `μ(sh G) ≤ C ∫ g [log(e + g)]^β dμ`, with `C` depending only on `B > 0` and `β ≥ 0`.

For `β > 0`, the moment bound gives the exponential overlap estimate
`∫_{sh G} exp(c h_G^{1/β}) dμ ≤ (e + 1) μ(sh G)` with `c = ½ (eB)^{-1/β}`, and
pairing on the selected family and Young's inequality with
`ε = 1/(2(e + 1))` give the bound after absorption. For `β = 0`, letting `q → ∞` gives
`h_G ≤ B` almost everywhere, and the pairing inequality on selected rectangles gives `μ(sh G) ≤ B ∫ g dμ`. -/
theorem exists_measure_setShadow_le_of_moments {B β : ℝ} (hB : 0 < B) (hβ : 0 ≤ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
      (S : Rectangle d → Set (Point d)), (∀ R, MeasurableSet (S R)) →
      ∀ G : Set (Rectangle d), G.Finite → μ (setShadow S G) ≠ ∞ →
      (∀ q : ℝ, 2 ≤ q → ∫⁻ x, setOverlap S G x ^ q ∂μ ≤
        ENNReal.ofReal ((B * q ^ β) ^ q) * μ (setShadow S G)) →
      ∀ g : Point d → ℝ, AEMeasurable g μ → (∀ x, 0 ≤ g x) →
      (∀ R ∈ G, μ (S R) ≤ ∫⁻ y in S R, ENNReal.ofReal (g y) ∂μ) →
      μ (setShadow S G) ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz β (g x)) ∂μ := by
  rcases hβ.eq_or_lt with rfl | hβpos
  · -- `β = 0`: the overlap is at most `B` almost everywhere.
    refine ⟨B, hB.le, ?_⟩
    intro m d μ S hS G hG hsh hmom g hgm hg0 htest
    have hmom' : ∀ q : ℝ, 2 ≤ q → ∫⁻ x, setOverlap S G x ^ q ∂μ ≤
        ENNReal.ofReal (B ^ q) * μ (setShadow S G) := by
      intro q hq
      simpa only [Real.rpow_zero, mul_one] using hmom q hq
    have hov_ae : ∀ᵐ x ∂μ, setOverlap S G x ≤ ENNReal.ofReal B :=
      ae_le_of_lintegral_rpow_le hsh (measurable_setOverlap_of_finite hS hG).aemeasurable
        hB.le hmom'
    have hpair := measure_setShadow_le_setLIntegral_mul_setOverlap μ hS hG hgm htest
    have hlog0 : ∀ x, logPowerOrlicz 0 (g x) = g x := fun x => by
      simp [logPowerOrlicz]
    simp_rw [hlog0]
    calc μ (setShadow S G)
        ≤ ∫⁻ x in setShadow S G, ENNReal.ofReal (g x) * setOverlap S G x ∂μ := hpair
      _ ≤ ∫⁻ x in setShadow S G, ENNReal.ofReal (g x) * ENNReal.ofReal B ∂μ :=
          lintegral_mono_ae (ae_restrict_of_ae (hov_ae.mono fun x hx => mul_le_mul' le_rfl hx))
      _ = ENNReal.ofReal B * ∫⁻ x in setShadow S G, ENNReal.ofReal (g x) ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun x => mul_comm _ _
      _ ≤ ENNReal.ofReal B * ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
  · -- `β > 0`: the moments and exponential integrability, Young's inequality and absorption.
    set c_exp : ℝ := 1 / 2 * (Real.exp 1 * B) ^ (-1 / β) with hc_exp_def
    have hc_exp : 0 < c_exp := by
      have : 0 < Real.exp 1 * B := mul_pos (Real.exp_pos 1) hB
      positivity
    set C_exp : ℝ := Real.exp 1 + 1 with hC_exp_def
    have hC_exp : 0 < C_exp := by positivity
    obtain ⟨Cε, hCε0, hY⟩ := young_log_exp β c_exp (1 / (2 * C_exp)) hβpos hc_exp
      (by positivity)
    refine ⟨2 * Cε, by positivity, ?_⟩
    intro m d μ S hS G hG hsh hmom g hgm hg0 htest
    have hHm : Measurable (setOverlap S G) := measurable_setOverlap_of_finite hS hG
    have huniv : (μ.restrict (setShadow S G)) univ = μ (setShadow S G) :=
      Measure.restrict_apply_univ _
    have : IsFiniteMeasure (μ.restrict (setShadow S G)) :=
      ⟨by rw [huniv]; exact hsh.lt_top⟩
    -- The exponential overlap estimate for the selected family
    have hexp : ∫⁻ x in setShadow S G,
        exp (ENNReal.ofReal c_exp * setOverlap S G x ^ (1 / β)) ∂μ ≤
          ENNReal.ofReal C_exp * μ (setShadow S G) := by
      have h := lintegral_exp_le_of_eLpNorm_le_sharp (ν := μ.restrict (setShadow S G))
        hHm hβpos hB fun q hq => by
          have hq0 : 0 < q := by linarith
          have hqne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
          rw [huniv]
          refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne ENNReal.ofReal_ne_top
              hHm.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
          simp only [eNorm_eq_self]
          have hm := hmom q hq
          have hroot := ENNReal.rpow_le_rpow hm (by positivity : (0 : ℝ) ≤ 1 / q)
          rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg
              (Real.rpow_nonneg (mul_nonneg hB.le (Real.rpow_nonneg hq0.le β)) q)
              (by positivity),
            ← Real.rpow_mul (mul_nonneg hB.le (Real.rpow_nonneg hq0.le β)),
            mul_one_div_cancel hq0.ne', Real.rpow_one] at hroot
      rwa [huniv] at h
    have hpair := measure_setShadow_le_setLIntegral_mul_setOverlap μ hS hG hgm htest
    have hov_fin : ∀ x, setOverlap S G x ≠ ⊤ := by
      obtain ⟨s, rfl⟩ := hG.exists_finset_coe
      exact fun x => setOverlap_finset_ne_top S s x
    set ε : ℝ := 1 / (2 * C_exp) with hε_def
    have hpt : ∀ x, ENNReal.ofReal (g x) * setOverlap S G x ≤
        ENNReal.ofReal Cε * ENNReal.ofReal (logPowerOrlicz β (g x)) +
          ENNReal.ofReal ε * exp (ENNReal.ofReal c_exp * setOverlap S G x ^ (1 / β)) := by
      intro x
      set u := g x
      set v := (setOverlap S G x).toReal
      have hu : 0 ≤ u := hg0 x
      have hv : 0 ≤ v := ENNReal.toReal_nonneg
      have hhv : setOverlap S G x = ENNReal.ofReal v := (ENNReal.ofReal_toReal (hov_fin x)).symm
      have hexpv : exp (ENNReal.ofReal c_exp * setOverlap S G x ^ (1 / β)) =
          ENNReal.ofReal (Real.exp (c_exp * v ^ (1 / β))) := by
        rw [hhv, ENNReal.ofReal_rpow_of_nonneg hv (by positivity), ← ENNReal.ofReal_mul hc_exp.le]
        exact exp_ofReal (by positivity)
      rw [hexpv, hhv, ← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul hCε0,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (mul_nonneg hCε0 (logPowerOrlicz_nonneg hu)) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hY u v hu hv)
    have hΦm : AEMeasurable (fun x => ENNReal.ofReal (logPowerOrlicz β (g x))) μ :=
      ((measurable_logPowerOrlicz β).comp_aemeasurable hgm).ennreal_ofReal
    have hεC : ENNReal.ofReal ε * (ENNReal.ofReal C_exp * μ (setShadow S G)) =
        μ (setShadow S G) / 2 := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hε_def,
        show 1 / (2 * C_exp) * C_exp = 2⁻¹ by field_simp, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
    have hstep : μ (setShadow S G) ≤
        ENNReal.ofReal Cε * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz β (g x)) ∂μ +
          μ (setShadow S G) / 2 := by
      calc μ (setShadow S G)
          ≤ ∫⁻ x in setShadow S G, ENNReal.ofReal (g x) * setOverlap S G x ∂μ := hpair
        _ ≤ ∫⁻ x in setShadow S G, (ENNReal.ofReal Cε *
              ENNReal.ofReal (logPowerOrlicz β (g x)) +
              ENNReal.ofReal ε * exp (ENNReal.ofReal c_exp * setOverlap S G x ^ (1 / β))) ∂μ :=
            lintegral_mono hpt
        _ = ENNReal.ofReal Cε *
              ∫⁻ x in setShadow S G, ENNReal.ofReal (logPowerOrlicz β (g x)) ∂μ +
            ENNReal.ofReal ε *
              ∫⁻ x in setShadow S G,
                exp (ENNReal.ofReal c_exp * setOverlap S G x ^ (1 / β)) ∂μ := by
            rw [lintegral_add_left' (hΦm.restrict.const_mul _),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal Cε * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz β (g x)) ∂μ +
            ENNReal.ofReal ε * (ENNReal.ofReal C_exp * μ (setShadow S G)) :=
            add_le_add (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
              (mul_le_mul' le_rfl hexp)
        _ = _ := by rw [hεC]
    have hG_half : μ (setShadow S G) / 2 ≤
        ENNReal.ofReal Cε * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz β (g x)) ∂μ := by
      have hne : μ (setShadow S G) / 2 ≠ ⊤ := ENNReal.div_ne_top hsh two_ne_zero
      refine (ENNReal.add_le_add_iff_right hne).mp ?_
      rwa [ENNReal.add_halves]
    calc μ (setShadow S G) = 2 * (μ (setShadow S G) / 2) :=
          (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
      _ ≤ 2 * (ENNReal.ofReal Cε * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz β (g x)) ∂μ) :=
          mul_le_mul' le_rfl hG_half
      _ = ENNReal.ofReal (2 * Cε) * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz β (g x)) ∂μ := by
          rw [← mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-! ## Half-open slices of incomparable grid families -/

section Slices

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- Projection injectivity on a half-open slice: if `G` is an incomparable family of grid
rectangles and `I, J ∈ G` have `t ∈ I^m ∩ J^m` (half-open last factors) and `I' = J'`, then
the last factors are nested, so `I ⊆ J` or `J ⊆ I`, and `I = J` by incomparability. -/
theorem injOn_initialProjection_Ico {D : ∀ i, CubeGrid (d i)} (hD : ∀ i, IcoGrid (D i))
    {G : Set (Rectangle d)} (hGD : G ⊆ gridRectangles D) (hinc : Incomparable G)
    (t : Fin (d (Fin.last n)) → ℝ) :
    InjOn initialProjection {R | R ∈ G ∧ t ∈ cubeIco (R (Fin.last n))} := by
  rintro R ⟨hR, htR⟩ S ⟨hS, htS⟩ hRS
  have hinit : ∀ i : Fin n, R i.castSucc = S i.castSucc := fun i => congrFun hRS i
  obtain ⟨a, ha⟩ := hGD hR (Fin.last n)
  obtain ⟨b, hb⟩ := hGD hS (Fin.last n)
  have hsub : ∀ {P Q : Rectangle d}, (∀ i : Fin n, P i.castSucc = Q i.castSucc) →
      P (Fin.last n) ≤ Q (Fin.last n) → rectangle P ⊆ rectangle Q := by
    intro P Q hPQ hlast
    refine Endpoint.rectangle_subset_rectangle_iff.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast i => exact (hPQ i).le
  rcases le_total a b with hab | hba
  · exact hinc R hR S hS (hsub hinit
      (Endpoint.le_of_mem_cubes_of_scale_le_Ico _ (hD _) ha hb hab htR htS))
  · exact (hinc S hS R hR (hsub (fun i => (hinit i).symm)
      (Endpoint.le_of_mem_cubes_of_scale_le_Ico _ (hD _) hb ha hba htS htR))).symm

end Slices

/-! ## The halo estimate for half-open rectangles -/

/-- Chebyshev's inequality with the weighted strong maximal bound, for the maximal function
over half-open grid rectangles: if `A ⊆ {M_𝒟 1_U ≥ 1/2}`, then
`ν(A) ≤ 2^s ‖M_𝒟 1_U‖_{L^s(ν)}^s ≤ 2^s C ν(U)` for `ν = v dx`. The half-open and the
`(lower, upper]` maximal functions agree outside a Lebesgue-null set, hence `ν`-almost
everywhere. -/
theorem measure_le_of_haloIco {m : ℕ} {d : Fin m → ℕ} {s C : ℝ} (hs : 0 < s)
    {v : Point d → ℝ} (hM : StrongMaximalBound s C v) (D : ∀ i, CubeGrid (d i))
    {A U : Set (Point d)} (hA : MeasurableSet A) (hU : MeasurableSet U)
    (hAU : A ⊆ {x | (2 : ℝ≥0∞)⁻¹ ≤ setAverageMaximal volume rectangleIco (gridRectangles D)
      (U.indicator fun _ => (1 : ℝ)) x}) :
    Weighted.weightedMeasure v A ≤
      ENNReal.ofReal (2 ^ s * C) * Weighted.weightedMeasure v U := by
  set f : Point d → ℝ := U.indicator fun _ => (1 : ℝ)
  have hae : setAverageMaximal volume rectangleIco (gridRectangles D) f =ᵐ[volume]
      maximal (gridRectangles D) f :=
    _root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq Measure.AbsolutelyContinuous.rfl
      (Endpoint.gridRectangles_countable D) f
  set Z := toMeasurable volume
    {x | setAverageMaximal volume rectangleIco (gridRectangles D) f x ≠
      maximal (gridRectangles D) f x}
  have hZ0 : volume Z = 0 := by
    rw [measure_toMeasurable]
    exact hae
  have hνZ : Weighted.weightedMeasure v Z = 0 :=
    withDensity_absolutelyContinuous _ _ hZ0
  have hAZ : MeasurableSet (A \ Z) := hA.diff (measurableSet_toMeasurable _ _)
  have hsub : A \ Z ⊆ {x | (2 : ℝ≥0∞)⁻¹ ≤ maximal (gridRectangles D) f x} := by
    rintro x ⟨hxA, hxZ⟩
    have hx : setAverageMaximal volume rectangleIco (gridRectangles D) f x =
        maximal (gridRectangles D) f x := by
      by_contra hne
      exact hxZ (subset_toMeasurable _ _ hne)
    have := hAU hxA
    simp only [mem_ofPred_eq] at this ⊢
    rwa [← hx]
  rw [← measure_sdiff_null (s := A) hνZ]
  exact Endpoint.measure_le_of_halo hs hM D hAZ hU hsub

/-! ## Weighted sparseness from Lebesgue sparseness -/

section WeightedSparse

variable {m : ℕ} {d : Fin m → ℕ}

/-- The shadow as a union over the members of the family. -/
theorem setShadow_eq_biUnion (S : Rectangle d → Set (Point d)) (F : Set (Rectangle d)) :
    setShadow S F = ⋃ R ∈ F, S R := by
  ext x
  simp [setShadow]

/-- The lower density bound for rectangular weights on half-open sparse pieces. Let `ν = v dx`
with `v` locally integrable and `A⁻¹ (|E|/|R|)^s ≤ ν(E)/ν(R)` for products of cubes `R` and
`E ⊆ R`. If the members of `G` are products of cubes and `G` is `1/2`-sparse for Lebesgue
measure with pieces `H ⊆ R` (half-open `R`), then the same pieces satisfy
`ν(H)/ν(R) ≥ A⁻¹ (|H|/|R|)^s ≥ 2^{-s} A⁻¹`, so `G` is `η`-sparse for `ν`, `η = 2^{-s} A^{-1}`.
The density bound is applied to `H ∩ R` for the `(lower, upper]` rectangle `R`, which differs
from `H` by a Lebesgue-null set; the half-open and `(lower, upper]` rectangles have the same
`ν`-measure since `ν ≪ dx`. -/
theorem setSparse_withDensity_of_lowerDensity {s A : ℝ} (hs : 0 ≤ s) {v : Point d → ℝ}
    (hv : LocallyIntegrable v volume) (hLD : LowerDensity s A v) {G : Set (Rectangle d)}
    (hcube : ∀ R ∈ G, IsCubeProduct R) (hsp : SetSparse volume rectangleIco (1 / 2) G) :
    SetSparse (volume.withDensity fun x => ENNReal.ofReal (v x)) rectangleIco
      ((2 : ℝ) ^ (-s) * A⁻¹) G := by
  obtain ⟨E, hE, hdisj⟩ := hsp
  refine ⟨E, fun R hR => ?_, hdisj⟩
  obtain ⟨hEm, hER, hEvol⟩ := hE R hR
  have hνac : (volume.withDensity fun x => ENNReal.ofReal (v x)) ≪ volume :=
    withDensity_absolutelyContinuous _ _
  refine ⟨hEm.mono_ac hνac, hER, ?_⟩
  have hIco : rectangleIco R =ᵐ[volume] rectangle R :=
    Endpoint.rectangleIco_ae_eq_rectangle Measure.AbsolutelyContinuous.rfl R
  -- `H ∩ R` lies in the `(lower, upper]` rectangle and has the Lebesgue measure of `H`.
  have hE'vol : volume (E R ∩ rectangle R) = volume (E R) := by
    have hnull : volume (E R \ rectangle R) = 0 :=
      measure_mono_null (sdiff_subset_sdiff_left hER) (ae_eq_set.1 hIco).1
    rw [← Set.sdiff_sdiff_right_self, measure_sdiff_null hnull]
  have hE'm : NullMeasurableSet (E R ∩ rectangle R) volume :=
    hEm.inter ((measurableSet_rectangleIco R).nullMeasurableSet.congr hIco)
  have hV0 : volume (rectangle R) ≠ 0 := Weighted.volume_rectangle_ne_zero R
  have hVt : volume (rectangle R) ≠ ∞ := Weighted.volume_rectangle_ne_top R
  have hWt : (volume.withDensity fun x => ENNReal.ofReal (v x)) (rectangle R) ≠ ∞ :=
    Endpoint.withDensity_rectangle_ne_top hv R
  rw [Endpoint.measure_rectangleIco hνac R]
  rcases eq_or_ne ((volume.withDensity fun x => ENNReal.ofReal (v x)) (rectangle R)) 0 with
    hW0 | hW0
  · rw [hW0, mul_zero]
    exact bot_le
  have hhalf : ENNReal.ofReal (1 / 2) ≤ volume (E R ∩ rectangle R) / volume (rectangle R) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hVt), hE'vol,
      ← Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl R]
    exact hEvol
  have h2 : (2 : ℝ) ^ (-s) = (1 / 2 : ℝ) ^ s := by
    rw [Real.rpow_neg zero_le_two, one_div, Real.inv_rpow zero_le_two]
  have hpow : ENNReal.ofReal ((2 : ℝ) ^ (-s)) ≤
      (volume (E R ∩ rectangle R) / volume (rectangle R)) ^ s := by
    rw [h2, ← ENNReal.ofReal_rpow_of_nonneg (x := 1 / 2) (by norm_num) hs]
    exact ENNReal.rpow_le_rpow hhalf hs
  have hLDR := hLD R (hcube R hR) (E R ∩ rectangle R) inter_subset_right hE'm
  calc ENNReal.ofReal ((2 : ℝ) ^ (-s) * A⁻¹) *
        (volume.withDensity fun x => ENNReal.ofReal (v x)) (rectangle R)
      = ENNReal.ofReal A⁻¹ * ENNReal.ofReal ((2 : ℝ) ^ (-s)) *
          (volume.withDensity fun x => ENNReal.ofReal (v x)) (rectangle R) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), mul_comm (ENNReal.ofReal _)]
    _ ≤ ENNReal.ofReal A⁻¹ * (volume (E R ∩ rectangle R) / volume (rectangle R)) ^ s *
          (volume.withDensity fun x => ENNReal.ofReal (v x)) (rectangle R) :=
        mul_le_mul' (mul_le_mul' le_rfl hpow) le_rfl
    _ ≤ (volume.withDensity fun x => ENNReal.ofReal (v x)) (E R ∩ rectangle R) /
          (volume.withDensity fun x => ENNReal.ofReal (v x)) (rectangle R) *
          (volume.withDensity fun x => ENNReal.ofReal (v x)) (rectangle R) :=
        mul_le_mul' hLDR le_rfl
    _ = (volume.withDensity fun x => ENNReal.ofReal (v x)) (E R ∩ rectangle R) :=
        ENNReal.div_mul_cancel hW0 hWt
    _ ≤ (volume.withDensity fun x => ENNReal.ofReal (v x)) (E R) :=
        measure_mono inter_subset_left

end WeightedSparse

/-! ## Fubini's theorem on the half-open slices -/

section SliceFubini

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- The two descriptions of the slice measure `μ_t = w(·, t) dx'` agree by definition. -/
theorem endpoint_sliceMeasure_eq (w : Point d → ℝ) (t : Fin (d (Fin.last n)) → ℝ) :
    Endpoint.sliceMeasure w t = sliceMeasure w t :=
  rfl

/-- The slice of a finite family is finite. -/
theorem sliceFamilyIco_finite {F : Set (Rectangle d)} (hF : F.Finite)
    (t : Fin (d (Fin.last n)) → ℝ) : (sliceFamilyIco F t).Finite :=
  (hF.subset (t := {R | R ∈ F ∧ t ∈ cubeIco (R (Fin.last n))}) fun _ hR => hR.1).image _

/-- The slice of the half-open shadow above `t` is the shadow of the slice family:
`{x' : (x', t) ∈ sh(F)} = sh(F_t)`. -/
theorem setShadow_slice (F : Set (Rectangle d)) (t : Fin (d (Fin.last n)) → ℝ) :
    {x' | appendLastPoint x' t ∈ setShadow rectangleIco F} =
      setShadow rectangleIco (sliceFamilyIco F t) :=
  Endpoint.shadowIco_slice F t

/-- Fubini's theorem for the shadow: `μ(sh F) = ∫ μ_t(sh F_t) dt` for `dμ = w dx`. -/
theorem weightedMeasure_setShadow_eq_lintegral {w : Point d → ℝ}
    (hw : AEStronglyMeasurable w volume) {F : Set (Rectangle d)} (hF : F.Finite) :
    Weighted.weightedMeasure w (setShadow rectangleIco F) =
      ∫⁻ t, sliceMeasure w t (setShadow rectangleIco (sliceFamilyIco F t)) := by
  rw [Weighted.weightedMeasure, Endpoint.measure_withDensity_slice hw
    (measurableSet_setShadow_of_finite measurableSet_rectangleIco hF)]
  refine lintegral_congr fun t => ?_
  rw [setShadow_slice, endpoint_sliceMeasure_eq]

/-- Fubini's theorem for the overlap of an incomparable family of half-open grid
rectangles: since each projection occurs once on the slice (`injOn_initialProjection_Ico`),
`h_G(x', t) = h_{G_t}(x')`, and `∫ h_G^q dμ = ∫ ∫ h_{G_t}^q dμ_t dt`. -/
theorem lintegral_setOverlap_rpow_eq {D : ∀ i, CubeGrid (d i)} (hD : ∀ i, IcoGrid (D i))
    {G : Set (Rectangle d)} (hGD : G ⊆ gridRectangles D) (hinc : Incomparable G)
    (hG : G.Finite) {w : Point d → ℝ} (hw : AEStronglyMeasurable w volume) (q : ℝ) :
    ∫⁻ x, setOverlap rectangleIco G x ^ q ∂(Weighted.weightedMeasure w) =
      ∫⁻ t, ∫⁻ x', setOverlap rectangleIco (sliceFamilyIco G t) x' ^ q ∂(sliceMeasure w t) := by
  rw [Weighted.weightedMeasure, Endpoint.lintegral_withDensity_slice hw _
    ((measurable_setOverlap_of_finite measurableSet_rectangleIco hG).pow_const q).aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [endpoint_sliceMeasure_eq]
  refine lintegral_congr fun x' => ?_
  have h := Endpoint.overlapIco_appendLastPoint_of_injOn
    (injOn_initialProjection_Ico hD hGD hinc t) x'
  change overlapIco G (appendLastPoint x' t) ^ q = overlapIco (sliceFamilyIco G t) x' ^ q
  rw [h]

end SliceFubini

/-- From the `L^q` bound `‖H‖_{L^q(ν)} ≤ a M^{1/q}` to the moment `∫ H^q dν ≤ a^q M`. -/
theorem lintegral_rpow_le_of_eLpNorm_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {H : X → ℝ≥0∞} (hH : AEMeasurable H ν) {q a : ℝ} (hq : 0 < q) (ha : 0 ≤ a) {M : ℝ≥0∞}
    (h : eLpNorm H (ENNReal.ofReal q) ν ≤ ENNReal.ofReal a * M ^ (1 / q)) :
    ∫⁻ x, H x ^ q ∂ν ≤ ENNReal.ofReal (a ^ q) * M := by
  have hqne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne ENNReal.ofReal_ne_top hH.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le] at h
  simp only [eNorm_eq_self] at h
  have hpow := ENNReal.rpow_le_rpow h hq.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg ha hq.le] at hpow

/-! ## The selected-slice endpoint -/

/-- **Weighted sparseness of the selected slices.** For almost every `t` the slice
density `w(·, t)` agrees almost
everywhere with the slice of a positive representative `w'` of `w`, which is locally
integrable and satisfies `[w'(·, t)]_{A_s} ≤ A`. The lower density bound
for `w'(·, t)` (`Endpoint.lowerDensity_of_apBound`) turns the Lebesgue `1/2`-sparse half-open
slice pieces of the selection into `η`-sparse pieces for `μ_t`, `η = 2^{-s} A^{-1}`. -/
theorem selectedSliceSparse : SelectedSliceSparse := by
  intro n hn d hd s A hs D hD w hwpos hw hslice F G hFD hsel
  obtain ⟨hr, hsr, -⟩ := Endpoint.positiveRepresentative_slice_data hwpos hw hslice
  have he : Weighted.positiveRepresentative w =ᵐ[volume] w :=
    Weighted.positiveRepresentative_ae_eq hwpos
  obtain ⟨hGF, -, -, hslices⟩ := hsel
  filter_upwards [hsr, Endpoint.ae_locallyIntegrable_slice hr.2, Endpoint.ae_slice_ae_eq he]
    with t hAp hloc heq
  have hμt : sliceMeasure w t = volume.withDensity
      fun x' => ENNReal.ofReal (Weighted.positiveRepresentative w (appendLastPoint x' t)) :=
    (withDensity_congr_ae (heq.fun_comp ENNReal.ofReal)).symm
  have hLD := Endpoint.lowerDensity_of_apBound hs (fun x' => hr.1 _) hloc hAp
  rw [hμt]
  refine setSparse_withDensity_of_lowerDensity (by linarith) hloc hLD (fun R hR => ?_)
    (hslices t).1
  obtain ⟨R₀, ⟨hR₀, -⟩, rfl⟩ := hR
  exact Endpoint.isCubeProduct_of_mem_gridRectangles
    (D := fun i : Fin n => D i.castSucc) fun i => hFD (hGF hR₀) i.castSucc

/-- **Endpoint from overlap on the selected slices**, given
the Córdoba–Fefferman selection.

Normalize `g = |f|/λ`. By the exhaustion of the weighted dyadic Zygmund endpoint
(`Endpoint.measure_levelSet_le_of_finite`, the half-open grid families being countable) it
suffices to bound `μ(sh F)` for finite `F ⊆ E` with `⟨g⟩_I^μ > 1` on `F`, which gives the
testing condition `μ(I) ≤ ∫_I g dμ`. Let `G ⊆ F` be the selection.

* For almost every `t`, the half-level halo containment on the slice, Chebyshev's
  inequality and the weighted strong maximal bound on `L^s(μ_t)` give
  `μ_t(sh F_t) ≤ 2^s C₁ μ_t(sh G_t)`; integrating in `t`, `μ(sh F) ≤ 2^s C₁ μ(sh G)`.
  The strong maximal bound for the slice weights is
  `Zygmund.DyadicFamilies.Slicing.exists_strongMaximalBound_of_weightedFullGridMaximal` applied to
  `Zygmund.DyadicFamilies.Maximal.weightedFullGridMaximal` (the weighted strong maximal estimate for rectangular
  `A_s` weights, uniform in the grids); it is applied to a positive representative of `w`,
  which has the same measure and slice bounds, and the constant is made uniform over the
  block dimensions of a given total dimension by `Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims`.
* Moments: `Incomparable G` is inclusion of the `(lower, upper]` rectangles, which is
  inclusion of the corners and hence of the half-open rectangles; with the half-open nesting
  of the grids (`IcoGrid`) each projection occurs once on a slice, so
  `h_G(x', t) = h_{G_t}(x')` and Fubini's theorem with the slice moment bounds gives
  `∫ h_G^q dμ ≤ (B q^β)^q μ(sh G)` for `q ≥ 2`.
* `exists_measure_setShadow_le_of_moments` now gives
  `μ(sh G) ≤ C ∫ g [log(e + g)]^β dμ`. For `β > 0` it pairs `g` with an exponentially
  integrable overlap. For `β = 0` it uses `h_G ≤ B` almost everywhere. -/
theorem selectedSliceEndpoint_of_selection (hsel : _root_.Zygmund.SingletonSlices.OrderedSliceSelection) :
    SelectedSliceEndpoint := by
  intro n hn N s A B β hs hB hβ
  have hs0 : 0 < s := by linarith
  -- The slice strong maximal constant, uniform over the block dimensions.
  obtain ⟨C₁, hC₁⟩ := _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N
    (fun (d : Fin (n + 1) → ℕ) (C : ℝ) => ∀ v : Point (fun i : Fin n => d i.castSucc) → ℝ,
      (∀ x, 0 < v x) → LocallyIntegrable v volume → ApBound s A v → StrongMaximalBound s C v)
    (by
      intro d C C' hCC' h v hv0 hv hAp D' E' hE'
      exact (h v hv0 hv hAp D' E' hE').trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCC') le_rfl))
    (fun d hd => _root_.Zygmund.DyadicFamilies.Slicing.exists_strongMaximalBound_of_weightedFullGridMaximal
      _root_.Zygmund.DyadicFamilies.Maximal.weightedFullGridMaximal (fun i : Fin n => d i.castSucc)
      (fun i => hd i.castSucc)
      s A hs)
  obtain ⟨C_mom, -, hC_mom⟩ := exists_measure_setShadow_le_of_moments hB hβ
  set K : ℝ := 2 ^ s * max C₁ 0 with hK
  have hK0 : 0 ≤ K := mul_nonneg (Real.rpow_nonneg zero_le_two _) (le_max_right _ _)
  refine ⟨K * C_mom, ?_⟩
  intro d hd hN D hD w hwpos hw hslice E hED hmom
  obtain ⟨hr, hsr, hμr⟩ := Endpoint.positiveRepresentative_slice_data hwpos hw hslice
  set w' := Weighted.positiveRepresentative w with hw'
  set μ := Weighted.weightedMeasure w with hμ
  have hwm : AEStronglyMeasurable w volume := hw.aestronglyMeasurable
  have hμac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  intro f hf lam hlam
  set g : Point d → ℝ := fun x => |f x| / lam with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (abs_nonneg _) hlam.le
  have hgm : AEMeasurable g μ :=
    (continuous_abs.measurable.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).div_const
      lam
  refine Endpoint.measure_levelSet_le_of_finite μ rectangleIco
    ((Endpoint.gridRectangles_countable D).mono hED) f lam _ ?_
  intro F hF hFsub
  have hFE : F ⊆ E := fun R hR => (hFsub hR).1
  rw [← setShadow_eq_biUnion rectangleIco F]
  -- The testing condition `μ(I) ≤ ∫_I g dμ` on `F`.
  have htest : ∀ R ∈ F, μ (rectangleIco R) ≤ ∫⁻ y in rectangleIco R, ENNReal.ofReal (g y) ∂μ := by
    intro R hR
    have h1 := Endpoint.one_lt_div_of_lt_div hlam (hFsub hR).2
    rw [← Endpoint.lintegral_ofReal_abs_div μ _ f hlam] at h1
    obtain ⟨-, h3⟩ := Endpoint.ne_top_and_le_of_one_lt_div h1
    refine h3.trans_eq (lintegral_congr fun y => ?_)
    rw [hg, abs_div, abs_of_pos hlam]
  -- The selection `G ⊆ F` of the Córdoba–Fefferman selection.
  obtain ⟨G, hGsel⟩ := hsel n hn d hd D hD F hF (hFE.trans hED)
  have hmomG := hmom F hFE hF G hGsel
  obtain ⟨hGF, hinc, -, hslices⟩ := hGsel
  have hGfin : G.Finite := hF.subset hGF
  have hGD : G ⊆ gridRectangles D := hGF.trans (hFE.trans hED)
  -- Comparison of the shadows of the original and selected families: `μ(sh F) ≤ 2^s C₁ μ(sh G)`.
  have hsel_sh : μ (setShadow rectangleIco F) ≤ ENNReal.ofReal K * μ (setShadow rectangleIco G) := by
    rw [← hμr, weightedMeasure_setShadow_eq_lintegral hr.2.aestronglyMeasurable hF,
      weightedMeasure_setShadow_eq_lintegral hr.2.aestronglyMeasurable hGfin,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hsr, Endpoint.ae_locallyIntegrable_slice hr.2] with t hAp hloc
    have hst := hC₁ d hd hN (fun x' => w' (appendLastPoint x' t)) (fun _ => hr.1 _) hloc hAp
    have hmeas := measure_le_of_haloIco hs0 hst (fun i : Fin n => D i.castSucc)
      (measurableSet_setShadow_of_finite measurableSet_rectangleIco (sliceFamilyIco_finite hF t))
      (measurableSet_setShadow_of_finite measurableSet_rectangleIco
        (sliceFamilyIco_finite hGfin t))
      (hslices t).2
    refine hmeas.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg zero_le_two _)
  -- The moments `∫ h_G^q dμ ≤ (B q^β)^q μ(sh G)` for `q ≥ 2`.
  have hmom_q : ∀ q : ℝ, 2 ≤ q → ∫⁻ x, setOverlap rectangleIco G x ^ q ∂μ ≤
      ENNReal.ofReal ((B * q ^ β) ^ q) * μ (setShadow rectangleIco G) := by
    intro q hq
    have hq0 : 0 < q := by linarith
    rw [hμ, lintegral_setOverlap_rpow_eq hD hGD hinc hGfin hwm q,
      weightedMeasure_setShadow_eq_lintegral hwm hGfin,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hmomG q hq] with t ht
    exact lintegral_rpow_le_of_eLpNorm_le
      (measurable_setOverlap_of_finite measurableSet_rectangleIco
        (sliceFamilyIco_finite hGfin t)).aemeasurable
      hq0 (mul_nonneg hB.le (Real.rpow_nonneg hq0.le β)) ht
  -- `μ(sh G) < ∞`.
  have hGsh : μ (setShadow rectangleIco G) ≠ ∞ := by
    obtain ⟨u, rfl⟩ := hGfin.exists_finset_coe
    rw [setShadow_finset]
    refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le u _)
    refine ENNReal.sum_ne_top.2 fun R _ => ?_
    rw [Endpoint.measure_rectangleIco hμac R]
    exact Endpoint.withDensity_rectangle_ne_top hw R
  -- The selected-family argument and comparison of the shadows of the original and selected families.
  have hG_bound := hC_mom μ rectangleIco measurableSet_rectangleIco G hGfin hGsh hmom_q g hgm hg0
    (fun R hR => htest R (hGF hR))
  have hfinal : μ (setShadow rectangleIco F) ≤
      ENNReal.ofReal (K * C_mom) * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz β (g x)) ∂μ :=
    calc μ (setShadow rectangleIco F)
        ≤ ENNReal.ofReal K * μ (setShadow rectangleIco G) := hsel_sh
      _ ≤ ENNReal.ofReal K *
            (ENNReal.ofReal C_mom * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz β (g x)) ∂μ) :=
          mul_le_mul' le_rfl hG_bound
      _ = ENNReal.ofReal (K * C_mom) * ∫⁻ x, ENNReal.ofReal (logPowerOrlicz β (g x)) ∂μ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hK0]
  exact hfinal

/-- **Endpoint from overlap on the selected slices**, with the
subfamilies supplied by the half-open Córdoba–Fefferman selection. -/
theorem selectedSliceEndpoint : SelectedSliceEndpoint :=
  selectedSliceEndpoint_of_selection orderedSliceSelection

end

end Zygmund.SingletonSlices
