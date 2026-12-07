module

public import Zygmund.FixedFamily.Forward
public import Zygmund.FixedFamily.Coefficients
public import Zygmund.FixedFamily.EndpointConverse

/-!
# Relations between the optimal exponents

Fix a family `E` and a measure `μ` for which `M_{E,μ}` is bounded on `L²(μ)`.
The sparse estimates range over finite `1/2`-sparse subfamilies. The implications are
* endpoint power `α` ⟹ strong power `α + 1`,
* strong power `β` ⟺ sparse exponential power `1/β` ⟹ endpoint power `β`.
For the optimal exponents `α`, `β`, `γ` (the infima of the admissible powers) these give
`α ≤ β = γ ≤ α + 1`.

The four implications are stated on the sets of admissible powers `endpointPowers`,
`strongPowers` and `exponentialPowers`:
* `strongPower_of_endpointPower`: the passage from the endpoint to strong L^p;
* `exponentialPower_of_strongPower`: the passage from strong L^p to sparse overlap at `η = 1/2`;
* `strongPower_of_exponentialPower`: the passage from strong L^p to sparse overlap at `η = 1/2`, followed by
  the passage from sparse overlap to strong L^p;
* `endpointPower_of_exponentialPower`: the passage from sparse overlap to the endpoint.

The fixed-family estimates use `η h_G`, while the unnormalized sparse overlap bound concerns `h_G`. At `η = 1/2` the two differ by the factor `(1/2)^{1/β}` in the constant `c`
of the exponential and by the factor `2` in the moments.

The strong powers form an upward closed set, because `p' ≥ 1`. A strong power `β`
therefore gives the positive strong powers `β + ε`, hence the sparse exponential and the
endpoint powers `β + ε`, for every `ε > 0`; this covers a strong power `β = 0`.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.DyadicFamilies.FixedFamily

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)}
  {E : Set (Rectangle d)}

/-! ## Rescaling the sparse estimates at `η = 1/2` -/

/-- `c (η x)^r = (c η^r) x^r` on `[0, ∞]`, for `c, η, r ≥ 0`. -/
theorem ofReal_mul_ofReal_mul_rpow {c η r : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) (hr : 0 ≤ r)
    (x : ℝ≥0∞) :
    ENNReal.ofReal c * (ENNReal.ofReal η * x) ^ r = ENNReal.ofReal (c * η ^ r) * x ^ r := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ENNReal.ofReal_rpow_of_nonneg hη hr, ← mul_assoc,
    ← ENNReal.ofReal_mul hc]

/-- At `η = 1/2`, the exponential estimate `∫_{sh G} exp(c (h_G/2)^{1/β}) dμ ≤ C μ(sh G)` of
the passage from strong L^p to sparse overlap is the sparse exponential overlap bound with power `1/β` and the constant
`c (1/2)^{1/β}` in place of `c`. -/
theorem halfSparseExponential_iff_sparseExponentialEstimate {β c C : ℝ} (hc : 0 ≤ c)
    (hβ : 0 < β) :
    HalfSparseExponential μ S E β (c * (1 / 2) ^ (1 / β)) C ↔
      SparseExponentialEstimate μ S E (1 / 2) β c C := by
  unfold HalfSparseExponential SparseExponentialEstimate
  simp_rw [ofReal_mul_ofReal_mul_rpow hc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (one_div_nonneg.2 hβ.le)]

/-- The overlap is twice `h_G/2`: `‖h_G‖_{L^p(μ)} ≤ 2 ‖h_G/2‖_{L^p(μ)}`. -/
theorem eLpNorm_setOverlap_le_two_mul {G : Set (Rectangle d)} (hG : G.Finite)
    (hS : ∀ R ∈ G, MeasurableSet (S R)) (p : ℝ≥0∞) :
    eLpNorm (setOverlap S G) p μ ≤
      2 * eLpNorm (fun x => ENNReal.ofReal (1 / 2) * setOverlap S G x) p μ := by
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
    (measurable_setOverlap hG hS).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [eNorm_eq_self, eNorm_eq_self, ← mul_assoc, h2, one_mul]

/-! ## The strong powers are upward closed -/

/-- A strong estimate with power `β` gives one with every larger power `β'`, since
`p' = p/(p - 1) ≥ 1` for `1 < p ≤ 2`. -/
theorem StrongEstimate.mono {β β' C : ℝ} (hββ' : β ≤ β') (h : StrongEstimate μ S E β C) :
    StrongEstimate μ S E β' (max C 0) := by
  intro p hp1 hp2 f hf
  refine (h p hp1 hp2 f hf).trans ?_
  have hp' : 1 ≤ p / (p - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h0 : 0 ≤ (p / (p - 1)) ^ β := Real.rpow_nonneg (by linarith) _
  have hle : C * (p / (p - 1)) ^ β ≤ max C 0 * (p / (p - 1)) ^ β' :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) h0).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp' hββ') (le_max_right C 0))
  gcongr

/-- The strong powers are upward closed. -/
theorem strongPowers_mono {β β' : ℝ} (hβ : β ∈ strongPowers μ S E) (hββ' : β ≤ β') :
    β' ∈ strongPowers μ S E := by
  obtain ⟨hβ0, C, hC⟩ := hβ
  exact ⟨hβ0.trans hββ', max C 0, hC.mono hββ'⟩

/-! ## The four implications -/

/-- **Endpoint power `α` gives strong power `α + 1`** for a
fixed family of rectangles. -/
theorem strongPower_of_endpointPower (hμ : IsLocallyFiniteMeasure μ)
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) (hX : FiniteExhaustion μ S E) {α : ℝ}
    (hα : α ∈ endpointPowers μ S E) : α + 1 ∈ strongPowers μ S E := by
  obtain ⟨hα0, C, hC⟩ := hα
  obtain ⟨C', hC'⟩ := fixedEndpointStrong α C hα0
  exact ⟨by linarith, C', hC' _ _ μ S E hμ hE hX hC⟩

/-- **Strong power `β > 0` gives sparse exponential power `1/β`**.
By duality (the passage from strong L^p to sparse overlap), the strong estimate
gives the moments `‖h_G/2‖_q ≲ q^β μ(sh G)^{1/q}` for finite `1/2`-sparse `G ⊆ E`, and these
give exponential integrability of `(h_G/2)^{1/β}`. -/
theorem exponentialPower_of_strongPower (hμ : IsLocallyFiniteMeasure μ)
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) (hX : FiniteExhaustion μ S E) {β : ℝ}
    (hβ : β ∈ strongPowers μ S E) (hβ0 : 0 < β) : β ∈ exponentialPowers μ S E := by
  obtain ⟨-, B, hB⟩ := hβ
  have hmom : SparseMomentEstimate μ S E (1 / 2) β B :=
    fixedStrongOverlap β B hβ0 _ _ μ S E hμ hE hX hB (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨c, C, hc, hexp⟩ := sparseMomentsExponential β B hβ0
  have hsp : SparseExponentialEstimate μ S E (1 / 2) β c C :=
    hexp _ _ μ S E hE (1 / 2) (by norm_num) hmom
  exact ⟨hβ0, c * (1 / 2) ^ (1 / β), C, mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _),
    (halfSparseExponential_iff_sparseExponentialEstimate hc.le hβ0).2 hsp⟩

/-- **Sparse exponential power `1/γ` gives strong power `γ`**.
Exponential integrability of `h_G^{1/γ}` over finite
`1/2`-sparse `G ⊆ E` gives the moments `‖h_G‖_q ≲ q^γ μ(sh G)^{1/q}`
(the passage from strong L^p to sparse overlap), and these give the strong estimate with power `γ`
(the passage from sparse overlap to strong L^p). -/
theorem strongPower_of_exponentialPower (hμ : IsLocallyFiniteMeasure μ)
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) (hX : FiniteExhaustion μ S E) {A : ℝ}
    (hA : StrongBound μ S E 2 A) {γ : ℝ} (hγ : γ ∈ exponentialPowers μ S E) :
    γ ∈ strongPowers μ S E := by
  obtain ⟨hγ0, c, C, hc, hexp⟩ := hγ
  -- the constant `c 2^{1/γ}` for `h_G/2` corresponds to `c` for `h_G`
  have hc' : 0 < c * 2 ^ (1 / γ) := mul_pos hc (Real.rpow_pos_of_pos two_pos _)
  have hcc : c * 2 ^ (1 / γ) * (1 / 2) ^ (1 / γ) = c := by
    rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hsp : SparseExponentialEstimate μ S E (1 / 2) γ (c * 2 ^ (1 / γ)) C :=
    (halfSparseExponential_iff_sparseExponentialEstimate hc'.le hγ0).1 (by rwa [hcc])
  obtain ⟨B, hB⟩ := sparseExponentialMoments γ (c * 2 ^ (1 / γ)) C hγ0 hc'
  have hmom : SparseMomentEstimate μ S E (1 / 2) γ B := hB _ _ μ S E hE (1 / 2) (by norm_num) hsp
  obtain ⟨C₀, hC₀⟩ := fixedOverlapStrong γ A hγ0
  refine ⟨hγ0.le, C₀ * (2 * max B 1),
    hC₀ _ _ μ S E (2 * max B 1) (by positivity) hμ hE hX hA ?_⟩
  -- the moments of `h_G` from those of `h_G/2`
  intro G hGE hG hGs q hq
  have hq0 : 0 ≤ q ^ γ := Real.rpow_nonneg (by linarith) _
  calc eLpNorm (setOverlap S G) (ENNReal.ofReal q) μ
      ≤ 2 * eLpNorm (fun x => ENNReal.ofReal (1 / 2) * setOverlap S G x)
          (ENNReal.ofReal q) μ :=
        eLpNorm_setOverlap_le_two_mul hG (fun R hR => (hE R (hGE hR)).1) _
    _ ≤ 2 * (ENNReal.ofReal (B * q ^ γ) * μ (setShadow S G) ^ (1 / q)) := by
        gcongr
        exact hmom G hGE hG hGs q hq
    _ = ENNReal.ofReal (2 * (B * q ^ γ)) * μ (setShadow S G) ^ (1 / q) := by
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
    _ ≤ ENNReal.ofReal (2 * max B 1 * q ^ γ) * μ (setShadow S G) ^ (1 / q) := by
        gcongr ENNReal.ofReal ?_ * _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left B 1) hq0)
          (by norm_num)

/-- **Sparse exponential power `1/γ` gives endpoint power `γ`** for a
fixed family of rectangles. -/
theorem endpointPower_of_exponentialPower (hμ : IsLocallyFiniteMeasure μ)
    (hE : ∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) (hX : FiniteExhaustion μ S E) {A : ℝ}
    (hA : StrongBound μ S E 2 A) {γ : ℝ} (hγ : γ ∈ exponentialPowers μ S E) :
    γ ∈ endpointPowers μ S E := by
  obtain ⟨hγ0, c, C, hc, hexp⟩ := hγ
  obtain ⟨C', hC'⟩ := fixedOverlapEndpoint γ c C A hγ0 hc
  exact ⟨hγ0.le, C', hC' _ _ μ S E hμ hE hX hA hexp⟩

/-! ## The optimal exponents -/

/-- **Relations between the optimal exponents**. For a fixed dyadic or open rectangle family and a locally finite `μ` with `M_{E,μ}` bounded on
`L²(μ)`, the infima `α`, `β`, `γ` of the endpoint, strong and sparse exponential powers
satisfy `α ≤ β = γ ≤ α + 1`.

Every strong power `β` gives the sparse exponential and endpoint powers `β + ε`, `ε > 0`;
hence `γ ≤ β` and `α ≤ β`. Every sparse exponential power is a strong power, so `β ≤ γ`, and
every endpoint power `α'` gives the strong power `α' + 1`, so `β ≤ α + 1`. -/
theorem optimalExponents : OptimalExponents := by
  intro m d μ S E A hμ hS hA hPe hPs hPx
  obtain ⟨hE, hX⟩ := dyadicOrOpenFamilyData m d μ S E hμ hS
  have hbe : BddBelow (endpointPowers μ S E) := ⟨0, fun α hα => hα.1⟩
  have hbs : BddBelow (strongPowers μ S E) := ⟨0, fun β hβ => hβ.1⟩
  have hbx : BddBelow (exponentialPowers μ S E) := ⟨0, fun γ hγ => hγ.1.le⟩
  -- a strong power `β` gives the sparse exponential power `β + ε` for every `ε > 0`
  have hadd : ∀ β ∈ strongPowers μ S E, ∀ ε : ℝ, 0 < ε → β + ε ∈ exponentialPowers μ S E :=
    fun β hβ ε hε => exponentialPower_of_strongPower hμ hE hX
      (strongPowers_mono hβ (le_add_of_nonneg_right hε.le)) (by linarith [hβ.1])
  have hβγ : sInf (strongPowers μ S E) = sInf (exponentialPowers μ S E) := by
    refine le_antisymm (csInf_le_csInf hbs hPx fun γ hγ =>
      strongPower_of_exponentialPower hμ hE hX hA hγ) ?_
    exact le_csInf hPs fun β hβ => le_of_forall_pos_le_add fun ε hε =>
      csInf_le hbx (hadd β hβ ε hε)
  refine ⟨?_, hβγ, ?_⟩
  · exact le_csInf hPs fun β hβ => le_of_forall_pos_le_add fun ε hε =>
      csInf_le hbe (endpointPower_of_exponentialPower hμ hE hX hA (hadd β hβ ε hε))
  · rw [← hβγ]
    have hβα : sInf (strongPowers μ S E) - 1 ≤ sInf (endpointPowers μ S E) :=
      le_csInf hPe fun α hα => by
        have := csInf_le hbs (strongPower_of_endpointPower hμ hE hX hα)
        linarith
    linarith

end

end Zygmund.DyadicFamilies.FixedFamily
