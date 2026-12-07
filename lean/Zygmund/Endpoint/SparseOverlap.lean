module

public import Zygmund.Endpoint.SparseMaximal
public import Zygmund.Endpoint.Specification.RectangleAndWeightIdentities

/-!
# Sparse `Φ`-Zygmund overlap from the dyadic Zygmund estimate

The second half of the proof of the sparse overlap under the slice condition. Given the `L^p` bound
`‖M f‖_{L^p(μ)}^p ≲ (p - 1)^{-n} ‖f‖_{L^p(μ)}^p` (`1 < p ≤ 2`) of `SparseMaximal`, the duality
calculation in the proof of the sparse overlap gives, for an `η`-sparse family `G`,
`‖h_G‖_{L^q(μ)}^q ≤ (C η^{-1} q^n)^q μ(sh G)` for `q ≥ 2`:
```
∫ h_G g dμ = ∑_{I ∈ G} μ(I) ⟨g⟩_I ≤ η^{-1} ∑_{I ∈ G} ∫_{E_I} M g dμ ≤ η^{-1} ∫_{sh G} M g dμ
           ≤ η^{-1} μ(sh G)^{1/q} ‖M g‖_{L^{q'}(μ)}.
```
Here the duality is carried out with the test function `g = h_G^{q-1}`, for which
`∫ h_G g dμ = ∫ h_G^q dμ = ‖g‖_{L^{q'}(μ)}^{q'}`; for a finite family this quantity is finite and
may be divided out. Countable families follow by monotone convergence over finite subfamilies.
The passage from moments to exponential integrability is that of the proof of the sparse overlap,
`lintegral_exp_le_of_moments_tail`.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

noncomputable section

/-! ## Rectangles, shadows, overlaps and maximal functions -/

section General

variable {m : ℕ} {d : Fin m → ℕ}

theorem measurableSet_rectangle (R : Rectangle d) : MeasurableSet (rectangle R) := by
  rw [rectangle_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem rectangle_subset_shadow {G : Set (Rectangle d)} {R : Rectangle d} (hR : R ∈ G) :
    rectangle R ⊆ shadow G :=
  subset_iUnion (fun R : G => rectangle R.1) ⟨R, hR⟩

theorem shadow_mono {F G : Set (Rectangle d)} (h : F ⊆ G) : shadow F ⊆ shadow G := by
  intro x hx
  obtain ⟨R, hx⟩ := mem_iUnion.mp hx
  exact rectangle_subset_shadow (h R.2) hx

theorem measurableSet_shadow {G : Set (Rectangle d)} (hG : G.Countable) :
    MeasurableSet (shadow G) := by
  have := hG.to_subtype
  exact MeasurableSet.iUnion fun R => measurableSet_rectangle R.1

/-- Sparseness passes to subfamilies, with the same sets `E_I`. -/
theorem MeasureSparse.mono {μ : Measure (Point d)} {eta : ℝ} {F G : Set (Rectangle d)}
    (h : MeasureSparse μ eta G) (hFG : F ⊆ G) : MeasureSparse μ eta F := by
  obtain ⟨E, hE, hd⟩ := h
  exact ⟨E, fun R hR => hE R (hFG hR), hd.mono hFG⟩

/-- `M_{F,μ} ≤ M_{G,μ}` for `F ⊆ G`. -/
theorem setAverageMaximal_mono_family (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) {F G : Set (Rectangle d)} (h : F ⊆ G)
    (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal μ S F f x ≤ setAverageMaximal μ S G f x :=
  biSup_mono fun _ hR => h hR

/-- For a countable family of measurable sets, the maximal function is a countable supremum
of constant multiples of indicators, hence measurable. -/
theorem measurable_setAverageMaximal (μ : Measure (Point d))
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)} (hG : G.Countable)
    (hS : ∀ R ∈ G, MeasurableSet (S R)) (f : Point d → ℝ) :
    Measurable (setAverageMaximal μ S G f) := by
  unfold setAverageMaximal
  refine Measurable.biSup (f := fun R x => ⨆ (_ : x ∈ S R),
    (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)) G hG fun R hR => ?_
  have : (fun x => ⨆ (_ : x ∈ S R), (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R)) =
      (S R).indicator fun _ => (∫⁻ y in S R, ENNReal.ofReal |f y| ∂μ) / μ (S R) := by
    classical
    funext x
    simp [iSup_eq_if, Set.indicator_apply]
  rw [this]
  exact measurable_const.indicator (hS R hR)

/-- The overlap of a finite family is the finite sum of the indicators. -/
theorem overlap_finset (F : Finset (Rectangle d)) (x : Point d) :
    overlap (↑F : Set (Rectangle d)) x =
      ∑ R ∈ F, (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) x :=
  Finset.tsum_subtype F fun R => (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) x

theorem measurable_overlap_finset (F : Finset (Rectangle d)) :
    Measurable (overlap (↑F : Set (Rectangle d))) := by
  rw [funext (overlap_finset F)]
  exact Finset.measurable_sum F fun R _ => measurable_const.indicator (measurableSet_rectangle R)

/-- The overlap of `G` is the supremum of the overlaps of its finite subfamilies. -/
theorem overlap_eq_iSup (G : Set (Rectangle d)) (x : Point d) :
    overlap G x = ⨆ s : Finset G,
      overlap (↑(s.map (Function.Embedding.subtype (· ∈ G))) : Set (Rectangle d)) x := by
  rw [overlap, tsum_eq_iSup_sum]
  congr 1
  funext s
  rw [overlap_finset, Finset.sum_map]
  rfl

theorem measurable_overlap {G : Set (Rectangle d)} (hG : G.Countable) :
    Measurable (overlap G) := by
  have := hG.to_subtype
  rw [funext (overlap_eq_iSup G)]
  exact Measurable.iSup fun s => measurable_overlap_finset _

end General

/-! ## Moments of the overlap by duality -/

/-- The numerical step closing the duality argument:
`η^{-q} (K (q-1)^n)^{q-1} ≤ (max(K,1) η^{-1} q^n)^q` for `q ≥ 2`. -/
theorem duality_constant_le {K q eta : ℝ} (hK : 0 < K) (hq : 2 ≤ q) (heta : 0 < eta) (n : ℕ) :
    eta⁻¹ ^ q * (K * (q - 1) ^ n) ^ (q - 1) ≤ (max K 1 * eta⁻¹ * q ^ n) ^ q := by
  have hq1 : 0 ≤ q - 1 := by linarith
  have hqn : 0 ≤ q ^ n := pow_nonneg (by linarith) n
  have heta' : 0 ≤ eta⁻¹ := inv_nonneg.mpr heta.le
  have hK1 : 0 ≤ max K 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : 0 ≤ K * (q - 1) ^ n := mul_nonneg hK.le (pow_nonneg hq1 n)
  have h2 : K * (q - 1) ^ n ≤ max K 1 * q ^ n :=
    mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hq1 (by linarith) n) (pow_nonneg hq1 n) hK1
  have h3 : 1 ≤ max K 1 * q ^ n :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ (by linarith))
  calc eta⁻¹ ^ q * (K * (q - 1) ^ n) ^ (q - 1)
      ≤ eta⁻¹ ^ q * (max K 1 * q ^ n) ^ (q - 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1 h2 hq1) (Real.rpow_nonneg heta' _)
    _ ≤ eta⁻¹ ^ q * (max K 1 * q ^ n) ^ q :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h3 (by linarith))
          (Real.rpow_nonneg heta' _)
    _ = (max K 1 * eta⁻¹ * q ^ n) ^ q := by
        rw [show max K 1 * eta⁻¹ * q ^ n = (max K 1 * q ^ n) * eta⁻¹ by ring,
          Real.mul_rpow (mul_nonneg hK1 hqn) heta', mul_comm]

/-- The moment bound of the duality calculation in the proof of the sparse overlap, for a finite
`η`-sparse family `F ⊆ Z` of rectangles of finite measure, assuming the `L^p` bound
`∫ (M_{Z,μ} f)^p dμ ≤ K (p - 1)^{-n} ∫ |f|^p dμ`, `1 < p ≤ 2`:
`∫ h_F^q dμ ≤ (max(K,1) η^{-1} q^n)^q μ(sh F)` for `q ≥ 2`.
The duality is tested with `g = h_F^{q-1}` and `p = q' = q/(q-1)`, so `(p - 1)^{-1} = q - 1`. -/
theorem lintegral_overlap_rpow_le_of_finset {n : ℕ} {d : Fin (n + 1) → ℕ}
    {μ : Measure (Point d)} (hμ : μ ≪ volume) {Z : Set (Rectangle d)} {K : ℝ} (hK : 0 < K)
    (hM : ∀ p : ℝ, 1 < p → p ≤ 2 → ∀ f : Point d → ℝ, AEStronglyMeasurable f μ →
      ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ < ∞ →
      ∫⁻ x, setAverageMaximal μ rectangle Z f x ^ p ∂μ ≤
        ENNReal.ofReal (K * ((p - 1)⁻¹) ^ n) * ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ)
    (F : Finset (Rectangle d)) (hFZ : (↑F : Set (Rectangle d)) ⊆ Z)
    (hfin : ∀ R ∈ F, μ (rectangle R) ≠ ∞) {eta : ℝ} (heta : 0 < eta)
    (hsp : MeasureSparse μ eta ↑F) {q : ℝ} (hq : 2 ≤ q) :
    ∫⁻ x, overlap (↑F : Set (Rectangle d)) x ^ q ∂μ ≤
      ENNReal.ofReal ((max K 1 * eta⁻¹ * q ^ n) ^ q) * μ (shadow ↑F) := by
  obtain ⟨E, hE, hEd⟩ := hsp
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hq10 : q - 1 ≠ 0 := (by linarith : (0 : ℝ) < q - 1).ne'
  have hqne : q ≠ 0 := hq0.ne'
  set h : Point d → ℝ≥0∞ := overlap (↑F : Set (Rectangle d)) with hh
  have hhm : Measurable h := measurable_overlap_finset F
  -- `h ≤ #F`, and `h = 0` off the shadow
  have hh_le : ∀ x, h x ≤ F.card := by
    intro x
    rw [hh, overlap_finset]
    calc ∑ R ∈ F, (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ ∑ R ∈ F, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun R _ => by
            by_cases hxR : x ∈ rectangle R <;> simp [hxR]
      _ = F.card := by simp
  have hh_ne_top : ∀ x, h x ≠ ∞ := fun x =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (hh_le x)
  have hh_zero : ∀ x ∉ shadow (↑F : Set (Rectangle d)), h x = 0 := by
    intro x hx
    rw [hh, overlap_finset]
    refine Finset.sum_eq_zero fun R hR => ?_
    have hxR : x ∉ rectangle R := fun hxR => hx (rectangle_subset_shadow (Finset.mem_coe.mpr hR) hxR)
    simp [hxR]
  have hshF : shadow (↑F : Set (Rectangle d)) = ⋃ R ∈ F, rectangle R := by
    ext x
    simp [shadow]
  have hshm : MeasurableSet (shadow (↑F : Set (Rectangle d))) := by
    rw [hshF]
    exact Finset.measurableSet_biUnion F fun R _ => measurableSet_rectangle R
  have hsh_fin : μ (shadow (↑F : Set (Rectangle d))) ≠ ∞ := by
    rw [hshF]
    exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun R hR => hfin R hR)
      (measure_biUnion_finset_le F _)
  -- `A = ∫ h^q dμ` is finite
  set A := ∫⁻ x, h x ^ q ∂μ with hA
  have hA_fin : A ≠ ∞ := by
    have hpt : ∀ x, h x ^ q ≤
        (F.card : ℝ≥0∞) ^ q * (shadow (↑F : Set (Rectangle d))).indicator 1 x := by
      intro x
      by_cases hx : x ∈ shadow (↑F : Set (Rectangle d))
      · rw [indicator_of_mem hx, Pi.one_apply, mul_one]
        exact ENNReal.rpow_le_rpow (hh_le x) hq0.le
      · rw [hh_zero x hx, ENNReal.zero_rpow_of_pos hq0]
        positivity
    refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
    rw [lintegral_const_mul _ (measurable_one.indicator hshm), lintegral_indicator_one hshm]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le (ENNReal.natCast_ne_top _))
      hsh_fin
  -- the test function `g = h^{q-1}`
  set g : Point d → ℝ := fun x => (h x).toReal ^ (q - 1) with hg
  have hgm : Measurable g := hhm.ennreal_toReal.pow_const _
  have hg0 : ∀ x, 0 ≤ g x := fun x => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hhq : ∀ x, h x ^ q = h x * ENNReal.ofReal |g x| := by
    intro x
    rw [abs_of_nonneg (hg0 x), hg, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (by linarith), ENNReal.ofReal_toReal (hh_ne_top x)]
    rcases eq_or_ne (h x) 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_pos hq0, zero_mul]
    · conv_lhs => rw [show q = 1 + (q - 1) by ring]
      rw [ENNReal.rpow_add _ _ h0 (hh_ne_top x), ENNReal.rpow_one]
  -- the conjugate exponent `q' = q/(q-1) ∈ (1, 2]`
  set q' := q / (q - 1) with hq'
  have hconj : q.HolderConjugate q' := Real.HolderConjugate.conjExponent hq1
  have hq'1 : 1 < q' := by
    rw [hq', lt_div_iff₀ (by linarith)]
    linarith
  have hq'2 : q' ≤ 2 := by
    rw [hq', div_le_iff₀ (by linarith)]
    linarith
  have hq'inv : (q' - 1)⁻¹ = q - 1 := by
    rw [hq']
    field_simp
    ring
  have hgq' : ∀ x, ENNReal.ofReal (|g x| ^ q') = h x ^ q := by
    intro x
    rw [abs_of_nonneg (hg0 x), hg, ← Real.rpow_mul ENNReal.toReal_nonneg,
      show (q - 1) * q' = q by rw [hq']; field_simp,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0.le,
      ENNReal.ofReal_toReal (hh_ne_top x)]
  -- the maximal function of the finite family, which is measurable
  set Mg : Point d → ℝ≥0∞ := setAverageMaximal μ rectangle (↑F : Set (Rectangle d)) g with hMg
  have hMgm : Measurable Mg :=
    measurable_setAverageMaximal μ F.countable_toSet (fun R _ => measurableSet_rectangle R) g
  -- sparseness: `μ(I) ⟨g⟩_I ≤ η^{-1} ∫_{E_I} M g dμ`
  have hsparse : ∀ R ∈ F, ∫⁻ y in rectangle R, ENNReal.ofReal |g y| ∂μ ≤
      ENNReal.ofReal eta⁻¹ * ∫⁻ y in E R, Mg y ∂μ := by
    intro R hR
    obtain ⟨hEm, hER, hEμ⟩ := hE R hR
    set I := ∫⁻ y in rectangle R, ENNReal.ofReal |g y| ∂μ with hI
    have havg : ∀ y ∈ E R, I / μ (rectangle R) ≤ Mg y := by
      intro y hy
      rw [hMg]
      unfold setAverageMaximal
      exact le_iSup₂_of_le R (Finset.mem_coe.mpr hR) (le_iSup_of_le (hER hy) le_rfl)
    have hμR : μ (rectangle R) ≤ ENNReal.ofReal eta⁻¹ * μ (E R) := by
      calc μ (rectangle R)
          = ENNReal.ofReal eta⁻¹ * (ENNReal.ofReal eta * μ (rectangle R)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr heta.le),
              inv_mul_cancel₀ heta.ne', ENNReal.ofReal_one, one_mul]
        _ ≤ _ := mul_le_mul' le_rfl hEμ
    have hEm' : NullMeasurableSet (E R) μ := hEm.mono_ac hμ
    rcases eq_or_ne (μ (rectangle R)) 0 with h0 | h0
    · rw [hI, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
      positivity
    calc I = μ (rectangle R) * (I / μ (rectangle R)) :=
          (ENNReal.mul_div_cancel h0 (hfin R hR)).symm
      _ ≤ ENNReal.ofReal eta⁻¹ * μ (E R) * (I / μ (rectangle R)) := mul_le_mul' hμR le_rfl
      _ = ENNReal.ofReal eta⁻¹ * ∫⁻ y in E R, I / μ (rectangle R) ∂μ := by
          rw [setLIntegral_const, mul_assoc, mul_comm (μ (E R))]
      _ ≤ _ := mul_le_mul' le_rfl
          (lintegral_mono_ae ((ae_restrict_mem₀ hEm').mono fun y hy => havg y hy))
  -- summing over `F`: `∫ h^q dμ ≤ η^{-1} ∫_{sh F} M g dμ`
  have hsum : A ≤ ENNReal.ofReal eta⁻¹ * ∫⁻ x in shadow (↑F : Set (Rectangle d)), Mg x ∂μ := by
    have hsplit : ∀ x, h x * ENNReal.ofReal |g x| =
        ∑ R ∈ F, (rectangle R).indicator (fun y => ENNReal.ofReal |g y|) x := by
      intro x
      rw [hh, overlap_finset, Finset.sum_mul]
      refine Finset.sum_congr rfl fun R _ => ?_
      by_cases hxR : x ∈ rectangle R <;> simp [hxR]
    calc A = ∫⁻ x, h x * ENNReal.ofReal |g x| ∂μ := lintegral_congr hhq
      _ = ∑ R ∈ F, ∫⁻ y in rectangle R, ENNReal.ofReal |g y| ∂μ := by
          rw [lintegral_congr hsplit, lintegral_finsetSum
            (f := fun R y => (rectangle R).indicator (fun y => ENNReal.ofReal |g y|) y) F
            fun R _ => (ENNReal.measurable_ofReal.comp
              (continuous_abs.measurable.comp hgm)).indicator (measurableSet_rectangle R)]
          exact Finset.sum_congr rfl fun R _ => lintegral_indicator (measurableSet_rectangle R) _
      _ ≤ ∑ R ∈ F, ENNReal.ofReal eta⁻¹ * ∫⁻ y in E R, Mg y ∂μ := Finset.sum_le_sum hsparse
      _ = ENNReal.ofReal eta⁻¹ * ∫⁻ y in ⋃ R ∈ F, E R, Mg y ∂μ := by
          rw [← Finset.mul_sum, lintegral_biUnion_finset₀]
          · exact fun R hR S hS hRS => (hEd hR hS hRS).aedisjoint
          · exact fun R hR => (hE R hR).1.mono_ac hμ
      _ ≤ _ := by
          refine mul_le_mul' le_rfl (lintegral_mono_set ?_)
          intro y hy
          simp only [mem_iUnion] at hy
          obtain ⟨R, hR, hyE⟩ := hy
          exact rectangle_subset_shadow (Finset.mem_coe.mpr hR) ((hE R hR).2.1 hyE)
  -- Hölder: `∫_{sh F} M g dμ ≤ μ(sh F)^{1/q} ‖M g‖_{L^{q'}(μ)}`
  have hhold : ∫⁻ x in shadow (↑F : Set (Rectangle d)), Mg x ∂μ ≤
      μ (shadow (↑F : Set (Rectangle d))) ^ (1 / q) * (∫⁻ x, Mg x ^ q' ∂μ) ^ (1 / q') := by
    have h1 : ∫⁻ x in shadow (↑F : Set (Rectangle d)), Mg x ∂μ =
        ∫⁻ x, ((shadow (↑F : Set (Rectangle d))).indicator (1 : Point d → ℝ≥0∞) * Mg) x ∂μ := by
      rw [← lintegral_indicator hshm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ shadow (↑F : Set (Rectangle d)) <;> simp [hx]
    have h2 : ∫⁻ x, (shadow (↑F : Set (Rectangle d))).indicator (1 : Point d → ℝ≥0∞) x ^ q ∂μ =
        μ (shadow (↑F : Set (Rectangle d))) := by
      rw [← lintegral_indicator_one hshm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ shadow (↑F : Set (Rectangle d)) <;>
        simp [hx, ENNReal.zero_rpow_of_pos hq0]
    rw [h1, ← h2]
    exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
      (measurable_one.indicator hshm).aemeasurable hMgm.aemeasurable
  -- the `L^{q'}` bound: `‖M g‖_{q'}^{q'} ≤ K (q - 1)^n ∫ h^q dμ`
  have hB : ∫⁻ x, Mg x ^ q' ∂μ ≤ ENNReal.ofReal (K * (q - 1) ^ n) * A := by
    calc ∫⁻ x, Mg x ^ q' ∂μ ≤ ∫⁻ x, setAverageMaximal μ rectangle Z g x ^ q' ∂μ :=
          lintegral_mono fun x => ENNReal.rpow_le_rpow
            (setAverageMaximal_mono_family μ rectangle hFZ g x) (by linarith)
      _ ≤ ENNReal.ofReal (K * ((q' - 1)⁻¹) ^ n) * ∫⁻ x, ENNReal.ofReal (|g x| ^ q') ∂μ :=
          hM q' hq'1 hq'2 g hgm.aestronglyMeasurable
            (by rw [lintegral_congr hgq']; exact hA_fin.lt_top)
      _ = ENNReal.ofReal (K * (q - 1) ^ n) * A := by rw [hq'inv, lintegral_congr hgq']
  -- combining: `A ≤ η^{-1} μ(sh F)^{1/q} (K (q-1)^n A)^{1/q'}`, then divide by `A^{1/q'}`
  set s := μ (shadow (↑F : Set (Rectangle d))) with hs
  set κ := ENNReal.ofReal (K * (q - 1) ^ n) with hκ
  set c := ENNReal.ofReal eta⁻¹ with hc
  have hmain : A ≤ c * (s ^ (1 / q) * (κ * A) ^ (1 / q')) :=
    hsum.trans (mul_le_mul' le_rfl (hhold.trans (mul_le_mul' le_rfl
      (ENNReal.rpow_le_rpow hB (by positivity)))))
  rcases eq_or_ne A 0 with hA0 | hA0
  · rw [hA0]
    positivity
  have hqq' : 1 / q' * q = q - 1 := by
    rw [hq']
    field_simp
  have hpow : A ^ q ≤ c ^ q * s * κ ^ (q - 1) * A ^ (q - 1) := by
    calc A ^ q ≤ (c * (s ^ (1 / q) * (κ * A) ^ (1 / q'))) ^ q := ENNReal.rpow_le_rpow hmain hq0.le
      _ = c ^ q * s * κ ^ (q - 1) * A ^ (q - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hqne, ENNReal.rpow_one, hqq',
          ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ q - 1 by linarith)]
        ring
  have hsplitA : A ^ q = A ^ (q - 1) * A := by
    conv_lhs => rw [show q = (q - 1) + 1 by ring]
    rw [ENNReal.rpow_add _ _ hA0 hA_fin, ENNReal.rpow_one]
  have hA1 : A ^ (q - 1) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hA_fin).ne'
  have hA2 : A ^ (q - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hA_fin
  have hA_le : A ≤ c ^ q * s * κ ^ (q - 1) := by
    calc A = (A ^ (q - 1))⁻¹ * (A ^ (q - 1) * A) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hA1 hA2, one_mul]
      _ ≤ (A ^ (q - 1))⁻¹ * (A ^ (q - 1) * (c ^ q * s * κ ^ (q - 1))) := by
          refine mul_le_mul' le_rfl ?_
          rw [← hsplitA, mul_comm (A ^ (q - 1))]
          exact hpow
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hA1 hA2, one_mul]
  calc A ≤ c ^ q * s * κ ^ (q - 1) := hA_le
    _ = ENNReal.ofReal (eta⁻¹ ^ q * (K * (q - 1) ^ n) ^ (q - 1)) * s := by
        rw [hc, hκ, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr heta.le) hq0.le,
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK.le (pow_nonneg (by linarith) n))
            (by linarith),
          ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr heta.le) _)]
        ring
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal (duality_constant_le hK hq heta n)) le_rfl

/-- The moment bound for a countable `η`-sparse family `G ⊆ Z` with `μ(sh G) < ∞`, by monotone
convergence over its finite subfamilies. -/
theorem lintegral_overlap_rpow_le {n : ℕ} {d : Fin (n + 1) → ℕ}
    {μ : Measure (Point d)} (hμ : μ ≪ volume) {Z : Set (Rectangle d)} {K : ℝ} (hK : 0 < K)
    (hM : ∀ p : ℝ, 1 < p → p ≤ 2 → ∀ f : Point d → ℝ, AEStronglyMeasurable f μ →
      ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ < ∞ →
      ∫⁻ x, setAverageMaximal μ rectangle Z f x ^ p ∂μ ≤
        ENNReal.ofReal (K * ((p - 1)⁻¹) ^ n) * ∫⁻ x, ENNReal.ofReal (|f x| ^ p) ∂μ)
    {G : Set (Rectangle d)} (hG : G.Countable) (hGZ : G ⊆ Z) (hfin : μ (shadow G) ≠ ∞)
    {eta : ℝ} (heta : 0 < eta) (hsp : MeasureSparse μ eta G) {q : ℝ} (hq : 2 ≤ q) :
    ∫⁻ x, overlap G x ^ q ∂μ ≤
      ENNReal.ofReal ((max K 1 * eta⁻¹ * q ^ n) ^ q) * μ (shadow G) := by
  have := hG.to_subtype
  have hq0 : 0 < q := by linarith
  set F : Finset G → Finset (Rectangle d) :=
    fun s => s.map (Function.Embedding.subtype (· ∈ G)) with hF
  have hFG : ∀ s, (↑(F s) : Set (Rectangle d)) ⊆ G := by
    intro s R hR
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hR
    exact a.2
  have hpow : ∀ x, overlap G x ^ q = ⨆ s, overlap (↑(F s) : Set (Rectangle d)) x ^ q := by
    intro x
    rw [overlap_eq_iSup G x, ← ENNReal.orderIsoRpow_apply q hq0, OrderIso.map_iSup]
    simp only [ENNReal.orderIsoRpow_apply]
    rfl
  have hmono : Monotone fun s x => overlap (↑(F s) : Set (Rectangle d)) x ^ q := by
    intro s t hst x
    refine ENNReal.rpow_le_rpow ?_ hq0.le
    rw [overlap_finset, overlap_finset]
    exact Finset.sum_le_sum_of_subset (Finset.map_subset_map.mpr hst)
  calc ∫⁻ x, overlap G x ^ q ∂μ
      = ⨆ s, ∫⁻ x, overlap (↑(F s) : Set (Rectangle d)) x ^ q ∂μ := by
        rw [lintegral_congr hpow]
        exact lintegral_iSup_directed
          (fun s => ((measurable_overlap_finset _).pow_const _).aemeasurable) hmono.directed_le
    _ ≤ _ := by
        refine iSup_le fun s => ?_
        refine (lintegral_overlap_rpow_le_of_finset hμ hK hM (F s) ((hFG s).trans hGZ)
          (fun R hR => ne_top_of_le_ne_top hfin
            (measure_mono (rectangle_subset_shadow (hFG s (Finset.mem_coe.mpr hR)))))
          heta (MeasureSparse.mono hsp (hFG s)) hq).trans ?_
        exact mul_le_mul' le_rfl (measure_mono (shadow_mono (hFG s)))

/-! ## The exponential estimate -/

/-- On finite values, the exponential on `[0, ∞]` is the real exponential. -/
theorem exp_ofReal {r : ℝ} (hr : 0 ≤ r) : exp (ENNReal.ofReal r) = ENNReal.ofReal (Real.exp r) := by
  rw [Zygmund.RectangleGeometry.exp, EReal.coe_ennreal_ofReal, max_eq_left hr, EReal.exp_coe]

/-- The cubes of one scale of a dyadic grid are pairwise disjoint with nonempty interiors,
hence countable. -/
theorem countable_cubes {k : ℕ} (D : CubeGrid k) (j : ℤ) : (D.cubes j).Countable := by
  refine Set.PairwiseDisjoint.countable_of_nonempty_interior
    (s := fun Q : BoxIntegral.Box (Fin k) => (Q : Set (Fin k → ℝ))) (D.pairwise_disjoint j)
    fun Q _ => ?_
  refine ⟨fun i => (Q.lower i + Q.upper i) / 2, mem_interior.mpr
    ⟨univ.pi fun i => Ioo (Q.lower i) (Q.upper i), ?_,
      isOpen_set_pi finite_univ fun i _ => isOpen_Ioo, ?_⟩⟩
  · intro x hx
    rw [BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def]
    intro i
    have := hx i (mem_univ i)
    exact ⟨this.1, this.2.le⟩
  · intro i _
    have := Q.lower_lt_upper i
    constructor <;> linarith

/-- A dyadic `Φ`-Zygmund family is countable. -/
theorem countable_dyadicZygmundRectangles {n : ℕ} {d : Fin (n + 1) → ℕ}
    (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ) :
    (dyadicZygmundRectangles D Phi).Countable := by
  refine (countable_iUnion fun k : Fin n → ℤ => countable_pi fun i =>
    countable_cubes (D i) ((Fin.snoc k (Phi k) : Fin (n + 1) → ℤ) i)).mono ?_
  intro R ⟨k, hk⟩
  exact mem_iUnion.mpr ⟨k, hk⟩

/-- The sparse overlap under the slice condition from the dyadic Zygmund estimate by slicing: if `M_{Z_Φ,μ}` satisfies the
`L log^{m-2} L` endpoint estimate with constant `C`, then every `η`-sparse `G ⊆ Z_Φ` satisfies
`∫_{sh G} exp(c (η h_G)^{1/(m-1)}) dμ ≤ C' μ(sh G)` with `c, C'` depending only on `m` and `C`.
The `L^p` bound (`lintegral_maximal_rpow_le`), the duality moments
(`lintegral_overlap_rpow_le`, with `M_{G,μ} ≤ M_{Z_Φ,μ}`) and the passage from moments to
exponential integrability of the sparse overlap (`lintegral_exp_le_of_moments_tail` with
`j = m - 1`: Chebyshev's inequality with the optimized real exponent, the stretched-exponential
tail and the exponential layer-cake formula) combine. The last step is applied on `S = sh G`
to the real-valued `H = h_G.toReal`, normalized by `max(K, 1) η^{-1}` where `K` is the
constant of the `L^p` bound. If `μ(sh G) = ∞` the bound is trivial. If `μ(sh G) < ∞` the
overlap is finite `μ`-almost everywhere, by its second moment, so `h_G = H` almost everywhere. -/
theorem phiSparseFromDyadic : PhiSparseFromDyadic := by
  intro n hn d _ C
  obtain ⟨K, hK, hLp⟩ := lintegral_maximal_rpow_le n (by omega) C
  obtain ⟨c₀, C₀, hc₀, hC₀, hexp⟩ := lintegral_exp_le_of_moments_tail n (by omega)
  have hK₁0 : 0 < max K 1 := lt_max_of_lt_right one_pos
  have hcf : 0 ≤ c₀ / max K 1 ^ (n : ℝ)⁻¹ := div_nonneg hc₀.le (Real.rpow_nonneg hK₁0.le _)
  refine ⟨c₀ / max K 1 ^ (n : ℝ)⁻¹, C₀,
    div_pos hc₀ (Real.rpow_pos_of_pos hK₁0 _), ?_⟩
  intro D Phi _ w _ _ μ hμ hC G hGZ eta heta _ hsp
  have : SFinite μ := by rw [hμ]; infer_instance
  have hμv : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous _ _
  have hG : G.Countable := (countable_dyadicZygmundRectangles D Phi).mono hGZ
  rcases eq_or_ne (μ (shadow G)) ∞ with hsh | hsh
  · rw [hsh, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₀).ne']
    exact le_top
  have hmom : ∀ q : ℝ, 2 ≤ q → ∫⁻ x, overlap G x ^ q ∂μ ≤
      ENNReal.ofReal ((max K 1 * eta⁻¹ * q ^ n) ^ q) * μ (shadow G) := fun q hq =>
    lintegral_overlap_rpow_le hμv hK (hLp μ rectangle _ hC) hG hGZ hsh heta hsp hq
  have hovm : Measurable (overlap G) := measurable_overlap hG
  set H : Point d → ℝ := fun x => (overlap G x).toReal with hH
  have hHm : Measurable H := hovm.ennreal_toReal
  have hH0 : ∀ x, 0 ≤ H x := fun x => ENNReal.toReal_nonneg
  have hKl : 0 < max K 1 * eta⁻¹ := mul_pos hK₁0 (inv_pos.mpr heta)
  have hmom' : ∀ q : ℝ, 2 ≤ q → ∫⁻ x, ENNReal.ofReal (H x ^ q) ∂μ ≤
      ENNReal.ofReal ((max K 1 * eta⁻¹ * q ^ n) ^ q) * μ (shadow G) := by
    intro q hq
    refine le_trans (lintegral_mono fun x => ?_) (hmom q hq)
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith)]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by linarith)
  have hbound := hexp μ (shadow G) H (max K 1 * eta⁻¹) hHm hH0 hKl hmom'
  -- `h_G < ∞` almost everywhere, by the second moment
  have hae : ∀ᵐ x ∂μ, overlap G x < ∞ := by
    have hne : ∫⁻ x, overlap G x ^ (2 : ℝ) ∂μ ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsh) (hmom 2 le_rfl)
    filter_upwards [ae_lt_top (hovm.pow_const _) hne] with x hx
    by_contra hx'
    rw [not_lt, top_le_iff] at hx'
    rw [hx', ENNReal.top_rpow_of_pos two_pos] at hx
    exact lt_irrefl _ hx
  refine le_trans (le_of_eq ?_) hbound
  refine lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun x hx => ?_))
  have hx' : overlap G x = ENNReal.ofReal (H x) := (ENNReal.ofReal_toReal hx.ne).symm
  have hηH : 0 ≤ eta * H x := mul_nonneg heta.le (hH0 x)
  have hpos : 0 ≤ c₀ / max K 1 ^ (n : ℝ)⁻¹ * (eta * H x) ^ (n : ℝ)⁻¹ :=
    mul_nonneg hcf (Real.rpow_nonneg hηH _)
  dsimp only
  rw [hx', ← ENNReal.ofReal_mul heta.le, ENNReal.ofReal_rpow_of_nonneg hηH (by positivity),
    ← ENNReal.ofReal_mul hcf, exp_ofReal hpos]
  congr 2
  have := heta.ne'
  have := hK₁0.ne'
  rw [show H x / (max K 1 * eta⁻¹) = eta * H x / max K 1 by field_simp,
    Real.div_rpow hηH hK₁0.le]
  ring

end

end Zygmund.Endpoint
