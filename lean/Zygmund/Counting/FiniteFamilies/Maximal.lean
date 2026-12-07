module

public import Zygmund.Counting.FiniteFamilies.Definitions
public import Zygmund.Weights.SparseMoments
public import Zygmund.Weights.FiniteExhaustion
public import Zygmund.Counting.FiniteFamilies.LocalOverlap
public import Zygmund.Counting.FiniteFamilies.Selection
public import Zygmund.MaximalEstimates.GlobalCoordinateEstimate
public import Zygmund.DyadicGeometry.Flatten
public import Zygmund.Weights.RectangularWeights

/-!
# From label counts to maximal estimates

The proof of the counting principle for geometric maximal operators.

## The strong estimate with power zero

If `N_ℰ(T) ≤ B` for every `T`, label the cubes in each coordinate of a finite
common-point family `H ⊆ ℰ` by their ranks in increasing order of side length: the rank
of a cube is the number of cubes `Jⁱ`, `J ∈ H`, strictly contained in it. At a common
point the cubes of one coordinate are nested, so these labels are admissible and
distinct rectangles receive distinct vectors. Hence `|H| ≤ N_ℰ(|H|) ≤ B`: at most `B`
rectangles of `ℰ` meet at a point. For finite `ℱ ⊆ ℰ`, Jensen's inequality gives
`(M_{ℱ,μ} f)^p ≤ ∑_{I ∈ ℱ} 1_I ⟨|f|^p⟩^μ_I`, hence
`‖M_{ℱ,μ} f‖_{L^p(μ)}^p ≤ ∫ |f|^p h_ℱ dμ ≤ B ‖f‖_{L^p(μ)}^p`, and increasing finite
families exhaust `ℰ`.
-/

open MeasureTheory
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.LabelCounting

open Zygmund.RectangleGeometry Zygmund.Weighted

variable {m : ℕ} {d : Fin m → ℕ}

noncomputable section

namespace ZeroPower

/-! ### Rank labels -/

/-- The rank of a cube `Q` in the `i`-th coordinate of `H`: the number of members `J ∈ H`
whose `i`-th cube is strictly contained in `Q`. -/
def rankLabel (H : Finset (Rectangle d)) (i : Fin m) (Q : BoxIntegral.Box (Fin (d i))) :
    Fin (H.card + 1) :=
  ⟨(H.filter fun J => (J i : Set (Fin (d i) → ℝ)) ⊂ Q).card,
    Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩

/-- Rank labels on a finite common-point family of grid rectangles are admissible and give
distinct vectors to distinct rectangles. -/
theorem card_le_distinctCount_of_commonPoint {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) {H : Finset (Rectangle d)}
    (hHE : (H : Set (Rectangle d)) ⊆ E) {x : Point d} (hx : ∀ I ∈ H, x ∈ rectangle I) :
    H.card ≤ distinctCount E H.card := by
  set r := rankLabel H with hr
  -- The `i`-th cubes of two members of `H` are nested.
  have hnest : ∀ I ∈ H, ∀ J ∈ H, ∀ i,
      (I i : Set (Fin (d i) → ℝ)) ⊆ J i ∨ (J i : Set (Fin (d i) → ℝ)) ⊆ I i := by
    intro I hI J hJ i
    obtain ⟨k, hk⟩ := hE (hHE hI) i
    obtain ⟨l, hl⟩ := hE (hHE hJ) i
    rcases (D i).nested k l (I i) (J i) hk hl with hdisj | h | h
    · exact absurd (hdisj.ne_of_mem (block_mem_of_mem_rectangle (hx I hI) i)
        (block_mem_of_mem_rectangle (hx J hJ) i)) (fun h => h rfl)
    · exact Or.inl h
    · exact Or.inr h
  have hmono : ∀ i (P Q : BoxIntegral.Box (Fin (d i))),
      (P : Set (Fin (d i) → ℝ)) ⊆ Q → r i P ≤ r i Q := by
    intro i P Q hPQ
    refine Finset.card_le_card fun J hJ => ?_
    rw [Finset.mem_filter] at hJ ⊢
    exact ⟨hJ.1, hJ.2.trans_subset hPQ⟩
  have hstrict : ∀ i, ∀ I ∈ H, ∀ (Q : BoxIntegral.Box (Fin (d i))),
      (I i : Set (Fin (d i) → ℝ)) ⊂ Q → r i (I i) < r i Q := by
    intro i I hI Q hIQ
    refine Finset.card_lt_card ⟨fun J hJ => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at hJ ⊢
      exact ⟨hJ.1, hJ.2.trans hIQ⟩
    · have := hsub (Finset.mem_filter.2 ⟨hI, hIQ⟩)
      exact (Finset.mem_filter.1 this).2.ne rfl
  have hadm : AdmissibleLabels E H.card H r :=
    ⟨hHE, ⟨x, hx⟩, fun i I _ J _ h => hmono i _ _ h⟩
  have hinj : Set.InjOn (labelVector r) (H : Set (Rectangle d)) := by
    intro I hI J hJ hIJ
    funext i
    have hi : r i (I i) = r i (J i) := congrFun hIJ i
    rcases hnest I hI J hJ i with h | h
    · rcases h.eq_or_ssubset with h' | h'
      · exact BoxIntegral.Box.injective_coe h'
      · exact absurd hi (hstrict i I hI _ h').ne
    · rcases h.eq_or_ssubset with h' | h'
      · exact (BoxIntegral.Box.injective_coe h').symm
      · exact absurd hi.symm (hstrict i J hJ _ h').ne
  calc H.card = (labelImage r H).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ distinctCount E H.card := card_labelImage_le_distinctCount hadm

/-- The overlap of a finite family is the number of its members containing the point. -/
theorem overlap_finset_eq (F : Finset (Rectangle d)) (x : Point d) :
    overlap (F : Set (Rectangle d)) x = ((F.filter fun I => x ∈ rectangle I).card : ℝ≥0∞) := by
  rw [overlap, Finset.tsum_subtype' F fun I => (rectangle I).indicator (fun _ => (1 : ℝ≥0∞)) x]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases h : x ∈ rectangle I <;> simp [h]

/-- **Bounded multiplicity.** If `N_ℰ(T) ≤ N` for every `T`, at most `N` members of a
finite `ℱ ⊆ ℰ` contain any point. -/
theorem overlap_le_of_distinctCount_le {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)}
    (hE : E ⊆ gridRectangles D) {N : ℕ} (hN : ∀ T, distinctCount E T ≤ N)
    {F : Finset (Rectangle d)} (hF : (F : Set (Rectangle d)) ⊆ E) (x : Point d) :
    overlap (F : Set (Rectangle d)) x ≤ N := by
  rw [overlap_finset_eq]
  set H := F.filter fun I => x ∈ rectangle I
  have hHE : (H : Set (Rectangle d)) ⊆ E := fun I hI => hF (Finset.mem_filter.1 hI).1
  have h := card_le_distinctCount_of_commonPoint hE hHE
    (x := x) fun I hI => (Finset.mem_filter.1 hI).2
  exact_mod_cast h.trans (hN _)

/-! ### Jensen's inequality and the bound for finite families -/

/-- **Jensen's inequality for averages**: `⟨g⟩^μ_R ≤ (⟨g^p⟩^μ_R)^{1/p}` for `p > 1`,
from Hölder's inequality on `R` with the constant function `1`. -/
theorem measureAverage_le_rpow {μ : Measure (Point d)} {R : Rectangle d}
    (hR : μ (rectangle R) ≠ ⊤) {g : Point d → ℝ≥0∞} (hg : AEMeasurable g μ) {p : ℝ}
    (hp : 1 < p) :
    measureAverage μ R g ≤ measureAverage μ R (fun x => g x ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_ne (μ (rectangle R)) 0 with h0 | h0
  · have : measureAverage μ R g = 0 := measureAverage_of_measure_eq_zero h0 g
    rw [this]
    exact zero_le
  set b := μ (rectangle R) with hb
  set A := ∫⁻ x in rectangle R, g x ^ p ∂μ with hA
  have hconj : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (rectangle R)) hconj
    (f := g) (g := fun _ => 1) hg.restrict aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one,
    Measure.restrict_apply_univ, one_div_div] at h
  have hsum : 1 / p + (p - 1) / p = 1 := by field_simp; ring
  have hsplit : b = b ^ (1 / p) * b ^ ((p - 1) / p) := by
    rw [← ENNReal.rpow_add _ _ h0 hR, hsum, ENNReal.rpow_one]
  have hc0 : b ^ ((p - 1) / p) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 h0) hR).ne'
  have hct : b ^ ((p - 1) / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (div_nonneg (by linarith) hp0.le) hR
  unfold measureAverage
  rw [← hb, ← hA]
  calc (∫⁻ x in rectangle R, g x ∂μ) / b
      ≤ (A ^ (1 / p) * b ^ ((p - 1) / p)) / b := ENNReal.div_le_div_right h _
    _ = (A ^ (1 / p) * b ^ ((p - 1) / p)) / (b ^ (1 / p) * b ^ ((p - 1) / p)) := by
        rw [← hsplit]
    _ = A ^ (1 / p) / b ^ (1 / p) := ENNReal.mul_div_mul_right _ _ hc0 hct
    _ = (A / b) ^ (1 / p) := (ENNReal.div_rpow_of_nonneg _ _ (by positivity)).symm

/-- `(M_{ℱ,μ} f)^p ≤ ∑_{I ∈ ℱ} 1_I ⟨|f|^p⟩^μ_I` for a finite family and `p > 1`. -/
theorem measureMaximal_rpow_le_sum {μ : Measure (Point d)}
    (hμR : ∀ R : Rectangle d, μ (rectangle R) ≠ ⊤) (F : Finset (Rectangle d))
    {f : Point d → ℝ} (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 < p) (x : Point d) :
    measureMaximal μ (F : Set (Rectangle d)) f x ^ p ≤
      ∑ R ∈ F, (rectangle R).indicator
        (fun _ => measureAverage μ R fun y => ENNReal.ofReal |f y| ^ p) x := by
  have hp0 : 0 < p := by linarith
  set S := ∑ R ∈ F, (rectangle R).indicator
    (fun _ => measureAverage μ R fun y => ENNReal.ofReal |f y| ^ p) x with hS
  have hg : AEMeasurable (fun y => ENNReal.ofReal |f y|) μ :=
    (continuous_abs.measurable.comp_aemeasurable hf).ennreal_ofReal
  have hle : measureMaximal μ (F : Set (Rectangle d)) f x ≤ S ^ (1 / p) := by
    refine iSup₂_le fun R hR => iSup_le fun hx => ?_
    refine (measureAverage_le_rpow (hμR R) hg hp).trans
      (ENNReal.rpow_le_rpow ?_ (by positivity))
    have hRF : R ∈ F := hR
    have := Finset.single_le_sum (f := fun R => (rectangle R).indicator
      (fun _ => measureAverage μ R fun y => ENNReal.ofReal |f y| ^ p) x)
      (fun _ _ => zero_le) hRF
    simpa [Set.indicator_of_mem hx] using this
  calc measureMaximal μ (F : Set (Rectangle d)) f x ^ p ≤ (S ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hle hp0.le
    _ = S := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- `∫ (M_{ℱ,μ} f)^p dμ ≤ N ∫ |f|^p dμ` for finite `ℱ` with overlap at most `N`. -/
theorem lintegral_measureMaximal_rpow_le {μ : Measure (Point d)}
    (hμR : ∀ R : Rectangle d, μ (rectangle R) ≠ ⊤) {F : Finset (Rectangle d)} {N : ℕ}
    (hov : ∀ x, overlap (F : Set (Rectangle d)) x ≤ N) {f : Point d → ℝ}
    (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ x, measureMaximal μ (F : Set (Rectangle d)) f x ^ p ∂μ ≤
      N * ∫⁻ x, ENNReal.ofReal |f x| ^ p ∂μ := by
  set gp : Point d → ℝ≥0∞ := fun y => ENNReal.ofReal |f y| ^ p with hgp
  have hgp_m : AEMeasurable gp μ :=
    ((continuous_abs.measurable.comp_aemeasurable hf).ennreal_ofReal).pow_const p
  -- Integrate the pointwise bound rectangle by rectangle.
  have hterm : ∀ R : Rectangle d,
      ∫⁻ x, (rectangle R).indicator (fun _ => measureAverage μ R gp) x ∂μ =
        ∫⁻ x in rectangle R, gp x ∂μ := by
    intro R
    rw [lintegral_indicator_const (measurableSet_rectangle R)]
    rcases eq_or_ne (μ (rectangle R)) 0 with h0 | h0
    · rw [h0, mul_zero, Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]
    · unfold measureAverage
      exact ENNReal.div_mul_cancel h0 (hμR R)
  calc ∫⁻ x, measureMaximal μ (F : Set (Rectangle d)) f x ^ p ∂μ
      ≤ ∫⁻ x, ∑ R ∈ F, (rectangle R).indicator (fun _ => measureAverage μ R gp) x ∂μ :=
        lintegral_mono fun x => measureMaximal_rpow_le_sum hμR F hf hp x
    _ = ∑ R ∈ F, ∫⁻ x in rectangle R, gp x ∂μ := by
        rw [lintegral_finsetSum' F fun R _ =>
          (aemeasurable_const.indicator (measurableSet_rectangle R))]
        exact Finset.sum_congr rfl fun R _ => hterm R
    _ = ∫⁻ x, overlap (F : Set (Rectangle d)) x * gp x ∂μ := by
        rw [lintegral_overlap_mul F.countable_toSet hgp_m,
          Finset.tsum_subtype' F fun R => ∫⁻ x in rectangle R, gp x ∂μ]
    _ ≤ ∫⁻ x, (N : ℝ≥0∞) * gp x ∂μ := lintegral_mono fun x => mul_le_mul' (hov x) le_rfl
    _ = N * ∫⁻ x, gp x ∂μ := lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)

/-- The `L^p(μ)` norm as the `p`-th root of `∫ |f|^p dμ`. -/
theorem eLpNorm_eq_lintegral_abs_rpow {μ : Measure (Point d)} {f : Point d → ℝ}
    (hf : AEMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    eLpNorm f (ENNReal.ofReal p) μ = (∫⁻ x, ENNReal.ofReal |f x| ^ p ∂μ) ^ (1 / p) := by
  have hpne : ENNReal.ofReal p ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  simp only [Real.eNorm_eq_ofReal_abs]

/-- The `L^p(μ)` bound `‖M_{ℱ,μ} f‖_{L^p(μ)} ≤ max(N, 1) ‖f‖_{L^p(μ)}` for finite `ℱ` with
overlap at most `N` and `p > 1`. -/
theorem eLpNorm_measureMaximal_finset_le {μ : Measure (Point d)}
    (hμR : ∀ R : Rectangle d, μ (rectangle R) ≠ ⊤) {F : Finset (Rectangle d)} {N : ℕ}
    (hov : ∀ x, overlap (F : Set (Rectangle d)) x ≤ N) {f : Point d → ℝ}
    (hf : AEMeasurable f μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (measureMaximal μ (F : Set (Rectangle d)) f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (max (N : ℝ) 1) * eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hpne : ENNReal.ofReal p ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp0
  have hMm : Measurable (measureMaximal μ (F : Set (Rectangle d)) f) :=
    measurable_measureMaximal μ F.countable_toSet f
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hMm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, eLpNorm_eq_lintegral_abs_rpow hf hp0]
  simp only [eNorm_eq_self]
  have hN1 : (N : ℝ≥0∞) ^ (1 / p) ≤ ENNReal.ofReal (max (N : ℝ) 1) := by
    have hmax : (N : ℝ≥0∞) ≤ ENNReal.ofReal (max (N : ℝ) 1) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have h1 : 1 ≤ ENNReal.ofReal (max (N : ℝ) 1) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    calc (N : ℝ≥0∞) ^ (1 / p) ≤ ENNReal.ofReal (max (N : ℝ) 1) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hmax (by positivity)
      _ ≤ ENNReal.ofReal (max (N : ℝ) 1) ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le h1 (by rw [div_le_one hp0]; exact hp.le)
      _ = ENNReal.ofReal (max (N : ℝ) 1) := ENNReal.rpow_one _
  calc (∫⁻ x, measureMaximal μ (F : Set (Rectangle d)) f x ^ p ∂μ) ^ (1 / p)
      ≤ ((N : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal |f x| ^ p ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_measureMaximal_rpow_le hμR hov hf hp) (by positivity)
    _ = (N : ℝ≥0∞) ^ (1 / p) * (∫⁻ x, ENNReal.ofReal |f x| ^ p ∂μ) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ ≤ ENNReal.ofReal (max (N : ℝ) 1) * (∫⁻ x, ENNReal.ofReal |f x| ^ p ∂μ) ^ (1 / p) :=
        mul_le_mul' hN1 le_rfl

/-! ### Exhaustion by finite families -/

/-- A countable family is the increasing union of finite subfamilies `ℱ_N`, and
`M_{ℰ,μ} f = sup_N M_{ℱ_N,μ} f`. A bound for all finite subfamilies therefore bounds
`M_{ℰ,μ}`. -/
theorem eLpNorm_measureMaximal_le_of_finset {μ : Measure (Point d)} {E : Set (Rectangle d)}
    (hE : E.Countable) {f : Point d → ℝ} {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (h : ∀ F : Finset (Rectangle d), (F : Set (Rectangle d)) ⊆ E →
      eLpNorm (measureMaximal μ (F : Set (Rectangle d)) f) (ENNReal.ofReal p) μ ≤ B) :
    eLpNorm (measureMaximal μ E f) (ENNReal.ofReal p) μ ≤ B := by
  rcases E.eq_empty_or_nonempty with hE0 | hEne
  · have := h ∅ (by simp)
    simpa [hE0] using this
  obtain ⟨e, rfl⟩ := hE.exists_eq_range hEne
  set Fn : ℕ → Finset (Rectangle d) := fun N => (Finset.range (N + 1)).image e with hFn
  have hFsub : ∀ N, (Fn N : Set (Rectangle d)) ⊆ Set.range e := by
    intro N R hR
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hR
    exact ⟨k, rfl⟩
  have hmono : Monotone fun N => measureMaximal μ (Fn N : Set (Rectangle d)) f := by
    intro N N' hNN' x
    refine measureMaximal_mono ?_ f x
    intro R hR
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hR
    exact Finset.mem_image.2 ⟨k, Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_range.1 hk) (by omega)), rfl⟩
  have heq : measureMaximal μ (Set.range e) f =
      fun x => ⨆ N, measureMaximal μ (Fn N : Set (Rectangle d)) f x := by
    funext x
    refine le_antisymm ?_ (iSup_le fun N => measureMaximal_mono (hFsub N) f x)
    refine iSup₂_le fun R hR => iSup_le fun hx => ?_
    obtain ⟨k, rfl⟩ := hR
    refine le_iSup_of_le k (measureAverage_le_measureMaximal ?_ hx f)
    exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), rfl⟩
  rw [heq]
  exact eLpNorm_iSup_le_of_monotone
    (fun N => measurable_measureMaximal μ (Fn N).countable_toSet f) hmono hp
    fun N => h (Fn N) (hFsub N)

end ZeroPower

open ZeroPower in
/-- **The strong estimate with power zero** (the counting principle for geometric maximal operators (2), `β = 0`). If
`N_ℰ(T) ≤ B` for every `T`, then `‖M_{ℰ,μ} f‖_{L^p(μ)} ≤ max(⌊B⌋, 1) ‖f‖_{L^p(μ)}` for every
`p > 1`, for any measure finite on rectangles. -/
theorem maximalBound_of_distinctCount_le_const {μ : Measure (Point d)}
    (hμR : ∀ R : Rectangle d, μ (rectangle R) ≠ ⊤) {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) {B : ℝ}
    (hB : ∀ T : ℕ, (distinctCount E T : ℝ) ≤ B) {p : ℝ} (hp : 1 < p) :
    MaximalBound μ E p (max (⌊B⌋₊ : ℝ) 1) := by
  intro f hf
  have hN : ∀ T, distinctCount E T ≤ ⌊B⌋₊ := fun T => Nat.le_floor (hB T)
  exact eLpNorm_measureMaximal_le_of_finset ((gridRectangles_countable D).mono hE)
    (by linarith) fun F hF =>
      eLpNorm_measureMaximal_finset_le hμR (overlap_le_of_distinctCount_le hE hN hF) hf hp

end

/-! ## The endpoint estimate

For the endpoint we select `𝒢 ⊆ ℱ` with small mutual overlap,
apply the width case of the local overlap estimate and the label tail bound, and combine with
Young's inequality for the logarithmic Young function
`uv ≤ C_ε u [log(e + u)]^γ + ε e^{c v^{1/γ}}`, absorbing `μ(sh 𝒢)/2`. -/

namespace Endpoint

/-- `log(e + u) ≥ 1` for `u ≥ 0`. -/
theorem one_le_log_e_add {u : ℝ} (hu : 0 ≤ u) : 1 ≤ Real.log (Real.exp 1 + u) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith

/-- **Young's inequality** the logarithmic Young function with a real power `γ > 0`: for `c, ε > 0`
there is `A ≥ 1` with `uv ≤ A u [log(e + u)]^γ + ε e^{c v^{1/γ}}` for `u, v ≥ 0`.
If `v ≤ A [log(e+u)]^γ` the first term suffices. Otherwise `u < e^{(c/2) v^{1/γ}}` and
`v` is large, so `v e^{(c/2) v^{1/γ}} ≤ ε e^{c v^{1/γ}}`. -/
theorem young_rpow {γ c ε : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      u * v ≤ A * (u * Real.log (Real.exp 1 + u) ^ γ) + ε * Real.exp (c * v ^ (1 / γ)) := by
  have hc2 : 0 < c / 2 := half_pos hc
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero γ (c / 2) hc2).eventually
      (gt_mem_nhds hε))
  set Y' := max Y 1 with hY'
  have hY'1 : 1 ≤ Y' := le_max_right _ _
  set A := max (max (Y' ^ γ) ((2 / c) ^ γ)) 1 with hA
  have hA1 : 1 ≤ A := le_max_right _ _
  have hA0 : 0 < A := by linarith
  have hγ' : 0 < 1 / γ := one_div_pos.2 hγ
  -- `A^{1/γ}` dominates `Y'` and `2/c`.
  have hAY : Y' ≤ A ^ (1 / γ) := by
    calc Y' = (Y' ^ γ) ^ (1 / γ) := by
          rw [one_div, Real.rpow_rpow_inv (by linarith) hγ.ne']
      _ ≤ A ^ (1 / γ) := Real.rpow_le_rpow (by positivity)
          ((le_max_left _ _).trans (le_max_left _ _)) hγ'.le
  have hAc : 2 / c ≤ A ^ (1 / γ) := by
    calc 2 / c = ((2 / c) ^ γ) ^ (1 / γ) := by
          rw [one_div, Real.rpow_rpow_inv (by positivity) hγ.ne']
      _ ≤ A ^ (1 / γ) := Real.rpow_le_rpow (by positivity)
          ((le_max_right _ _).trans (le_max_left _ _)) hγ'.le
  refine ⟨A, hA1, fun u v hu hv => ?_⟩
  set L := Real.log (Real.exp 1 + u) with hL
  have hL1 : 1 ≤ L := one_le_log_e_add hu
  have hexp_nonneg : 0 ≤ ε * Real.exp (c * v ^ (1 / γ)) := by positivity
  rcases le_or_gt v (A * L ^ γ) with hvle | hvgt
  · calc u * v ≤ u * (A * L ^ γ) := mul_le_mul_of_nonneg_left hvle hu
      _ = A * (u * L ^ γ) := by ring
      _ ≤ A * (u * L ^ γ) + ε * Real.exp (c * v ^ (1 / γ)) := le_add_of_nonneg_right hexp_nonneg
  · -- Large `v`.
    set y := v ^ (1 / γ) with hy
    have hLγ : 1 ≤ L ^ γ := Real.one_le_rpow hL1 hγ.le
    have hv0 : 0 < v := lt_of_lt_of_le' hvgt (by nlinarith)
    have hyv : y ^ γ = v := by rw [hy, one_div, Real.rpow_inv_rpow hv0.le hγ.ne']
    -- `y > A^{1/γ} L`.
    have hyL : A ^ (1 / γ) * L < y := by
      have h := Real.rpow_lt_rpow (by positivity) hvgt hγ'
      rwa [Real.mul_rpow hA0.le (by positivity), ← Real.rpow_mul (by linarith),
        mul_one_div_cancel hγ.ne', Real.rpow_one] at h
    have hAp : 0 < A ^ (1 / γ) := Real.rpow_pos_of_pos hA0 _
    have hLy : L < c / 2 * y := by
      have h1 : L < y / A ^ (1 / γ) := by rw [lt_div_iff₀ hAp]; linarith
      have h2 : y / A ^ (1 / γ) ≤ c / 2 * y := by
        rw [div_le_iff₀ hAp]
        have hy0 : 0 ≤ y := by positivity
        have : 1 ≤ c / 2 * A ^ (1 / γ) := by
          rw [div_le_iff₀ hc] at hAc
          linarith
        nlinarith
      linarith
    have hu_lt : u < Real.exp (c / 2 * y) := by
      have : Real.exp L = Real.exp 1 + u := Real.exp_log (by positivity)
      have h := Real.exp_lt_exp.2 hLy
      linarith [Real.exp_pos 1]
    have hyY : Y ≤ y := by
      have : Y' ≤ y := by
        have hLA : A ^ (1 / γ) ≤ A ^ (1 / γ) * L := le_mul_of_one_le_right hAp.le hL1
        linarith
      exact (le_max_left _ _).trans this
    have hdecay := hY y hyY
    calc u * v ≤ Real.exp (c / 2 * y) * v := mul_le_mul_of_nonneg_right hu_lt.le hv0.le
      _ = (y ^ γ * Real.exp (-(c / 2) * y)) * Real.exp (c * y) := by
          rw [hyv, show c * y = c / 2 * y + c / 2 * y by ring, Real.exp_add,
            show -(c / 2) * y = -(c / 2 * y) by ring, Real.exp_neg]
          field_simp
      _ ≤ ε * Real.exp (c * y) :=
          mul_le_mul_of_nonneg_right hdecay.le (Real.exp_pos _).le
      _ ≤ A * (u * L ^ γ) + ε * Real.exp (c * y) := by
          have : 0 ≤ A * (u * L ^ γ) := by positivity
          linarith

/-- `μ(sh 𝒢) ≤ ∑_{I ∈ 𝒢} μ(I) ≤ ∫ (|f|/λ) h_𝒢 dμ` when every member has average above `λ`. -/
theorem measure_shadow_le_lintegral_mul_overlap {μ : Measure (Point d)} {G : Finset (Rectangle d)}
    {f : Point d → ℝ} (hf : AEMeasurable f μ) {lam : ℝ} (hlam : 0 < lam)
    (havg : ∀ I ∈ G, ENNReal.ofReal lam * μ (rectangle I) ≤
      ∫⁻ x in rectangle I, ENNReal.ofReal |f x| ∂μ) :
    μ (shadow (G : Set (Rectangle d))) ≤
      ∫⁻ x, ENNReal.ofReal (|f x| / lam) * overlap (G : Set (Rectangle d)) x ∂μ := by
  have hg : AEMeasurable (fun x => ENNReal.ofReal |f x|) μ :=
    (continuous_abs.measurable.comp_aemeasurable hf).ennreal_ofReal
  calc μ (shadow (G : Set (Rectangle d))) ≤ ∑ I ∈ G, μ (rectangle I) := by
        rw [shadow_eq_biUnion]
        simpa using measure_biUnion_finset_le G fun I => rectangle I
    _ ≤ ∑ I ∈ G, ENNReal.ofReal lam⁻¹ * ∫⁻ x in rectangle I, ENNReal.ofReal |f x| ∂μ :=
        Finset.sum_le_sum fun I hI => le_ofReal_inv_mul_of_ofReal_mul_le hlam (havg I hI)
    _ = ENNReal.ofReal lam⁻¹ *
          ∫⁻ x, overlap (G : Set (Rectangle d)) x * ENNReal.ofReal |f x| ∂μ := by
        rw [lintegral_overlap_mul G.countable_toSet hg,
          Finset.tsum_subtype' G fun I => ∫⁻ x in rectangle I, ENNReal.ofReal |f x| ∂μ,
          Finset.mul_sum]
    _ = ∫⁻ x, ENNReal.ofReal (|f x| / lam) * overlap (G : Set (Rectangle d)) x ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [div_eq_mul_inv, mul_comm |f x|, ENNReal.ofReal_mul (inv_nonneg.2 hlam.le)]
        ring

/-- The overlap of a finite family is finite. -/
theorem overlap_finset_ne_top (G : Finset (Rectangle d)) (x : Point d) :
    overlap (G : Set (Rectangle d)) x ≠ ⊤ := by
  rw [ZeroPower.overlap_finset_eq]; exact ENNReal.natCast_ne_top _

/-- **Absorption** (proof of the counting principle for geometric maximal operators (1), `α > 0`). If every member of `𝒢` has
average of `|f|` above `λ`, `∫_{sh 𝒢} exp(c h_𝒢^{1/α}) dμ ≤ C μ(sh 𝒢)` with `C ≥ 1`, and
Young's inequality holds with `ε = 1/(2C)`, then
`μ(sh 𝒢) ≤ 2A ∫ (|f|/λ) [log(e + |f|/λ)]^α dμ`. -/
theorem measure_shadow_le_of_young {μ : Measure (Point d)} {G : Finset (Rectangle d)}
    (hμG : μ (shadow (G : Set (Rectangle d))) ≠ ⊤) {f : Point d → ℝ} (hf : AEMeasurable f μ)
    {lam : ℝ} (hlam : 0 < lam)
    (havg : ∀ I ∈ G, ENNReal.ofReal lam * μ (rectangle I) ≤
      ∫⁻ x in rectangle I, ENNReal.ofReal |f x| ∂μ)
    {α c Ct A : ℝ} (hCt : 1 ≤ Ct) (hA : 0 ≤ A)
    (hexp : ∫⁻ x in shadow (G : Set (Rectangle d)),
        exp (ENNReal.ofReal c * overlap (G : Set (Rectangle d)) x ^ (1 / α)) ∂μ ≤
      ENNReal.ofReal Ct * μ (shadow (G : Set (Rectangle d))))
    (hyoung : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      u * v ≤ A * (u * Real.log (Real.exp 1 + u) ^ α) + 1 / (2 * Ct) * Real.exp (c * v ^ (1 / α)))
    (hα : 0 < α) (hc : 0 < c) :
    μ (shadow (G : Set (Rectangle d))) ≤
      ENNReal.ofReal (2 * A) * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
        Real.log (Real.exp 1 + |f x| / lam) ^ α) ∂μ := by
  set U := shadow (G : Set (Rectangle d)) with hU
  have hUm : MeasurableSet U := measurableSet_shadow G.countable_toSet
  set Φ : Point d → ℝ≥0∞ := fun x => ENNReal.ofReal (|f x| / lam *
    Real.log (Real.exp 1 + |f x| / lam) ^ α) with hΦ
  have hΦm : AEMeasurable Φ μ := by
    have hu : AEMeasurable (fun x => |f x| / lam) μ :=
      (continuous_abs.measurable.comp_aemeasurable hf).div_const lam
    refine (hu.mul ?_).ennreal_ofReal
    exact ((Real.measurable_log.comp_aemeasurable (aemeasurable_const.add hu)).pow_const α)
  set ε : ℝ := 1 / (2 * Ct) with hε
  have hε0 : 0 < ε := by positivity
  set X : Point d → ℝ≥0∞ := fun x => U.indicator (fun x => ENNReal.ofReal ε *
    exp (ENNReal.ofReal c * overlap (G : Set (Rectangle d)) x ^ (1 / α))) x
  -- Pointwise Young inequality on the shadow.
  have hpt : ∀ x, ENNReal.ofReal (|f x| / lam) * overlap (G : Set (Rectangle d)) x ≤
      ENNReal.ofReal A * Φ x + X x := by
    intro x
    by_cases hx : x ∈ U
    · set v := (overlap (G : Set (Rectangle d)) x).toReal with hv
      have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
      have hov : overlap (G : Set (Rectangle d)) x = ENNReal.ofReal v :=
        (ENNReal.ofReal_toReal (overlap_finset_ne_top G x)).symm
      have hu0 : 0 ≤ |f x| / lam := div_nonneg (abs_nonneg _) hlam.le
      have hexpx : exp (ENNReal.ofReal c * overlap (G : Set (Rectangle d)) x ^ (1 / α)) =
          ENNReal.ofReal (Real.exp (c * v ^ (1 / α))) := by
        rw [hov, ENNReal.ofReal_rpow_of_nonneg hv0 (one_div_nonneg.2 hα.le),
          ← ENNReal.ofReal_mul hc.le, exp_ofReal (mul_nonneg hc.le (by positivity))]
      simp only [X, Set.indicator_of_mem hx, hexpx, hΦ]
      rw [hov, ← ENNReal.ofReal_mul hu0, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hε0.le,
        ← ENNReal.ofReal_add (mul_nonneg hA (mul_nonneg hu0 (Real.rpow_nonneg
          (le_trans zero_le_one (one_le_log_e_add hu0)) _))) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hyoung _ _ hu0 hv0)
    · have h0 : overlap (G : Set (Rectangle d)) x = 0 := overlap_eq_zero_of_notMem_shadow hx
      simp [h0]
  have hXint : ∫⁻ x, X x ∂μ ≤ ENNReal.ofReal (1 / 2) * μ U := by
    rw [lintegral_indicator hUm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal ε * ∫⁻ x in U, exp (ENNReal.ofReal c *
          overlap (G : Set (Rectangle d)) x ^ (1 / α)) ∂μ
        ≤ ENNReal.ofReal ε * (ENNReal.ofReal Ct * μ U) := mul_le_mul' le_rfl hexp
      _ = ENNReal.ofReal (1 / 2) * μ U := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hε0.le]
          congr 2
          rw [hε]; field_simp
  have hmain : μ U ≤ ENNReal.ofReal A * ∫⁻ x, Φ x ∂μ + ENNReal.ofReal (1 / 2) * μ U := by
    calc μ U ≤ ∫⁻ x, ENNReal.ofReal (|f x| / lam) * overlap (G : Set (Rectangle d)) x ∂μ :=
          measure_shadow_le_lintegral_mul_overlap hf hlam havg
      _ ≤ ∫⁻ x, (ENNReal.ofReal A * Φ x + X x) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal A * ∫⁻ x, Φ x ∂μ + ∫⁻ x, X x ∂μ := by
          rw [lintegral_add_left' (hΦm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal A * ∫⁻ x, Φ x ∂μ + ENNReal.ofReal (1 / 2) * μ U := by gcongr
  -- Absorb `μ(U)/2`.
  have hhalf : ENNReal.ofReal (1 / 2) * μ U ≤ ENNReal.ofReal A * ∫⁻ x, Φ x ∂μ := by
    have hsplit : μ U = ENNReal.ofReal (1 / 2) * μ U + ENNReal.ofReal (1 / 2) * μ U := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have hfin : ENNReal.ofReal (1 / 2) * μ U ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμG
    have h2 : ENNReal.ofReal (1 / 2) * μ U + ENNReal.ofReal (1 / 2) * μ U ≤
        ENNReal.ofReal A * ∫⁻ x, Φ x ∂μ + ENNReal.ofReal (1 / 2) * μ U := by
      rw [← hsplit]; exact hmain
    exact (ENNReal.add_le_add_iff_right hfin).1 h2
  calc μ U = ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2) * μ U) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal A * ∫⁻ x, Φ x ∂μ) := mul_le_mul' le_rfl hhalf
    _ = ENNReal.ofReal (2 * A) * ∫⁻ x, Φ x ∂μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]

/-- The case `α = 0`: if `h_𝒢 ≤ B₁` almost everywhere, `μ(sh 𝒢) ≤ B₁ ∫ |f|/λ dμ`. -/
theorem measure_shadow_le_of_ae_bound {μ : Measure (Point d)} {G : Finset (Rectangle d)}
    {f : Point d → ℝ} (hf : AEMeasurable f μ) {lam : ℝ} (hlam : 0 < lam)
    (havg : ∀ I ∈ G, ENNReal.ofReal lam * μ (rectangle I) ≤
      ∫⁻ x in rectangle I, ENNReal.ofReal |f x| ∂μ)
    {B₁ : ℝ} (hB : ∀ᵐ x ∂μ, overlap (G : Set (Rectangle d)) x ≤ ENNReal.ofReal B₁) :
    μ (shadow (G : Set (Rectangle d))) ≤
      ENNReal.ofReal B₁ * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
        Real.log (Real.exp 1 + |f x| / lam) ^ (0 : ℝ)) ∂μ := by
  simp only [Real.rpow_zero, mul_one]
  calc μ (shadow (G : Set (Rectangle d)))
      ≤ ∫⁻ x, ENNReal.ofReal (|f x| / lam) * overlap (G : Set (Rectangle d)) x ∂μ :=
        measure_shadow_le_lintegral_mul_overlap hf hlam havg
    _ ≤ ∫⁻ x, ENNReal.ofReal (|f x| / lam) * ENNReal.ofReal B₁ ∂μ :=
        lintegral_mono_ae (hB.mono fun x hx => mul_le_mul' le_rfl hx)
    _ = ENNReal.ofReal B₁ * ∫⁻ x, ENNReal.ofReal (|f x| / lam) ∂μ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

/-- From a count bound `N(T) ≤ B (T+1)^α` (for `W_ℰ` or `N_ℰ`) to the local bound with
power `α` and `B₁ = max(C,0) max(B,0) (|C_μ| + 1)^α`, at `T = ⌊C_μ (K+1)⌋`. -/
theorem count_local_le (cnt : ℕ → ℕ) {B α Cμ C K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hW : ∀ T : ℕ, (cnt T : ℝ) ≤ B * ((T : ℝ) + 1) ^ α) (y : ℝ≥0∞) :
    ENNReal.ofReal C * (cnt ⌊Cμ * (K + 1)⌋₊ : ℝ≥0∞) * y ≤
      ENNReal.ofReal (max C 0 * max B 0 * (|Cμ| + 1) ^ α * (K + 1) ^ α) * y := by
  have hT : ((⌊Cμ * (K + 1)⌋₊ : ℕ) : ℝ) ≤ |Cμ| * (K + 1) := by
    rcases le_or_gt (Cμ * (K + 1)) 0 with h | h
    · rw [Nat.floor_of_nonpos h, Nat.cast_zero]; positivity
    · exact (Nat.floor_le h.le).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  set T := ⌊Cμ * (K + 1)⌋₊
  have hT1 : (T : ℝ) + 1 ≤ (|Cμ| + 1) * (K + 1) := by nlinarith [abs_nonneg Cμ]
  have hWT : (cnt T : ℝ) ≤ max B 0 * ((|Cμ| + 1) ^ α * (K + 1) ^ α) := by
    calc (cnt T : ℝ) ≤ B * ((T : ℝ) + 1) ^ α := hW T
      _ ≤ max B 0 * ((T : ℝ) + 1) ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max B 0 * ((|Cμ| + 1) * (K + 1)) ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hT1 hα) (le_max_right _ _)
      _ = max B 0 * ((|Cμ| + 1) ^ α * (K + 1) ^ α) := by
          rw [Real.mul_rpow (by positivity) (by linarith)]
  gcongr
  calc ENNReal.ofReal C * (cnt T : ℝ≥0∞)
      ≤ ENNReal.ofReal (max C 0) * ENNReal.ofReal (cnt T : ℝ) := by
        rw [ENNReal.ofReal_natCast]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
    _ = ENNReal.ofReal (max C 0 * (cnt T : ℝ)) :=
        (ENNReal.ofReal_mul (le_max_right _ _)).symm
    _ ≤ ENNReal.ofReal (max C 0 * max B 0 * (|Cμ| + 1) ^ α * (K + 1) ^ α) := by
        apply ENNReal.ofReal_le_ofReal
        calc max C 0 * (cnt T : ℝ)
            ≤ max C 0 * (max B 0 * ((|Cμ| + 1) ^ α * (K + 1) ^ α)) :=
              mul_le_mul_of_nonneg_left hWT (le_max_right _ _)
          _ = _ := by ring

/-- **Exhaustion of the level set** `{M_{ℰ,μ} f > λ}` by shadows of finite families whose
members have average above `λ`. -/
theorem measure_level_le_of_finset {μ : Measure (Point d)} {E : Set (Rectangle d)}
    (hE : E.Countable) (f : Point d → ℝ) (lam : ℝ) {M : ℝ≥0∞}
    (h : ∀ F : Finset (Rectangle d), (F : Set (Rectangle d)) ⊆ E →
      (∀ I ∈ F, ENNReal.ofReal lam < measureAverage μ I fun y => ENNReal.ofReal |f y|) →
      μ (shadow (F : Set (Rectangle d))) ≤ M) :
    μ {x | ENNReal.ofReal lam < measureMaximal μ E f x} ≤ M := by
  set E' := {I | I ∈ E ∧ ENNReal.ofReal lam < measureAverage μ I fun y => ENNReal.ofReal |f y|}
  have hE' : E'.Countable := hE.mono fun I hI => hI.1
  have hlevel : {x | ENNReal.ofReal lam < measureMaximal μ E f x} = shadow E' := by
    ext x
    simp only [Set.mem_ofPred_eq, measureMaximal, mem_shadow_iff, lt_iSup_iff]
    constructor
    · rintro ⟨I, hI, hx, hlt⟩
      exact ⟨I, ⟨hI, hlt⟩, hx⟩
    · rintro ⟨I, ⟨hI, hlt⟩, hx⟩
      exact ⟨I, hI, hx, hlt⟩
  rw [hlevel]
  rcases E'.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp [shadow]
  obtain ⟨e, he⟩ := hE'.exists_eq_range hne
  set Fn : ℕ → Finset (Rectangle d) := fun N => (Finset.range (N + 1)).image e
  have hFsub : ∀ N, (Fn N : Set (Rectangle d)) ⊆ E' := by
    intro N R hR
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hR
    rw [he]; exact ⟨k, rfl⟩
  have hunion : shadow E' = ⋃ N, shadow (Fn N : Set (Rectangle d)) := by
    ext x
    simp only [mem_shadow_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨R, hR, hx⟩
      rw [he] at hR
      obtain ⟨k, rfl⟩ := hR
      exact ⟨k, e k, Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), rfl⟩, hx⟩
    · rintro ⟨N, R, hR, hx⟩
      exact ⟨R, hFsub N hR, hx⟩
  have hmono : Monotone fun N => shadow (Fn N : Set (Rectangle d)) := by
    intro N N' hNN'
    refine shadow_mono fun R hR => ?_
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hR
    exact Finset.mem_image.2 ⟨k, Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_range.1 hk) (by omega)), rfl⟩
  rw [hunion, hmono.measure_iUnion]
  exact iSup_le fun N => h (Fn N) ((hFsub N).trans fun I hI => hI.1)
    fun I hI => (hFsub N hI).2

/-- From `⟨|f|⟩^μ_I > λ` with `μ(I) < ∞`: `λ μ(I) ≤ ∫_I |f| dμ`. -/
theorem ofReal_mul_le_of_lt_average {μ : Measure (Point d)} {I : Rectangle d}
    (hI : μ (rectangle I) ≠ ⊤) {f : Point d → ℝ} {lam : ℝ}
    (h : ENNReal.ofReal lam < measureAverage μ I fun y => ENNReal.ofReal |f y|) :
    ENNReal.ofReal lam * μ (rectangle I) ≤ ∫⁻ x in rectangle I, ENNReal.ofReal |f x| ∂μ := by
  rcases eq_or_ne (μ (rectangle I)) 0 with h0 | h0
  · rw [h0, mul_zero]; exact zero_le
  exact (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hI)).1 h.le

end Endpoint

open _root_.Zygmund.DyadicFamilies.LabelCounting.Endpoint in
/-- **Dyadic label counts, endpoint part** (the counting principle for geometric maximal operators (1)), from the case of small
overlap of the local overlap estimate. Selection with small overlap, the width case of local
overlap, the label tail bound, Young's inequality and absorption; for `α = 0` the essential
overlap bound. -/
theorem labelCountEndpoint_of_localOverlapWidth (hLO : LocalOverlapWidth d) :
    LabelCountEndpoint d := by
  intro hm hd s hs A B α hα
  obtain ⟨ρ, hρ0, hρ12, Cμ, C, hloc⟩ := hLO hm hd s hs A
  obtain ⟨Csel, hsel⟩ := labelSelection (d := d) hd s hs A ρ hρ0 (by linarith)
  set B₁ := max C 0 * max B 0 * (|Cμ| + 1) ^ α with hB₁
  obtain ⟨a, c, Ct, -, hc, htail⟩ := labelTail d hm hd s hs A ρ B₁ α hρ0 (by linarith) hα
  set Ct' := max Ct 1 with hCt'
  have hCt'1 : 1 ≤ Ct' := le_max_right _ _
  -- The constant of the finite-family bound.
  obtain ⟨K₀, hK₀, hfinite⟩ : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (μ : Measure (Point d))
      (G : Finset (Rectangle d)) (f : Point d → ℝ) (lam : ℝ),
      μ (shadow (G : Set (Rectangle d))) ≠ ⊤ → AEMeasurable f μ → 0 < lam →
      (∀ I ∈ G, ENNReal.ofReal lam * μ (rectangle I) ≤
        ∫⁻ x in rectangle I, ENNReal.ofReal |f x| ∂μ) →
      (0 < α → ∫⁻ x in shadow (G : Set (Rectangle d)),
        exp (ENNReal.ofReal c * overlap (G : Set (Rectangle d)) x ^ (1 / α)) ∂μ ≤
          ENNReal.ofReal Ct * μ (shadow (G : Set (Rectangle d)))) →
      (α = 0 → ∀ᵐ x ∂μ, overlap (G : Set (Rectangle d)) x ≤ ENNReal.ofReal B₁) →
      μ (shadow (G : Set (Rectangle d))) ≤ ENNReal.ofReal K₀ *
        ∫⁻ x, ENNReal.ofReal (|f x| / lam * Real.log (Real.exp 1 + |f x| / lam) ^ α) ∂μ := by
    rcases hα.eq_or_lt with hα0 | hαpos
    · refine ⟨max B₁ 0, le_max_right _ _, fun μ G f lam _ hf hlam havg _ hzero => ?_⟩
      have h := measure_shadow_le_of_ae_bound hf hlam havg (hzero hα0.symm)
      rw [← hα0]
      exact h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
    · obtain ⟨Ay, hAy1, hyoung⟩ := young_rpow hαpos hc (ε := 1 / (2 * Ct')) (by positivity)
      refine ⟨2 * Ay, by linarith, fun μ G f lam hμG hf hlam havg hexp _ => ?_⟩
      exact measure_shadow_le_of_young hμG hf hlam havg hCt'1 (by linarith)
        ((hexp hαpos).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl))
        hyoung hαpos hc
  refine ⟨max Csel 0 * K₀, ?_⟩
  intro w hw hchar D E hE hW f hf lam hlam
  set μ := weightedMeasure w with hμ
  have hfm : AEMeasurable f μ := hf.aestronglyMeasurable.aemeasurable
  refine measure_level_le_of_finset ((gridRectangles_countable D).mono hE) f lam ?_
  intro F hF hFavg
  obtain ⟨G, hGF, hov, hsh⟩ := hsel w hw hchar D F (hF.trans hE)
  have hGE : (G : Set (Rectangle d)) ⊆ E := (Finset.coe_subset.2 hGF).trans hF
  have hlocG : ∀ S : Set (Point d), MeasurableSet S → μ S < ⊤ → ∀ K : ℝ, 0 ≤ K →
      ∑ I ∈ densityFamily μ S K G, μ (S ∩ rectangle I) ≤
        ENNReal.ofReal (B₁ * (K + 1) ^ α) * μ S := by
    intro S hS hSf K hK
    refine (hloc w hw hchar D E hE G hGE S hS hSf K hK hov).trans ?_
    have h := count_local_le (widthCount E) (C := C) (Cμ := Cμ) hα hK hW (μ S)
    rwa [hB₁]
  have ht := htail w hw hchar D G (hGE.trans hE) (Or.inl hov) hlocG
  have havg : ∀ I ∈ G, ENNReal.ofReal lam * μ (rectangle I) ≤
      ∫⁻ x in rectangle I, ENNReal.ofReal |f x| ∂μ := fun I hI =>
    ofReal_mul_le_of_lt_average (weightedMeasure_rectangle_ne_top hw.2 I) (hFavg I (hGF hI))
  have hGbound := hfinite μ G f lam (Local.weightedMeasure_shadow_ne_top hw.2 G) hfm hlam havg
    (fun hαpos => (ht.1 hαpos).2) (fun hα0 => ht.2 hα0)
  calc μ (shadow (F : Set (Rectangle d))) ≤ ENNReal.ofReal Csel * μ (shadow (G : Set (Rectangle d))) :=
        hsh
    _ ≤ ENNReal.ofReal (max Csel 0) * (ENNReal.ofReal K₀ * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
          Real.log (Real.exp 1 + |f x| / lam) ^ α) ∂μ) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hGbound
    _ = ENNReal.ofReal (max Csel 0 * K₀) * ∫⁻ x, ENNReal.ofReal (|f x| / lam *
          Real.log (Real.exp 1 + |f x| / lam) ^ α) ∂μ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (le_max_right _ _)]

/-- **Dyadic label counts, endpoint part**, from the local overlap estimate. -/
theorem labelCountEndpoint_of_localOverlap (hLO : LocalOverlap d) : LabelCountEndpoint d :=
  labelCountEndpoint_of_localOverlapWidth hLO.width

/-- **Dyadic label counts, endpoint part** (the counting principle for geometric maximal operators (1)). -/
theorem labelCountEndpoint (d : Fin m → ℕ) : LabelCountEndpoint d :=
  labelCountEndpoint_of_localOverlapWidth (localOverlapWidth d)

/-! ## The strong estimate

For `β > 0`, every finite `1/2`-sparse `𝒢 ⊆ ℰ` satisfies the distinct-label case of the
local overlap estimate with power `β`; the label tail bound gives
`∫_{sh 𝒢} exp(c h_𝒢^{1/β}) dμ ≤ C μ(sh 𝒢)`, and `u^k ≤ (k/e)^k e^u` turns this into
`‖h_𝒢‖_{L^q(μ)} ≲ q^β μ(sh 𝒢)^{1/q}`. The passage from sparse overlap to strong L^p, with the
`L²(μ)` bound of `M_{ℰ,μ} ≤ M_{𝒟,μ}`, gives the strong estimate. The two assumptions are `GridOverlapImpliesStrong` and
`DensityMeasureFullGridL2Bound`.
-/

namespace Strong

/-- `u^k ≤ (k/e)^k e^u` for `u ≥ 0` and `k > 0`: `log(u/k) ≤ u/k - 1`. -/
theorem rpow_le_mul_exp {u k : ℝ} (hu : 0 ≤ u) (hk : 0 < k) :
    u ^ k ≤ (k / Real.exp 1) ^ k * Real.exp u := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [Real.zero_rpow hk.ne']; positivity
  have hke : 0 < k / Real.exp 1 := div_pos hk (Real.exp_pos 1)
  rw [← Real.exp_log (Real.rpow_pos_of_pos hu k),
    ← Real.exp_log (mul_pos (Real.rpow_pos_of_pos hke k) (Real.exp_pos u)), Real.exp_le_exp,
    Real.log_mul (Real.rpow_pos_of_pos hke k).ne' (Real.exp_pos u).ne', Real.log_exp,
    Real.log_rpow hu, Real.log_rpow hke, Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu hk)
  rw [Real.log_div hu.ne' hk.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hk.le
  have h3 : k * (u / k - 1) = u - k := by field_simp
  nlinarith

/-- `v^q ≤ (βq/(ec))^{βq} e^{c v^{1/β}}` for `v ≥ 0`. -/
theorem rpow_le_exp_rpow {v β c q : ℝ} (hv : 0 ≤ v) (hβ : 0 < β) (hc : 0 < c) (hq : 0 < q) :
    v ^ q ≤ (β * q / (Real.exp 1 * c)) ^ (β * q) * Real.exp (c * v ^ (1 / β)) := by
  have hβq : 0 < β * q := mul_pos hβ hq
  set u := c * v ^ (1 / β) with hu
  have hu0 : 0 ≤ u := by positivity
  have hpow : u ^ (β * q) = c ^ (β * q) * v ^ q := by
    rw [hu, Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hv]
    congr 2
    field_simp
  have hcpos : 0 < c ^ (β * q) := Real.rpow_pos_of_pos hc _
  have hmain := rpow_le_mul_exp hu0 hβq
  rw [hpow] at hmain
  have hK : (β * q / (Real.exp 1 * c)) ^ (β * q) =
      (β * q / Real.exp 1) ^ (β * q) / c ^ (β * q) := by
    rw [show β * q / (Real.exp 1 * c) = β * q / Real.exp 1 / c by ring,
      Real.div_rpow (by positivity) hc.le]
  rw [hK, div_mul_eq_mul_div, le_div_iff₀ hcpos]
  nlinarith

/-- **Moments from exponential integrability.** If
`∫_{sh 𝒢} exp(c h_𝒢^{1/β}) dμ ≤ C μ(sh 𝒢)` with `C ≥ 1`, then
`‖h_𝒢‖_{L^q(μ)} ≤ (β/(ec))^β C q^β μ(sh 𝒢)^{1/q}` for `q ≥ 1`. -/
theorem eLpNorm_overlap_le_of_exp {μ : Measure (Point d)} (G : Finset (Rectangle d))
    {β c Cx : ℝ} (hβ : 0 < β) (hc : 0 < c) (hCx : 1 ≤ Cx)
    (hexp : ∫⁻ x in shadow (G : Set (Rectangle d)),
        exp (ENNReal.ofReal c * overlap (G : Set (Rectangle d)) x ^ (1 / β)) ∂μ ≤
      ENNReal.ofReal Cx * μ (shadow (G : Set (Rectangle d)))) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (overlap (G : Set (Rectangle d))) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal ((β / (Real.exp 1 * c)) ^ β * Cx * q ^ β) *
        μ (shadow (G : Set (Rectangle d))) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  set h := overlap (G : Set (Rectangle d)) with hhdef
  set U := shadow (G : Set (Rectangle d)) with hU
  have hUm : MeasurableSet U := measurableSet_shadow G.countable_toSet
  have hm : Measurable h := measurable_overlap G.countable_toSet
  set K := β * q / (Real.exp 1 * c) with hKdef
  have hK0 : 0 < K := by positivity
  have hqne : ENNReal.ofReal q ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hq0
  -- Pointwise comparison on the shadow.
  have hpt : ∀ x ∈ U, h x ^ q ≤ ENNReal.ofReal (K ^ (β * q)) *
      exp (ENNReal.ofReal c * h x ^ (1 / β)) := by
    intro x _
    set v := (h x).toReal
    have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
    have hv : h x = ENNReal.ofReal v :=
      (ENNReal.ofReal_toReal (Endpoint.overlap_finset_ne_top G x)).symm
    rw [hv, ENNReal.ofReal_rpow_of_nonneg hv0 hq0.le,
      ENNReal.ofReal_rpow_of_nonneg hv0 (one_div_nonneg.2 hβ.le), ← ENNReal.ofReal_mul hc.le,
      exp_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (rpow_le_exp_rpow hv0 hβ hc hq0)
  have hint : ∫⁻ x, h x ^ q ∂μ ≤ ENNReal.ofReal (K ^ (β * q)) * (ENNReal.ofReal Cx * μ U) := by
    have hsupp : ∫⁻ x, h x ^ q ∂μ = ∫⁻ x in U, h x ^ q ∂μ := by
      rw [← lintegral_indicator hUm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hhdef, overlap_eq_zero_of_notMem_shadow hx,
          ENNReal.zero_rpow_of_pos hq0]
    rw [hsupp]
    calc ∫⁻ x in U, h x ^ q ∂μ
        ≤ ∫⁻ x in U, ENNReal.ofReal (K ^ (β * q)) *
            exp (ENNReal.ofReal c * h x ^ (1 / β)) ∂μ := setLIntegral_mono' hUm hpt
      _ = ENNReal.ofReal (K ^ (β * q)) *
            ∫⁻ x in U, exp (ENNReal.ofReal c * h x ^ (1 / β)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul' le_rfl hexp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le]
  simp only [eNorm_eq_self]
  have hKq : (K ^ (β * q) * Cx) ^ (1 / q) = K ^ β * Cx ^ (1 / q) := by
    rw [Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_mul hK0.le]
    congr 2
    field_simp
  have hCxq : Cx ^ (1 / q) ≤ Cx := by
    calc Cx ^ (1 / q) ≤ Cx ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hCx (by rw [div_le_one hq0]; exact hq)
      _ = Cx := Real.rpow_one _
  have hKβ : K ^ β = (β / (Real.exp 1 * c)) ^ β * q ^ β := by
    rw [hKdef, show β * q / (Real.exp 1 * c) = β / (Real.exp 1 * c) * q by ring,
      Real.mul_rpow (by positivity) hq0.le]
  calc (∫⁻ x, h x ^ q ∂μ) ^ (1 / q)
      ≤ (ENNReal.ofReal (K ^ (β * q)) * (ENNReal.ofReal Cx * μ U)) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal (K ^ (β * q) * Cx) ^ (1 / q) * μ U ^ (1 / q) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    _ = ENNReal.ofReal (K ^ β * Cx ^ (1 / q)) * μ U ^ (1 / q) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), hKq]
    _ ≤ ENNReal.ofReal ((β / (Real.exp 1 * c)) ^ β * Cx * q ^ β) * μ U ^ (1 / q) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
        rw [hKβ]
        calc (β / (Real.exp 1 * c)) ^ β * q ^ β * Cx ^ (1 / q)
            ≤ (β / (Real.exp 1 * c)) ^ β * q ^ β * Cx :=
              mul_le_mul_of_nonneg_left hCxq (by positivity)
          _ = (β / (Real.exp 1 * c)) ^ β * Cx * q ^ β := by ring

end Strong

/-- **The intrinsic full-grid `L²(μ)` bound** (for the density measure,
the product of one-parameter dyadic maximal bounds with the change of measure for `𝒟`):
`‖M_{𝒟,μ} f‖_{L²(μ)} ≤ L ‖f‖_{L²(μ)}` for `[w]_{A_s} ≤ A`, uniformly in the grids. -/
def DensityMeasureFullGridL2Bound (d : Fin m → ℕ) : Prop :=
  (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, ∃ L : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ D : ∀ i, CubeGrid (d i), MaximalBound (weightedMeasure w) (gridRectangles D) 2 L

/-- **Sparse overlap moments to the strong estimate** (the passage from sparse overlap to strong L^p), for a
family `ℰ ⊆ 𝒟` and a measure finite on rectangles with `‖M_{ℰ,μ}‖_{L²(μ)} ≤ L`: if
`‖h_𝒢‖_{L^q(μ)} ≤ B q^β μ(sh 𝒢)^{1/q}` for `q ≥ 2` and every finite `1/2`-sparse `𝒢 ⊆ ℰ`,
then `‖M_{ℰ,μ}‖_{L^p(μ) → L^p(μ)} ≤ C B (p')^β` for `1 < p ≤ 2`, with `C` depending on
`β, L`. -/
def GridOverlapImpliesStrong (d : Fin m → ℕ) : Prop :=
  ∀ β : ℝ, 0 < β → ∀ L : ℝ, ∃ C : ℝ,
    ∀ (μ : Measure (Point d)) (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)),
    E ⊆ gridRectangles D → (∀ R : Rectangle d, μ (rectangle R) ≠ ⊤) →
    MaximalBound μ E 2 L → ∀ B : ℝ, 0 ≤ B →
    (∀ G : Finset (Rectangle d), (G : Set (Rectangle d)) ⊆ E →
      MeasureSparse μ (1 / 2) (G : Set (Rectangle d)) → ∀ q : ℝ, 2 ≤ q →
        eLpNorm (overlap (G : Set (Rectangle d))) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (B * q ^ β) * μ (shadow (G : Set (Rectangle d))) ^ (1 / q)) →
    ∀ p : ℝ, 1 < p → p ≤ 2 → MaximalBound μ E p (C * B * (p / (p - 1)) ^ β)

/-- At `β = 0`, the strong estimate in `LabelCountStrong` holds
with constant `max(⌊B⌋, 1)`. -/
theorem labelCountStrong_powerZero : 2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s →
    ∀ A B : ℝ, ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    (∀ T : ℕ, (distinctCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ (0 : ℝ)) →
    ∀ p : ℝ, 1 < p → p ≤ 2 →
      MaximalBound (weightedMeasure w) E p (C * (p / (p - 1)) ^ (0 : ℝ)) := by
  intro _ _ s _ A B
  refine ⟨max (⌊B⌋₊ : ℝ) 1, fun w hw _ D E hE hN p hp _ => ?_⟩
  have hB : ∀ T : ℕ, (distinctCount E T : ℝ) ≤ B := fun T => by
    simpa only [Real.rpow_zero, mul_one] using hN T
  simpa only [Real.rpow_zero, mul_one] using
    maximalBound_of_distinctCount_le_const (weightedMeasure_rectangle_ne_top hw.2) hE hB hp

open _root_.Zygmund.DyadicFamilies.LabelCounting.Endpoint Strong in
/-- The strong estimate from dyadic label counts follows from the local overlap
estimate, the intrinsic full-grid `L²(μ)` bound and
the passage from sparse overlap to strong L^p. The case `β = 0` uses rank labels. -/
theorem labelCountStrong_of (hLO : LocalOverlap d) (hL2 : DensityMeasureFullGridL2Bound d)
    (hFOS : GridOverlapImpliesStrong d) : LabelCountStrong d := by
  intro hm hd s hs A B β hβ
  rcases hβ.eq_or_lt with hβ0 | hβpos
  · subst hβ0
    exact labelCountStrong_powerZero hm hd s hs A B
  obtain ⟨ρ, hρ0, hρ12, Cμ, C, hloc⟩ := hLO hm hd s hs A
  set B₁ := max C 0 * max B 0 * (|Cμ| + 1) ^ β with hB₁
  obtain ⟨a, c, Ct, -, hc, htail⟩ := labelTail d hm hd s hs A ρ B₁ β hρ0 (by linarith) hβ
  obtain ⟨L, hL⟩ := hL2 hd s hs A
  obtain ⟨Cf, hCf⟩ := hFOS β hβpos L
  set Bm := (β / (Real.exp 1 * c)) ^ β * max Ct 1 with hBm
  have hBm0 : 0 ≤ Bm := by positivity
  refine ⟨Cf * Bm, fun w hw hchar D E hE hN p hp hp2 => ?_⟩
  set μ := weightedMeasure w with hμ
  have hmom : ∀ G : Finset (Rectangle d), (G : Set (Rectangle d)) ⊆ E →
      MeasureSparse μ (1 / 2) (G : Set (Rectangle d)) → ∀ q : ℝ, 2 ≤ q →
        eLpNorm (overlap (G : Set (Rectangle d))) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (Bm * q ^ β) * μ (shadow (G : Set (Rectangle d))) ^ (1 / q) := by
    intro G hGE hsp q hq
    have hlocG : ∀ S : Set (Point d), MeasurableSet S → μ S < ⊤ → ∀ K : ℝ, 0 ≤ K →
        ∑ I ∈ densityFamily μ S K G, μ (S ∩ rectangle I) ≤
          ENNReal.ofReal (B₁ * (K + 1) ^ β) * μ S := by
      intro S hS hSf K hK
      refine ((hloc w hw hchar D E hE G hGE S hS hSf K hK).2 hsp).trans ?_
      have h := count_local_le (distinctCount E) (C := C) (Cμ := Cμ) hβ hK hN (μ S)
      rwa [hB₁]
    have ht := htail w hw hchar D G (hGE.trans hE) (Or.inr hsp) hlocG
    have hexp := ((ht.1 hβpos).2).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left Ct 1)) le_rfl)
    have h := eLpNorm_overlap_le_of_exp G hβpos hc (le_max_right Ct 1) hexp
      (show (1 : ℝ) ≤ q by linarith)
    rw [hBm, show (β / (Real.exp 1 * c)) ^ β * max Ct 1 * q ^ β =
      (β / (Real.exp 1 * c)) ^ β * max Ct 1 * q ^ β from rfl] at *
    simpa only [mul_assoc] using h
  have h := hCf μ D E hE (weightedMeasure_rectangle_ne_top hw.2) (MaximalBound.mono hE ((gridRectangles_countable D).mono hE) (hL w hw hchar D))
    Bm hBm0 hmom p hp hp2
  simpa only [mul_assoc] using h

/-! ## The exponential estimate

For `p > 2`, Hölder's inequality gives `M_{ℰ,μ} f ≤ [M_{ℰ,μ}(|f|^{p/2})]^{2/p}` and
`‖M_{ℰ,μ}‖_{p→p} ≤ ‖M_{ℰ,μ}‖_{2→2}^{2/p}` (the strong estimate with power growth in p′). The strong estimate therefore
holds for every `1 < p < ∞`, and the passage from strong L^p to sparse overlap gives the exponential bound for
every sparse fraction `η`. -/

/-- A larger constant preserves a maximal bound. -/
theorem maximalBound_const_mono {μ : Measure (Point d)} {E : Set (Rectangle d)} {p L L' : ℝ}
    (hL : L ≤ L') (h : MaximalBound μ E p L) : MaximalBound μ E p L' := fun f hf =>
  (h f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hL) le_rfl)

open ZeroPower in
/-- **The strong estimate with power growth in p′**: an `L²(μ)` bound `L` gives the bound `max(L, 1)` on `L^p(μ)`,
`p > 2`. -/
theorem maximalBound_of_two {μ : Measure (Point d)}
    (hμR : ∀ R : Rectangle d, μ (rectangle R) ≠ ⊤) {E : Set (Rectangle d)} (hE : E.Countable)
    {L : ℝ} (h2 : MaximalBound μ E 2 L) {p : ℝ} (hp : 2 < p) :
    MaximalBound μ E p (max L 1) := by
  intro f hf
  have hp0 : 0 < p := by linarith
  set r := p / 2 with hr
  have hr1 : 1 < r := by rw [hr]; linarith
  set g : Point d → ℝ := fun x => |f x| ^ r with hg
  have hgm : AEMeasurable g μ :=
    (continuous_abs.measurable.comp_aemeasurable hf).pow_const r
  have hfa : AEMeasurable (fun y => ENNReal.ofReal |f y|) μ :=
    (continuous_abs.measurable.comp_aemeasurable hf).ennreal_ofReal
  have hgeq : ∀ y, ENNReal.ofReal |f y| ^ r = ENNReal.ofReal |g y| := by
    intro y
    rw [hg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
  -- Pointwise `M f ≤ (M g)^{1/r}`.
  have hpt : ∀ x, measureMaximal μ E f x ≤ measureMaximal μ E g x ^ (1 / r) := by
    intro x
    refine iSup₂_le fun R hR => iSup_le fun hx => ?_
    refine (measureAverage_le_rpow (hμR R) hfa hr1).trans ?_
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    simp only [hgeq]
    exact measureAverage_le_measureMaximal hR hx g
  have hMf : Measurable (measureMaximal μ E f) := measurable_measureMaximal μ hE f
  have hMg : Measurable (measureMaximal μ E g) := measurable_measureMaximal μ hE g
  have hpne : ENNReal.ofReal p ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hp0
  have h2ne : ENNReal.ofReal 2 ≠ 0 := by norm_num
  have hint : ∫⁻ x, measureMaximal μ E f x ^ p ∂μ ≤ ∫⁻ x, measureMaximal μ E g x ^ (2 : ℝ) ∂μ := by
    refine lintegral_mono fun x => ?_
    calc measureMaximal μ E f x ^ p ≤ (measureMaximal μ E g x ^ (1 / r)) ^ p :=
          ENNReal.rpow_le_rpow (hpt x) hp0.le
      _ = measureMaximal μ E g x ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul]; congr 1; rw [hr]; field_simp
  have hL2 := h2 g hgm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2ne ENNReal.ofReal_ne_top hMg.aestronglyMeasurable,
    eLpNorm_eq_lintegral_abs_rpow hgm (by norm_num : (0 : ℝ) < 2),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] at hL2
  simp only [eNorm_eq_self] at hL2
  have hgp : ∫⁻ x, ENNReal.ofReal |g x| ^ (2 : ℝ) ∂μ = ∫⁻ x, ENNReal.ofReal |f x| ^ p ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [← hgeq, ← ENNReal.rpow_mul]; congr 1; rw [hr]; ring
  rw [hgp] at hL2
  set I := ∫⁻ x, ENNReal.ofReal |f x| ^ p ∂μ with hI
  set Mg := ∫⁻ x, measureMaximal μ E g x ^ (2 : ℝ) ∂μ with hMgI
  -- Square the `L²` bound.
  have hsq : Mg ≤ ENNReal.ofReal L ^ (2 : ℝ) * I := by
    have h := ENNReal.rpow_le_rpow hL2 (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hMf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_abs_rpow hf hp0, ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self]
  set M1 := ENNReal.ofReal (max L 1) with hM1
  have hM11 : 1 ≤ M1 := by rw [hM1, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hLM : ENNReal.ofReal L ≤ M1 := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  calc (∫⁻ x, measureMaximal μ E f x ^ p ∂μ) ^ (1 / p) ≤ Mg ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ ≤ (ENNReal.ofReal L ^ (2 : ℝ) * I) ^ (1 / p) := ENNReal.rpow_le_rpow hsq (by positivity)
    _ = ENNReal.ofReal L ^ (2 / p) * I ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
        congr 2; ring
    _ ≤ M1 ^ (2 / p) * I ^ (1 / p) := mul_le_mul' (ENNReal.rpow_le_rpow hLM (by positivity)) le_rfl
    _ ≤ M1 ^ (1 : ℝ) * I ^ (1 / p) :=
        mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le hM11
          (by rw [div_le_one hp0]; linarith)) le_rfl
    _ = M1 * I ^ (1 / p) := by rw [ENNReal.rpow_one]

/-- **Dyadic label counts, exponential overlap** (the counting principle for geometric maximal operators (2), `β > 0`), from
the strong part: extend to `p > 2` by the strong estimate with power growth in p′ and apply the passage from strong L^p to sparse overlap
(`Zygmund.Weighted.overlap_bounds_of_maximalBound`). -/
theorem labelCountExponential_of_strong (hS : LabelCountStrong d) : LabelCountExponential d := by
  intro hm hd s hs A B β hβ
  obtain ⟨C, hC⟩ := hS hm hd s hs A B β hβ.le
  set B' := max (C * 2 ^ β) 1 with hB'
  have hB'0 : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨overlapExpConst B' β, expBound, overlapExpConst_pos _ _, ?_⟩
  intro w hw hchar D E hE hN eta G hGE heta hsp
  set μ := weightedMeasure w with hμ
  have hEc : E.Countable := (gridRectangles_countable D).mono hE
  have hmaxE : ∀ p : ℝ, 1 < p → MaximalBound μ E p (B' * (p / (p - 1)) ^ β) := by
    intro p hp
    have hpp : 1 ≤ (p / (p - 1)) ^ β :=
      Real.one_le_rpow ((one_le_div (by linarith)).2 (by linarith)) hβ.le
    rcases le_or_gt p 2 with hp2 | hp2
    · refine maximalBound_const_mono ?_ (hC w hw hchar D E hE hN p hp hp2)
      have hpow : 0 ≤ (p / (p - 1)) ^ β := le_trans zero_le_one hpp
      have hC2 : C ≤ B' := by
        rcases le_or_gt C 0 with hC0 | hC0
        · linarith [le_max_right (C * 2 ^ β) 1]
        · have h2 : (1 : ℝ) ≤ 2 ^ β := Real.one_le_rpow (by norm_num) hβ.le
          nlinarith [le_max_left (C * 2 ^ β) 1]
      exact mul_le_mul_of_nonneg_right hC2 hpow
    · have h2 := hC w hw hchar D E hE hN 2 (by norm_num) le_rfl
      rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num] at h2
      refine maximalBound_const_mono ?_
        (maximalBound_of_two (weightedMeasure_rectangle_ne_top hw.2) hEc h2 hp2)
      calc max (C * 2 ^ β) 1 = B' * 1 := by rw [mul_one]
        _ ≤ B' * (p / (p - 1)) ^ β := mul_le_mul_of_nonneg_left hpp hB'0.le
  have hmaxG : ∀ p : ℝ, 1 < p →
      MaximalBound μ (G : Set (Rectangle d)) p (B' * (p / (p - 1)) ^ β) := fun p hp =>
    MaximalBound.mono hGE G.countable_toSet (hmaxE p hp)
  exact (overlap_bounds_of_maximalBound G.countable_toSet hB'0 hβ heta hsp hmaxG).2

/-- **Dyadic label counts, exponential overlap**, from the same inputs as the strong part. -/
theorem labelCountExponential_of (hLO : LocalOverlap d) (hL2 : DensityMeasureFullGridL2Bound d)
    (hFOS : GridOverlapImpliesStrong d) : LabelCountExponential d :=
  labelCountExponential_of_strong (labelCountStrong_of hLO hL2 hFOS)

/-! ## Local overlap from the average label bound

Conditional density gives `B₀, δ`. Choose `ρ_μ` so that
`m √(e B₀) ρ_μ^{δ/(2m)} ≤ 1/4`. In the sparse case the full-grid
`L²(μ)` bound `L_μ` gives `D_μ = 4 L_μ²`, and the argument takes an
integer `n ≥ A D_μ ρ_μ^{-s}`. The signed fibre average then supplies the
local overlap bound. -/

/-- **Local overlap** (the local overlap estimate) from the signed fibre average and the intrinsic
full-grid `L²(μ)` bound. -/
theorem localOverlap_of (hSA : SignedAverage d) (hL2 : DensityMeasureFullGridL2Bound d) :
    LocalOverlap d := by
  intro hm hd s hs A
  set A' := max A 1 with hA'
  have hA'0 : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨B₀, δ, hB₀, hδ, hδ1, hCD⟩ := conditionalDensity d hd s hs A' hA'0
  obtain ⟨L, hL⟩ := hL2 hd s hs A'
  set L' := max L 1 with hL'
  have hL'0 : 0 < L' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  -- the signed small-overlap condition.
  obtain ⟨ρ, hρ0, hρhalf, hsmall⟩ := exists_signedRho (κ := (m : ℝ) * Real.sqrt B₀ *
    Real.exp (1 / 2)) (mul_pos (mul_pos hm0 (Real.sqrt_pos.2 (by linarith))) (Real.exp_pos _))
    hδ hm0
  -- The multiplicity `n ≥ A D_μ ρ^{-s}` with `D_μ = 4 L²`.
  set n := ⌈A' * (4 * L' ^ 2) / ρ ^ s⌉₊ + 1 with hn
  have hn1 : 1 ≤ n := Nat.le_add_left 1 _
  have hρs : 0 < ρ ^ s := Real.rpow_pos_of_pos hρ0 s
  have hnρ : A' * (4 * L' ^ 2) ≤ n * ρ ^ s := by
    have h1 : A' * (4 * L' ^ 2) / ρ ^ s ≤ n := by
      calc A' * (4 * L' ^ 2) / ρ ^ s ≤ (⌈A' * (4 * L' ^ 2) / ρ ^ s⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ n := by rw [hn]; push_cast; linarith
    rwa [div_le_iff₀ hρs] at h1
  refine ⟨ρ, hρ0, hρhalf, budgetConst d s A', 4 * n, ?_⟩
  intro w hw hchar D E hE G hGE S hS hSf K hK
  have hcharA : rectangularCharacteristic s w ≤ ENNReal.ofReal A' :=
    hchar.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  -- A measurable representative.
  obtain ⟨w', hw'm, hw'0, hw'e⟩ := Zygmund.Weighted.IsWeight.exists_measurable_pos_ae_eq hw
  have hw' : IsWeight w' := ⟨hw'0, (locallyIntegrable_iff).2 fun Kc hKc =>
    Integrable.congr (hw.2.integrableOn_isCompact hKc) (ae_restrict_of_ae hw'e.symm)⟩
  have hchar' : rectangularCharacteristic s w' ≤ ENNReal.ofReal A' := by
    rwa [Zygmund.Weighted.rectangularCharacteristic_congr_ae s hw'e]
  have hμ : weightedMeasure w = weightedMeasure w' :=
    Zygmund.Weighted.weightedMeasure_congr_ae hw'e.symm
  have hUC : ∀ i, ∀ᵐ x ∂(volume : Measure (Point d)),
      UpperComparison (fibreMeasure w' i x) (D i) B₀ δ := fun i =>
    (hCD w' hw' hchar' D i).mono fun x hx => hx.2
  rw [hμ] at hSf ⊢
  constructor
  · intro hov
    refine (sum_densityFamily_le_widthCount hSA hm hd hs hA'0 hB₀ hδ hδ1 hρ0.le hsmall hw'm hw'
      hchar' D hUC hE G hGE hS hSf hK hov).trans ?_
    refine mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl) le_rfl
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  · intro hsp
    exact sum_densityFamily_le_distinctCount hSA hm hd hs hA'0 hB₀ hδ hδ1 hρ0.le hsmall hw'm
      hw' hchar' D hUC hL'0 (maximalBound_const_mono (le_max_left _ _) (hL w' hw' hchar' D))
      hE G hGE hS hSf hK hsp hn1 hnρ

/-- **Dyadic label counts, endpoint part**, from the signed fibre average and the intrinsic
`L²(μ)` bound. -/
theorem labelCountEndpoint_of_signedAverage (hSA : SignedAverage d)
    (hL2 : DensityMeasureFullGridL2Bound d) : LabelCountEndpoint d :=
  labelCountEndpoint_of_localOverlap (localOverlap_of hSA hL2)

/-- **Dyadic label counts, strong part**, from the signed fibre average, the intrinsic `L²(μ)`
bound and the passage from sparse overlap to strong L^p. -/
theorem labelCountStrong_of_signedAverage (hSA : SignedAverage d)
    (hL2 : DensityMeasureFullGridL2Bound d) (hFOS : GridOverlapImpliesStrong d) :
    LabelCountStrong d :=
  labelCountStrong_of (localOverlap_of hSA hL2) hL2 hFOS

/-- **Local overlap** (the local overlap estimate) from the intrinsic full-grid `L²(μ)` bound
alone; the signed fibre average is `signedAverage`. -/
theorem localOverlap_of_L2 (hL2 : DensityMeasureFullGridL2Bound d) : LocalOverlap d :=
  localOverlap_of (signedAverage d) hL2

/-- **Dyadic label counts, endpoint part**, from the intrinsic `L²(μ)` bound. -/
theorem labelCountEndpoint_of_L2 (hL2 : DensityMeasureFullGridL2Bound d) : LabelCountEndpoint d :=
  labelCountEndpoint_of_localOverlap (localOverlap_of_L2 hL2)

/-- **Dyadic label counts, strong part**, from the intrinsic `L²(μ)` bound and
the passage from sparse overlap to strong L^p. -/
theorem labelCountStrong_of_L2 (hL2 : DensityMeasureFullGridL2Bound d)
    (hFOS : GridOverlapImpliesStrong d) : LabelCountStrong d :=
  labelCountStrong_of (localOverlap_of_L2 hL2) hL2 hFOS

/-- **Dyadic label counts, exponential overlap**, from the same inputs. -/
theorem labelCountExponential_of_L2 (hL2 : DensityMeasureFullGridL2Bound d)
    (hFOS : GridOverlapImpliesStrong d) : LabelCountExponential d :=
  labelCountExponential_of (localOverlap_of_L2 hL2) hL2 hFOS

/-! ## The intrinsic `L²(μ)` bound from the ordinary maximal inequality

`L_μ < ∞` : the product of one-parameter dyadic maximal bounds gives `‖M_𝒟 f‖_p ≤ (p')^m ‖f‖_p` for
Lebesgue measure (in grouped coordinates, identified with `Point d` by the measure preserving
`flattenCoordinates`), and the change of measure for `𝒟` gives
`‖M_{𝒟,μ}‖_{L²(μ)} ≤ C 2^m`. -/

section GridL2

/-- The Lebesgue maximal function of a flattened point is the grouped maximal function. -/
theorem maximal_flattenCoordinates (G : Set (Rectangle d)) (f : Point d → ℝ)
    (y : Zygmund.Dyadic.Specification.ProductPoint d) :
    maximal G f (Zygmund.Dyadic.Geometry.flattenCoordinates d y) =
      Zygmund.Dyadic.Specification.productMaximal G
        (fun z => f (Zygmund.Dyadic.Geometry.flattenCoordinates d z)) y := by
  set e := Zygmund.Dyadic.Geometry.flattenCoordinates d with he
  have hmp := Zygmund.Dyadic.Geometry.volume_preserving_flattenCoordinates d
  have hpre : ∀ R : Rectangle d,
      e ⁻¹' rectangle R = Zygmund.Dyadic.Specification.productRectangle R := by
    intro R
    ext z
    simp only [Set.mem_preimage, rectangle, Zygmund.Dyadic.Specification.productRectangle,
      Set.mem_ofPred_eq, he, Zygmund.Dyadic.Geometry.flattenCoordinates_apply,
      BoxIntegral.Box.mem_coe, BoxIntegral.Box.mem_def, Set.mem_Ioc]
  unfold maximal Zygmund.Dyadic.Specification.productMaximal
  refine iSup_congr fun R => iSup_congr fun _ => ?_
  have hx : e y ∈ rectangle R ↔ y ∈ Zygmund.Dyadic.Specification.productRectangle R := by
    rw [← hpre R]; rfl
  refine iSup_congr_Prop hx fun _ => ?_
  rw [← hpre R, hmp.measure_preimage_equiv]
  congr 1
  exact (hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun x => ENNReal.ofReal |f x|) (rectangle R)).symm

/-- **The product of one-parameter dyadic maximal bounds on `Point d`**: `‖M_𝒟 f‖_p ≤ (p')^m ‖f‖_p`. -/
theorem maximalBound_volume_gridRectangles (hm : 1 ≤ m) (hd : ∀ i, 0 < d i)
    (D : ∀ i, CubeGrid (d i)) {p : ℝ} (hp : 1 < p) :
    MaximalBound volume (gridRectangles D) p ((p / (p - 1)) ^ m) := by
  rw [maximalBound_volume_iff]
  intro f hf
  have hpdiv : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
  by_cases hnorm : eLpNorm f (ENNReal.ofReal p) volume = ⊤
  · rw [hnorm, ENNReal.mul_top (ENNReal.ofReal_pos.2 (pow_pos hpdiv m)).ne']
    exact le_top
  set e := Zygmund.Dyadic.Geometry.flattenCoordinates d with he
  have hmp := Zygmund.Dyadic.Geometry.volume_preserving_flattenCoordinates d
  have hmem : MemLp f (ENNReal.ofReal p) volume := lt_top_iff_ne_top.mpr hnorm
  have hg : MemLp (fun z => f (e z)) (ENNReal.ofReal p) volume := hmem.comp_measurePreserving hmp
  have hcore := Zygmund.Dyadic.Specification.ordinary_product_maximal_estimate m hm d hd D p hp
    (fun z => f (e z)) hg
  have hfe : eLpNorm (fun z => f (e z)) (ENNReal.ofReal p) volume =
      eLpNorm f (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp
  have hM : Measurable (maximal (gridRectangles D) f) :=
    measurable_measureMaximal volume (gridRectangles_countable D) f
  have hMe : eLpNorm (fun z => maximal (gridRectangles D) f (e z)) (ENNReal.ofReal p) volume =
      eLpNorm (maximal (gridRectangles D) f) (ENNReal.ofReal p) volume :=
    eLpNorm_comp_measurePreserving hM.aestronglyMeasurable hmp
  have hpt : (fun z => maximal (gridRectangles D) f (e z)) =
      Zygmund.Dyadic.Specification.productMaximal (gridRectangles D) (fun z => f (e z)) :=
    funext fun z => maximal_flattenCoordinates (gridRectangles D) f z
  rw [← hMe, hpt, ← hfe]
  exact hcore

/-- The weighted full-grid maximal operator is bounded on `L²(μ)` for `m ≥ 2`.
Apply change of measure to the product of the one-parameter dyadic maximal bounds. -/
theorem densityMeasureFullGridL2Bound (d : Fin m → ℕ) (hm : 2 ≤ m) : DensityMeasureFullGridL2Bound d := by
  intro hd s hs A
  obtain ⟨C, hC⟩ := Zygmund.Weighted.weightedMaximalTransfer hm d hd s hs A 1 m
    (Nat.cast_nonneg m)
  refine ⟨C * (2 / (2 - 1)) ^ (m : ℝ), fun w hw hchar D => ?_⟩
  refine hC D (gridRectangles D) subset_rfl (fun p hp _ => ?_) w hw hchar 2 (by norm_num)
  rw [one_mul, Real.rpow_natCast]
  exact maximalBound_volume_gridRectangles (by omega) hd D hp

/-- Local overlap estimates for families with small mutual overlap and for sparse families. -/
theorem localOverlap (d : Fin m → ℕ) : LocalOverlap d := fun hm =>
  localOverlap_of_L2 (densityMeasureFullGridL2Bound d hm) hm

/-- **Dyadic label counts, strong part** (the counting principle for geometric maximal operators (2)), from
the passage from sparse overlap to strong L^p. -/
theorem labelCountStrong_of_fixedOverlapStrong (hFOS : GridOverlapImpliesStrong d) :
    LabelCountStrong d := fun hm =>
  labelCountStrong_of_L2 (densityMeasureFullGridL2Bound d hm) hFOS hm

/-- **Dyadic label counts, exponential overlap**, from the passage from sparse overlap to strong L^p. -/
theorem labelCountExponential_of_fixedOverlapStrong (hFOS : GridOverlapImpliesStrong d) :
    LabelCountExponential d :=
  labelCountExponential_of_strong (labelCountStrong_of_fixedOverlapStrong hFOS)

end GridL2

end Zygmund.DyadicFamilies.LabelCounting
