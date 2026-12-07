module

public import Zygmund.Counting.FiniteFamilies.LocalOverlap
public import Zygmund.DyadicFamilies.Estimates.WeightedLabels

/-!
# Countable families: Tonelli, total mass and exponential tails

General facts used to pass the steps of the proof of the counting principle from finite to countable
families of rectangles.

* For countable `𝒢` and measurable `S`, Tonelli gives `∫_S h_𝒢 dμ = ∑_{I ∈ 𝒢} μ(S ∩ I)`;
  with `S = {h_𝒢 > t}` this gives `t μ({h_𝒢 > t}) ≤ ∑_{I ∈ 𝒢} μ({h_𝒢 > t} ∩ I)`.
* An unordered sum of nonnegative terms over `𝒢` splits along any predicate, and it is
  bounded by any common bound for its finite partial sums.
* Small mutual overlap (the small mutual overlap condition) and `η`-sparseness pass to subfamilies, and
  shadows are monotone.

These give the total label mass bound for an arbitrary subfamily of a grid,
from its finite subfamilies, and the passage from local overlap to L^q for a countable family. In the lemma
the hypothesis `∑_{I ∈ 𝒢} μ(I) ≤ C₀ μ(sh 𝒢)` concerns `𝒢` itself, so the density split is
carried out directly on the countable sum: for `Ω = {h_𝒢 > λ}`,
`λ μ(Ω) ≤ ∑_{I ∈ 𝒢_K(Ω)} μ(Ω ∩ I) + ∑_{I ∈ 𝒢 ∖ 𝒢_K(Ω)} μ(Ω ∩ I)
  ≤ B₁ (K+1)^σ μ(Ω) + 2^{-K} C₀ μ(sh 𝒢)`.
For `σ = 0` the local bound gives `∫_E h_𝒢 dμ ≤ B₁ μ(E)` for every measurable `E` of finite
measure, since each rectangle meeting `E` in positive measure lies in `𝒢_K(E)` for large `K`.
-/

open MeasureTheory
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen

open Zygmund.RectangleGeometry Zygmund.Weighted Zygmund.DyadicFamilies.LabelCounting

noncomputable section

section Generic

variable {m : ℕ} {d : Fin m → ℕ}

/-- Shadows are monotone: `𝒢' ⊆ 𝒢` gives `sh 𝒢' ⊆ sh 𝒢`. -/
theorem shadow_subset_shadow {G G' : Set (Rectangle d)} (h : G' ⊆ G) :
    shadow G' ⊆ shadow G := by
  intro x hx
  simp only [shadow, Set.mem_iUnion] at hx ⊢
  obtain ⟨R, hR⟩ := hx
  exact ⟨⟨R.1, h R.2⟩, hR⟩

/-- Small mutual overlap passes to subfamilies: `I ∩ sh(𝒢' ∖ {I}) ⊆ I ∩ sh(𝒢 ∖ {I})`. -/
theorem smallOverlap_mono {ρ : ℝ} {G G' : Set (Rectangle d)} (hG : SmallOverlap ρ G)
    (h : G' ⊆ G) : SmallOverlap ρ G' := fun I hI =>
  (measure_mono (Set.inter_subset_inter_right _
    (shadow_subset_shadow (Set.sdiff_subset_sdiff_left h)))).trans (hG I (h hI))

/-- `η`-sparseness passes to subfamilies, with the same pieces. -/
theorem measureSparse_mono {μ : Measure (Point d)} {eta : ℝ} {G G' : Set (Rectangle d)}
    (hG : MeasureSparse μ eta G) (h : G' ⊆ G) : MeasureSparse μ eta G' := by
  obtain ⟨E, hE, hdisj⟩ := hG
  exact ⟨E, fun R hR => hE R (h hR), hdisj.mono h⟩

/-- **Tonelli for a countable family**: `∫_S h_𝒢 dμ = ∑_{I ∈ 𝒢} μ(S ∩ I)`. -/
theorem setLIntegral_overlap {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) {S : Set (Point d)} (hS : MeasurableSet S) :
    ∫⁻ x in S, overlap G x ∂μ = ∑' I : G, μ (S ∩ rectangle I.1) := by
  have h := lintegral_overlap_mul (μ := μ) hG (g := S.indicator fun _ => 1)
    (aemeasurable_const.indicator hS)
  rw [← lintegral_indicator hS]
  calc ∫⁻ x, S.indicator (overlap G) x ∂μ
        = ∫⁻ x, overlap G x * S.indicator (fun _ => 1) x ∂μ := by
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ S <;> simp [hx]
    _ = ∑' I : G, μ (S ∩ rectangle I.1) := by
          rw [h]
          refine tsum_congr fun I => ?_
          rw [lintegral_indicator_const hS, one_mul, Measure.restrict_apply hS]

/-- **Chebyshev on a level set**: for countable `𝒢`,
`t μ({h_𝒢 > t}) ≤ ∫_{h_𝒢 > t} h_𝒢 dμ = ∑_{I ∈ 𝒢} μ({h_𝒢 > t} ∩ I)`. -/
theorem ofReal_mul_measure_level_le_tsum {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) (t : ℝ) :
    ENNReal.ofReal t * μ {x | ENNReal.ofReal t < overlap G x} ≤
      ∑' I : G, μ ({x | ENNReal.ofReal t < overlap G x} ∩ rectangle I.1) := by
  have hE : MeasurableSet {x | ENNReal.ofReal t < overlap G x} :=
    measurableSet_lt measurable_const (measurable_overlap hG)
  calc ENNReal.ofReal t * μ {x | ENNReal.ofReal t < overlap G x}
        = ∫⁻ _ in {x | ENNReal.ofReal t < overlap G x}, ENNReal.ofReal t ∂μ := by
          rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ x in {x | ENNReal.ofReal t < overlap G x}, overlap G x ∂μ :=
          setLIntegral_mono (measurable_overlap hG) fun _ hx => le_of_lt hx
    _ = _ := setLIntegral_overlap hG hE

/-- An unordered sum of nonnegative terms over `𝒢` splits along a predicate `P`. -/
theorem tsum_subtype_eq_add {α : Type*} (G : Set α) (P : α → Prop) (f : α → ℝ≥0∞) :
    ∑' I : G, f I =
      ∑' I : {I | I ∈ G ∧ P I}, f I + ∑' I : {I | I ∈ G ∧ ¬ P I}, f I := by
  rw [tsum_subtype G f, tsum_subtype {I | I ∈ G ∧ P I} f,
    tsum_subtype {I | I ∈ G ∧ ¬ P I} f, ← tsum_add]
  refine tsum_congr fun I => ?_
  by_cases hG : I ∈ G <;> by_cases hP : P I <;> simp [Set.indicator, hG, hP]

/-- A common bound for the sums over finite subfamilies of `𝒢` bounds the unordered sum
over `𝒢`. -/
theorem tsum_subtype_le_of_finset {α : Type*} (G : Set α) (f : α → ℝ≥0∞) {c : ℝ≥0∞}
    (h : ∀ F : Finset α, (F : Set α) ⊆ G → ∑ I ∈ F, f I ≤ c) : ∑' I : G, f I ≤ c := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hs := h (s.map (Function.Embedding.subtype _)) (by
    intro x hx
    simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image,
      Finset.mem_coe] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2)
  rwa [Finset.sum_map] at hs

end Generic

variable {m : ℕ}

/-! ## Total mass (the total mass bound for the labels) -/

/-- **Total mass** (the total mass bound for the labels). The finite case uses the disjoint pieces
`E_I ⊆ I`: the sparse pieces, or `E_I = I ∖ sh(𝒢 ∖ {I})` with
`μ(E_I) ≥ A⁻¹ (1 - ρ)^s μ(I)` under the small mutual overlap condition. A finite `𝒢' ⊆ 𝒢` inherits the
hypothesis and `μ(sh 𝒢') ≤ μ(sh 𝒢)`, which bounds every finite partial sum. -/
theorem countableTotalMass (d : Fin m → ℕ) : CountableTotalMass d := by
  intro _ s hs A ρ hρ hρ1
  set A' := max A 1 with hA'
  refine ⟨max 2 (A' * ((1 - ρ) ^ s)⁻¹), ?_⟩
  intro w hw hchar D G hG hcase
  have hchar' : rectangularCharacteristic s w ≤ ENNReal.ofReal A' :=
    hchar.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  refine tsum_subtype_le_of_finset G (fun I => weightedMeasure w (rectangle I)) fun F hF => ?_
  calc ∑ I ∈ F, weightedMeasure w (rectangle I)
      ≤ ENNReal.ofReal (max 2 (A' * ((1 - ρ) ^ s)⁻¹)) *
          weightedMeasure w (shadow (F : Set (Rectangle d))) := by
        rcases hcase with hov | hsp
        · refine (Local.sum_measure_le_of_smallOverlap hw hs
            (lt_of_lt_of_le one_pos (le_max_right _ _)) hchar' hρ.le hρ1 (hF.trans hG)
            (smallOverlap_mono hov hF)).trans ?_
          gcongr
          exact le_max_right _ _
        · refine (Local.sum_measure_le_of_sparse (measureSparse_mono hsp hF)).trans ?_
          gcongr
          exact le_max_left _ _
    _ ≤ ENNReal.ofReal (max 2 (A' * ((1 - ρ) ^ s)⁻¹)) * weightedMeasure w (shadow G) := by
        gcongr
        exact shadow_subset_shadow hF

/-! ## From a local bound to exponential overlap (the passage from local overlap to L^q) -/

section Tail

variable {d : Fin m → ℕ}

/-- The level set `{h_𝒢 > t}` lies in `sh 𝒢`. -/
theorem level_subset_shadow' (G : Set (Rectangle d)) (t : ℝ) :
    {x | ENNReal.ofReal t < overlap G x} ⊆ shadow G := fun _ hx =>
  setOf_overlap_ne_zero_subset _ (ne_bot_of_gt hx)

/-- **Splitting at density `2^{-K}`** for a countable family: if
`∑_{I ∈ 𝒢_K(Ω)} μ(Ω ∩ I) ≤ b μ(Ω)` for `Ω = {h_𝒢 > t}`, then
`t μ(Ω) ≤ b μ(Ω) + 2^{-K} ∑_{I ∈ 𝒢} μ(I)`. The rectangles outside `𝒢_K(Ω)` satisfy
`μ(Ω ∩ I) < 2^{-K} μ(I)`. -/
theorem mul_measure_level_le_tsum {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) (t K : ℝ) {b : ℝ≥0∞}
    (hloc : ∑' I : densitySubfamily μ {x | ENNReal.ofReal t < overlap G x} K G,
        μ ({x | ENNReal.ofReal t < overlap G x} ∩ rectangle I.1) ≤
      b * μ {x | ENNReal.ofReal t < overlap G x}) :
    ENNReal.ofReal t * μ {x | ENNReal.ofReal t < overlap G x} ≤
      b * μ {x | ENNReal.ofReal t < overlap G x} +
        ENNReal.ofReal ((2 : ℝ) ^ (-K)) * ∑' I : G, μ (rectangle I.1) := by
  set Ω := {x | ENNReal.ofReal t < overlap G x} with hΩ
  set P : Rectangle d → Prop := fun I =>
    ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangle I) ≤ μ (Ω ∩ rectangle I) with hP
  have hsmall : ∑' I : {I | I ∈ G ∧ ¬ P I}, μ (Ω ∩ rectangle I.1) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-K)) * ∑' I : G, μ (rectangle I.1) := by
    calc ∑' I : {I | I ∈ G ∧ ¬ P I}, μ (Ω ∩ rectangle I.1)
        ≤ ∑' I : {I | I ∈ G ∧ ¬ P I}, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangle I.1) :=
          tsum_le_tsum fun I => le_of_lt (not_le.1 I.2.2)
      _ ≤ ∑' I : G, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangle I.1) :=
          le_add_self.trans_eq (tsum_subtype_eq_add G P
            (fun I => ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangle I))).symm
      _ = _ := ENNReal.tsum_mul_left
  calc ENNReal.ofReal t * μ Ω ≤ ∑' I : G, μ (Ω ∩ rectangle I.1) :=
        ofReal_mul_measure_level_le_tsum hG t
    _ = ∑' I : {I | I ∈ G ∧ P I}, μ (Ω ∩ rectangle I.1) +
        ∑' I : {I | I ∈ G ∧ ¬ P I}, μ (Ω ∩ rectangle I.1) :=
        tsum_subtype_eq_add G P (fun I => μ (Ω ∩ rectangle I))
    _ ≤ b * μ Ω + ENNReal.ofReal ((2 : ℝ) ^ (-K)) * ∑' I : G, μ (rectangle I.1) :=
        add_le_add hloc hsmall

open Local in
/-- **The exponential tail** (the label tail bound, `σ > 0`) for a countable family with
`μ(sh 𝒢) < ∞`. Under the local bound with `B ≥ 1` and `∑_{I ∈ 𝒢} μ(I) ≤ C₀ μ(sh 𝒢)`,
`μ({h_𝒢 > t}) ≤ C e^{-a t^{1/σ}} μ(sh 𝒢)` for every `t ≥ 0`: for `t ≥ 2B` take
`K = (t/(2B))^{1/σ} - 1`, and for smaller `t` use `{h_𝒢 > t} ⊆ sh 𝒢`. -/
theorem measure_level_le_tail_tsum {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) (hfin : μ (shadow G) ≠ ⊤) {CV B σ : ℝ}
    (hV : ∑' I : G, μ (rectangle I.1) ≤ ENNReal.ofReal CV * μ (shadow G))
    (hB : 1 ≤ B) (hσ : 0 < σ)
    (hloc : ∀ K : ℝ, 0 ≤ K → ∀ t : ℝ,
      ∑' I : densitySubfamily μ {x | ENNReal.ofReal t < overlap G x} K G,
          μ ({x | ENNReal.ofReal t < overlap G x} ∩ rectangle I.1) ≤
        ENNReal.ofReal (B * (K + 1) ^ σ) * μ {x | ENNReal.ofReal t < overlap G x})
    {t : ℝ} (ht : 0 ≤ t) :
    μ {x | ENNReal.ofReal t < overlap G x} ≤
      ENNReal.ofReal (Local.labelTailConst B σ CV *
        Real.exp (-(Local.labelTailRate B σ * t ^ (1 / σ)))) * μ (shadow G) := by
  set E := {x | ENNReal.ofReal t < overlap G x} with hEdef
  set a := Local.labelTailRate B σ with ha
  have hB0 : 0 < B := by linarith
  have hEfin : μ E ≠ ⊤ := measure_ne_top_of_subset (level_subset_shadow' G t) hfin
  rcases le_or_gt (2 * B) t with hlarge | hsmall
  · -- Large `t`: choose `K = (t/(2B))^{1/σ} - 1`, so that `B (K+1)^σ = t/2`.
    set u := (t / (2 * B)) ^ (1 / σ) with hu
    have hu1 : 1 ≤ u := Real.one_le_rpow ((one_le_div (by linarith)).2 hlarge)
      (one_div_nonneg.2 hσ.le)
    have hK0 : 0 ≤ u - 1 := by linarith
    have hKpow : B * (u - 1 + 1) ^ σ = t / 2 := by
      rw [sub_add_cancel, hu, one_div, Real.rpow_inv_rpow (by positivity) hσ.ne']
      field_simp
    have hlev := mul_measure_level_le_tsum (μ := μ) hG t (u - 1) (hloc (u - 1) hK0 t)
    rw [hKpow] at hlev
    have hsplit : ENNReal.ofReal t = ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    have hlev2 : ENNReal.ofReal (t / 2) * μ E + ENNReal.ofReal (t / 2) * μ E ≤
        ENNReal.ofReal (t / 2) * μ E +
          ENNReal.ofReal ((2 : ℝ) ^ (-(u - 1))) * ∑' I : G, μ (rectangle I.1) := by
      rw [← add_mul, ← hsplit]; exact hlev
    have hhalf : ENNReal.ofReal (t / 2) * μ E ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(u - 1))) * ∑' I : G, μ (rectangle I.1) :=
      (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEfin)).1 hlev2
    have hone : 1 ≤ ENNReal.ofReal (t / 2) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hpow : (2 : ℝ) ^ (-(u - 1)) * CV = 2 * CV * Real.exp (-(a * t ^ (1 / σ))) := by
      rw [hu, two_rpow_neg_choice ht hB0, ha, Local.labelTailRate]; ring
    calc μ E ≤ ENNReal.ofReal (t / 2) * μ E := le_mul_of_one_le_left zero_le hone
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(u - 1))) * ∑' I : G, μ (rectangle I.1) := hhalf
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(u - 1))) * (ENNReal.ofReal CV * μ (shadow G)) :=
          mul_le_mul' le_rfl hV
      _ = ENNReal.ofReal (2 * CV * Real.exp (-(a * t ^ (1 / σ)))) * μ (shadow G) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), hpow]
      _ ≤ ENNReal.ofReal (Local.labelTailConst B σ CV * Real.exp (-(a * t ^ (1 / σ)))) *
          μ (shadow G) := by
          gcongr
          exact le_max_left _ _
  · -- Small `t`: the tail factor is at least one.
    have hle1 : 1 ≤ Local.labelTailConst B σ CV * Real.exp (-(a * t ^ (1 / σ))) := by
      have hmono : t ^ (1 / σ) ≤ (2 * B) ^ (1 / σ) :=
        Real.rpow_le_rpow ht hsmall.le (one_div_nonneg.2 hσ.le)
      have ha0 : 0 < a := Local.tailRate_pos hB0
      calc (1 : ℝ) = Real.exp (a * (2 * B) ^ (1 / σ)) * Real.exp (-(a * (2 * B) ^ (1 / σ))) := by
            rw [← Real.exp_add]; simp
        _ ≤ Local.labelTailConst B σ CV * Real.exp (-(a * t ^ (1 / σ))) := by
            have hC : Real.exp (a * (2 * B) ^ (1 / σ)) ≤ Local.labelTailConst B σ CV :=
              le_max_right _ _
            have hE : Real.exp (-(a * (2 * B) ^ (1 / σ))) ≤ Real.exp (-(a * t ^ (1 / σ))) :=
              Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hmono ha0.le))
            exact mul_le_mul hC hE (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hC)
    calc μ E ≤ μ (shadow G) := measure_mono (level_subset_shadow' G t)
      _ = ENNReal.ofReal 1 * μ (shadow G) := by simp
      _ ≤ _ := by gcongr

/-- **The case `σ = 0`, integrated form.** If `∑_{I ∈ 𝒢_K(E)} μ(E ∩ I) ≤ B₁ μ(E)` for every
`K ≥ 0` and rectangles have finite measure, then `∑_{I ∈ 𝒢} μ(E ∩ I) ≤ B₁ μ(E)`: a finite
`𝒢' ⊆ 𝒢` lies, up to rectangles with `μ(E ∩ I) = 0`, in `𝒢_K(E)` once `K` is large, since
`2^{-K} μ(I) → 0`. -/
theorem tsum_measure_inter_le_of_local_zero {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hfinI : ∀ I : Rectangle d, μ (rectangle I) ≠ ⊤) {S : Set (Point d)} {b : ℝ≥0∞}
    (hloc : ∀ K : ℝ, 0 ≤ K →
      ∑' I : densitySubfamily μ S K G, μ (S ∩ rectangle I.1) ≤ b) :
    ∑' I : G, μ (S ∩ rectangle I.1) ≤ b := by
  refine tsum_subtype_le_of_finset G (fun I => μ (S ∩ rectangle I)) fun F hF => ?_
  -- `2^{-K} → 0` as `K → ∞`.
  have h2 : Filter.Tendsto (fun K : ℝ => ENNReal.ofReal ((2 : ℝ) ^ (-K))) Filter.atTop
      (nhds 0) := by
    have h := tendsto_rpow_atTop_of_base_lt_one (2⁻¹ : ℝ) (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (h.congr fun K => ?_)
    rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  have hev : ∀ I ∈ F, ∀ᶠ K : ℝ in Filter.atTop, μ (S ∩ rectangle I) = 0 ∨
      ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangle I) ≤ μ (S ∩ rectangle I) := by
    intro I _
    by_cases h0 : μ (S ∩ rectangle I) = 0
    · exact Filter.Eventually.of_forall fun _ => Or.inl h0
    · have hlim := ENNReal.Tendsto.mul_const h2 (Or.inr (hfinI I))
      rw [zero_mul] at hlim
      exact (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 h0))).mono fun _ hK =>
        Or.inr hK.le
  obtain ⟨K, hK, hKF⟩ := ((Filter.eventually_ge_atTop (0 : ℝ)).and
    ((Filter.eventually_all_finset F).2 hev)).exists
  calc ∑ I ∈ F, μ (S ∩ rectangle I)
      = ∑ I ∈ F, (densitySubfamily μ S K G).indicator (fun I => μ (S ∩ rectangle I)) I := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rcases hKF I hI with h | h
        · by_cases hm : I ∈ densitySubfamily μ S K G <;> simp [Set.indicator, hm, h]
        · rw [Set.indicator_of_mem (show I ∈ densitySubfamily μ S K G from ⟨hF hI, h⟩)]
    _ ≤ ∑' I, (densitySubfamily μ S K G).indicator (fun I => μ (S ∩ rectangle I)) I :=
        sum_le_tsum F
    _ = ∑' I : densitySubfamily μ S K G, μ (S ∩ rectangle I.1) :=
        (tsum_subtype (densitySubfamily μ S K G) fun I => μ (S ∩ rectangle I)).symm
    _ ≤ b := hloc K hK

/-- **The essential bound** (the label tail bound, `σ = 0`). If `∫_E h_𝒢 dμ ≤ B₁ μ(E)` for every
measurable `E` of finite measure and `μ` is σ-finite, then `h_𝒢 ≤ B₁` almost everywhere:
for `t > B₁` and `E = {h_𝒢 > t} ∩ S_n`, with `S_n` of finite measure exhausting the space,
`t μ(E) ≤ B₁ μ(E)` forces `μ(E) = 0`. -/
theorem ae_overlap_le_of_setLIntegral_le {μ : Measure (Point d)} [SigmaFinite μ]
    {G : Set (Rectangle d)} (hG : G.Countable) {B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hint : ∀ S : Set (Point d), MeasurableSet S → μ S < ⊤ →
      ∫⁻ x in S, overlap G x ∂μ ≤ ENNReal.ofReal B₁ * μ S) :
    ∀ᵐ x ∂μ, overlap G x ≤ ENNReal.ofReal B₁ := by
  have hnull : ∀ t : ℝ, B₁ < t → μ {x | ENNReal.ofReal t < overlap G x} = 0 := by
    intro t hbt
    have hlev : MeasurableSet {x | ENNReal.ofReal t < overlap G x} :=
      measurableSet_lt measurable_const (measurable_overlap hG)
    refine measure_mono_null (t := ⋃ n, {x | ENNReal.ofReal t < overlap G x} ∩
      spanningSets μ n) (fun x hx => ?_) (measure_iUnion_null fun n => ?_)
    · have hxU : x ∈ ⋃ n, spanningSets μ n := by
        rw [iUnion_spanningSets]; exact Set.mem_univ x
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hxU
      exact Set.mem_iUnion.2 ⟨n, hx, hn⟩
    · set E := {x | ENNReal.ofReal t < overlap G x} ∩ spanningSets μ n
      have hEm : MeasurableSet E := hlev.inter (measurableSet_spanningSets μ n)
      have hEfin : μ E < ⊤ :=
        (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)
      have hle : ENNReal.ofReal t * μ E ≤ ENNReal.ofReal B₁ * μ E := by
        calc ENNReal.ofReal t * μ E = ∫⁻ _ in E, ENNReal.ofReal t ∂μ := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ x in E, overlap G x ∂μ :=
              setLIntegral_mono (measurable_overlap hG) fun _ hx => le_of_lt hx.1
          _ ≤ ENNReal.ofReal B₁ * μ E := hint E hEm hEfin
      by_contra h0
      have := (ENNReal.mul_le_mul_iff_left h0 hEfin.ne).1 hle
      exact absurd ((ENNReal.ofReal_le_ofReal_iff hB₁).1 this) (not_le.2 hbt)
  -- `{h_𝒢 > B₁}` is a countable union of the null level sets `{h_𝒢 > B₁ + 1/(n+1)}`.
  refine ae_iff.2 (measure_mono_null (t := ⋃ n : ℕ,
    {x | ENNReal.ofReal (B₁ + 1 / ((n : ℝ) + 1)) < overlap G x}) ?_
    (measure_iUnion_null fun n => hnull _ (by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith)))
  intro x hx
  have hx' : ENNReal.ofReal B₁ < overlap G x := not_le.1 hx
  obtain ⟨q, hbq, hqh⟩ := exists_between hx'
  have hqtop : q ≠ ⊤ := ne_top_of_lt hqh
  have hbq' : B₁ < q.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hB₁ hqtop).1 hbq
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hbq')
  refine Set.mem_iUnion.2 ⟨n, lt_of_le_of_lt ?_ hqh⟩
  rw [← ENNReal.ofReal_toReal hqtop]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Tail

open Local in
/-- **From a local bound to exponential overlap** (the passage from local overlap to L^q) for a subfamily of a
dyadic grid, with `a = log 2 · (2B)^{-1/σ}`, `c = a/2` and
`C = 1 + max(2C₀, e^{a (2B)^{1/σ}})`, where `B = max(B₁, 1)`. -/
theorem countableLabelTail : CountableLabelTail := by
  intro σ B₁ C₀ hσ hB₁ hC₀
  set B := max B₁ 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB0 : 0 < B := by linarith
  have ha : 0 < Local.labelTailRate B σ := Local.tailRate_pos hB0
  have hCst : 0 ≤ Local.labelTailConst B σ C₀ := le_trans (by positivity) (le_max_left _ _)
  refine ⟨Local.labelTailRate B σ, Local.labelTailRate B σ / 2, 1 + Local.labelTailConst B σ C₀,
    ha, half_pos ha, by linarith, ?_⟩
  intro m d w hA D G hG hV hloc
  obtain ⟨s, -, hw, -⟩ := hA
  set μ := weightedMeasure w with hμ
  have hGc : G.Countable := (gridRectangles_countable D).mono hG
  refine ⟨fun hσpos => ?_, fun hσ0 => ?_⟩
  · -- `σ > 0`. If `μ(sh 𝒢) = ∞` both bounds are trivial.
    by_cases hfin : μ (shadow G) = ⊤
    · have htop : ∀ (u : ℝ≥0∞) (r : ℝ), 0 < r → u ≤ ENNReal.ofReal r * μ (shadow G) :=
        fun u r hr => by rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hr).ne']; exact le_top
      exact ⟨fun lam _ => htop _ _ (mul_pos (by linarith) (Real.exp_pos _)),
        htop _ _ (by linarith)⟩
    have hlocB : ∀ K : ℝ, 0 ≤ K → ∀ t : ℝ,
        ∑' I : densitySubfamily μ {x | ENNReal.ofReal t < overlap G x} K G,
            μ ({x | ENNReal.ofReal t < overlap G x} ∩ rectangle I.1) ≤
          ENNReal.ofReal (B * (K + 1) ^ σ) * μ {x | ENNReal.ofReal t < overlap G x} := by
      intro K hK t
      refine (hloc _ (measurableSet_lt measurable_const (measurable_overlap hGc))
        ((measure_mono (level_subset_shadow' G t)).trans_lt (lt_top_iff_ne_top.2 hfin))
        K hK).trans ?_
      gcongr
      exact le_max_left _ _
    have htail : ∀ t : ℝ, 0 ≤ t →
        μ {x | ENNReal.ofReal t < overlap G x} ≤
          ENNReal.ofReal (Local.labelTailConst B σ C₀ *
            Real.exp (-(Local.labelTailRate B σ * t ^ (1 / σ)))) * μ (shadow G) :=
      fun t ht => measure_level_le_tail_tsum hGc hfin hV hB1 hσpos hlocB ht
    constructor
    · intro t ht
      refine (htail t ht.le).trans ?_
      gcongr
      · linarith
      · rw [neg_mul]
    · have h := setLIntegral_exp_le_of_tail (μ := μ) (S := shadow G)
        (measurable_overlap hGc).aemeasurable hσpos hCst (half_pos ha)
        (half_lt_self ha) fun t ht => (measure_mono Set.inter_subset_left).trans (htail t ht)
      have hconst : 1 + Local.labelTailConst B σ C₀ * (Local.labelTailRate B σ / 2) /
          (Local.labelTailRate B σ - Local.labelTailRate B σ / 2) =
          1 + Local.labelTailConst B σ C₀ := by
        field_simp
        ring
      rwa [hconst] at h
  · -- `σ = 0`: `∫_E h_𝒢 dμ = ∑_{I ∈ 𝒢} μ(E ∩ I) ≤ B₁ μ(E)`, hence `h_𝒢 ≤ B₁` a.e.
    subst hσ0
    have : SigmaFinite μ := by rw [hμ, weightedMeasure]; infer_instance
    refine ae_overlap_le_of_setLIntegral_le hGc hB₁.le fun S hS hSfin => ?_
    rw [setLIntegral_overlap hGc hS]
    refine tsum_measure_inter_le_of_local_zero (weightedMeasure_rectangle_ne_top hw.2)
      fun K hK => ?_
    simpa only [Real.rpow_zero, mul_one] using hloc S hS hSfin K hK

end

end Zygmund.DyadicFamilies.HalfOpen
