module

public import Zygmund.Counting.FiniteFamilies.Density
public import Zygmund.Weights.SparseMoments
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Local overlap and its consequences

The local overlap estimate bounds the mass of the selected rectangles
at each density level. It gives the tail estimate used in the counting principle.

## Tails from local overlap

Suppose `∑_{I ∈ 𝒢_K} μ(S ∩ I) ≤ B₁ (K+1)^σ μ(S)` for every measurable `S` of finite measure
and every real `K ≥ 0`. Write `V = ∑_{I ∈ 𝒢} μ(I)` and `E_t = {h_𝒢 > t}`. Splitting the
rectangles at density `2^{-K}` in `E_t` gives
`t μ(E_t) ≤ ∫_{E_t} h_𝒢 dμ ≤ B₁ (K+1)^σ μ(E_t) + 2^{-K} V`.
For `σ > 0` and `t ≥ 2B₁` (with `B₁ ≥ 1`), the choice `K = (t/(2B₁))^{1/σ} - 1` gives
`μ(E_t) ≤ 2^{1-K} V / t`. The mass `V` is controlled by `μ(sh 𝒢)`: through the sparse
pieces for a `1/2`-sparse family, and for the small mutual overlap condition through the disjoint sets
`I ∖ sh(𝒢 ∖ {I})` of Lebesgue measure at least `(1 - ρ)|I|` and the lower density bound. For `σ = 0`, letting `K → ∞` gives `h_𝒢 ≤ B₁` almost
everywhere.
-/

open MeasureTheory
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.LabelCounting

open Zygmund.RectangleGeometry Zygmund.Weighted

variable {m : ℕ} {d : Fin m → ℕ}

noncomputable section

namespace Local

theorem measurableSet_shadow_finset (G : Finset (Rectangle d)) :
    MeasurableSet (shadow (G : Set (Rectangle d))) :=
  measurableSet_shadow G.countable_toSet

/-- `μ(sh 𝒢) < ∞` for a finite family and `μ = w dx` with locally integrable `w`. -/
theorem weightedMeasure_shadow_ne_top {w : Point d → ℝ} (hw : LocallyIntegrable w volume)
    (G : Finset (Rectangle d)) : weightedMeasure w (shadow (G : Set (Rectangle d))) ≠ ⊤ := by
  rw [shadow_eq_biUnion]
  refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le G _)
  exact ENNReal.sum_ne_top.2 fun I _ => weightedMeasure_rectangle_ne_top hw I

/-- For a `1/2`-sparse family, `∑_{I ∈ 𝒢} μ(I) ≤ 2 μ(sh 𝒢)`. -/
theorem sum_measure_le_of_sparse {μ : Measure (Point d)} {G : Finset (Rectangle d)}
    (hsp : MeasureSparse μ (1 / 2) (G : Set (Rectangle d))) :
    ∑ I ∈ G, μ (rectangle I) ≤ ENNReal.ofReal 2 * μ (shadow (G : Set (Rectangle d))) := by
  obtain ⟨P, hP, hdisj⟩ := hsp
  have hpiece : ∀ I ∈ G, μ (rectangle I) ≤ ENNReal.ofReal 2 * μ (P I) := by
    intro I hI
    have h := le_ofReal_inv_mul_of_ofReal_mul_le (by norm_num : (0 : ℝ) < 1 / 2) (hP I hI).2.2
    simpa [one_div, inv_inv] using h
  have hunion : ∑ I ∈ G, μ (P I) = μ (⋃ I ∈ G, P I) := by
    refine (measure_biUnion_finset₀ ?_ fun I hI => (hP I hI).1).symm
    intro I hI J hJ hIJ
    exact (hdisj hI hJ hIJ).aedisjoint
  have hsub : (⋃ I ∈ G, P I) ⊆ shadow (G : Set (Rectangle d)) := by
    refine Set.iUnion₂_subset fun I hI => ?_
    exact ((hP I hI).2.1).trans (rectangle_subset_shadow (show I ∈ (G : Set (Rectangle d)) from hI))
  calc ∑ I ∈ G, μ (rectangle I) ≤ ∑ I ∈ G, ENNReal.ofReal 2 * μ (P I) :=
        Finset.sum_le_sum hpiece
    _ = ENNReal.ofReal 2 * μ (⋃ I ∈ G, P I) := by rw [← Finset.mul_sum, hunion]
    _ ≤ ENNReal.ofReal 2 * μ (shadow (G : Set (Rectangle d))) := by gcongr

/-- The free parts `I ∖ sh(𝒢 ∖ {I})` of distinct members are disjoint. -/
theorem disjoint_freeParts {G : Finset (Rectangle d)} {I J : Rectangle d} (hJ : J ∈ G)
    (hIJ : I ≠ J) :
    Disjoint (rectangle I \ shadow ((G : Set (Rectangle d)) \ {I}))
      (rectangle J \ shadow ((G : Set (Rectangle d)) \ {J})) := by
  rw [Set.disjoint_left]
  rintro x ⟨-, hnotI⟩ ⟨hxJ, -⟩
  exact hnotI (rectangle_subset_shadow
    (show J ∈ (G : Set (Rectangle d)) \ {I} from
      ⟨Finset.mem_coe.2 hJ, fun h => hIJ (Set.mem_singleton_iff.1 h).symm⟩) hxJ)

/-- Under the small mutual overlap condition with `0 ≤ ρ < 1`, the free part `I ∖ sh(𝒢 ∖ {I})` has
Lebesgue measure at least `(1 - ρ)|I|`. -/
theorem volume_freePart_ge {G : Finset (Rectangle d)} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hov : SmallOverlap ρ (G : Set (Rectangle d))) {I : Rectangle d} (hI : I ∈ G) :
    ENNReal.ofReal (1 - ρ) * volume (rectangle I) ≤
      volume (rectangle I \ shadow ((G : Set (Rectangle d)) \ {I})) := by
  set S := shadow ((G : Set (Rectangle d)) \ {I})
  have hSm : MeasurableSet S := measurableSet_shadow ((G.countable_toSet).mono Set.sdiff_subset)
  have hsplit := measure_inter_add_sdiff (μ := volume) (rectangle I) hSm
  have hfinS : volume (rectangle I ∩ S) ≠ ⊤ :=
    measure_ne_top_of_subset Set.inter_subset_left (volume_rectangle_ne_top I)
  have hfinP : volume (rectangle I \ S) ≠ ⊤ :=
    measure_ne_top_of_subset Set.sdiff_subset (volume_rectangle_ne_top I)
  have hreal := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add hfinS hfinP] at hreal
  have hle : (volume (rectangle I ∩ S)).toReal ≤ ρ * (volume (rectangle I)).toReal := by
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hρ0 ENNReal.toReal_nonneg) ?_
    rw [ENNReal.ofReal_mul hρ0, ENNReal.ofReal_toReal (volume_rectangle_ne_top I)]
    exact hov I hI
  rw [← ENNReal.ofReal_toReal (volume_rectangle_ne_top I), ← ENNReal.ofReal_toReal hfinP,
    ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 1 - ρ)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Under the small mutual overlap condition with `0 ≤ ρ < 1` and `[w]_{A_s} ≤ A`,
`∑_{I ∈ 𝒢} μ(I) ≤ A (1 - ρ)^{-s} μ(sh 𝒢)` for finite `𝒢 ⊆ 𝒟`. -/
theorem sum_measure_le_of_smallOverlap {w : Point d → ℝ} (hw : IsWeight w) {s A ρ : ℝ}
    (hs : 1 < s) (hA : 0 < A) (hchar : rectangularCharacteristic s w ≤ ENNReal.ofReal A)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {D : ∀ i, CubeGrid (d i)} {G : Finset (Rectangle d)}
    (hG : (G : Set (Rectangle d)) ⊆ gridRectangles D)
    (hov : SmallOverlap ρ (G : Set (Rectangle d))) :
    ∑ I ∈ G, weightedMeasure w (rectangle I) ≤
      ENNReal.ofReal (A * ((1 - ρ) ^ s)⁻¹) *
        weightedMeasure w (shadow (G : Set (Rectangle d))) := by
  set μ := weightedMeasure w
  set P : Rectangle d → Set (Point d) := fun I =>
    rectangle I \ shadow ((G : Set (Rectangle d)) \ {I}) with hPdef
  have hPm : ∀ I : Rectangle d, MeasurableSet (P I) := fun I =>
    (measurableSet_rectangle I).diff
      (measurableSet_shadow ((G.countable_toSet).mono Set.sdiff_subset))
  have hs0 : 0 < s := by linarith
  have hρ' : 0 < 1 - ρ := by linarith
  set c : ℝ := (1 - ρ) ^ s with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hρ' s
  have hpiece : ∀ I ∈ G, μ (rectangle I) ≤ ENNReal.ofReal (A * c⁻¹) * μ (P I) := by
    intro I hI
    have hvol := volume_freePart_ge hρ0 hρ1.le hov hI
    have hratio : ENNReal.ofReal (1 - ρ) ≤ volume (P I) / volume (rectangle I) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (volume_rectangle_ne_zero I))
        (Or.inl (volume_rectangle_ne_top I))).2 hvol
    have hpow : ENNReal.ofReal c ≤ (volume (P I) / volume (rectangle I)) ^ s := by
      rw [hc, ← ENNReal.ofReal_rpow_of_nonneg hρ'.le hs0.le]
      exact ENNReal.rpow_le_rpow hratio hs0.le
    have hlow := signedLowerDensity d s hs A hA w hw hchar I
      (gridRectangles_subset_cubeRectangles D (hG hI)) (P I) (hPm I) Set.sdiff_subset
    have hone : ENNReal.ofReal (A * c⁻¹) * (ENNReal.ofReal A⁻¹ * ENNReal.ofReal c) = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hA.le), ← ENNReal.ofReal_mul
        (mul_nonneg hA.le (inv_nonneg.2 hc0.le))]
      rw [show A * c⁻¹ * (A⁻¹ * c) = 1 by field_simp, ENNReal.ofReal_one]
    calc μ (rectangle I)
        = ENNReal.ofReal (A * c⁻¹) * (ENNReal.ofReal A⁻¹ * ENNReal.ofReal c * μ (rectangle I)) := by
          rw [← mul_assoc, hone, one_mul]
      _ ≤ ENNReal.ofReal (A * c⁻¹) *
          (ENNReal.ofReal A⁻¹ * (volume (P I) / volume (rectangle I)) ^ s * μ (rectangle I)) := by
          gcongr
      _ ≤ ENNReal.ofReal (A * c⁻¹) * μ (P I) := mul_le_mul' le_rfl hlow
  have hunion : ∑ I ∈ G, μ (P I) = μ (⋃ I ∈ G, P I) := by
    refine (measure_biUnion_finset ?_ fun I _ => hPm I).symm
    intro I _ J hJ hIJ
    exact disjoint_freeParts hJ hIJ
  have hsub : (⋃ I ∈ G, P I) ⊆ shadow (G : Set (Rectangle d)) := by
    refine Set.iUnion₂_subset fun I hI => ?_
    exact Set.sdiff_subset.trans
      (rectangle_subset_shadow (show I ∈ (G : Set (Rectangle d)) from hI))
  calc ∑ I ∈ G, μ (rectangle I) ≤ ∑ I ∈ G, ENNReal.ofReal (A * c⁻¹) * μ (P I) :=
        Finset.sum_le_sum hpiece
    _ = ENNReal.ofReal (A * c⁻¹) * μ (⋃ I ∈ G, P I) := by rw [← Finset.mul_sum, hunion]
    _ ≤ ENNReal.ofReal (A * c⁻¹) * μ (shadow (G : Set (Rectangle d))) := by gcongr

/-- The level sets `E_t = {h_𝒢 > t}` are measurable. -/
theorem measurableSet_level (G : Finset (Rectangle d)) (t : ℝ) :
    MeasurableSet {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} :=
  measurableSet_lt measurable_const (measurable_overlap G.countable_toSet)

theorem level_subset_shadow (G : Finset (Rectangle d)) {t : ℝ} :
    {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} ⊆
      shadow (G : Set (Rectangle d)) := fun _ hx =>
  setOf_overlap_ne_zero_subset _ (ne_bot_of_gt hx)

/-- **Splitting at density `2^{-K}`**: if the local bound
`∑_{I ∈ 𝒢_K} μ(E ∩ I) ≤ b μ(E)` holds for `E = {h_𝒢 > t}`, then
`t μ(E) ≤ b μ(E) + 2^{-K} ∑_{I ∈ 𝒢} μ(I)`. -/
theorem mul_measure_level_le {μ : Measure (Point d)} (G : Finset (Rectangle d)) (t K : ℝ)
    {b : ℝ≥0∞}
    (hloc : ∑ I ∈ densityFamily μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} K G,
        μ ({x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} ∩ rectangle I) ≤
      b * μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x}) :
    ENNReal.ofReal t * μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} ≤
      b * μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} +
        ENNReal.ofReal ((2 : ℝ) ^ (-K)) * ∑ I ∈ G, μ (rectangle I) := by
  set E := {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} with hEdef
  have hE : MeasurableSet E := measurableSet_level G t
  -- `t μ(E) ≤ ∫_E h dμ = ∑_{I ∈ 𝒢} μ(E ∩ I)`.
  have hint : ENNReal.ofReal t * μ E ≤ ∑ I ∈ G, μ (E ∩ rectangle I) := by
    calc ENNReal.ofReal t * μ E = ∫⁻ x in E, ENNReal.ofReal t ∂μ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in E, overlap (G : Set (Rectangle d)) x ∂μ :=
          setLIntegral_mono (measurable_overlap G.countable_toSet) fun _ hx => (le_of_lt hx)
      _ = ∫⁻ x, overlap (G : Set (Rectangle d)) x * E.indicator (fun _ => 1) x ∂μ := by
          rw [← lintegral_indicator hE]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ E <;> simp [hx]
      _ = ∑ I ∈ G, μ (E ∩ rectangle I) := by
          rw [lintegral_overlap_mul G.countable_toSet
            (aemeasurable_const.indicator hE),
            Finset.tsum_subtype' G fun I => ∫⁻ x in rectangle I, E.indicator (fun _ => 1) x ∂μ]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [lintegral_indicator_const hE, one_mul, Measure.restrict_apply hE]
  -- The rectangles of density below `2^{-K}` in `E`.
  have hsmall : ∑ I ∈ G.filter (fun I => ¬ (ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangle I) ≤
        μ (E ∩ rectangle I))), μ (E ∩ rectangle I) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-K)) * ∑ I ∈ G, μ (rectangle I) := by
    calc _ ≤ ∑ I ∈ G.filter (fun I => ¬ (ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangle I) ≤
          μ (E ∩ rectangle I))), ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangle I) :=
          Finset.sum_le_sum fun I hI => le_of_lt (not_le.1 (Finset.mem_filter.1 hI).2)
      _ ≤ ∑ I ∈ G, ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangle I) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = _ := by rw [Finset.mul_sum]
  calc ENNReal.ofReal t * μ E ≤ ∑ I ∈ G, μ (E ∩ rectangle I) := hint
    _ = ∑ I ∈ densityFamily μ E K G, μ (E ∩ rectangle I) +
        ∑ I ∈ G.filter (fun I => ¬ (ENNReal.ofReal ((2 : ℝ) ^ (-K)) * μ (rectangle I) ≤
          μ (E ∩ rectangle I))), μ (E ∩ rectangle I) :=
        (Finset.sum_filter_add_sum_filter_not G _ _).symm
    _ ≤ b * μ E + ENNReal.ofReal ((2 : ℝ) ^ (-K)) * ∑ I ∈ G, μ (rectangle I) :=
        add_le_add hloc hsmall

/-- With `K = (t/(2B))^{1/σ} - 1`: `2^{-K} = 2 e^{-a t^{1/σ}}`, `a = log 2 · (2B)^{-1/σ}`. -/
theorem two_rpow_neg_choice {t B σ : ℝ} (ht : 0 ≤ t) (hB : 0 < B) :
    (2 : ℝ) ^ (-((t / (2 * B)) ^ (1 / σ) - 1)) =
      2 * Real.exp (-(Real.log 2 * (2 * B) ^ (-(1 / σ)) * t ^ (1 / σ))) := by
  have h2B : 0 ≤ 2 * B := by linarith
  rw [neg_sub, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) ((t / (2 * B)) ^ (1 / σ)),
    Real.div_rpow ht h2B, Real.rpow_neg h2B, div_eq_mul_inv, div_eq_mul_inv, Real.exp_neg]
  ring_nf

/-- The rate `a = log 2 · (2B)^{-1/σ}` of the exponential tail. -/
def labelTailRate (B σ : ℝ) : ℝ := Real.log 2 * (2 * B) ^ (-(1 / σ))

/-- The tail constant `max(2 C_V, e^{a (2B)^{1/σ}})`. -/
def labelTailConst (B σ CV : ℝ) : ℝ := max (2 * CV) (Real.exp (labelTailRate B σ * (2 * B) ^ (1 / σ)))

theorem tailRate_pos {B σ : ℝ} (hB : 0 < B) : 0 < labelTailRate B σ :=
  mul_pos (Real.log_pos (by norm_num)) (Real.rpow_pos_of_pos (by linarith) _)

/-- **The exponential tail** (the label tail bound, `σ > 0`). Under the local bound with
`B ≥ 1` and `∑_{I ∈ 𝒢} μ(I) ≤ C_V μ(sh 𝒢)`,
`μ({h_𝒢 > t}) ≤ C e^{-a t^{1/σ}} μ(sh 𝒢)` for every `t ≥ 0`. -/
theorem measure_level_le_tail {μ : Measure (Point d)} {G : Finset (Rectangle d)}
    (hfin : μ (shadow (G : Set (Rectangle d))) ≠ ⊤) {CV B σ : ℝ}
    (hV : ∑ I ∈ G, μ (rectangle I) ≤ ENNReal.ofReal CV * μ (shadow (G : Set (Rectangle d))))
    (hB : 1 ≤ B) (hσ : 0 < σ)
    (hloc : ∀ K : ℝ, 0 ≤ K → ∀ t : ℝ,
      ∑ I ∈ densityFamily μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} K G,
          μ ({x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} ∩ rectangle I) ≤
        ENNReal.ofReal (B * (K + 1) ^ σ) *
          μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x})
    {t : ℝ} (ht : 0 ≤ t) :
    μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} ≤
      ENNReal.ofReal (labelTailConst B σ CV * Real.exp (-(labelTailRate B σ * t ^ (1 / σ)))) *
        μ (shadow (G : Set (Rectangle d))) := by
  set E := {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} with hEdef
  set a := labelTailRate B σ with ha
  have hB0 : 0 < B := by linarith
  have hEfin : μ E ≠ ⊤ := measure_ne_top_of_subset (level_subset_shadow G) hfin
  have hexp_pos : 0 < Real.exp (-(a * t ^ (1 / σ))) := Real.exp_pos _
  rcases le_or_gt (2 * B) t with hlarge | hsmall
  · -- Large `t`: choose `K = (t/(2B))^{1/σ} - 1`.
    set u := (t / (2 * B)) ^ (1 / σ) with hu
    have hu1 : 1 ≤ u := Real.one_le_rpow ((one_le_div (by linarith)).2 hlarge)
      (one_div_nonneg.2 hσ.le)
    have hK0 : 0 ≤ u - 1 := by linarith
    have hKpow : B * (u - 1 + 1) ^ σ = t / 2 := by
      rw [sub_add_cancel, hu, one_div, Real.rpow_inv_rpow (by positivity) hσ.ne']
      field_simp
    have hlev := mul_measure_level_le (μ := μ) G t (u - 1) (hloc (u - 1) hK0 t)
    rw [hKpow] at hlev
    have hsplit : ENNReal.ofReal t = ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := by
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    have hlev2 : ENNReal.ofReal (t / 2) * μ E + ENNReal.ofReal (t / 2) * μ E ≤
        ENNReal.ofReal (t / 2) * μ E +
          ENNReal.ofReal ((2 : ℝ) ^ (-(u - 1))) * ∑ I ∈ G, μ (rectangle I) := by
      rw [← add_mul, ← hsplit]; exact hlev
    have hhalf : ENNReal.ofReal (t / 2) * μ E ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(u - 1))) * ∑ I ∈ G, μ (rectangle I) :=
      (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEfin)).1 hlev2
    have hone : 1 ≤ ENNReal.ofReal (t / 2) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    have hpow : (2 : ℝ) ^ (-(u - 1)) * CV = 2 * CV * Real.exp (-(a * t ^ (1 / σ))) := by
      rw [hu, two_rpow_neg_choice ht hB0, ha, labelTailRate]; ring
    calc μ E ≤ ENNReal.ofReal (t / 2) * μ E := le_mul_of_one_le_left zero_le hone
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(u - 1))) * ∑ I ∈ G, μ (rectangle I) := hhalf
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(u - 1))) *
          (ENNReal.ofReal CV * μ (shadow (G : Set (Rectangle d)))) := mul_le_mul' le_rfl hV
      _ = ENNReal.ofReal (2 * CV * Real.exp (-(a * t ^ (1 / σ)))) *
          μ (shadow (G : Set (Rectangle d))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), hpow]
      _ ≤ ENNReal.ofReal (labelTailConst B σ CV * Real.exp (-(a * t ^ (1 / σ)))) *
          μ (shadow (G : Set (Rectangle d))) := by
          gcongr
          exact le_max_left _ _
  · -- Small `t`: the tail factor is at least one.
    have hle1 : 1 ≤ labelTailConst B σ CV * Real.exp (-(a * t ^ (1 / σ))) := by
      have hmono : t ^ (1 / σ) ≤ (2 * B) ^ (1 / σ) :=
        Real.rpow_le_rpow ht hsmall.le (one_div_nonneg.2 hσ.le)
      have ha0 : 0 < a := tailRate_pos hB0
      calc (1 : ℝ) = Real.exp (a * (2 * B) ^ (1 / σ)) * Real.exp (-(a * (2 * B) ^ (1 / σ))) := by
            rw [← Real.exp_add]; simp
        _ ≤ labelTailConst B σ CV * Real.exp (-(a * t ^ (1 / σ))) := by
            have hC : Real.exp (a * (2 * B) ^ (1 / σ)) ≤ labelTailConst B σ CV := le_max_right _ _
            have hE : Real.exp (-(a * (2 * B) ^ (1 / σ))) ≤ Real.exp (-(a * t ^ (1 / σ))) :=
              Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hmono ha0.le))
            exact mul_le_mul hC hE (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hC)
    calc μ E ≤ μ (shadow (G : Set (Rectangle d))) := measure_mono (level_subset_shadow G)
      _ = ENNReal.ofReal 1 * μ (shadow (G : Set (Rectangle d))) := by simp
      _ ≤ _ := by gcongr

/-- **The essential bound** (the label tail bound, `σ = 0`): if
`∑_{I ∈ 𝒢_K} μ(E ∩ I) ≤ B₁ μ(E)` for the level sets and every `K ≥ 0`, then `h_𝒢 ≤ B₁`
almost everywhere. For `t > B₁`, `(t - B₁) μ(E_t) ≤ 2^{-K} ∑_I μ(I)` for every `K`. -/
theorem ae_overlap_le_of_local_zero {μ : Measure (Point d)} {G : Finset (Rectangle d)}
    (hfin : μ (shadow (G : Set (Rectangle d))) ≠ ⊤) (hVfin : ∑ I ∈ G, μ (rectangle I) ≠ ⊤)
    {B₁ : ℝ}
    (hloc : ∀ K : ℝ, 0 ≤ K → ∀ t : ℝ,
      ∑ I ∈ densityFamily μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} K G,
          μ ({x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} ∩ rectangle I) ≤
        ENNReal.ofReal B₁ * μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x}) :
    ∀ᵐ x ∂μ, overlap (G : Set (Rectangle d)) x ≤ ENNReal.ofReal B₁ := by
  set b := max B₁ 0 with hbdef
  have hb0 : 0 ≤ b := le_max_right _ _
  have hb : ENNReal.ofReal B₁ = ENNReal.ofReal b := by
    rcases le_total B₁ 0 with h | h
    · rw [hbdef, max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [hbdef, max_eq_left h]
  -- Level sets above `b` are null.
  have hnull : ∀ t : ℝ, b < t →
      μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} = 0 := by
    intro t hbt
    set E := {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x}
    have hEfin : μ E ≠ ⊤ := measure_ne_top_of_subset (level_subset_shadow G) hfin
    set δ := t - b
    have hδ : 0 < δ := sub_pos.2 hbt
    have hstep : ∀ n : ℕ, δ * (μ E).toReal ≤
        (2 : ℝ) ^ (-(n : ℝ)) * (∑ I ∈ G, μ (rectangle I)).toReal := by
      intro n
      have hlev := mul_measure_level_le (μ := μ) G t n (hloc n (Nat.cast_nonneg n) t)
      rw [hb] at hlev
      have hsplit : ENNReal.ofReal t = ENNReal.ofReal b + ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add hb0 hδ.le]; congr 1; ring
      have hlev2 : ENNReal.ofReal b * μ E + ENNReal.ofReal δ * μ E ≤
          ENNReal.ofReal b * μ E +
            ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) * ∑ I ∈ G, μ (rectangle I) := by
        rw [← add_mul, ← hsplit]; exact hlev
      have hcancel : ENNReal.ofReal δ * μ E ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) * ∑ I ∈ G, μ (rectangle I) :=
        (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEfin)).1 hlev2
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin) hcancel
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le,
        ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _)] at this
    have hlim : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ)) *
        (∑ I ∈ G, μ (rectangle I)).toReal) Filter.atTop (nhds 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (∑ I ∈ G, μ (rectangle I)).toReal
      rw [zero_mul] at h
      refine h.congr fun n => ?_
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    have hle0 : δ * (μ E).toReal ≤ 0 := ge_of_tendsto' hlim hstep
    have hm0 : (μ E).toReal = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hδ) ENNReal.toReal_nonneg
    rcases (ENNReal.toReal_eq_zero_iff _).1 hm0 with h | h
    · exact h
    · exact absurd h hEfin
  -- `{h > B₁}` is a countable union of such level sets.
  refine ae_iff.2 (measure_mono_null (t := ⋃ n : ℕ,
    {x | ENNReal.ofReal (b + 1 / ((n : ℝ) + 1)) < overlap (G : Set (Rectangle d)) x}) ?_
    (measure_iUnion_null fun n => hnull _ (by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith)))
  intro x hx
  have hx' : ENNReal.ofReal b < overlap (G : Set (Rectangle d)) x := by
    rw [← hb]; exact not_le.1 hx
  obtain ⟨q, hbq, hqh⟩ := exists_between hx'
  have hqtop : q ≠ ⊤ := ne_top_of_lt hqh
  have hbq' : b < q.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hb0 hqtop).1 hbq
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hbq')
  refine Set.mem_iUnion.2 ⟨n, lt_of_le_of_lt ?_ hqh⟩
  rw [← ENNReal.ofReal_toReal hqtop]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Local

open Local in
/-- **Tails and exponential integrability from local overlap**. -/
theorem labelTail {m : ℕ} (d : Fin m → ℕ) : LabelTail d := by
  intro _ _ s hs A ρ B₁ σ hρ hρ1 hσ
  set A' := max A 1 with hA'
  set CV : ℝ := max 2 (A' * ((1 - ρ) ^ s)⁻¹) with hCVdef
  set B := max B₁ 1 with hBdef
  have hB1 : 1 ≤ B := le_max_right _ _
  have hB0 : 0 < B := by linarith
  have ha : 0 < labelTailRate B σ := tailRate_pos hB0
  refine ⟨labelTailRate B σ, labelTailRate B σ / 2, 1 + labelTailConst B σ CV, ha, half_pos ha, ?_⟩
  intro w hw hchar D G hG hcase hloc
  set μ := weightedMeasure w with hμ
  have hfin : μ (shadow (G : Set (Rectangle d))) ≠ ⊤ := weightedMeasure_shadow_ne_top hw.2 G
  have hchar' : rectangularCharacteristic s w ≤ ENNReal.ofReal A' :=
    hchar.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hCV : 0 ≤ CV := le_trans (by norm_num) (le_max_left _ _)
  have hV : ∑ I ∈ G, μ (rectangle I) ≤ ENNReal.ofReal CV * μ (shadow (G : Set (Rectangle d))) := by
    rcases hcase with hov | hsp
    · refine (sum_measure_le_of_smallOverlap hw hs (lt_of_lt_of_le one_pos (le_max_right _ _))
        hchar' hρ.le hρ1 hG hov).trans ?_
      gcongr
      exact le_max_right _ _
    · refine (sum_measure_le_of_sparse hsp).trans ?_
      gcongr
      exact le_max_left _ _
  have hlevelfin : ∀ t : ℝ,
      μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} < ⊤ := fun t =>
    (measure_ne_top_of_subset (level_subset_shadow G) hfin).lt_top
  refine ⟨fun hσpos => ?_, fun hσ0 => ?_⟩
  · have hlocB : ∀ K : ℝ, 0 ≤ K → ∀ t : ℝ,
        ∑ I ∈ densityFamily μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} K G,
            μ ({x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} ∩ rectangle I) ≤
          ENNReal.ofReal (B * (K + 1) ^ σ) *
            μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} := by
      intro K hK t
      refine (hloc _ (measurableSet_level G t) (hlevelfin t) K hK).trans ?_
      gcongr
      exact le_max_left _ _
    have htail : ∀ t : ℝ, 0 ≤ t →
        μ {x | ENNReal.ofReal t < overlap (G : Set (Rectangle d)) x} ≤
          ENNReal.ofReal (labelTailConst B σ CV * Real.exp (-(labelTailRate B σ * t ^ (1 / σ)))) *
            μ (shadow (G : Set (Rectangle d))) := fun t ht =>
      measure_level_le_tail hfin hV hB1 hσpos hlocB ht
    have hC0 : 0 ≤ labelTailConst B σ CV := le_trans (by positivity) (le_max_left _ _)
    constructor
    · intro t ht
      refine (htail t ht.le).trans ?_
      gcongr
      · linarith
      · rw [neg_mul]
    · have h := setLIntegral_exp_le_of_tail (μ := μ) (S := shadow (G : Set (Rectangle d)))
        (measurable_overlap G.countable_toSet).aemeasurable hσpos hC0 (half_pos ha)
        (half_lt_self ha) fun t ht => (measure_mono Set.inter_subset_left).trans (htail t ht)
      have hconst : 1 + labelTailConst B σ CV * (labelTailRate B σ / 2) / (labelTailRate B σ - labelTailRate B σ / 2) =
          1 + labelTailConst B σ CV := by
        field_simp
        ring
      rwa [hconst] at h
  · subst hσ0
    have hVfin : ∑ I ∈ G, μ (rectangle I) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun I _ => weightedMeasure_rectangle_ne_top hw.2 I
    refine ae_overlap_le_of_local_zero hfin hVfin fun K hK t => ?_
    have h := hloc _ (measurableSet_level G t) (hlevelfin t) K hK
    simpa only [Real.rpow_zero, mul_one] using h

/-! ## Fibre labels (the signed labels) and the domination estimate

For `x ∈ E ∩ I`, `τᵢ(x, I) = ∑_{xᵢ ∈ P ⊆ Iⁱ} b^{μ^x_i}_P(Eᵢ(x))` and `rᵢ(x, I) = ⌊τᵢ(x, I)⌋`.
If `xᵢ ∈ Jⁱ ⊆ Iⁱ`, the chain of cubes containing `xᵢ` splits at `Jⁱ`:
`τᵢ(x, I) = τᵢ(x, J) + τ_{Eᵢ(x)}(Jⁱ, Iⁱ)`, and `b_P(F) = b_P(F ∩ Iⁱ)` for `P ⊆ Iⁱ`. -/

section Labels

variable {n : ℕ}

/-- `∑_{y ∈ P ⊆ Q} b^ν_P(F)`, the label sum of the signed labels at `y`. -/
def labelSum (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (F : Set (Fin n → ℝ)) (y : Fin n → ℝ)
    (Q : BoxIntegral.Box (Fin n)) : ℝ≥0∞ :=
  ∑' p : cubesBetween D y Q, relativeVariance ν D p.1.1 p.1.2 F

theorem cubeAverage_inter_of_subset {ν : Measure (Fin n → ℝ)} {F K : Set (Fin n → ℝ)}
    {J : BoxIntegral.Box (Fin n)} (h : (J : Set (Fin n → ℝ)) ⊆ K) :
    cubeAverage ν (F ∩ K) J = cubeAverage ν F J := by
  unfold cubeAverage
  rw [Set.inter_assoc, Set.inter_eq_right.2 h]

/-- `b_P(F ∩ K) = b_P(F)` for `P ⊆ K`: the relative variance only sees `F ∩ P`. -/
theorem relativeVariance_inter_of_subset {ν : Measure (Fin n → ℝ)} {D : CubeGrid n} {k : ℤ}
    {P : BoxIntegral.Box (Fin n)} {F K : Set (Fin n → ℝ)} (hP : (P : Set (Fin n → ℝ)) ⊆ K) :
    relativeVariance ν D k P (F ∩ K) = relativeVariance ν D k P F := by
  have h1 : F ∩ K ∩ (P : Set (Fin n → ℝ)) = F ∩ P := by
    rw [Set.inter_assoc, Set.inter_eq_right.2 hP]
  unfold relativeVariance
  rw [h1, cubeAverage_inter_of_subset hP]
  split_ifs
  · rfl
  · congr 2
    funext J
    rw [cubeAverage_inter_of_subset (J.2.2.trans hP)]

theorem pathSum_inter_of_subset {ν : Measure (Fin n → ℝ)} {D : CubeGrid n}
    {F K : Set (Fin n → ℝ)} {J Q : BoxIntegral.Box (Fin n)} (hQ : (Q : Set (Fin n → ℝ)) ⊆ K) :
    pathSum ν D (F ∩ K) J Q = pathSum ν D F J Q :=
  tsum_congr fun p => relativeVariance_inter_of_subset (p.2.2.2.trans hQ)

/-- **Splitting the chain at `J`**: for a grid cube `J` with `y ∈ J ⊆ Q`,
`∑_{y ∈ P ⊆ Q} b_P = ∑_{y ∈ P ⊆ J} b_P + τ(J, Q)`. -/
theorem labelSum_eq_add_pathSum {ν : Measure (Fin n → ℝ)} (D : CubeGrid n) (F : Set (Fin n → ℝ))
    {y : Fin n → ℝ} {kJ : ℤ} {J Q : BoxIntegral.Box (Fin n)} (hJ : J ∈ D.cubes kJ)
    (hy : y ∈ (J : Set (Fin n → ℝ))) (hJQ : (J : Set (Fin n → ℝ)) ⊆ Q) :
    labelSum ν D F y Q = labelSum ν D F y J + pathSum ν D F J Q := by
  have hset : cubesBetween D y Q = cubesBetween D y J ∪ cubesAbove D J Q := by
    ext ⟨k, P⟩
    simp only [cubesBetween, cubesAbove, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hP, hyP, hPQ⟩
      rcases D.nested k kJ P J hP hJ with hd | hs | hs
      · exact absurd hy (Set.disjoint_left.1 hd hyP)
      · exact Or.inl ⟨hP, hyP, hs⟩
      · by_cases heq : (P : Set (Fin n → ℝ)) = J
        · exact Or.inl ⟨hP, hyP, heq.le⟩
        · exact Or.inr ⟨hP, ⟨hs, fun h => heq (subset_antisymm h hs)⟩, hPQ⟩
    · rintro (⟨hP, hyP, hPJ⟩ | ⟨hP, hJP, hPQ⟩)
      · exact ⟨hP, hyP, hPJ.trans hJQ⟩
      · exact ⟨hP, hJP.1 hy, hPQ⟩
  have hdisj : Disjoint (cubesBetween D y J) (cubesAbove D J Q) := by
    rw [Set.disjoint_left]
    rintro ⟨k, P⟩ ⟨-, -, hPJ⟩ ⟨-, hJP, -⟩
    exact hJP.2 hPJ
  unfold labelSum pathSum
  rw [hset, Summable.tsum_union_of_disjoint
      (f := fun p : ℤ × BoxIntegral.Box (Fin n) => relativeVariance ν D p.1 p.2 F) hdisj
      CompleteLattice.summable CompleteLattice.summable]

theorem pathSum_self_eq_zero {ν : Measure (Fin n → ℝ)} (D : CubeGrid n) (F : Set (Fin n → ℝ))
    (Q : BoxIntegral.Box (Fin n)) : pathSum ν D F Q Q = 0 := by
  have h : cubesAbove D Q Q = ∅ := by
    ext ⟨k, P⟩
    simp only [cubesAbove, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, hQP, hPQ⟩
    exact hQP.2 hPQ
  unfold pathSum
  rw [h, tsum_empty]

/-- If `a ≤ b` are finite and `⌊b⌋ ≤ ⌊a⌋`, then `b - a < 1`: here `b = a + p`. -/
theorem lt_one_of_floor_add_le {a p : ℝ} (ha : 0 ≤ a) (h : ⌊a + p⌋₊ ≤ ⌊a⌋₊) : p < 1 := by
  by_contra hp1
  have hp1' : 1 ≤ p := not_lt.1 hp1
  have h1 : ⌊a + 1⌋₊ ≤ ⌊a + p⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Nat.floor_add_one ha] at h1
  omega

end Labels

section Domination

variable {m : ℕ} {d : Fin m → ℕ}

/-- The fibre label sum `τᵢ(x, I)` of the signed labels. -/
def labelTau (w : Point d → ℝ) (D : ∀ i, CubeGrid (d i)) (E : Set (Point d)) (i : Fin m)
    (x : Point d) (I : Rectangle d) : ℝ≥0∞ :=
  labelSum (fibreMeasure w i x) (D i) (fibreSet E i x) (block x i) (I i)

/-- The label `rᵢ(x, I) = ⌊τᵢ(x, I)⌋`. -/
def labelFloor (w : Point d → ℝ) (D : ∀ i, CubeGrid (d i)) (E : Set (Point d)) (i : Fin m)
    (x : Point d) (I : Rectangle d) : ℕ :=
  ⌊(labelTau w D E i x I).toReal⌋₊

theorem block_updateBlock_same (x : Point d) (i : Fin m) (y : Fin (d i) → ℝ) :
    block (updateBlock x i y) i = y := by
  funext l
  rw [block_apply, updateBlock_apply_same]

theorem block_updateBlock_of_ne (x : Point d) {i j : Fin m} (y : Fin (d i) → ℝ) (h : j ≠ i) :
    block (updateBlock x i y) j = block x j := by
  funext l
  rw [block_apply, block_apply, updateBlock_apply_of_ne _ _ (by simpa using h)]

/-- For `x ∈ I`, `(x₁, …, y, …, x_m) ∈ I` exactly when `y ∈ Iⁱ`. -/
theorem updateBlock_mem_rectangle_iff {x : Point d} {I : Rectangle d} (hx : x ∈ rectangle I)
    (i : Fin m) (y : Fin (d i) → ℝ) :
    updateBlock x i y ∈ rectangle I ↔ y ∈ (I i : Set (Fin (d i) → ℝ)) := by
  rw [mem_rectangle_iff_block]
  rw [mem_rectangle_iff_block] at hx
  constructor
  · intro h
    simpa only [block_updateBlock_same] using h i
  · intro hy j
    by_cases hji : j = i
    · subst hji
      rw [block_updateBlock_same]
      exact hy
    · rw [block_updateBlock_of_ne x y hji]
      exact hx j

/-- The fibre of `E ∩ I` through `x ∈ I` is `Eᵢ(x) ∩ Iⁱ`. -/
theorem fibreSet_inter_rectangle {E : Set (Point d)} {x : Point d} {I : Rectangle d}
    (hx : x ∈ rectangle I) (i : Fin m) :
    fibreSet (E ∩ rectangle I) i x = fibreSet E i x ∩ (I i : Set (Fin (d i) → ℝ)) := by
  ext y
  simp only [fibreSet, Set.mem_ofPred_eq, Set.mem_inter_iff, updateBlock_mem_rectangle_iff hx]

/-- In one grid, a nonempty finite family of grid cubes with a common point has a member
contained in all the others (cubes containing a common point are nested). -/
theorem exists_subset_forall_of_common_point {n : ℕ} (D : CubeGrid n)
    (C : Finset (BoxIntegral.Box (Fin n))) (hC : C.Nonempty)
    (hgrid : ∀ c ∈ C, ∃ k, c ∈ D.cubes k) {y : Fin n → ℝ}
    (hy : ∀ c ∈ C, y ∈ (c : Set (Fin n → ℝ))) :
    ∃ R ∈ C, ∀ c ∈ C, (R : Set (Fin n → ℝ)) ⊆ c := by
  obtain ⟨c₀, hc₀⟩ := hC
  obtain ⟨⟨R, hR⟩, -, hmin⟩ := C.attach.exists_min_image
    (fun c => Classical.choose (hgrid c.1 c.2)) ⟨⟨c₀, hc₀⟩, Finset.mem_attach _ _⟩
  refine ⟨R, hR, fun c hc => ?_⟩
  exact Zygmund.Weighted.CubeGrid.subset_of_le D (Classical.choose_spec (hgrid R hR))
    (Classical.choose_spec (hgrid c hc)) (hmin ⟨c, hc⟩ (Finset.mem_attach _ _))
    ⟨y, hy R hR, hy c hc⟩

/-- The set `U = I ∩ {h_ℋ ≥ n}`. -/
def multipleSet (I : Rectangle d) (H : Finset (Rectangle d)) (n : ℕ) : Set (Point d) :=
  rectangle I ∩ {x | n ≤ (H.filter fun J => x ∈ rectangle J).card}

/-- The products of the factors of `I` and of the members of `ℋ` that lie in `U`. -/
def dominationFamily (I : Rectangle d) (H : Finset (Rectangle d)) (n : ℕ) :
    Finset (Rectangle d) :=
  (Fintype.piFinset fun i => insert (I i) (H.image fun J => J i)).filter
    (fun R => rectangle R ⊆ multipleSet I H n)

theorem dominationFamily_spec {D : ∀ i, CubeGrid (d i)} {I : Rectangle d}
    (hI : I ∈ gridRectangles D) {H : Finset (Rectangle d)} (hH : ∀ J ∈ H, J ∈ gridRectangles D)
    (n : ℕ) : ∀ R ∈ dominationFamily I H n, R ∈ gridRectangles D ∧ rectangle R ⊆ rectangle I := by
  intro R hR
  obtain ⟨hRpi, hRU⟩ := Finset.mem_filter.1 hR
  refine ⟨fun i => ?_, hRU.trans Set.inter_subset_left⟩
  rcases Finset.mem_insert.1 (Fintype.mem_piFinset.1 hRpi i) with h | h
  · rw [h]; exact hI i
  · obtain ⟨J, hJ, hJi⟩ := Finset.mem_image.1 h
    rw [← hJi]; exact hH J hJ i

theorem volume_biUnion_dominationFamily_le (I : Rectangle d) (H : Finset (Rectangle d))
    (n : ℕ) : volume (⋃ R ∈ dominationFamily I H n, rectangle R) ≤ volume (multipleSet I H n) :=
  measure_mono (Set.iUnion₂_subset fun _ hR => (Finset.mem_filter.1 hR).2)

/-- The dominated points: `x ∈ E ∩ I` with finite labels at which at least `n` rectangles
`J ∈ ℋ` containing `x` have `r(x, J) ≥ r(x, I)`. -/
def dominatedSet (w : Point d → ℝ) (D : ∀ i, CubeGrid (d i)) (E : Set (Point d))
    (I : Rectangle d) (H : Finset (Rectangle d)) (n : ℕ) : Set (Point d) :=
  {x | x ∈ E ∩ rectangle I ∧ (∀ i, labelTau w D E i x I ≠ ⊤) ∧
    n ≤ (H.filter fun J => x ∈ rectangle J ∧
      ∀ i, labelFloor w D E i x I ≤ labelFloor w D E i x J).card}

/-- One coordinate of the domination argument: if `xᵢ ∈ Jⁱ ⊆ Iⁱ`, `τᵢ(x, I) < ∞` and
`rᵢ(x, I) ≤ rᵢ(x, J)`, then `τ_{Eᵢ(x)}(Jⁱ, Iⁱ) = τᵢ(x, I) - τᵢ(x, J) < 1`. -/
theorem pathSum_le_one_of_labelFloor_le {w : Point d → ℝ} {D : ∀ i, CubeGrid (d i)}
    {E : Set (Point d)} {x : Point d} {I J : Rectangle d} {i : Fin m} {kJ : ℤ}
    (hkJ : J i ∈ (D i).cubes kJ) (hxJ : x ∈ rectangle J)
    (hJI : (J i : Set (Fin (d i) → ℝ)) ⊆ I i) (hfin : labelTau w D E i x I ≠ ⊤)
    (hlab : labelFloor w D E i x I ≤ labelFloor w D E i x J) :
    pathSum (fibreMeasure w i x) (D i) (fibreSet E i x) (J i) (I i) ≤ ENNReal.ofReal 1 := by
  have hτI : labelTau w D E i x I = labelTau w D E i x J +
      pathSum (fibreMeasure w i x) (D i) (fibreSet E i x) (J i) (I i) :=
    labelSum_eq_add_pathSum (D i) (fibreSet E i x) hkJ ((mem_rectangle_iff_block.1 hxJ) i) hJI
  have hJfin : labelTau w D E i x J ≠ ⊤ := fun h => hfin (by rw [hτI, h, top_add])
  have hpfin : pathSum (fibreMeasure w i x) (D i) (fibreSet E i x) (J i) (I i) ≠ ⊤ :=
    fun h => hfin (by rw [hτI, h, add_top])
  unfold labelFloor at hlab
  rw [hτI, ENNReal.toReal_add hJfin hpfin] at hlab
  have hlt := lt_one_of_floor_add_le ENNReal.toReal_nonneg hlab
  rw [← ENNReal.ofReal_toReal hpfin]
  exact ENNReal.ofReal_le_ofReal hlt.le

/-- The dominated points are good points of `F = E ∩ I` for the domination family and
`η = 1`. -/
theorem dominatedSet_subset_goodFibrePoints {w : Point d → ℝ} {D : ∀ i, CubeGrid (d i)}
    {I : Rectangle d} (hI : I ∈ gridRectangles D) {E : Set (Point d)}
    {H : Finset (Rectangle d)} (hH : ∀ J ∈ H, J ∈ gridRectangles D) (n : ℕ) :
    dominatedSet w D E I H n ⊆
      goodFibrePoints w D I (E ∩ rectangle I) (dominationFamily I H n) 1 := by
  rintro x ⟨⟨hxE, hxI⟩, hfin, hcount⟩
  set S := H.filter fun J => x ∈ rectangle J ∧
    ∀ i, labelFloor w D E i x I ≤ labelFloor w D E i x J with hSdef
  have hSH : S ⊆ H := Finset.filter_subset _ _
  have hRex : ∀ i, ∃ Ri : BoxIntegral.Box (Fin (d i)),
      Ri ∈ (insert (I i) (S.image fun J => J i) : Finset (BoxIntegral.Box (Fin (d i)))) ∧
      ∀ c ∈ (insert (I i) (S.image fun J => J i) : Finset (BoxIntegral.Box (Fin (d i)))),
        (Ri : Set (Fin (d i) → ℝ)) ⊆ (c : Set (Fin (d i) → ℝ)) := by
    intro i
    refine exists_subset_forall_of_common_point (D i) _ ⟨I i, Finset.mem_insert_self _ _⟩
      (fun c hc => ?_) (y := block x i) (fun c hc => ?_)
    · rcases Finset.mem_insert.1 hc with h | h
      · rw [h]; exact hI i
      · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 h
        exact hH J (hSH hJ) i
    · rcases Finset.mem_insert.1 hc with h | h
      · rw [h]; exact (mem_rectangle_iff_block.1 hxI) i
      · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 h
        exact (mem_rectangle_iff_block.1 (Finset.mem_filter.1 hJ).2.1) i
  choose R hRC hRmin using hRex
  have hRI : ∀ i, (R i : Set (Fin (d i) → ℝ)) ⊆ I i := fun i =>
    hRmin i (I i) (Finset.mem_insert_self _ _)
  have hRJ : ∀ J ∈ S, rectangle R ⊆ rectangle J := fun J hJ =>
    Zygmund.Weighted.rectangle_subset_rectangle_iff.2 fun i =>
      hRmin i (J i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hJ))
  have hxR : x ∈ rectangle R := by
    refine mem_rectangle_iff_block.2 fun i => ?_
    rcases Finset.mem_insert.1 (hRC i) with h | h
    · rw [h]; exact (mem_rectangle_iff_block.1 hxI) i
    · obtain ⟨J, hJ, hJi⟩ := Finset.mem_image.1 h
      rw [← hJi]; exact (mem_rectangle_iff_block.1 (Finset.mem_filter.1 hJ).2.1) i
  have hR𝒥 : R ∈ dominationFamily I H n := by
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, fun z hz => ⟨?_, ?_⟩⟩
    · exact Finset.insert_subset_insert _ (Finset.image_subset_image hSH) (hRC i)
    · exact Zygmund.Weighted.rectangle_subset_rectangle_iff.2 hRI hz
    · refine hcount.trans (Finset.card_le_card fun J hJ => ?_)
      exact Finset.mem_filter.2 ⟨hSH hJ, hRJ J hJ hz⟩
  refine ⟨⟨hxE, hxI⟩, R, hR𝒥, hxR, fun i => ?_⟩
  rw [fibreSet_inter_rectangle hxI, pathSum_inter_of_subset le_rfl]
  rcases Finset.mem_insert.1 (hRC i) with h | h
  · rw [h, pathSum_self_eq_zero]
    simp
  · obtain ⟨J, hJ, hJi⟩ := Finset.mem_image.1 h
    obtain ⟨hJH, hxJ, hlab⟩ := Finset.mem_filter.1 hJ
    obtain ⟨kJ, hkJ⟩ := hH J hJH i
    rw [← hJi]
    exact pathSum_le_one_of_labelFloor_le hkJ hxJ (hJi ▸ hRI i) (hfin i) (hlab i)

/-- **Domination** (the inequalities for comparable labels). If `U = I ∩ {h_ℋ ≥ n}` has `|U| ≤ ρ |I|`, the
dominated points satisfy `μ(X) ≤ m √B₀ e^{1/2} ρ^{δ/(2m)} μ(E ∩ I)`. At `x ∈ X` the
intersection `R` of `I` with the dominating rectangles is, coordinatewise, the smallest of the
nested cubes containing `xᵢ`; it lies in `U`, and `τ_{Eᵢ(x) ∩ Iⁱ}(Rⁱ, Iⁱ) < 1`. So `X` lies in
`F_1(𝒥)` for `F = E ∩ I` and the family `𝒥` of these products, and the product estimate for signed labels
applies. -/
theorem weightedMeasure_dominatedSet_le (hm : 1 ≤ m) (hd : ∀ i, 0 < d i) {w : Point d → ℝ}
    (hw : IsWeight w) (D : ∀ i, CubeGrid (d i)) {B₀ δ : ℝ} (hB₀ : 1 ≤ B₀) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hUC : ∀ i, ∀ᵐ x ∂(volume : Measure (Point d)),
      UpperComparison (fibreMeasure w i x) (D i) B₀ δ)
    {I : Rectangle d} (hI : I ∈ gridRectangles D) {E : Set (Point d)} (hE : MeasurableSet E)
    (H : Finset (Rectangle d)) (hH : ∀ J ∈ H, J ∈ gridRectangles D) (n : ℕ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hU : volume (multipleSet I H n) ≤ ENNReal.ofReal ρ * volume (rectangle I)) :
    weightedMeasure w (dominatedSet w D E I H n) ≤
      ENNReal.ofReal ((m : ℝ) * Real.sqrt B₀ * Real.exp (1 / 2) * ρ ^ (δ / (2 * m))) *
        weightedMeasure w (E ∩ rectangle I) :=
  (measure_mono (dominatedSet_subset_goodFibrePoints hI hH n)).trans
    (signedProduct d hm hd w hw D B₀ δ hB₀ hδ hδ1 hUC I hI (E ∩ rectangle I)
      (hE.inter (measurableSet_rectangle I)) Set.inter_subset_right (dominationFamily I H n)
      (dominationFamily_spec hI hH n) 1 ρ zero_le_one hρ
      ((volume_biUnion_dominationFamily_le I H n).trans hU))

end Domination

/-! ## Measurability of the labels and the budget (the common budget for the labels) -/

section Budget

variable {m : ℕ} {d : Fin m → ℕ}

theorem labelSum_eq_tsum_indicator {n : ℕ} (ν : Measure (Fin n → ℝ)) (D : CubeGrid n)
    (F : Set (Fin n → ℝ)) (y : Fin n → ℝ) (Q : BoxIntegral.Box (Fin n)) :
    labelSum ν D F y Q = ∑' p : subcubes D Q, (p.1.2 : Set (Fin n → ℝ)).indicator
      (fun _ => relativeVariance ν D p.1.1 p.1.2 F) y := by
  unfold labelSum
  rw [tsum_subtype (cubesBetween D y Q) (fun p => relativeVariance ν D p.1 p.2 F),
    tsum_subtype (subcubes D Q) (fun p => (p.2 : Set (Fin n → ℝ)).indicator
      (fun _ => relativeVariance ν D p.1 p.2 F) y)]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ subcubes D Q
  · by_cases hy : y ∈ (p.2 : Set (Fin n → ℝ))
    · have hb : p ∈ cubesBetween D y Q := ⟨hp.1, hy, hp.2⟩
      rw [Set.indicator_of_mem hb, Set.indicator_of_mem hp, Set.indicator_of_mem hy]
    · have hb : p ∉ cubesBetween D y Q := fun h => hy h.2.1
      rw [Set.indicator_of_notMem hb, Set.indicator_of_mem hp, Set.indicator_of_notMem hy]
  · have hb : p ∉ cubesBetween D y Q := fun h => hp ⟨h.1, h.2.2⟩
    rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hp]

theorem measurable_block (i : Fin m) : Measurable fun x : Point d => block x i :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

/-- `x ↦ τᵢ(x, I)` is measurable for a measurable density and measurable `E`. -/
theorem measurable_labelTau {w : Point d → ℝ} (hwm : Measurable w) (D : ∀ i, CubeGrid (d i))
    {E : Set (Point d)} (hE : MeasurableSet E) (i : Fin m) (I : Rectangle d) :
    Measurable fun x => labelTau w D E i x I := by
  have : Countable (subcubes (D i) (I i)) := (countable_subcubes _ _).to_subtype
  have h : (fun x => labelTau w D E i x I) = fun x => ∑' p : subcubes (D i) (I i),
      (p.1.2 : Set (Fin (d i) → ℝ)).indicator
        (fun _ => relativeVariance (fibreMeasure w i x) (D i) p.1.1 p.1.2 (fibreSet E i x))
        (block x i) := funext fun x => labelSum_eq_tsum_indicator _ _ _ _ _
  rw [h]
  refine Measurable.tsum fun p => ?_
  simp only [Set.indicator]
  exact Measurable.ite ((measurable_block i) (measurableSet_box_coe p.1.2))
    (measurable_relativeVariance_fibre hwm hE i (D i) p.1.1 p.1.2) measurable_const

theorem measurable_labelFloor {w : Point d → ℝ} (hwm : Measurable w) (D : ∀ i, CubeGrid (d i))
    {E : Set (Point d)} (hE : MeasurableSet E) (i : Fin m) (I : Rectangle d) :
    Measurable fun x => labelFloor w D E i x I :=
  (measurable_labelTau hwm D hE i I).ennreal_toReal.nat_floor

/-- The dominated set is measurable. -/
theorem measurableSet_dominatedSet {w : Point d → ℝ} (hwm : Measurable w)
    (D : ∀ i, CubeGrid (d i)) {E : Set (Point d)} (hE : MeasurableSet E) (I : Rectangle d)
    (H : Finset (Rectangle d)) (n : ℕ) : MeasurableSet (dominatedSet w D E I H n) := by
  have hcard : Measurable fun x => (H.filter fun J => x ∈ rectangle J ∧
      ∀ i, labelFloor w D E i x I ≤ labelFloor w D E i x J).card := by
    simp only [Finset.card_filter]
    refine Finset.measurable_sum _ fun J _ => Measurable.ite ?_ measurable_const measurable_const
    have hJ : MeasurableSet {x | ∀ i, labelFloor w D E i x I ≤ labelFloor w D E i x J} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le (measurable_labelFloor hwm D hE i I) (measurable_labelFloor hwm D hE i J)
    exact (measurableSet_rectangle J).inter hJ
  have hset : dominatedSet w D E I H n = (E ∩ rectangle I) ∩
      ((⋂ i, {x | labelTau w D E i x I ≠ ⊤}) ∩ {x | n ≤ (H.filter fun J => x ∈ rectangle J ∧
        ∀ i, labelFloor w D E i x I ≤ labelFloor w D E i x J).card}) := by
    ext x
    simp only [dominatedSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [hset]
  refine (hE.inter (measurableSet_rectangle I)).inter (MeasurableSet.inter ?_
    (measurableSet_le measurable_const hcard))
  exact MeasurableSet.iInter fun i =>
    (measurable_labelTau hwm D hE i I (measurableSet_singleton (⊤ : ℝ≥0∞))).compl

/-- **The average label bound** (the signed fibre average):
`∫_{E ∩ I} τᵢ(x, I) dμ ≤ (2/cᵢ) μ(E ∩ I) log(μ(I)/μ(E ∩ I))`, `cᵢ = A⁻¹ 2^{-dᵢ s}`. -/
def SignedAverage (d : Fin m → ℕ) : Prop :=
  (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ, 0 < A →
  ∀ w : Point d → ℝ, Measurable w → IsWeight w →
    rectangularCharacteristic s w ≤ ENNReal.ofReal A →
  ∀ (D : ∀ i, CubeGrid (d i)) (I : Rectangle d), I ∈ gridRectangles D →
  ∀ E : Set (Point d), MeasurableSet E → ∀ i : Fin m,
    ∫⁻ x in E ∩ rectangle I, labelTau w D E i x I ∂(weightedMeasure w) ≤
      ENNReal.ofReal (2 / (A⁻¹ * (2 : ℝ) ^ (-((d i : ℝ) * s)))) *
        weightedMeasure w (E ∩ rectangle I) *
        ENNReal.ofReal (Real.log ((weightedMeasure w (rectangle I)).toReal /
          (weightedMeasure w (E ∩ rectangle I)).toReal))

/-- The constant `C_μ = 4 log 2 ∑ᵢ cᵢ⁻¹` of the common budget for the labels. -/
def budgetConst (d : Fin m → ℕ) (s A : ℝ) : ℝ :=
  4 * Real.log 2 * ∑ i, 2 / (A⁻¹ * (2 : ℝ) ^ (-((d i : ℝ) * s))) / 2

theorem budgetConst_nonneg (d : Fin m → ℕ) (s : ℝ) {A : ℝ} (hA : 0 < A) :
    0 ≤ budgetConst d s A := by
  unfold budgetConst
  have : ∀ i, 0 ≤ 2 / (A⁻¹ * (2 : ℝ) ^ (-((d i : ℝ) * s))) / 2 := fun i => by positivity
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

/-- **The label budget** (the common budget for the labels). For `I ∈ 𝒢_K`,
`μ({x ∈ E ∩ I : ∑ᵢ τᵢ(x, I) > C_μ (K+1)}) ≤ μ(E ∩ I)/2`: the logarithm in
the signed fibre average is at most `K log 2`, and Chebyshev's inequality applies. -/
theorem weightedMeasure_budget_le (hSA : SignedAverage d) (hd : ∀ i, 0 < d i) {s : ℝ}
    (hs : 1 < s) {A : ℝ} (hA : 0 < A) {w : Point d → ℝ} (hwm : Measurable w) (hw : IsWeight w)
    (hchar : rectangularCharacteristic s w ≤ ENNReal.ofReal A) (D : ∀ i, CubeGrid (d i))
    {I : Rectangle d} (hI : I ∈ gridRectangles D) {E : Set (Point d)} (hE : MeasurableSet E)
    {K : ℝ} (hK : 0 ≤ K)
    (hdens : ENNReal.ofReal ((2 : ℝ) ^ (-K)) * weightedMeasure w (rectangle I) ≤
      weightedMeasure w (E ∩ rectangle I)) :
    weightedMeasure w {x | x ∈ E ∩ rectangle I ∧
        ENNReal.ofReal (budgetConst d s A * (K + 1)) < ∑ i, labelTau w D E i x I} ≤
      weightedMeasure w (E ∩ rectangle I) / 2 := by
  set μ := weightedMeasure w with hμ
  set M := μ (E ∩ rectangle I) with hM
  have hIt : μ (rectangle I) ≠ ⊤ := weightedMeasure_rectangle_ne_top hw.2 I
  have hMt : M ≠ ⊤ := ne_top_of_le_ne_top hIt (measure_mono Set.inter_subset_right)
  rcases eq_or_ne M 0 with hM0 | hM0
  · have hsub : {x | x ∈ E ∩ rectangle I ∧
        ENNReal.ofReal (budgetConst d s A * (K + 1)) < ∑ i, labelTau w D E i x I} ⊆
        E ∩ rectangle I := fun x hx => hx.1
    refine (measure_mono hsub).trans ?_
    rw [← hM, hM0]
    simp
  have hI0 : μ (rectangle I) ≠ 0 := fun h => hM0 (le_antisymm
    ((measure_mono Set.inter_subset_right).trans h.le) (by positivity))
  -- The logarithm is at most `K log 2`.
  have hlog : Real.log ((μ (rectangle I)).toReal / M.toReal) ≤ K * Real.log 2 := by
    have hMr : 0 < M.toReal := ENNReal.toReal_pos hM0 hMt
    have hIr : 0 < (μ (rectangle I)).toReal := ENNReal.toReal_pos hI0 hIt
    have h1 : (2 : ℝ) ^ (-K) * (μ (rectangle I)).toReal ≤ M.toReal := by
      have := ENNReal.toReal_mono hMt hdens
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
    have h2 : (μ (rectangle I)).toReal / M.toReal ≤ (2 : ℝ) ^ K := by
      rw [div_le_iff₀ hMr]
      have h3 : (2 : ℝ) ^ K * (2 : ℝ) ^ (-K) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) K,
        Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (-K)]
    calc Real.log ((μ (rectangle I)).toReal / M.toReal) ≤ Real.log ((2 : ℝ) ^ K) :=
          Real.log_le_log (by positivity) h2
      _ = K * Real.log 2 := Real.log_rpow (by norm_num) K
  -- The integral of the label sum.
  have hint : ∫⁻ x in E ∩ rectangle I, ∑ i, labelTau w D E i x I ∂μ ≤
      ENNReal.ofReal (budgetConst d s A * K / 2) * M := by
    rw [lintegral_finsetSum' _ fun i _ => (measurable_labelTau hwm D hE i I).aemeasurable]
    calc ∑ i, ∫⁻ x in E ∩ rectangle I, labelTau w D E i x I ∂μ
        ≤ ∑ i, ENNReal.ofReal (2 / (A⁻¹ * (2 : ℝ) ^ (-((d i : ℝ) * s)))) * M *
            ENNReal.ofReal (K * Real.log 2) := by
          refine Finset.sum_le_sum fun i _ => (hSA hd s hs A hA w hwm hw hchar D I hI E hE i).trans ?_
          exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hlog)
      _ = ENNReal.ofReal (budgetConst d s A * K / 2) * M := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          rw [mul_comm _ M, mul_assoc, mul_comm M, ← ENNReal.ofReal_sum_of_nonneg
            (fun i _ => by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          unfold budgetConst
          rw [← Finset.sum_div]
          ring
  -- Chebyshev.
  set c := budgetConst d s A with hc
  have hc0 : 0 ≤ c := budgetConst_nonneg d s hA
  have hmeas : Measurable fun x => ∑ i, labelTau w D E i x I :=
    Finset.measurable_sum _ fun i _ => measurable_labelTau hwm D hE i I
  have hcheb : ENNReal.ofReal (c * (K + 1)) *
      μ {x | x ∈ E ∩ rectangle I ∧ ENNReal.ofReal (c * (K + 1)) < ∑ i, labelTau w D E i x I} ≤
      ENNReal.ofReal (c * K / 2) * M := by
    refine le_trans ?_ hint
    have h := mul_meas_ge_le_lintegral₀ (μ := μ.restrict (E ∩ rectangle I)) hmeas.aemeasurable
      (ENNReal.ofReal (c * (K + 1)))
    refine le_trans (mul_le_mul' le_rfl ?_) h
    rw [Measure.restrict_apply' (hE.inter (measurableSet_rectangle I))]
    refine measure_mono fun x hx => ⟨le_of_lt hx.2, hx.1⟩
  rcases eq_or_lt_of_le hc0 with hc00 | hcpos
  · -- `c = 0` only if there are no coordinates; then the label sum vanishes.
    have hK1 : ENNReal.ofReal (c * K / 2) = 0 := by rw [← hc00]; simp
    rw [hK1, zero_mul] at hint
    have h0 : μ {x | x ∈ E ∩ rectangle I ∧ ENNReal.ofReal (c * (K + 1)) <
        ∑ i, labelTau w D E i x I} = 0 := by
      have hae : ∀ᵐ x ∂(μ.restrict (E ∩ rectangle I)), ∑ i, labelTau w D E i x I = 0 :=
        (lintegral_eq_zero_iff hmeas).1 (le_antisymm hint (by positivity))
      rw [ae_restrict_iff' (hE.inter (measurableSet_rectangle I))] at hae
      refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae)
      obtain ⟨hx1, hx2⟩ := hx
      intro h
      rw [h hx1] at hx2
      exact ENNReal.not_lt_zero hx2
    rw [h0]
    simp
  · have hpos : ENNReal.ofReal (c * (K + 1)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hfin : ENNReal.ofReal (c * (K + 1)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hhalf : ENNReal.ofReal (c * K / 2) * M ≤ ENNReal.ofReal (c * (K + 1)) * (M / 2) := by
      have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [ENNReal.div_eq_inv_mul, ← mul_assoc, h2, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      nlinarith
    calc μ {x | x ∈ E ∩ rectangle I ∧ ENNReal.ofReal (c * (K + 1)) < ∑ i, labelTau w D E i x I}
        = (ENNReal.ofReal (c * (K + 1)))⁻¹ * (ENNReal.ofReal (c * (K + 1)) *
            μ {x | x ∈ E ∩ rectangle I ∧
              ENNReal.ofReal (c * (K + 1)) < ∑ i, labelTau w D E i x I}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpos hfin, one_mul]
      _ ≤ (ENNReal.ofReal (c * (K + 1)))⁻¹ * (ENNReal.ofReal (c * (K + 1)) * (M / 2)) :=
          mul_le_mul' le_rfl (hcheb.trans hhalf)
      _ = M / 2 := by rw [← mul_assoc, ENNReal.inv_mul_cancel hpos hfin, one_mul]

end Budget

/-! ## The retained sets `Y_I` and the counts -/

section Counting

variable {m : ℕ} {d : Fin m → ℕ}

/-- The exceptional set of the common budget for the labels. -/
def budgetBad (w : Point d → ℝ) (D : ∀ i, CubeGrid (d i)) (E : Set (Point d)) (I : Rectangle d)
    (c K : ℝ) : Set (Point d) :=
  {x | x ∈ E ∩ rectangle I ∧ ENNReal.ofReal (c * (K + 1)) < ∑ i, labelTau w D E i x I}

/-- `Y_I`: `E ∩ I` without the budget exceptional set and the dominated set. -/
def goodSet (w : Point d → ℝ) (D : ∀ i, CubeGrid (d i)) (E : Set (Point d)) (I : Rectangle d)
    (H : Finset (Rectangle d)) (n : ℕ) (c K : ℝ) : Set (Point d) :=
  (E ∩ rectangle I) \ (budgetBad w D E I c K ∪ dominatedSet w D E I H n)

theorem measurableSet_goodSet {w : Point d → ℝ} (hwm : Measurable w) (D : ∀ i, CubeGrid (d i))
    {E : Set (Point d)} (hE : MeasurableSet E) (I : Rectangle d) (H : Finset (Rectangle d))
    (n : ℕ) (c K : ℝ) : MeasurableSet (goodSet w D E I H n c K) := by
  refine (hE.inter (measurableSet_rectangle I)).diff (MeasurableSet.union ?_
    (measurableSet_dominatedSet hwm D hE I H n))
  exact (hE.inter (measurableSet_rectangle I)).inter (measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun i _ => measurable_labelTau hwm D hE i I))

/-- `μ(E ∩ I) ≤ 4 μ(Y_I)` when the two exceptional sets have measure at most `μ(E ∩ I)/2`
and `μ(E ∩ I)/4`. -/
theorem weightedMeasure_le_four_mul_goodSet {w : Point d → ℝ} {D : ∀ i, CubeGrid (d i)}
    {E : Set (Point d)} {I : Rectangle d} {H : Finset (Rectangle d)} {n : ℕ} {c K : ℝ}
    (hfin : weightedMeasure w (E ∩ rectangle I) ≠ ⊤)
    (hbud : weightedMeasure w (budgetBad w D E I c K) ≤ weightedMeasure w (E ∩ rectangle I) / 2)
    (hdom : weightedMeasure w (dominatedSet w D E I H n) ≤
      weightedMeasure w (E ∩ rectangle I) / 4) :
    weightedMeasure w (E ∩ rectangle I) ≤ 4 * weightedMeasure w (goodSet w D E I H n c K) := by
  set μ := weightedMeasure w
  set M := μ (E ∩ rectangle I) with hM
  set Y := μ (goodSet w D E I H n c K) with hY
  have hcover : E ∩ rectangle I ⊆ goodSet w D E I H n c K ∪
      (budgetBad w D E I c K ∪ dominatedSet w D E I H n) := by
    intro x hx
    by_cases hb : x ∈ budgetBad w D E I c K ∪ dominatedSet w D E I H n
    · exact Or.inr hb
    · exact Or.inl ⟨hx, hb⟩
  have h1 : M ≤ Y + (M / 2 + M / 4) :=
    (measure_mono hcover).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add hbud hdom))))
  have hYM : Y ≤ M := measure_mono Set.sdiff_subset
  have hYt : Y ≠ ⊤ := ne_top_of_le_ne_top hfin hYM
  have hr := ENNReal.toReal_mono (by
    refine ENNReal.add_ne_top.2 ⟨hYt, ENNReal.add_ne_top.2 ⟨?_, ?_⟩⟩ <;>
      exact ENNReal.div_ne_top hfin (by norm_num)) h1
  rw [ENNReal.toReal_add hYt (ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hfin (by norm_num),
      ENNReal.div_ne_top hfin (by norm_num)⟩),
    ENNReal.toReal_add (ENNReal.div_ne_top hfin (by norm_num))
      (ENNReal.div_ne_top hfin (by norm_num)),
    ENNReal.toReal_div, ENNReal.toReal_div] at hr
  have h4 : M.toReal ≤ 4 * Y.toReal := by
    norm_num at hr
    linarith
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal hYt,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h4

/-- `∑_{y ∈ P ⊆ Q} b_P` increases with `Q`. -/
theorem labelSum_mono {n : ℕ} (ν : Measure (Fin n → ℝ)) (D : CubeGrid n) (F : Set (Fin n → ℝ))
    (y : Fin n → ℝ) {Q Q' : BoxIntegral.Box (Fin n)}
    (h : (Q : Set (Fin n → ℝ)) ⊆ Q') : labelSum ν D F y Q ≤ labelSum ν D F y Q' := by
  unfold labelSum
  exact tsum_mono_subtype (fun p : ℤ × BoxIntegral.Box (Fin n) => relativeVariance ν D p.1 p.2 F)
    (fun p (hp : p ∈ cubesBetween D y Q) =>
      (⟨hp.1, hp.2.1, hp.2.2.trans h⟩ : p ∈ cubesBetween D y Q'))

/-- **Admissible labels at a point.** If `x` lies in every `I ∈ ℋ` and the label sums at `x`
are at most `c (K+1)`, then `rᵢ(x, ·)` (truncated at `T = ⌊c(K+1)⌋`, which does not affect
`ℋ`) is an admissible assignment on `ℋ`; labels increase with the cube (`labelSum_mono`). -/
theorem exists_admissibleLabels {w : Point d → ℝ} {D : ∀ i, CubeGrid (d i)} {S : Set (Point d)}
    {E : Set (Rectangle d)} {H : Finset (Rectangle d)} (hHE : (H : Set (Rectangle d)) ⊆ E)
    {c K : ℝ} (hcK : 0 ≤ c * (K + 1)) (x : Point d)
    (hgood : ∀ I ∈ H, x ∈ rectangle I ∧
      ∑ i, labelTau w D S i x I ≤ ENNReal.ofReal (c * (K + 1))) :
    ∃ r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (⌊c * (K + 1)⌋₊ + 1),
      AdmissibleLabels E ⌊c * (K + 1)⌋₊ H r ∧
      ∀ I ∈ H, ∀ i, ((r i (I i) : Fin (⌊c * (K + 1)⌋₊ + 1)) : ℕ) = labelFloor w D S i x I := by
  set T := ⌊c * (K + 1)⌋₊ with hT
  have hτle : ∀ I ∈ H, ∀ i, labelTau w D S i x I ≤ ENNReal.ofReal (c * (K + 1)) := fun I hI i =>
    (Finset.single_le_sum (f := fun j => labelTau w D S j x I) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans (hgood I hI).2
  have hfinτ : ∀ I ∈ H, ∀ i, labelTau w D S i x I ≠ ⊤ := fun I hI i =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hτle I hI i)
  refine ⟨fun i B => ⟨min ⌊(labelSum (fibreMeasure w i x) (D i) (fibreSet S i x) (block x i)
      B).toReal⌋₊ T, Nat.lt_succ_of_le (min_le_right _ _)⟩, ⟨hHE, ⟨x, fun I hI => (hgood I hI).1⟩,
      fun i I hI J hJ hIJ => ?_⟩, fun I hI i => ?_⟩
  · refine Fin.mk_le_mk.2 (min_le_min_right T (Nat.floor_le_floor ?_))
    exact ENNReal.toReal_mono (hfinτ J hJ i) (labelSum_mono _ _ _ _ hIJ)
  · exact min_eq_left (Nat.floor_le_floor (ENNReal.toReal_le_of_le_ofReal hcK (hτle I hI i)))

/-- **The count with small overlap.** At a point `x` the rectangles `I ∈ 𝒢_K` with `x ∈ Y_I`
(for `ℋ = 𝒢_K ∖ {I}`, `n = 1`) carry admissible labels `rᵢ(x, ·) ≤ T` and pairwise
incomparable label vectors; hence there are at most `W_ℰ(T)` of them. -/
theorem card_goodSet_le_widthCount {w : Point d → ℝ} {D : ∀ i, CubeGrid (d i)}
    {S : Set (Point d)} {E : Set (Rectangle d)} {GK : Finset (Rectangle d)}
    (hGE : (GK : Set (Rectangle d)) ⊆ E) {c K : ℝ} (hcK : 0 ≤ c * (K + 1)) (x : Point d) :
    (GK.filter fun I => x ∈ goodSet w D S I (GK.erase I) 1 c K).card ≤
      widthCount E ⌊c * (K + 1)⌋₊ := by
  set T := ⌊c * (K + 1)⌋₊ with hT
  set H := GK.filter fun I => x ∈ goodSet w D S I (GK.erase I) 1 c K with hH
  have hgood : ∀ I ∈ H, x ∈ S ∩ rectangle I ∧
      (∑ i, labelTau w D S i x I ≤ ENNReal.ofReal (c * (K + 1))) ∧
      x ∉ dominatedSet w D S I (GK.erase I) 1 := by
    intro I hI
    obtain ⟨hx, hnot⟩ := (Finset.mem_filter.1 hI).2
    refine ⟨hx, not_lt.1 fun h => hnot (Or.inl ⟨hx, h⟩), fun h => hnot (Or.inr h)⟩
  have hfinτ : ∀ I ∈ H, ∀ i, labelTau w D S i x I ≠ ⊤ := fun I hI i =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (f := fun j => labelTau w D S j x I) (fun _ _ => zero_le)
        (Finset.mem_univ i)).trans (hgood I hI).2.1)
  obtain ⟨r, hadm, hval⟩ := exists_admissibleLabels (H := H)
    (fun I hI => hGE (Finset.mem_coe.2 (Finset.mem_filter.1 hI).1)) hcK x
    (fun I hI => ⟨(hgood I hI).1.2, (hgood I hI).2.1⟩)
  have hanti : ∀ I ∈ H, ∀ J ∈ H, I ≠ J → ¬ labelVector r I ≤ labelVector r J := by
    intro I hI J hJ hne hle
    have hlf : ∀ i, labelFloor w D S i x I ≤ labelFloor w D S i x J := fun i => by
      rw [← hval I hI i, ← hval J hJ i]
      exact Fin.le_def.1 (hle i)
    apply (hgood I hI).2.2
    refine ⟨(hgood I hI).1, hfinτ I hI, ?_⟩
    exact Finset.card_pos.2 ⟨J, Finset.mem_filter.2
      ⟨Finset.mem_erase.2 ⟨hne.symm, (Finset.mem_filter.1 hJ).1⟩, (hgood J hJ).1.2, hlf⟩⟩
  have hinj : Set.InjOn (labelVector r) H := fun I hI J hJ heq => by
    by_contra hne
    exact hanti I hI J hJ hne heq.le
  have hcard : (labelImage r H).card = H.card := Finset.card_image_of_injOn hinj
  have hwidth : (labelImage r H).card ≤ _root_.Zygmund.IncomparableLabelVectors.width (labelImage r H) := by
    unfold _root_.Zygmund.IncomparableLabelVectors.width
    refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.2
      ⟨Finset.mem_powerset_self _, ?_⟩)
    intro a ha b hb hab hle
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hb
    exact hanti I hI J hJ (fun h => hab (h ▸ rfl)) hle
  calc H.card = (labelImage r H).card := hcard.symm
    _ ≤ _root_.Zygmund.IncomparableLabelVectors.width (labelImage r H) := hwidth
    _ ≤ widthCount E T := width_labelImage_le_widthCount hadm

end Counting

/-! ## The two cases of the local overlap estimate -/

section Cases

variable {m : ℕ} {d : Fin m → ℕ}

theorem ofReal_quarter_mul (M : ℝ≥0∞) : ENNReal.ofReal (1 / 4) * M = M / 4 := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.div_eq_inv_mul]
  norm_num

/-- `I ∩ {h_{𝒢_K ∖ {I}} ≥ 1} ⊆ I ∩ sh(𝒢 ∖ {I})`. -/
theorem multipleSet_erase_subset {G GK : Finset (Rectangle d)} (hGK : GK ⊆ G) (I : Rectangle d) :
    multipleSet I (GK.erase I) 1 ⊆ rectangle I ∩ shadow ((G : Set (Rectangle d)) \ {I}) := by
  rintro x ⟨hxI, hx⟩
  obtain ⟨J, hJ⟩ := Finset.card_pos.1 hx
  obtain ⟨hJI, hxJ⟩ := Finset.mem_filter.1 hJ
  obtain ⟨hne, hJG⟩ := Finset.mem_erase.1 hJI
  exact ⟨hxI, Set.mem_iUnion.2 ⟨⟨J, Finset.mem_coe.2 (hGK hJG), hne⟩, hxJ⟩⟩

/-- `∑_{I ∈ 𝒢_K} 1_{Y_I}` is the number of `I ∈ 𝒢_K` with `x ∈ Y_I`. -/
theorem sum_indicator_eq_card {GK : Finset (Rectangle d)} (Y : Rectangle d → Set (Point d))
    (x : Point d) :
    ∑ I ∈ GK, (Y I).indicator (fun _ => (1 : ℝ≥0∞)) x = ((GK.filter fun I => x ∈ Y I).card : ℝ≥0∞) := by
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]

/-- **The local overlap estimate, the case of small overlap**, for a measurable density:
`∑_{I ∈ 𝒢_K} μ(S ∩ I) ≤ 4 W_ℰ(T) μ(S)`. -/
theorem sum_densityFamily_le_widthCount (hSA : SignedAverage d) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) {s : ℝ} (hs : 1 < s) {A : ℝ} (hA : 0 < A) {B₀ δ : ℝ} (hB₀ : 1 ≤ B₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hsmall : (m : ℝ) * Real.sqrt B₀ * Real.exp (1 / 2) * ρ ^ (δ / (2 * m)) ≤ 1 / 4)
    {w : Point d → ℝ} (hwm : Measurable w) (hw : IsWeight w)
    (hchar : rectangularCharacteristic s w ≤ ENNReal.ofReal A) (D : ∀ i, CubeGrid (d i))
    (hUC : ∀ i, ∀ᵐ x ∂(volume : Measure (Point d)),
      UpperComparison (fibreMeasure w i x) (D i) B₀ δ)
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) (G : Finset (Rectangle d))
    (hGE : (G : Set (Rectangle d)) ⊆ E) {S : Set (Point d)} (hS : MeasurableSet S)
    (hSf : weightedMeasure w S < ⊤) {K : ℝ} (hK : 0 ≤ K)
    (hov : SmallOverlap ρ (G : Set (Rectangle d))) :
    ∑ I ∈ densityFamily (weightedMeasure w) S K G, weightedMeasure w (S ∩ rectangle I) ≤
      ENNReal.ofReal 4 * (widthCount E ⌊budgetConst d s A * (K + 1)⌋₊ : ℝ≥0∞) *
        weightedMeasure w S := by
  set μ := weightedMeasure w with hμ
  set GK := densityFamily μ S K G with hGKdef
  set c := budgetConst d s A with hc
  have hc0 : 0 ≤ c := budgetConst_nonneg d s hA
  have hGKG : GK ⊆ G := Finset.filter_subset _ _
  have hfour : ∀ I ∈ GK, μ (S ∩ rectangle I) ≤ 4 * μ (goodSet w D S I (GK.erase I) 1 c K) := by
    intro I hI
    have hIgrid : I ∈ gridRectangles D := hE (hGE (Finset.mem_coe.2 (hGKG hI)))
    have hdensI := (Finset.mem_filter.1 hI).2
    have hfinI : μ (S ∩ rectangle I) ≠ ⊤ :=
      ne_top_of_le_ne_top hSf.ne (measure_mono Set.inter_subset_left)
    have hbud : μ (budgetBad w D S I c K) ≤ μ (S ∩ rectangle I) / 2 :=
      weightedMeasure_budget_le hSA hd hs hA hwm hw hchar D hIgrid hS hK hdensI
    have hU : volume (multipleSet I (GK.erase I) 1) ≤ ENNReal.ofReal ρ * volume (rectangle I) :=
      (measure_mono (multipleSet_erase_subset hGKG I)).trans (hov I (Finset.mem_coe.2 (hGKG hI)))
    have hdom := weightedMeasure_dominatedSet_le (by omega) hd hw D hB₀ hδ hδ1 hUC hIgrid hS
      (GK.erase I) (fun J hJ => hE (hGE (Finset.mem_coe.2 (hGKG (Finset.mem_of_mem_erase hJ)))))
      1 hρ0 hU
    have hdom' : μ (dominatedSet w D S I (GK.erase I) 1) ≤ μ (S ∩ rectangle I) / 4 := by
      refine hdom.trans ?_
      rw [← ofReal_quarter_mul]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hsmall) le_rfl
    exact weightedMeasure_le_four_mul_goodSet hfinI hbud hdom'
  have hmeasY : ∀ I, MeasurableSet (goodSet w D S I (GK.erase I) 1 c K) := fun I =>
    measurableSet_goodSet hwm D hS I _ 1 c K
  have hpt : ∀ x, ∑ I ∈ GK, (goodSet w D S I (GK.erase I) 1 c K).indicator
      (fun _ => (1 : ℝ≥0∞)) x ≤
      S.indicator (fun _ => (widthCount E ⌊c * (K + 1)⌋₊ : ℝ≥0∞)) x := by
    intro x
    rw [sum_indicator_eq_card]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
      exact_mod_cast card_goodSet_le_widthCount (fun I hI => hGE (Finset.mem_coe.2
        (hGKG (Finset.mem_coe.1 hI)))) (by positivity) x
    · have h0 : GK.filter (fun I => x ∈ goodSet w D S I (GK.erase I) 1 c K) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun I _ hx => hxS hx.1.1
      rw [h0, Finset.card_empty, Nat.cast_zero]
      exact zero_le
  calc ∑ I ∈ GK, μ (S ∩ rectangle I)
      ≤ ∑ I ∈ GK, 4 * μ (goodSet w D S I (GK.erase I) 1 c K) := Finset.sum_le_sum hfour
    _ = 4 * ∫⁻ x, ∑ I ∈ GK, (goodSet w D S I (GK.erase I) 1 c K).indicator
          (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
        rw [← Finset.mul_sum, lintegral_finsetSum' _ fun I _ =>
          (measurable_const.indicator (hmeasY I)).aemeasurable]
        congr 1
        exact Finset.sum_congr rfl fun I _ => (lintegral_indicator_one (hmeasY I)).symm
    _ ≤ 4 * ∫⁻ x, S.indicator (fun _ => (widthCount E ⌊c * (K + 1)⌋₊ : ℝ≥0∞)) x ∂μ :=
        mul_le_mul' le_rfl (lintegral_mono hpt)
    _ = ENNReal.ofReal 4 * (widthCount E ⌊c * (K + 1)⌋₊ : ℝ≥0∞) * μ S := by
        rw [lintegral_indicator_const hS, ← mul_assoc]
        norm_num

end Cases

/-! ## The order by total labels for sparse families

With `L_μ = ‖M_{𝒟,μ}‖_{L²(μ)→L²(μ)}`, the `q = 2` duality estimate gives
`∑_{J ∈ ℋ} ∫_J h_ℋ dμ = ‖h_ℋ‖²_{L²(μ)} ≤ 4 L_μ² μ(sh ℋ) ≤ 4 L_μ² ∑_{J ∈ ℋ} μ(J)` for every
`1/2`-sparse `ℋ`, so some `J ∈ ℋ` has `∫_J h_ℋ dμ ≤ 4 L_μ² μ(J)`; choosing it first and
repeating orders `𝒢_K`. -/

section Ordering

variable {m : ℕ} {d : Fin m → ℕ}

/-- **Duality with one maximal bound.** For an `η`-sparse countable family with
`0 < μ(sh G) < ∞` and `‖M_{G,μ}‖_{L^{q'}(μ)} ≤ L`, `q' = q/(q-1)`:
`‖h_G‖_{L^q(μ)} ≤ η⁻¹ μ(sh G)^{1/q} L`. -/
theorem eLpNorm_overlap_le_of_maximalBound_conj {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) {L eta : ℝ} (hL : 0 < L) (heta : 0 < eta)
    (hsp : MeasureSparse μ eta G) {q : ℝ} (hq : 1 < q) (hmax : MaximalBound μ G (q / (q - 1)) L)
    (hS0 : μ (shadow G) ≠ 0) (hS : μ (shadow G) ≠ ⊤) :
    eLpNorm (overlap G) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal eta⁻¹ * μ (shadow G) ^ (1 / q) * ENNReal.ofReal L := by
  have hq0 : 0 < q := by linarith
  have hq'1 : 1 < q / (q - 1) := one_lt_div_sub_one hq
  have hq'0 : 0 < q / (q - 1) := by linarith
  have hC0 : ENNReal.ofReal eta⁻¹ * μ (shadow G) ^ (1 / q) * ENNReal.ofReal L ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact (ENNReal.ofReal_pos.2 (inv_pos.2 heta)).ne'
    · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hS0) hS).ne'
    · exact (ENNReal.ofReal_pos.2 hL).ne'
  refine eLpNorm_le_of_forall_test (measurable_overlap hG).aemeasurable hq
    (ne_top_of_le_ne_top hS (measure_mono (setOf_overlap_ne_zero_subset G))) fun g hg => ?_
  rcases eq_or_ne (eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ) ⊤ with hgn | hgn
  · rw [hgn, ENNReal.mul_top hC0]
    exact le_top
  have hgfin : ∀ᵐ x ∂μ, g x ≠ ⊤ := by
    have h1 : ∫⁻ x, g x ^ (q / (q - 1)) ∂μ ≠ ⊤ := by
      intro htop
      apply hgn
      rw [eLpNorm_ofReal_eq_lintegral hg hq'0, htop,
        ENNReal.top_rpow_of_pos (one_div_pos.2 hq'0)]
    filter_upwards [ae_lt_top' (hg.pow_const (q / (q - 1))) h1] with x hx hgx
    rw [hgx, ENNReal.top_rpow_of_pos hq'0] at hx
    exact lt_irrefl _ hx
  have hfm : AEMeasurable (fun x => (g x).toReal) μ := hg.ennreal_toReal
  have hfg : ∀ᵐ x ∂μ, ENNReal.ofReal |(g x).toReal| = g x := by
    filter_upwards [hgfin] with x hx
    rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx]
  have hnorm : eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal (q / (q - 1))) μ =
      eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ := by
    have hae : ∀ᵐ x ∂μ, ‖(g x).toReal‖ₑ = ‖g x‖ₑ := by
      filter_upwards [hfg] with x hx
      rw [Real.eNorm_eq_ofReal_abs, hx, eNorm_eq_self]
    have hne : ENNReal.ofReal (q / (q - 1)) ≠ 0 := by simpa using hq'0
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hfm.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hg.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  have hM := measurable_measureMaximal μ hG fun x => (g x).toReal
  have hexp : 1 / (q / (q - 1)) = (q - 1) / q := one_div_div _ _
  calc ∫⁻ x, overlap G x * g x ∂μ
      = ∫⁻ x, overlap G x * ENNReal.ofReal |(g x).toReal| ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hfg] with x hx
        rw [hx]
    _ ≤ ENNReal.ofReal eta⁻¹ *
          ∫⁻ x in shadow G, measureMaximal μ G (fun x => (g x).toReal) x ∂μ :=
        lintegral_overlap_mul_le hG heta hsp hS hfm
    _ ≤ ENNReal.ofReal eta⁻¹ * (μ (shadow G) ^ (1 / q) *
          eLpNorm (measureMaximal μ G fun x => (g x).toReal) (ENNReal.ofReal (q / (q - 1))) μ) := by
        gcongr ENNReal.ofReal eta⁻¹ * ?_
        rw [eLpNorm_ofReal_eq_lintegral hM.aemeasurable hq'0, hexp]
        exact setLIntegral_le_measure_rpow_mul hM.aemeasurable hq
    _ ≤ ENNReal.ofReal eta⁻¹ * (μ (shadow G) ^ (1 / q) * (ENNReal.ofReal L *
          eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal (q / (q - 1))) μ)) := by
        gcongr
        exact hmax (fun x => (g x).toReal) hfm
    _ = ENNReal.ofReal eta⁻¹ * μ (shadow G) ^ (1 / q) * ENNReal.ofReal L *
          eLpNorm g (ENNReal.ofReal (q / (q - 1))) μ := by
        rw [hnorm]
        ring

/-- **The `q = 2` duality estimate** (the passage from strong L^p to sparse overlap with `q = 2`): for a
`1/2`-sparse countable family with `‖M_{G,μ}‖_{L²(μ)} ≤ L`,
`∫ h_G² dμ ≤ 4 L² μ(sh G)`. -/
theorem lintegral_overlap_sq_le {μ : Measure (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) {L : ℝ} (hL : 0 < L) (hsp : MeasureSparse μ (1 / 2) G)
    (hmax : MaximalBound μ G 2 L) (hS : μ (shadow G) ≠ ⊤) :
    ∫⁻ x, overlap G x * overlap G x ∂μ ≤ ENNReal.ofReal (4 * L ^ 2) * μ (shadow G) := by
  rcases eq_or_ne (μ (shadow G)) 0 with hS0 | hS0
  · have h0 : overlap G =ᵐ[μ] 0 :=
      ae_iff.2 (measure_mono_null (setOf_overlap_ne_zero_subset G) hS0)
    have h00 : (fun x => overlap G x * overlap G x) =ᵐ[μ] 0 := by
      filter_upwards [h0] with x hx
      simp [hx]
    rw [lintegral_congr_ae h00]
    simp
  have hmax' : MaximalBound μ G (2 / (2 - 1)) L := by norm_num; exact hmax
  have h := eLpNorm_overlap_le_of_maximalBound_conj hG hL (by norm_num) hsp (by norm_num) hmax'
    hS0 hS
  rw [eLpNorm_ofReal_eq_lintegral (measurable_overlap hG).aemeasurable (by norm_num)] at h
  have hsq : ∫⁻ x, overlap G x * overlap G x ∂μ = ∫⁻ x, overlap G x ^ (2 : ℝ) ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_two, pow_two]
  rw [hsq]
  have h2 := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 2 by norm_num)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hL.le (by norm_num)]
  rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  norm_num

theorem MeasureSparse.mono {μ : Measure (Point d)} {eta : ℝ} {G G' : Set (Rectangle d)}
    (h : MeasureSparse μ eta G) (hG' : G' ⊆ G) : MeasureSparse μ eta G' := by
  obtain ⟨E, hE, hdisj⟩ := h
  exact ⟨E, fun R hR => hE R (hG' hR), hdisj.mono hG'⟩

theorem MaximalBound.mono {μ : Measure (Point d)} {G G' : Set (Rectangle d)} (hG' : G' ⊆ G)
    (hc : G'.Countable) {p L : ℝ} (h : MaximalBound μ G p L) : MaximalBound μ G' p L := by
  intro f hf
  refine le_trans ?_ (h f hf)
  refine eLpNorm_mono_eNorm (measurable_measureMaximal μ hc f).aestronglyMeasurable fun x => ?_
  simp only [eNorm_eq_self]
  exact measureMaximal_mono hG' f x

/-- `∫ h_ℋ² dμ = ∑_{J ∈ ℋ} ∑_{J' ∈ ℋ} μ(J ∩ J')` for a finite family. -/
theorem lintegral_overlap_sq_eq (μ : Measure (Point d)) (H : Finset (Rectangle d)) :
    ∫⁻ x, overlap (H : Set (Rectangle d)) x * overlap (H : Set (Rectangle d)) x ∂μ =
      ∑ J ∈ H, ∑ J' ∈ H, μ (rectangle J ∩ rectangle J') := by
  rw [lintegral_overlap_mul H.countable_toSet (measurable_overlap H.countable_toSet).aemeasurable,
    Finset.tsum_subtype' H (fun J => ∫⁻ x in rectangle J, overlap (H : Set (Rectangle d)) x ∂μ)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [lintegral_overlap H.countable_toSet,
    Finset.tsum_subtype' H (fun J' => (μ.restrict (rectangle J)) (rectangle J'))]
  refine Finset.sum_congr rfl fun J' _ => ?_
  rw [Measure.restrict_apply (measurableSet_rectangle J'), Set.inter_comm]

/-- **One step of the ordering.** In a nonempty `1/2`-sparse finite `ℋ` with
`‖M_{ℋ,μ}‖_{L²(μ)} ≤ L`, some `J ∈ ℋ` has `∑_{J' ∈ ℋ ∖ {J}} μ(J ∩ J') ≤ 4L² μ(J)`. -/
theorem exists_sum_inter_le {μ : Measure (Point d)} (hfin : ∀ R : Rectangle d, μ (rectangle R) ≠ ⊤)
    {L : ℝ} (hL : 0 < L) (H : Finset (Rectangle d)) (hne : H.Nonempty)
    (hsp : MeasureSparse μ (1 / 2) (H : Set (Rectangle d)))
    (hmax : MaximalBound μ (H : Set (Rectangle d)) 2 L) :
    ∃ J ∈ H, ∑ J' ∈ H.erase J, μ (rectangle J ∩ rectangle J') ≤
      ENNReal.ofReal (4 * L ^ 2) * μ (rectangle J) := by
  have hsh : μ (shadow (H : Set (Rectangle d))) ≤ ∑ J ∈ H, μ (rectangle J) := by
    rw [shadow_eq_biUnion]
    exact measure_biUnion_finset_le H _
  have hShfin : μ (shadow (H : Set (Rectangle d))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun J _ => hfin J) hsh
  have h := (lintegral_overlap_sq_le H.countable_toSet hL hsp hmax hShfin).trans
    (mul_le_mul' le_rfl hsh)
  rw [lintegral_overlap_sq_eq, Finset.mul_sum] at h
  obtain ⟨J, hJ, hJle⟩ : ∃ J ∈ H, ∑ J' ∈ H, μ (rectangle J ∩ rectangle J') ≤
      ENNReal.ofReal (4 * L ^ 2) * μ (rectangle J) := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    exact absurd h (not_le.2 (ENNReal.sum_lt_sum_of_nonempty hne hcon))
  exact ⟨J, hJ, (Finset.sum_le_sum_of_subset (Finset.erase_subset J H)).trans hJle⟩

/-- **Greedy ordering.** If every nonempty subfamily `ℋ' ⊆ ℋ` has a member `J` with
`P ℋ' J`, there is a rank `σ`, injective on `ℋ`, such that every `I ∈ ℋ` satisfies `P` in the
family of members of rank at least that of `I`. -/
theorem exists_rank {α : Type*} [DecidableEq α] (P : Finset α → α → Prop) :
    ∀ H : Finset α, (∀ H' ⊆ H, H'.Nonempty → ∃ J ∈ H', P H' J) →
      ∃ σ : α → ℕ, Set.InjOn σ H ∧ ∀ I ∈ H, P (H.filter fun J => σ I ≤ σ J) I := by
  intro H
  induction H using Finset.strongInduction with
  | H H ih =>
    intro hkey
    rcases H.eq_empty_or_nonempty with h0 | hne
    · exact ⟨fun _ => 0, by simp [h0], by simp [h0]⟩
    obtain ⟨J, hJ, hPJ⟩ := hkey H subset_rfl hne
    obtain ⟨σ', hinj', hσ'⟩ := ih (H.erase J) (Finset.erase_ssubset hJ)
      fun H' hH' hne' => hkey H' (hH'.trans (Finset.erase_subset J H)) hne'
    refine ⟨fun x => if x = J then 0 else σ' x + 1, ?_, fun I hI => ?_⟩
    · intro a ha b hb hab
      simp only at hab
      by_cases haJ : a = J <;> by_cases hbJ : b = J
      · rw [haJ, hbJ]
      · simp [haJ, hbJ] at hab
      · simp [haJ, hbJ] at hab
      · simp only [haJ, hbJ, ite_false, add_left_inj] at hab
        exact hinj' (Finset.mem_erase.2 ⟨haJ, ha⟩) (Finset.mem_erase.2 ⟨hbJ, hb⟩) hab
    · by_cases hIJ : I = J
      · subst hIJ
        have : H.filter (fun x => (if I = I then 0 else σ' I + 1) ≤
            (if x = I then 0 else σ' x + 1)) = H :=
          Finset.filter_true_of_mem fun x _ => by simp
        rw [this]
        exact hPJ
      · have hfil : H.filter (fun x => (if I = J then 0 else σ' I + 1) ≤
            (if x = J then 0 else σ' x + 1)) =
            (H.erase J).filter fun x => σ' I ≤ σ' x := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, hIJ, ite_false]
          by_cases hxJ : x = J
          · simp [hxJ]
          · simp [hxJ]
        rw [hfil]
        exact hσ' I (Finset.mem_erase.2 ⟨hIJ, hI⟩)

end Ordering

/-! ## The sparse case -/

section SparseCase

variable {m : ℕ} {d : Fin m → ℕ}

/-- The set `U = I ∩ {h_ℋ ≥ n}` is measurable. -/
theorem measurableSet_multipleSet (I : Rectangle d) (H : Finset (Rectangle d)) (n : ℕ) :
    MeasurableSet (multipleSet I H n) := by
  have hcard : Measurable fun x : Point d => (H.filter fun J => x ∈ rectangle J).card := by
    simp only [Finset.card_filter]
    exact Finset.measurable_sum _ fun J _ =>
      Measurable.ite (measurableSet_rectangle J) measurable_const measurable_const
  exact (measurableSet_rectangle I).inter (measurableSet_le measurable_const hcard)

/-- **Chebyshev for the overlap with `I`**: `n μ(I ∩ {h_ℋ ≥ n}) ≤ ∑_{J ∈ ℋ} μ(I ∩ J)`. -/
theorem natCast_mul_measure_multipleSet_le (μ : Measure (Point d)) (I : Rectangle d)
    (H : Finset (Rectangle d)) (n : ℕ) :
    (n : ℝ≥0∞) * μ (multipleSet I H n) ≤ ∑ J ∈ H, μ (rectangle I ∩ rectangle J) := by
  have hpt : ∀ x, (n : ℝ≥0∞) * (multipleSet I H n).indicator (fun _ => (1 : ℝ≥0∞)) x ≤
      ∑ J ∈ H, (rectangle I ∩ rectangle J).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ multipleSet I H n
    · rw [Set.indicator_of_mem hx, mul_one]
      obtain ⟨hxI, hxn⟩ := hx
      have h1 : ∑ J ∈ H, (rectangle I ∩ rectangle J).indicator (fun _ => (1 : ℝ≥0∞)) x =
          ∑ J ∈ H, (rectangle J).indicator (fun _ => (1 : ℝ≥0∞)) x :=
        Finset.sum_congr rfl fun J _ => by
          by_cases hJ : x ∈ rectangle J
          · rw [Set.indicator_of_mem hJ,
              Set.indicator_of_mem (show x ∈ rectangle I ∩ rectangle J from ⟨hxI, hJ⟩)]
          · rw [Set.indicator_of_notMem hJ,
              Set.indicator_of_notMem (show x ∉ rectangle I ∩ rectangle J from fun h => hJ h.2)]
      rw [h1, sum_indicator_eq_card (fun J => rectangle J) x]
      exact_mod_cast hxn
    · rw [Set.indicator_of_notMem hx, mul_zero]
      exact zero_le
  have hint := lintegral_mono (μ := μ) hpt
  rw [lintegral_const_mul _ (measurable_const.indicator (measurableSet_multipleSet I H n)),
    lintegral_indicator_const (measurableSet_multipleSet I H n), one_mul,
    lintegral_finsetSum' _ fun J _ => (measurable_const.indicator
      ((measurableSet_rectangle I).inter (measurableSet_rectangle J))).aemeasurable] at hint
  refine hint.trans (le_of_eq (Finset.sum_congr rfl fun J _ => ?_))
  rw [lintegral_indicator_const ((measurableSet_rectangle I).inter (measurableSet_rectangle J)),
    one_mul]

/-- **Small multiple-overlap set** (proof of the local overlap estimate, sparse case): if
`∑_{J ∈ ℋ} μ(I ∩ J) ≤ D μ(I)` and `A D ≤ n ρ^s` then `|I ∩ {h_ℋ ≥ n}| ≤ ρ |I|`, by Chebyshev
and the lower density comparison the signed lower density. -/
theorem volume_multipleSet_le {s : ℝ} (hs : 1 < s) {A : ℝ} (hA : 0 < A) {w : Point d → ℝ}
    (hw : IsWeight w) (hchar : rectangularCharacteristic s w ≤ ENNReal.ofReal A)
    {I : Rectangle d} (hIc : I ∈ cubeRectangles d) (H : Finset (Rectangle d)) {n : ℕ}
    (hn : 1 ≤ n) {Dμ ρ : ℝ} (hDμ : 0 ≤ Dμ) (hρ : 0 ≤ ρ) (hnρ : A * Dμ ≤ n * ρ ^ s)
    (hsum : ∑ J ∈ H, weightedMeasure w (rectangle I ∩ rectangle J) ≤
      ENNReal.ofReal Dμ * weightedMeasure w (rectangle I)) :
    volume (multipleSet I H n) ≤ ENNReal.ofReal ρ * volume (rectangle I) := by
  set μ := weightedMeasure w with hμ
  set U := multipleSet I H n with hUdef
  have hUI : U ⊆ rectangle I := Set.inter_subset_left
  have hUm : MeasurableSet U := measurableSet_multipleSet I H n
  have hI0 := volume_rectangle_ne_zero I
  have hIt := volume_rectangle_ne_top I
  have hμI0 := weightedMeasure_rectangle_ne_zero hw I
  have hμIt := weightedMeasure_rectangle_ne_top hw.2 I
  have hlow := signedLowerDensity d s hs A hA w hw hchar I hIc U hUm hUI
  have hcheb := natCast_mul_measure_multipleSet_le μ I H n
  set a := volume U / volume (rectangle I) with ha
  have hat : a ≠ ⊤ := ENNReal.div_ne_top (ne_top_of_le_ne_top hIt (measure_mono hUI)) hI0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- In real numbers: `A⁻¹ a^s μ(I) ≤ μ(U) ≤ D μ(I)/n`.
  have hμUt : μ U ≠ ⊤ := ne_top_of_le_ne_top hμIt (measure_mono hUI)
  have h1 : A⁻¹ * a.toReal ^ s * (μ (rectangle I)).toReal ≤ (μ U).toReal := by
    have := ENNReal.toReal_mono hμUt hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hA.le),
      ← ENNReal.toReal_rpow] at this
  have h2 : (n : ℝ) * (μ U).toReal ≤ Dμ * (μ (rectangle I)).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμIt)
      (hcheb.trans hsum)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hDμ] at this
  have hμIr : 0 < (μ (rectangle I)).toReal := ENNReal.toReal_pos hμI0 hμIt
  have hs0 : 0 < s := by linarith
  have h3 : a.toReal ^ s ≤ ρ ^ s := by
    have h4 : (n : ℝ) * (A⁻¹ * a.toReal ^ s * (μ (rectangle I)).toReal) ≤
        Dμ * (μ (rectangle I)).toReal :=
      (mul_le_mul_of_nonneg_left h1 hn0.le).trans h2
    have h5 : (n : ℝ) * a.toReal ^ s ≤ A * Dμ := by
      have h6 : (n : ℝ) * (A⁻¹ * a.toReal ^ s * (μ (rectangle I)).toReal) * A =
          (n * a.toReal ^ s) * (μ (rectangle I)).toReal := by
        field_simp
      have h7 := mul_le_mul_of_nonneg_right h4 hA.le
      rw [h6] at h7
      have h8 : (n : ℝ) * a.toReal ^ s * (μ (rectangle I)).toReal ≤
          A * Dμ * (μ (rectangle I)).toReal := by linarith
      exact le_of_mul_le_mul_right h8 hμIr
    have h9 : (n : ℝ) * a.toReal ^ s ≤ n * ρ ^ s := h5.trans hnρ
    exact le_of_mul_le_mul_left h9 hn0
  have h10 : a.toReal ≤ ρ :=
    (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg hρ hs0).1 h3
  have h11 : a ≤ ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_toReal hat]
    exact ENNReal.ofReal_le_ofReal h10
  calc volume U = a * volume (rectangle I) := (ENNReal.div_mul_cancel hI0 hIt).symm
    _ ≤ ENNReal.ofReal ρ * volume (rectangle I) := mul_le_mul' h11 le_rfl

/-- **The local overlap estimate, the sparse case**, for a measurable density with
`‖M_{𝒟,μ}‖_{L²(μ)} ≤ L`: `∑_{I ∈ 𝒢_K} μ(S ∩ I) ≤ 4n N_ℰ(T) μ(S)` for an integer
`n ≥ A (4L²) ρ^{-s}`. Order `𝒢_K` by the order by total labels (rank `σ`) and take for `I` the later
rectangles `ℋ`; then `|I ∩ {h_ℋ ≥ n}| ≤ ρ |I|`, the domination estimate applies, and at a fixed
point each label vector occurs at most `n` times among the retained rectangles. -/
theorem sum_densityFamily_le_distinctCount (hSA : SignedAverage d) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) {s : ℝ} (hs : 1 < s) {A : ℝ} (hA : 0 < A) {B₀ δ : ℝ} (hB₀ : 1 ≤ B₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hsmall : (m : ℝ) * Real.sqrt B₀ * Real.exp (1 / 2) * ρ ^ (δ / (2 * m)) ≤ 1 / 4)
    {w : Point d → ℝ} (hwm : Measurable w) (hw : IsWeight w)
    (hchar : rectangularCharacteristic s w ≤ ENNReal.ofReal A) (D : ∀ i, CubeGrid (d i))
    (hUC : ∀ i, ∀ᵐ x ∂(volume : Measure (Point d)),
      UpperComparison (fibreMeasure w i x) (D i) B₀ δ)
    {L : ℝ} (hL : 0 < L) (hmax : MaximalBound (weightedMeasure w) (gridRectangles D) 2 L)
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D) (G : Finset (Rectangle d))
    (hGE : (G : Set (Rectangle d)) ⊆ E) {S : Set (Point d)} (hS : MeasurableSet S)
    (hSf : weightedMeasure w S < ⊤) {K : ℝ} (hK : 0 ≤ K)
    (hsp : MeasureSparse (weightedMeasure w) (1 / 2) (G : Set (Rectangle d)))
    {n : ℕ} (hn : 1 ≤ n) (hnρ : A * (4 * L ^ 2) ≤ n * ρ ^ s) :
    ∑ I ∈ densityFamily (weightedMeasure w) S K G, weightedMeasure w (S ∩ rectangle I) ≤
      ENNReal.ofReal (4 * n) * (distinctCount E ⌊budgetConst d s A * (K + 1)⌋₊ : ℝ≥0∞) *
        weightedMeasure w S := by
  set μ := weightedMeasure w with hμ
  set GK := densityFamily μ S K G with hGKdef
  set c := budgetConst d s A with hc
  have hc0 : 0 ≤ c := budgetConst_nonneg d s hA
  have hcK : 0 ≤ c * (K + 1) := by positivity
  have hGKG : GK ⊆ G := Finset.filter_subset _ _
  have hgridGK : ∀ J ∈ GK, J ∈ gridRectangles D := fun J hJ =>
    hE (hGE (Finset.mem_coe.2 (hGKG hJ)))
  have hfinR : ∀ R : Rectangle d, μ (rectangle R) ≠ ⊤ := fun R =>
    weightedMeasure_rectangle_ne_top hw.2 R
  -- The order by total labels.
  obtain ⟨σ, -, hσ⟩ := exists_rank (fun (H' : Finset (Rectangle d)) J =>
      ∑ J' ∈ H'.erase J, μ (rectangle J ∩ rectangle J') ≤
        ENNReal.ofReal (4 * L ^ 2) * μ (rectangle J)) GK
    fun H' hH' hne => exists_sum_inter_le hfinR hL H' hne
      (MeasureSparse.mono hsp fun J hJ => Finset.mem_coe.2 (hGKG (hH' hJ)))
      (MaximalBound.mono (fun J hJ => hgridGK J (hH' hJ)) H'.countable_toSet hmax)
  set later : Rectangle d → Finset (Rectangle d) := fun I =>
    (GK.filter fun J => σ I ≤ σ J).erase I with hlater
  have hlaterGK : ∀ I, later I ⊆ GK := fun I =>
    (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hfour : ∀ I ∈ GK, μ (S ∩ rectangle I) ≤ 4 * μ (goodSet w D S I (later I) n c K) := by
    intro I hI
    have hIgrid := hgridGK I hI
    have hdensI := (Finset.mem_filter.1 hI).2
    have hfinI : μ (S ∩ rectangle I) ≠ ⊤ :=
      ne_top_of_le_ne_top hSf.ne (measure_mono Set.inter_subset_left)
    have hbud : μ (budgetBad w D S I c K) ≤ μ (S ∩ rectangle I) / 2 :=
      weightedMeasure_budget_le hSA hd hs hA hwm hw hchar D hIgrid hS hK hdensI
    have hU := volume_multipleSet_le hs hA hw hchar (gridRectangles_subset_cubeRectangles D hIgrid)
      (later I) hn (by positivity) hρ0 hnρ (hσ I hI)
    have hdom := weightedMeasure_dominatedSet_le (by omega) hd hw D hB₀ hδ hδ1 hUC hIgrid hS
      (later I) (fun J hJ => hgridGK J (hlaterGK I hJ)) n hρ0 hU
    have hdom' : μ (dominatedSet w D S I (later I) n) ≤ μ (S ∩ rectangle I) / 4 := by
      refine hdom.trans ?_
      rw [← ofReal_quarter_mul]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hsmall) le_rfl
    exact weightedMeasure_le_four_mul_goodSet hfinI hbud hdom'
  have hmeasY : ∀ I, MeasurableSet (goodSet w D S I (later I) n c K) := fun I =>
    measurableSet_goodSet hwm D hS I _ n c K
  -- At a fixed point each label vector occurs at most `n` times.
  have hcount : ∀ x, (GK.filter fun I => x ∈ goodSet w D S I (later I) n c K).card ≤
      n * distinctCount E ⌊c * (K + 1)⌋₊ := by
    intro x
    set Hx := GK.filter fun I => x ∈ goodSet w D S I (later I) n c K with hHx
    have hmemY : ∀ I ∈ Hx, x ∈ goodSet w D S I (later I) n c K := fun I hI =>
      (Finset.mem_filter.1 hI).2
    have hgood : ∀ I ∈ Hx, x ∈ rectangle I ∧
        ∑ i, labelTau w D S i x I ≤ ENNReal.ofReal (c * (K + 1)) := fun I hI =>
      ⟨(hmemY I hI).1.2, not_lt.1 fun h => (hmemY I hI).2 (Or.inl ⟨(hmemY I hI).1, h⟩)⟩
    have hfinτ : ∀ I ∈ Hx, ∀ i, labelTau w D S i x I ≠ ⊤ := fun I hI i =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((Finset.single_le_sum (f := fun j => labelTau w D S j x I) (fun _ _ => zero_le)
          (Finset.mem_univ i)).trans (hgood I hI).2)
    obtain ⟨r, hadm, hval⟩ := exists_admissibleLabels (H := Hx)
      (fun I hI => hGE (Finset.mem_coe.2 (hGKG (Finset.mem_filter.1 hI).1))) hcK x hgood
    have hfib : ∀ v ∈ Hx.image (labelVector r),
        (Hx.filter fun I => labelVector r I = v).card ≤ n := by
      intro v hv
      obtain ⟨I₁, hI₁, rfl⟩ := Finset.mem_image.1 hv
      set F := Hx.filter fun I => labelVector r I = labelVector r I₁ with hF
      obtain ⟨I₀, hI₀F, hmin⟩ := F.exists_min_image σ ⟨I₁, Finset.mem_filter.2 ⟨hI₁, rfl⟩⟩
      obtain ⟨hI₀Hx, hI₀v⟩ := Finset.mem_filter.1 hI₀F
      have hsub : F.erase I₀ ⊆ (later I₀).filter fun J => x ∈ rectangle J ∧
          ∀ i, labelFloor w D S i x I₀ ≤ labelFloor w D S i x J := by
        intro J hJ
        obtain ⟨hne, hJF⟩ := Finset.mem_erase.1 hJ
        obtain ⟨hJHx, hJv⟩ := Finset.mem_filter.1 hJF
        refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 hJHx).1, hmin J hJF⟩⟩, (hgood J hJHx).1, fun i => ?_⟩
        rw [← hval I₀ hI₀Hx i, ← hval J hJHx i]
        have h := congrFun (hJv.trans hI₀v.symm) i
        exact le_of_eq (congrArg Fin.val h.symm)
      have hlt : ((later I₀).filter fun J => x ∈ rectangle J ∧
          ∀ i, labelFloor w D S i x I₀ ≤ labelFloor w D S i x J).card < n := by
        by_contra hge
        exact (hmemY I₀ hI₀Hx).2 (Or.inr ⟨(hmemY I₀ hI₀Hx).1, hfinτ I₀ hI₀Hx, not_lt.1 hge⟩)
      have h1 := (Finset.card_le_card hsub).trans_lt hlt
      have h2 := Finset.card_erase_add_one hI₀F
      omega
    calc Hx.card ≤ n * (Hx.image (labelVector r)).card := Finset.card_le_mul_card_image Hx n hfib
      _ ≤ n * distinctCount E ⌊c * (K + 1)⌋₊ :=
          Nat.mul_le_mul_left _ (card_labelImage_le_distinctCount hadm)
  have hpt : ∀ x, ∑ I ∈ GK, (goodSet w D S I (later I) n c K).indicator
      (fun _ => (1 : ℝ≥0∞)) x ≤
      S.indicator (fun _ => ((n * distinctCount E ⌊c * (K + 1)⌋₊ : ℕ) : ℝ≥0∞)) x := by
    intro x
    rw [sum_indicator_eq_card]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
      exact_mod_cast hcount x
    · have h0 : GK.filter (fun I => x ∈ goodSet w D S I (later I) n c K) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun I _ hx => hxS hx.1.1
      rw [h0, Finset.card_empty, Nat.cast_zero]
      exact zero_le
  calc ∑ I ∈ GK, μ (S ∩ rectangle I)
      ≤ ∑ I ∈ GK, 4 * μ (goodSet w D S I (later I) n c K) := Finset.sum_le_sum hfour
    _ = 4 * ∫⁻ x, ∑ I ∈ GK, (goodSet w D S I (later I) n c K).indicator
          (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
        rw [← Finset.mul_sum, lintegral_finsetSum' _ fun I _ =>
          (measurable_const.indicator (hmeasY I)).aemeasurable]
        congr 1
        exact Finset.sum_congr rfl fun I _ => (lintegral_indicator_one (hmeasY I)).symm
    _ ≤ 4 * ∫⁻ x, S.indicator
          (fun _ => ((n * distinctCount E ⌊c * (K + 1)⌋₊ : ℕ) : ℝ≥0∞)) x ∂μ :=
        mul_le_mul' le_rfl (lintegral_mono hpt)
    _ = ENNReal.ofReal (4 * n) * (distinctCount E ⌊c * (K + 1)⌋₊ : ℝ≥0∞) * μ S := by
        rw [lintegral_indicator_const hS, ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_natCast]
        push_cast
        norm_num
        ring

end SparseCase

/-! ## Integration along one block

For a measurable density and a probability density `φ` on `ℝ^{dᵢ}`,
`∫ f dμ = ∫ φ(xᵢ) (∫ f(x₁, …, y, …, x_m) dμ^x_i(y)) dx`: the inner integral does not depend
on `xᵢ`, and the identity is Tonelli's theorem along block `i`. It is proved by peeling off
the last block: the last fibres are the sections over `ℝ^{d'}`, and the fibres along a first
block are fibres of the slices `w(·, t)`. -/

section Disintegration

open Zygmund.Endpoint

variable {m : ℕ} {d : Fin m → ℕ}

/-- `∫ f(x₁, …, y, …, x_m) dμ^x_i(y)`. -/
def fibreLIntegral (w : Point d → ℝ) (i : Fin m) (f : Point d → ℝ≥0∞) (x : Point d) : ℝ≥0∞ :=
  ∫⁻ y, f (updateBlock x i y) ∂(fibreMeasure w i x)

theorem measurable_updateBlock_right (x : Point d) (i : Fin m) :
    Measurable fun y : Fin (d i) → ℝ => updateBlock x i y :=
  ((continuous_updateBlock i).comp (Continuous.prodMk_right x)).measurable

theorem fibreLIntegral_eq {w : Point d → ℝ} (hw : Measurable w) {f : Point d → ℝ≥0∞}
    (hf : Measurable f) (i : Fin m) (x : Point d) :
    fibreLIntegral w i f x =
      ∫⁻ y, ENNReal.ofReal (w (updateBlock x i y)) * f (updateBlock x i y) := by
  unfold fibreLIntegral fibreMeasure
  have hW : Measurable fun y : Fin (d i) → ℝ => ENNReal.ofReal (w (updateBlock x i y)) :=
    (hw.comp (measurable_updateBlock_right x i)).ennreal_ofReal
  have hF : Measurable fun y : Fin (d i) → ℝ => f (updateBlock x i y) :=
    hf.comp (measurable_updateBlock_right x i)
  exact lintegral_withDensity_eq_lintegral_mul _ hW hF

theorem measurable_fibreLIntegral {w : Point d → ℝ} (hw : Measurable w) {f : Point d → ℝ≥0∞}
    (hf : Measurable f) (i : Fin m) : Measurable (fibreLIntegral w i f) := by
  have h : fibreLIntegral w i f = fun x =>
      ∫⁻ y, ENNReal.ofReal (w (updateBlock x i y)) * f (updateBlock x i y) :=
    funext (fibreLIntegral_eq hw hf i)
  rw [h]
  exact ((hw.comp (measurable_updateBlock i)).ennreal_ofReal.mul
    (hf.comp (measurable_updateBlock i))).lintegral_prod_right'

theorem block_appendLastPoint_castSucc {n : ℕ} {d : Fin (n + 1) → ℕ}
    (x' : Point fun i : Fin n => d i.castSucc) (t : Fin (d (Fin.last n)) → ℝ) (j : Fin n) :
    block (appendLastPoint x' t) j.castSucc = block x' j := by
  funext l
  rw [block_apply, block_apply, appendLastPoint_apply_castSucc]

theorem block_appendLastPoint_last {n : ℕ} {d : Fin (n + 1) → ℕ}
    (x' : Point fun i : Fin n => d i.castSucc) (t : Fin (d (Fin.last n)) → ℝ) :
    block (appendLastPoint x' t) (Fin.last n) = t := by
  funext l
  rw [block_apply, appendLastPoint_apply_last]

/-- Integration along one block, for every number of blocks. -/
def Disintegration (d : Fin m → ℕ) : Prop :=
  ∀ w : Point d → ℝ, Measurable w → ∀ f : Point d → ℝ≥0∞, Measurable f →
    ∀ (i : Fin m) (φ : (Fin (d i) → ℝ) → ℝ≥0∞), Measurable φ → ∫⁻ y, φ y = 1 →
      ∫⁻ x, f x ∂(weightedMeasure w) = ∫⁻ x, φ (block x i) * fibreLIntegral w i f x

theorem disintegration_zero (d : Fin 0 → ℕ) : Disintegration d :=
  fun _ _ _ _ i => i.elim0

theorem disintegration_succ {n : ℕ} {d : Fin (n + 1) → ℕ}
    (ih : Disintegration fun i : Fin n => d i.castSucc) : Disintegration d := by
  intro w hw f hf i φ hφ hφ1
  have hg : Measurable fun x => ENNReal.ofReal (w x) * f x := hw.ennreal_ofReal.mul hf
  have hLHS : ∫⁻ x, f x ∂(weightedMeasure w) =
      ∫⁻ p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ),
        ENNReal.ofReal (w (appendLastPoint p.1 p.2)) * f (appendLastPoint p.1 p.2)
        ∂((volume : Measure (Point fun i : Fin n => d i.castSucc)).prod volume) := by
    rw [weightedMeasure, lintegral_withDensity_eq_lintegral_mul _ hw.ennreal_ofReal hf,
      ← measurePreserving_appendLastPoint.lintegral_comp_emb measurableEmbedding_appendLastPoint]
    rfl
  have hRm : Measurable fun x => φ (block x i) * fibreLIntegral w i f x :=
    (hφ.comp (measurable_block i)).mul (measurable_fibreLIntegral hw hf i)
  have hRHS : ∫⁻ x, φ (block x i) * fibreLIntegral w i f x =
      ∫⁻ p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ),
        φ (block (appendLastPoint p.1 p.2) i) * fibreLIntegral w i f (appendLastPoint p.1 p.2)
        ∂((volume : Measure (Point fun i : Fin n => d i.castSucc)).prod volume) :=
    (measurePreserving_appendLastPoint.lintegral_comp_emb measurableEmbedding_appendLastPoint
      (fun x => φ (block x i) * fibreLIntegral w i f x)).symm
  rw [hLHS, hRHS]
  have hgm : Measurable fun p : (Point fun i : Fin n => d i.castSucc) ×
      (Fin (d (Fin.last n)) → ℝ) =>
        ENNReal.ofReal (w (appendLastPoint p.1 p.2)) * f (appendLastPoint p.1 p.2) :=
    hg.comp Endpoint.measurable_appendLastPoint
  have hRm' : Measurable fun p : (Point fun i : Fin n => d i.castSucc) ×
      (Fin (d (Fin.last n)) → ℝ) =>
        φ (block (appendLastPoint p.1 p.2) i) * fibreLIntegral w i f (appendLastPoint p.1 p.2) :=
    hRm.comp Endpoint.measurable_appendLastPoint
  induction i using Fin.lastCases with
  | last =>
    rw [lintegral_prod _ hgm.aemeasurable, lintegral_prod _ hRm'.aemeasurable]
    refine lintegral_congr fun x' => ?_
    have hfi : ∀ t, fibreLIntegral w (Fin.last n) f (appendLastPoint x' t) =
        ∫⁻ s, ENNReal.ofReal (w (appendLastPoint x' s)) * f (appendLastPoint x' s) := by
      intro t
      rw [fibreLIntegral_eq hw hf]
      simp only [updateBlock_appendLastPoint_last]
    simp only [block_appendLastPoint_last, hfi]
    rw [lintegral_mul_const _ hφ, hφ1, one_mul]
  | cast j =>
    rw [lintegral_prod_symm _ hgm.aemeasurable, lintegral_prod_symm _ hRm'.aemeasurable]
    refine lintegral_congr fun t => ?_
    have hwt : Measurable fun z : Point (fun i : Fin n => d i.castSucc) => w (appendLastPoint z t) :=
      hw.comp (Endpoint.measurable_appendLastPoint_left t)
    have hft : Measurable fun z : Point (fun i : Fin n => d i.castSucc) => f (appendLastPoint z t) :=
      hf.comp (Endpoint.measurable_appendLastPoint_left t)
    have h1 := ih _ hwt _ hft j φ hφ hφ1
    rw [weightedMeasure, lintegral_withDensity_eq_lintegral_mul _ hwt.ennreal_ofReal hft] at h1
    have hfi : ∀ x', fibreLIntegral w j.castSucc f (appendLastPoint x' t) =
        fibreLIntegral (fun z => w (appendLastPoint z t)) j (fun z => f (appendLastPoint z t)) x' := by
      intro x'
      simp only [fibreLIntegral, fibreMeasure_castSucc_appendLastPoint,
        updateBlock_appendLastPoint_castSucc]
    simp only [block_appendLastPoint_castSucc, hfi]
    exact h1

theorem disintegration : ∀ {m : ℕ} (d : Fin m → ℕ), Disintegration d
  | 0, d => disintegration_zero d
  | _ + 1, _ => disintegration_succ (disintegration _)

end Disintegration

/-! ## Fibres of a locally integrable weight are locally integrable

For almost every `x`, `y ↦ w(x₁, …, y, …, x_m)` is locally integrable. The measurable
condition `∫_{|y| ≤ N} w(x₁, …, y, …, x_m) dy < ∞` for all `N` is inherited block by block,
peeling off the last block. -/

section FibreIntegrability

open Zygmund.Endpoint

variable {m : ℕ} {d : Fin m → ℕ}

/-- Finite integrals over all balls give local integrability. -/
theorem locallyIntegrable_of_lintegral_closedBall_ne_top {k : ℕ} {v : (Fin k → ℝ) → ℝ}
    (hv : Measurable v) (hv0 : ∀ y, 0 ≤ v y)
    (h : ∀ N : ℕ, ∫⁻ y in Metric.closedBall (0 : Fin k → ℝ) N, ENNReal.ofReal (v y) ≠ ⊤) :
    LocallyIntegrable v volume := by
  refine (locallyIntegrable_iff).2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge R
  refine ⟨hv.aestronglyMeasurable, ?_⟩
  have hsub : K ⊆ Metric.closedBall (0 : Fin k → ℝ) N :=
    hR.trans (Metric.closedBall_subset_closedBall hN)
  calc ∫⁻ y in K, ‖v y‖ₑ = ∫⁻ y in K, ENNReal.ofReal (v y) := by
        refine lintegral_congr fun y => ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hv0 y)]
    _ ≤ ∫⁻ y in Metric.closedBall (0 : Fin k → ℝ) N, ENNReal.ofReal (v y) :=
        lintegral_mono_set hsub
    _ < ⊤ := (h N).lt_top

theorem lintegral_closedBall_ne_top_of_locallyIntegrable {k : ℕ} {v : (Fin k → ℝ) → ℝ}
    (hv : LocallyIntegrable v volume) (N : ℕ) :
    ∫⁻ y in Metric.closedBall (0 : Fin k → ℝ) N, ENNReal.ofReal (v y) ≠ ⊤ :=
  (hv.integrableOn_isCompact (isCompact_closedBall _ _)).lintegral_lt_top.ne

/-- The fibre condition is measurable in the base point. -/
theorem measurableSet_fibre_ball_finite {w : Point d → ℝ} (hw : Measurable w) (i : Fin m) :
    MeasurableSet {x : Point d | ∀ N : ℕ, ∫⁻ y in Metric.closedBall (0 : Fin (d i) → ℝ) N,
      ENNReal.ofReal (w (updateBlock x i y)) ≠ ⊤} := by
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun N => ?_
  have hm : Measurable fun x : Point d => ∫⁻ y in Metric.closedBall (0 : Fin (d i) → ℝ) N,
      ENNReal.ofReal (w (updateBlock x i y)) :=
    ((hw.comp (measurable_updateBlock i)).ennreal_ofReal).lintegral_prod_right'
  exact (hm (measurableSet_singleton ⊤)).compl

/-- Fibres of locally integrable nonnegative measurable functions have finite integrals over
balls, for almost every base point. -/
def FibreIntegrable (d : Fin m → ℕ) : Prop :=
  ∀ w : Point d → ℝ, Measurable w → LocallyIntegrable w volume → ∀ i : Fin m,
    ∀ᵐ x ∂(volume : Measure (Point d)), ∀ N : ℕ,
      ∫⁻ y in Metric.closedBall (0 : Fin (d i) → ℝ) N, ENNReal.ofReal (w (updateBlock x i y)) ≠ ⊤

theorem fibreIntegrable_zero (d : Fin 0 → ℕ) : FibreIntegrable d := fun _ _ _ i => i.elim0

theorem fibreIntegrable_succ {n : ℕ} {d : Fin (n + 1) → ℕ}
    (ih : FibreIntegrable fun i : Fin n => d i.castSucc) : FibreIntegrable d := by
  intro w hw hwi i
  set B := {x : Point d | ¬ ∀ N : ℕ, ∫⁻ y in Metric.closedBall (0 : Fin (d i) → ℝ) N,
      ENNReal.ofReal (w (updateBlock x i y)) ≠ ⊤} with hBdef
  have hBm : MeasurableSet B := (measurableSet_fibre_ball_finite hw i).compl
  refine ae_iff.2 ?_
  change volume B = 0
  have hpre : MeasurableSet ((fun p : (Point fun i : Fin n => d i.castSucc) ×
      (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' B) :=
    hBm.preimage Endpoint.measurable_appendLastPoint
  rw [← measurePreserving_appendLastPoint.measure_preimage hBm.nullMeasurableSet]
  induction i using Fin.lastCases with
  | last =>
    rw [Measure.prod_apply hpre]
    have h0 : (fun x' : Point fun i : Fin n => d i.castSucc =>
        volume (Prod.mk x' ⁻¹' ((fun p : (Point fun i : Fin n => d i.castSucc) ×
          (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' B))) =ᵐ[volume] 0 := by
      filter_upwards [ae_locallyIntegrable_lastFibre hwi] with x' hx'
      have hempty : Prod.mk x' ⁻¹' ((fun p : (Point fun i : Fin n => d i.castSucc) ×
          (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' B) = ∅ := by
        ext t
        simp only [Set.mem_preimage, hBdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_not, updateBlock_appendLastPoint_last]
        exact lintegral_closedBall_ne_top_of_locallyIntegrable hx'
      simp [hempty]
    rw [lintegral_congr_ae h0]
    simp
  | cast j =>
    rw [Measure.prod_apply_symm hpre]
    have h0 : (fun t : Fin (d (Fin.last n)) → ℝ => volume ((fun x => (x, t)) ⁻¹'
        ((fun p : (Point fun i : Fin n => d i.castSucc) × (Fin (d (Fin.last n)) → ℝ) =>
          appendLastPoint p.1 p.2) ⁻¹' B))) =ᵐ[volume] 0 := by
      filter_upwards [ae_locallyIntegrable_slice hwi] with t ht
      have hih := ih (fun x => w (appendLastPoint x t))
        (hw.comp (Endpoint.measurable_appendLastPoint_left t)) ht j
      have hset : (fun x => (x, t)) ⁻¹' ((fun p : (Point fun i : Fin n => d i.castSucc) ×
          (Fin (d (Fin.last n)) → ℝ) => appendLastPoint p.1 p.2) ⁻¹' B) =
          {x' | ¬ ∀ N : ℕ, ∫⁻ y in Metric.closedBall (0 : Fin (d j.castSucc) → ℝ) N,
            ENNReal.ofReal (w (appendLastPoint (updateBlock x' j y) t)) ≠ ⊤} := by
        ext x'
        simp only [Set.mem_preimage, hBdef, Set.mem_ofPred_eq, updateBlock_appendLastPoint_castSucc]
      rw [hset]
      exact ae_iff.1 hih
    rw [lintegral_congr_ae h0]
    simp

theorem fibreIntegrable : ∀ {m : ℕ} (d : Fin m → ℕ), FibreIntegrable d
  | 0, d => fibreIntegrable_zero d
  | _ + 1, _ => fibreIntegrable_succ (fibreIntegrable _)

/-- **Fibre measures are density measures** for almost every base point. -/
theorem ae_isDensityMeasure_fibreMeasure {w : Point d → ℝ} (hwm : Measurable w)
    (hw : IsWeight w) (i : Fin m) :
    ∀ᵐ x ∂(volume : Measure (Point d)), IsDensityMeasure (fibreMeasure w i x) := by
  filter_upwards [fibreIntegrable d w hwm hw.2 i] with x hx
  exact ⟨fun y => w (updateBlock x i y), fun y => hw.1 _,
    locallyIntegrable_of_lintegral_closedBall_ne_top
      (hwm.comp (measurable_updateBlock_right x i)) (fun y => (hw.1 _).le) hx, rfl⟩

end FibreIntegrability

/-! ## The fibrewise square-function bound -/

section FibreSquare

variable {m : ℕ} {d : Fin m → ℕ}

theorem updateBlock_updateBlock (x : Point d) (i : Fin m) (y₀ y : Fin (d i) → ℝ) :
    updateBlock (updateBlock x i y₀) i y = updateBlock x i y := by
  funext k
  obtain ⟨⟨b, l⟩, rfl⟩ := (finSigmaFinEquiv (n := d)).surjective k
  by_cases hb : b = i
  · subst hb
    rw [updateBlock_apply_same, updateBlock_apply_same]
  · rw [updateBlock_apply_of_ne _ _ (by simpa using hb), updateBlock_apply_of_ne _ _ (by simpa using hb),
      updateBlock_apply_of_ne _ _ (by simpa using hb)]

theorem fibreMeasure_updateBlock (w : Point d → ℝ) (x : Point d) (i : Fin m)
    (y : Fin (d i) → ℝ) : fibreMeasure w i (updateBlock x i y) = fibreMeasure w i x := by
  simp only [fibreMeasure, updateBlock_updateBlock]

theorem fibreSet_updateBlock (E : Set (Point d)) (x : Point d) (i : Fin m) (y : Fin (d i) → ℝ) :
    fibreSet E i (updateBlock x i y) = fibreSet E i x := by
  ext z
  simp only [fibreSet, Set.mem_ofPred_eq, updateBlock_updateBlock]

theorem labelTau_updateBlock (w : Point d → ℝ) (D : ∀ i, CubeGrid (d i)) (E : Set (Point d))
    (x : Point d) (i : Fin m) (y : Fin (d i) → ℝ) (I : Rectangle d) :
    labelTau w D E i (updateBlock x i y) I =
      labelSum (fibreMeasure w i x) (D i) (fibreSet E i x) y (I i) := by
  rw [labelTau, fibreMeasure_updateBlock, fibreSet_updateBlock, block_updateBlock_same]

/-- `∑_{y ∈ P ⊆ Q} b_P(F) = ∑_{y ∈ P ⊆ Q} b_P(F ∩ Q)`. -/
theorem labelSum_inter_self {n : ℕ} (ν : Measure (Fin n → ℝ)) (D : CubeGrid n)
    (F : Set (Fin n → ℝ)) (y : Fin n → ℝ) (Q : BoxIntegral.Box (Fin n)) :
    labelSum ν D (F ∩ Q) y Q = labelSum ν D F y Q :=
  tsum_congr fun p => relativeVariance_inter_of_subset p.2.2.2

/-- If some point of the `i`-th fibre through `x` lies in `I`, the fibre meets `I` exactly in
`Iⁱ`. -/
theorem updateBlock_mem_rectangle_iff' {x : Point d} {I : Rectangle d} {i : Fin m}
    {y₀ : Fin (d i) → ℝ} (h₀ : updateBlock x i y₀ ∈ rectangle I) (y : Fin (d i) → ℝ) :
    updateBlock x i y ∈ rectangle I ↔ y ∈ (I i : Set (Fin (d i) → ℝ)) := by
  rw [← updateBlock_updateBlock x i y₀ y]
  exact updateBlock_mem_rectangle_iff h₀ i y

theorem fibreLIntegral_indicator_one {w : Point d → ℝ} {S : Set (Point d)} (hS : MeasurableSet S)
    (i : Fin m) (x : Point d) :
    fibreLIntegral w i (S.indicator fun _ => 1) x = fibreMeasure w i x (fibreSet S i x) := by
  unfold fibreLIntegral
  rw [← lintegral_indicator_one (measurableSet_fibreSet hS i x)]
  refine lintegral_congr fun y => ?_
  by_cases hy : updateBlock x i y ∈ S
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ fibreSet S i x from hy)]
    rfl
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ fibreSet S i x from hy)]

/-- **The fibrewise bound.** For a fibre measure `ν = ν^x_i` which is a density measure with
the child bound `c`, `∫ 1_{E∩I}(x₁, …, y, …) τᵢ(…, y, …, I) dν(y) ≤ (2/c) g log(u/g)`, where
`g = ν(Eᵢ(x) ∩ Iⁱ)` and `u = ν(Iⁱ)` are the fibre masses of `E ∩ I` and `I`
(the quadratic estimate for signed overlap for `F = Eᵢ(x) ∩ Iⁱ ⊆ Q = Iⁱ`; both sides vanish if the fibre misses `I`). -/
theorem fibreLIntegral_labelTau_le {w : Point d → ℝ} (D : ∀ i, CubeGrid (d i))
    {I : Rectangle d} (hI : I ∈ gridRectangles D) {E : Set (Point d)} (hE : MeasurableSet E)
    (i : Fin m) (hdi : 0 < d i) {c : ℝ} (hc : 0 < c) (x : Point d)
    (hDM : IsDensityMeasure (fibreMeasure w i x))
    (hLC : LowerChildComparison (fibreMeasure w i x) (D i) c) :
    fibreLIntegral w i ((E ∩ rectangle I).indicator fun z => labelTau w D E i z I) x ≤
      ENNReal.ofReal (2 / c) * fibreLIntegral w i ((E ∩ rectangle I).indicator fun _ => 1) x *
        ENNReal.ofReal (Real.log ((fibreLIntegral w i ((rectangle I).indicator fun _ => 1) x).toReal /
          (fibreLIntegral w i ((E ∩ rectangle I).indicator fun _ => 1) x).toReal)) := by
  have hEI : MeasurableSet (E ∩ rectangle I) := hE.inter (measurableSet_rectangle I)
  rw [fibreLIntegral_indicator_one hEI, fibreLIntegral_indicator_one (measurableSet_rectangle I)]
  set ν := fibreMeasure w i x with hν
  by_cases h₀ : ∃ y₀, updateBlock x i y₀ ∈ rectangle I
  · obtain ⟨y₀, hy₀⟩ := h₀
    have hFEI : fibreSet (E ∩ rectangle I) i x = fibreSet E i x ∩ (I i : Set (Fin (d i) → ℝ)) := by
      ext y
      simp only [fibreSet, Set.mem_ofPred_eq, Set.mem_inter_iff, updateBlock_mem_rectangle_iff' hy₀]
    have hFI : fibreSet (rectangle I) i x = (I i : Set (Fin (d i) → ℝ)) := by
      ext y
      simp only [fibreSet, Set.mem_ofPred_eq, updateBlock_mem_rectangle_iff' hy₀]
    rw [hFEI, hFI]
    set F' := fibreSet E i x ∩ (I i : Set (Fin (d i) → ℝ)) with hF'
    have hF'm : MeasurableSet F' := (measurableSet_fibreSet hE i x).inter (measurableSet_box_coe _)
    -- the left side is the square-function integral over `F'`
    have hL : fibreLIntegral w i ((E ∩ rectangle I).indicator fun z => labelTau w D E i z I) x =
        ∫⁻ y in F', labelSum ν (D i) F' y (I i) ∂ν := by
      unfold fibreLIntegral
      rw [← lintegral_indicator hF'm]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ F'
      · have hy' : updateBlock x i y ∈ E ∩ rectangle I := by
          have : y ∈ fibreSet (E ∩ rectangle I) i x := by rw [hFEI]; exact hy
          exact this
        rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy, labelTau_updateBlock,
          labelSum_inter_self]
      · have hy' : updateBlock x i y ∉ E ∩ rectangle I := by
          intro h
          apply hy
          have : y ∈ fibreSet (E ∩ rectangle I) i x := h
          rwa [hFEI] at this
        rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
    rw [hL]
    rcases eq_or_ne (ν F') 0 with h0 | h0
    · rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]
      exact zero_le
    obtain ⟨k, hk⟩ := hI i
    exact signedSquare (d i) hdi ν hDM (D i) c hc hLC k (I i) hk F' hF'm Set.inter_subset_right
      (pos_iff_ne_zero.2 h0)
  · have h₀' : ∀ y, updateBlock x i y ∉ rectangle I := fun y hy => h₀ ⟨y, hy⟩
    have hL : fibreLIntegral w i ((E ∩ rectangle I).indicator fun z => labelTau w D E i z I) x =
        0 := by
      unfold fibreLIntegral
      have h0 : (fun y => (E ∩ rectangle I).indicator (fun z => labelTau w D E i z I)
          (updateBlock x i y)) = fun _ => 0 :=
        funext fun y => Set.indicator_of_notMem
          (fun h : updateBlock x i y ∈ E ∩ rectangle I => h₀' y h.2) _
      rw [h0, lintegral_zero]
    rw [hL]
    exact zero_le

end FibreSquare

/-! ## The average label bound (the signed fibre average) -/

section Average

variable {m : ℕ} {d : Fin m → ℕ}

/-- `g log(u/g) + g ≤ g log(U/G) + u G/U` for `0 ≤ g ≤ u` and `0 < G ≤ U`: this is
`log t ≤ t - 1` at `t = uG/(gU)`. -/
theorem mul_log_add_le {g u G U : ℝ} (hg : 0 ≤ g) (hgu : g ≤ u) (hG : 0 < G) (hGU : G ≤ U) :
    g * Real.log (u / g) + g ≤ g * Real.log (U / G) + u * (G / U) := by
  have hU : 0 < U := lt_of_lt_of_le hG hGU
  rcases hg.eq_or_lt with h0 | hpos
  · subst h0
    simp only [zero_mul, add_zero, zero_add]
    exact mul_nonneg (hg.trans hgu) (by positivity)
  have hu : 0 < u := lt_of_lt_of_le hpos hgu
  have ht : 0 < u * G / (g * U) := by positivity
  have hlog := Real.log_le_sub_one_of_pos ht
  have hsplit : Real.log (u * G / (g * U)) = Real.log (u / g) - Real.log (U / G) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hsplit] at hlog
  have h1 : g * (Real.log (u / g) - Real.log (U / G)) ≤ g * (u * G / (g * U) - 1) :=
    mul_le_mul_of_nonneg_left hlog hpos.le
  have h2 : g * (u * G / (g * U) - 1) = u * (G / U) - g := by
    field_simp
  nlinarith

/-- **The log-sum inequality** (Jensen's inequality for `a ↦ a log(1/a)`): if `g ≤ u < ∞`
with `∫ g = G > 0` and `∫ u = U < ∞`, then `∫ g log(u/g) ≤ G log(U/G)`. -/
theorem lintegral_mul_log_le {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {g u : X → ℝ≥0∞} (hg : Measurable g) (hu : Measurable u) (hgu : ∀ᵐ x ∂ρ, g x ≤ u x)
    (hut : ∀ᵐ x ∂ρ, u x ≠ ⊤) {G U : ℝ≥0∞} (hG : ∫⁻ x, g x ∂ρ = G) (hU : ∫⁻ x, u x ∂ρ = U)
    (hG0 : G ≠ 0) (hUt : U ≠ ⊤) :
    ∫⁻ x, g x * ENNReal.ofReal (Real.log ((u x).toReal / (g x).toReal)) ∂ρ ≤
      G * ENNReal.ofReal (Real.log (U.toReal / G.toReal)) := by
  have hGU : G ≤ U := hG ▸ hU ▸ lintegral_mono_ae hgu
  have hGt : G ≠ ⊤ := ne_top_of_le_ne_top hUt hGU
  have hGr : 0 < G.toReal := ENNReal.toReal_pos hG0 hGt
  have hGUr : G.toReal ≤ U.toReal := ENNReal.toReal_mono hUt hGU
  have hUr : 0 < U.toReal := lt_of_lt_of_le hGr hGUr
  set L0 := Real.log (U.toReal / G.toReal) with hL0
  have hL00 : 0 ≤ L0 := Real.log_nonneg ((le_div_iff₀ hGr).2 (by linarith))
  have hpt : ∀ᵐ x ∂ρ, g x * ENNReal.ofReal (Real.log ((u x).toReal / (g x).toReal)) + g x ≤
      g x * ENNReal.ofReal L0 + u x * ENNReal.ofReal (G.toReal / U.toReal) := by
    filter_upwards [hgu, hut] with x hgux hux
    have hgx : g x ≠ ⊤ := ne_top_of_le_ne_top hux hgux
    have hr := mul_log_add_le ENNReal.toReal_nonneg (ENNReal.toReal_mono hux hgux) hGr hGUr
    have hlogx : 0 ≤ (g x).toReal * Real.log ((u x).toReal / (g x).toReal) := by
      rcases (ENNReal.toReal_nonneg (a := g x)).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · exact mul_nonneg h0.le (Real.log_nonneg ((le_div_iff₀ h0).2 (by
          rw [one_mul]; exact ENNReal.toReal_mono hux hgux)))
    have e1 : g x * ENNReal.ofReal (Real.log ((u x).toReal / (g x).toReal)) =
        ENNReal.ofReal ((g x).toReal * Real.log ((u x).toReal / (g x).toReal)) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hgx]
    calc g x * ENNReal.ofReal (Real.log ((u x).toReal / (g x).toReal)) + g x
        = ENNReal.ofReal ((g x).toReal * Real.log ((u x).toReal / (g x).toReal)) +
            ENNReal.ofReal (g x).toReal := by rw [e1, ENNReal.ofReal_toReal hgx]
      _ = ENNReal.ofReal ((g x).toReal * Real.log ((u x).toReal / (g x).toReal) +
            (g x).toReal) := (ENNReal.ofReal_add hlogx ENNReal.toReal_nonneg).symm
      _ ≤ ENNReal.ofReal ((g x).toReal * L0 + (u x).toReal * (G.toReal / U.toReal)) :=
          ENNReal.ofReal_le_ofReal hr
      _ = ENNReal.ofReal ((g x).toReal * L0) +
            ENNReal.ofReal ((u x).toReal * (G.toReal / U.toReal)) :=
          ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hL00) (by positivity)
      _ = g x * ENNReal.ofReal L0 + u x * ENNReal.ofReal (G.toReal / U.toReal) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hgx, ENNReal.ofReal_toReal hux]
  have hLm : Measurable fun x => ENNReal.ofReal (Real.log ((u x).toReal / (g x).toReal)) :=
    (Real.measurable_log.comp (hu.ennreal_toReal.div hg.ennreal_toReal)).ennreal_ofReal
  have hint := lintegral_mono_ae hpt
  rw [lintegral_add_right _ hg, hG, lintegral_add_left (hg.mul_const _),
    lintegral_mul_const _ hg, lintegral_mul_const _ hu, hG, hU] at hint
  have hUG : U * ENNReal.ofReal (G.toReal / U.toReal) = G := by
    calc U * ENNReal.ofReal (G.toReal / U.toReal)
        = ENNReal.ofReal U.toReal * ENNReal.ofReal (G.toReal / U.toReal) := by
          rw [ENNReal.ofReal_toReal hUt]
      _ = ENNReal.ofReal (U.toReal * (G.toReal / U.toReal)) :=
          (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
      _ = ENNReal.ofReal G.toReal := by
          congr 1
          field_simp
      _ = G := ENNReal.ofReal_toReal hGt
  rw [hUG] at hint
  exact (ENNReal.add_le_add_iff_right hGt).1 hint

/-- `y ∈ Iⁱ` whenever `(x₁, …, y, …, x_m) ∈ I`. -/
theorem fibreSet_rectangle_subset (I : Rectangle d) (i : Fin m) (x : Point d) :
    fibreSet (rectangle I) i x ⊆ (I i : Set (Fin (d i) → ℝ)) := fun y hy => by
  have h := (mem_rectangle_iff_block.1 hy) i
  rwa [block_updateBlock_same] at h

/-- **The average label bound** (the signed fibre average), for measurable weights. -/
theorem signedAverage (d : Fin m → ℕ) : SignedAverage d := by
  intro hd s hs A hA w hwm hw hchar D I hI E hE i
  set μ := weightedMeasure w with hμ
  have hEI : MeasurableSet (E ∩ rectangle I) := hE.inter (measurableSet_rectangle I)
  set G := μ (E ∩ rectangle I) with hGdef
  set U := μ (rectangle I) with hUdef
  have hUt : U ≠ ⊤ := weightedMeasure_rectangle_ne_top hw.2 I
  rcases eq_or_ne G 0 with hG0 | hG0
  · rw [Measure.restrict_eq_zero.2 hG0, lintegral_zero_measure]
    exact zero_le
  set c := A⁻¹ * (2 : ℝ) ^ (-((d i : ℝ) * s)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨B₀, δ, -, -, -, hCD⟩ := conditionalDensity d hd s hs A hA
  have hLC : ∀ᵐ x ∂(volume : Measure (Point d)),
      LowerChildComparison (fibreMeasure w i x) (D i) c :=
    (hCD w hw hchar D i).mono fun x hx => hx.1
  have hDM := ae_isDensityMeasure_fibreMeasure hwm hw i
  -- The normalized indicator is `φ = |Iⁱ|⁻¹ 1_{Iⁱ}`.
  set φ : (Fin (d i) → ℝ) → ℝ≥0∞ := (I i : Set (Fin (d i) → ℝ)).indicator
    (fun _ => (volume (I i : Set (Fin (d i) → ℝ)))⁻¹) with hφ
  have hφm : Measurable φ := measurable_const.indicator (measurableSet_box_coe _)
  have hφ1 : ∫⁻ y, φ y = 1 := by
    rw [hφ, lintegral_indicator_const (measurableSet_box_coe _),
      ENNReal.inv_mul_cancel (volume_box_ne_zero _) (volume_box_ne_top _)]
  set ρ := (volume : Measure (Point d)).withDensity fun x => φ (block x i) with hρ
  have ha : Measurable fun x : Point d => φ (block x i) := hφm.comp (measurable_block i)
  have hdis : ∀ f : Point d → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂μ = ∫⁻ x, fibreLIntegral w i f x ∂ρ := fun f hf => by
    rw [disintegration d w hwm f hf i φ hφm hφ1, hρ,
      lintegral_withDensity_eq_lintegral_mul _ ha (measurable_fibreLIntegral hwm hf i)]
    rfl
  set τf := (E ∩ rectangle I).indicator fun z => labelTau w D E i z I with hτf
  have hτm : Measurable τf := (measurable_labelTau hwm D hE i I).indicator hEI
  set g := fibreLIntegral w i ((E ∩ rectangle I).indicator fun _ => (1 : ℝ≥0∞)) with hgdef
  set u := fibreLIntegral w i ((rectangle I).indicator fun _ => (1 : ℝ≥0∞)) with hudef
  have hgm : Measurable g := measurable_fibreLIntegral hwm (measurable_const.indicator hEI) i
  have hum : Measurable u :=
    measurable_fibreLIntegral hwm (measurable_const.indicator (measurableSet_rectangle I)) i
  have hG : ∫⁻ x, g x ∂ρ = G := by
    rw [← hdis _ (measurable_const.indicator hEI), lintegral_indicator_const hEI, one_mul]
  have hU : ∫⁻ x, u x ∂ρ = U := by
    rw [← hdis _ (measurable_const.indicator (measurableSet_rectangle I)),
      lintegral_indicator_const (measurableSet_rectangle I), one_mul]
  have hρac : ρ ≪ volume := withDensity_absolutelyContinuous _ _
  have hgu : ∀ᵐ x ∂ρ, g x ≤ u x := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [hgdef, hudef, fibreLIntegral_indicator_one hEI,
      fibreLIntegral_indicator_one (measurableSet_rectangle I)]
    exact measure_mono fun y hy => hy.2
  have hut : ∀ᵐ x ∂ρ, u x ≠ ⊤ := by
    refine hρac.ae_le ?_
    filter_upwards [hDM] with x hx
    rw [hudef, fibreLIntegral_indicator_one (measurableSet_rectangle I)]
    exact ne_top_of_le_ne_top (hx.box_ne_top (I i)) (measure_mono (fibreSet_rectangle_subset I i x))
  have hfib : ∀ᵐ x ∂ρ, fibreLIntegral w i τf x ≤
      ENNReal.ofReal (2 / c) * (g x * ENNReal.ofReal (Real.log ((u x).toReal / (g x).toReal))) := by
    refine hρac.ae_le ?_
    filter_upwards [hDM, hLC] with x hx hlc
    rw [← mul_assoc]
    exact fibreLIntegral_labelTau_le D hI hE i (hd i) hc0 x hx hlc
  have hjensen := lintegral_mul_log_le hgm hum hgu hut hG hU hG0 hUt
  calc ∫⁻ x in E ∩ rectangle I, labelTau w D E i x I ∂μ
      = ∫⁻ x, τf x ∂μ := (lintegral_indicator hEI _).symm
    _ = ∫⁻ x, fibreLIntegral w i τf x ∂ρ := hdis τf hτm
    _ ≤ ∫⁻ x, ENNReal.ofReal (2 / c) *
          (g x * ENNReal.ofReal (Real.log ((u x).toReal / (g x).toReal))) ∂ρ :=
        lintegral_mono_ae hfib
    _ = ENNReal.ofReal (2 / c) *
          ∫⁻ x, g x * ENNReal.ofReal (Real.log ((u x).toReal / (g x).toReal)) ∂ρ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 / c) * (G * ENNReal.ofReal (Real.log (U.toReal / G.toReal))) :=
        mul_le_mul' le_rfl hjensen
    _ = _ := by rw [mul_assoc]

end Average

/-! ## The width case of the local overlap estimate, unconditionally -/

section WidthCase

variable {m : ℕ} {d : Fin m → ℕ}

/-- The case of small overlap of the local overlap estimate (the first case of `LocalOverlap`). -/
def LocalOverlapWidth (d : Fin m → ℕ) : Prop :=
  2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ,
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ Cμ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)), E ⊆ gridRectangles D →
    ∀ G : Finset (Rectangle d), (G : Set (Rectangle d)) ⊆ E →
    ∀ S : Set (Point d), MeasurableSet S → weightedMeasure w S < ⊤ →
    ∀ K : ℝ, 0 ≤ K → SmallOverlap ρ (G : Set (Rectangle d)) →
      ∑ I ∈ densityFamily (weightedMeasure w) S K G, weightedMeasure w (S ∩ rectangle I) ≤
        ENNReal.ofReal C * (widthCount E ⌊Cμ * (K + 1)⌋₊ : ℝ≥0∞) * weightedMeasure w S

theorem LocalOverlap.width (h : LocalOverlap d) : LocalOverlapWidth d := by
  intro hm hd s hs A
  obtain ⟨ρ, h0, h1, Cμ, C, h⟩ := h hm hd s hs A
  exact ⟨ρ, h0, h1, Cμ, C, fun w hw hc D E hE G hG S hS hSf K hK =>
    (h w hw hc D E hE G hG S hS hSf K hK).1⟩

/-- `ρ_μ` of the signed small-overlap condition: `0 < ρ < 1/2` and `κ ρ^{δ/(2m)} ≤ 1/4` for `κ > 0`. -/
theorem exists_signedRho {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) {k : ℝ} (hk : 0 < k) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ κ * ρ ^ (δ / (2 * k)) ≤ 1 / 4 := by
  refine ⟨min (1 / 4) ((4 * κ)⁻¹ ^ (2 * k / δ)), lt_min (by norm_num)
    (Real.rpow_pos_of_pos (inv_pos.2 (by positivity)) _),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  have h1 : (min (1 / 4) ((4 * κ)⁻¹ ^ (2 * k / δ))) ^ (δ / (2 * k)) ≤
      ((4 * κ)⁻¹ ^ (2 * k / δ)) ^ (δ / (2 * k)) :=
    Real.rpow_le_rpow (le_min (by norm_num) (Real.rpow_nonneg (by positivity) _))
      (min_le_right _ _) (by positivity)
  rw [← Real.rpow_mul (inv_nonneg.2 (by positivity)),
    show 2 * k / δ * (δ / (2 * k)) = 1 by field_simp, Real.rpow_one] at h1
  calc κ * (min (1 / 4) ((4 * κ)⁻¹ ^ (2 * k / δ))) ^ (δ / (2 * k)) ≤ κ * (4 * κ)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 hκ.le
    _ = 1 / 4 := by field_simp

/-- **The local overlap estimate, the case of small overlap**: `∑_{I ∈ 𝒢_K} μ(S ∩ I) ≤ 4 W_ℰ(T) μ(S)`
with `T = ⌊C_μ (K+1)⌋`, for every weight with `[w]_{A_s} ≤ A`. -/
theorem localOverlapWidth (d : Fin m → ℕ) : LocalOverlapWidth d := by
  intro hm hd s hs A
  set A' := max A 1 with hA'
  have hA'0 : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨B₀, δ, hB₀, hδ, hδ1, hCD⟩ := conditionalDensity d hd s hs A' hA'0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨ρ, hρ0, hρhalf, hsmall⟩ := exists_signedRho (κ := (m : ℝ) * Real.sqrt B₀ *
    Real.exp (1 / 2)) (mul_pos (mul_pos hm0 (Real.sqrt_pos.2 (by linarith))) (Real.exp_pos _))
    hδ hm0
  refine ⟨ρ, hρ0, hρhalf, budgetConst d s A', 4, ?_⟩
  intro w hw hchar D E hE G hGE S hS hSf K hK hov
  have hcharA : rectangularCharacteristic s w ≤ ENNReal.ofReal A' :=
    hchar.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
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
  exact sum_densityFamily_le_widthCount (signedAverage d) hm hd hs hA'0 hB₀ hδ hδ1 hρ0.le hsmall
    hw'm hw' hchar' D hUC hE G hGE hS hSf hK hov

end WidthCase

end

end Zygmund.DyadicFamilies.LabelCounting
