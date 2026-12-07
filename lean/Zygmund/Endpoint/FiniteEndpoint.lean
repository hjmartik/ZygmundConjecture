module

public import Zygmund.Endpoint.SelectedShadows
public import Zygmund.Endpoint.Absorption
public import Zygmund.Endpoint.EndpointExhaustion
public import Zygmund.Endpoint.SliceInjectivity

/-!
# The endpoint estimate for a family with selection and slice control

The proof of the weighted dyadic Zygmund endpoint, for a family `𝓔` of products of cubes from grids `D`,
with `μ = w dx`. Normalize to `g = |f|/λ` and fix a finite testing family
`F ⊆ {I ∈ 𝓔 : ⟨g⟩_I^μ > 1}`. The ordered selection gives an incomparable `G ⊆ F`;
comparison of the shadows of the original and selected families gives `μ(sh F) ≤ 2^s C₁ μ(sh G)`; the slices of `G` are weakly incomparable,
so the exponential overlap estimate for the selected family holds; the pairing inequality on selected rectangles, the logarithmic Young function and absorption give
`μ(sh F) ≤ 2C₃ ∫ g (log(e+g))^{m-2} dμ`. Finally the increasing finite families exhaust
`{M_{𝓔,μ} f > λ}`.

The slice property of `𝓔` (weak incomparability and the slice overlap identity for incomparable
subfamilies) is a hypothesis here; the weak incomparability of slices and its dyadic analogue supply it.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

/-- The testing condition `⟨g⟩_I^μ > 1` forces `μ(I) < ∞` and `μ(I) ≤ ∫_I g dμ`. -/
theorem ne_top_and_le_of_one_lt_div {a b : ℝ≥0∞} (h : 1 < a / b) : b ≠ ∞ ∧ b ≤ a := by
  have hb : b ≠ ∞ := by
    rintro rfl
    simp [ENNReal.div_top] at h
  refine ⟨hb, ?_⟩
  by_cases hb0 : b = 0
  · simp [hb0]
  have := (ENNReal.lt_div_iff_mul_lt (Or.inl hb0) (Or.inl hb)).1 h
  rw [one_mul] at this
  exact this.le

/-- The shadow as a union over the members of the family. -/
theorem shadow_eq_biUnion {m : ℕ} {d : Fin m → ℕ} (F : Set (Rectangle d)) :
    shadow F = ⋃ R ∈ F, rectangle R := by
  ext x
  simp [shadow]

/-- Incomparable families with at least one factor are weakly incomparable. -/
theorem weaklyIncomparable_of_incomparable {m : ℕ} {d : Fin m → ℕ} (hm : 0 < m)
    {G : Set (Rectangle d)} (h : Incomparable G) : WeaklyIncomparable G := by
  intro R hR S hS hall
  have hsub : rectangle R ⊆ rectangle S := by
    intro x hx i j
    have hRS := (hall i).subset
    have hxi : (fun j => x (finSigmaFinEquiv (n := d) ⟨i, j⟩)) ∈ (R i : Set (Fin (d i) → ℝ)) := by
      rw [Box.mem_coe, Box.mem_def]
      exact fun j => hx i j
    have := hRS hxi
    rw [Box.mem_coe, Box.mem_def] at this
    exact this j
  have hRS : R = S := h R hR S hS hsub
  subst hRS
  exact ssubset_irrefl _ (hall ⟨0, hm⟩)

/-- Normalized averages: `⟨|f|/λ⟩ = λ⁻¹ ⟨|f|⟩`. -/
theorem lintegral_ofReal_abs_div {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (S : Set (Point d)) (f : Point d → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ y in S, ENNReal.ofReal |f y / lam| ∂μ =
      ENNReal.ofReal lam⁻¹ * ∫⁻ y in S, ENNReal.ofReal |f y| ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  rw [abs_div, abs_of_pos hlam, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hlam.le)]

theorem one_lt_div_of_lt_div {a b : ℝ≥0∞} {lam : ℝ} (hlam : 0 < lam)
    (h : ENNReal.ofReal lam < a / b) : 1 < ENNReal.ofReal lam⁻¹ * a / b := by
  have hc0 : ENNReal.ofReal lam ≠ 0 := by simpa using hlam
  rw [mul_div_assoc, ENNReal.ofReal_inv_of_pos hlam, mul_comm, ← div_eq_mul_inv,
    ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), one_mul]
  exact h

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- A positive weight with the slice `A_s` bound forces `A > 0`. -/
theorem pos_of_sliceApBound {s A : ℝ} (hs : 1 < s) {w : Point d → ℝ} (hw0 : ∀ x, 0 < w x)
    (hw : LocallyIntegrable w volume) (hslice : SliceApBound s A w) : 0 < A := by
  by_contra hA
  push Not at hA
  obtain ⟨t, ht, hmeas⟩ :=
    (hslice.and (ae_aestronglyMeasurable_slice hw.aestronglyMeasurable)).exists
  -- The unit cube product.
  let R : Rectangle (fun i : Fin n => d i.castSucc) := fun _ =>
    ⟨0, 1, fun _ => zero_lt_one⟩
  have hcube : IsCubeProduct R := fun _ _ _ => rfl
  have hR := ht R hcube
  rw [ENNReal.ofReal_eq_zero.2 hA, nonpos_iff_eq_zero, mul_eq_zero] at hR
  have hvol0 := (volume_rectangle_pos R).ne'
  have hvolt := volume_rectangle_ne_top R
  have hpos : ∀ g : Point (fun i : Fin n => d i.castSucc) → ℝ,
      AEStronglyMeasurable g volume → (∀ x, 0 < g x) →
      (∫⁻ x in rectangle R, ENNReal.ofReal (g x)) / volume (rectangle R) ≠ 0 := by
    intro g hg hg0
    refine (ENNReal.div_pos ?_ hvolt).ne'
    rw [Ne, lintegral_eq_zero_iff' hg.aemeasurable.ennreal_ofReal.restrict]
    intro hzero
    have : volume (rectangle R) = 0 := by
      have h2 : ∀ᵐ x ∂(volume.restrict (rectangle R)), False := hzero.mono fun x hx => by
        simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
        exact (hx.trans_lt (hg0 x)).false
      rw [ae_iff, Measure.restrict_apply' (measurableSet_rectangle R)] at h2
      simpa using h2
    exact hvol0 this
  rcases hR with h1 | h2
  · exact hpos _ hmeas (fun x => hw0 _) h1
  · rw [ENNReal.rpow_eq_zero_iff] at h2
    rcases h2 with ⟨h2, -⟩ | ⟨h2, h3⟩
    · exact hpos _ (hmeas.aemeasurable.pow_const _ |>.aestronglyMeasurable)
        (fun x => Real.rpow_pos_of_pos (hw0 _) _) h2
    · exact absurd h3 (by linarith)

/-- The proof of the weighted dyadic Zygmund endpoint for a family `𝓔` of grid rectangles whose incomparable
subfamilies have weakly incomparable slices satisfying the slice overlap identity, with the fixed-family estimates as hypotheses. The constant `C = 2C₃` depends only on `n, s, A, C₁, c₂, C₂`.
-/
theorem logEndpointBound_of_sliceEstimates (hn : 2 ≤ n) {s A C₁ c₂ C₂ : ℝ} (hs : 1 < s)
    (hA : 0 < A) (hc₂ : 0 < c₂) (hsup : DensityMaximalAndOverlapOnSlices n (fun i => d i.castSucc) s A C₁ c₂ C₂) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, (∀ x, 0 < w x) → LocallyIntegrable w volume →
      SliceApBound s A w → ∀ (D : ∀ i, CubeGrid (d i)) (𝓔 : Set (Rectangle d)),
      OrderedSliceSelection D → 𝓔 ⊆ gridRectangles D →
      (∀ G ⊆ 𝓔, Incomparable G → ∀ t, WeaklyIncomparable (sliceFamily G t) ∧
        ∀ x', overlap G (appendLastPoint x' t) = overlap (sliceFamily G t) x') →
      LogEndpointBound (volume.withDensity fun x => ENNReal.ofReal (w x)) rectangle 𝓔 C := by
  set η : ℝ := (2 : ℝ) ^ (-s) * A⁻¹ with hη_def
  set p : ℝ := ((n - 1 : ℕ) : ℝ)⁻¹ with hp_def
  have hη : 0 < η := mul_pos (Real.rpow_pos_of_pos two_pos _) (inv_pos.2 hA)
  have hc : 0 < c₂ * η ^ p := mul_pos hc₂ (Real.rpow_pos_of_pos hη _)
  have h2s : (0 : ℝ) ≤ 2 ^ s := Real.rpow_nonneg zero_le_two _
  obtain ⟨C₃, -, habs⟩ := measure_shadow_le_of_absorption (n - 1) (by omega)
    (C₁ := 2 ^ s * max C₁ 0) (c := c₂ * η ^ p) (C₂ := max C₂ 1)
    (mul_nonneg h2s (le_max_right _ _)) hc (lt_of_lt_of_le one_pos (le_max_right _ _))
  refine ⟨2 * C₃, ?_⟩
  intro w hw0 hw hslice D 𝓔 hsel h𝓔 hslices f hf lam hlam
  set μ := volume.withDensity fun x => ENNReal.ofReal (w x) with hμ_def
  set g : Point d → ℝ := fun x => |f x| / lam with hg_def
  have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (abs_nonneg _) hlam.le
  have hgm : AEMeasurable g μ :=
    (continuous_abs.measurable.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable).div_const
      lam
  refine measure_levelSet_le_of_finite μ rectangle ((gridRectangles_countable D).mono h𝓔) f lam
    _ ?_
  intro F hF hFsub
  rw [← shadow_eq_biUnion]
  -- The testing condition `⟨g⟩_I^μ > 1` for the members of `F`.
  have htest : ∀ R ∈ F, μ (rectangle R) ≠ ∞ ∧
      μ (rectangle R) ≤ ∫⁻ y in rectangle R, ENNReal.ofReal (g y) ∂μ := by
    intro R hR
    have h1 := one_lt_div_of_lt_div hlam (hFsub hR).2
    rw [← lintegral_ofReal_abs_div μ _ f hlam] at h1
    obtain ⟨h2, h3⟩ := ne_top_and_le_of_one_lt_div h1
    refine ⟨h2, h3.trans_eq (lintegral_congr fun y => ?_)⟩
    rw [hg_def, abs_div, abs_of_pos hlam]
  have hF𝓔 : F ⊆ 𝓔 := fun R hR => (hFsub hR).1
  -- The ordered selection.
  obtain ⟨G, hGF, hinc, hGsel⟩ := hsel F hF (hF𝓔.trans h𝓔)
  have hG : G.Finite := hF.subset hGF
  have hsel1 := measure_shadow_le_of_selection hs hw0 hw hslice hsup D hF hG
    (fun t => (hGsel t).2)
  have hexp := lintegral_exp_overlap_le_of_slices hn hs hA hw0 hw hslice hsup D hG
    ((hGF.trans hF𝓔).trans h𝓔) (fun t => (hGsel t).1) (hslices G (hGF.trans hF𝓔) hinc)
  exact habs μ F G g hF hGF hgm hg0 (fun R hR => (htest R hR).1)
    (fun R hR => (htest R (hGF hR)).2)
    (hsel1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h2s)) le_rfl))
    (hexp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl))

end Zygmund.Endpoint
