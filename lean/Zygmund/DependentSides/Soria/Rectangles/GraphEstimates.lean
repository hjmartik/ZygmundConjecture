module

public import Zygmund.DependentSides.Soria.Rectangles.RestrictedGraphs
public import Zygmund.DependentSides.Soria.DigitConstruction.SmallOverlap

/-!
# The dyadic Soria estimates for the graph families (the endpoint with two distinguished coordinates)

Consider two successive dependent sides given by maps `Φ, Ψ` that are
nondecreasing on their domains. Every
family of dyadic rectangles whose integer scale tuples lie among the tuples
`(a, b, Φ(a, b), Ψ(Φ(a, b), b))` satisfies the endpoint, strong, sparse exponential and
small-overlap exponential estimates of `SoriaConclusions`. The threshold `ρ` and the
constants depend only on the block dimensions and the weight data `s, A`; they are uniform in
the maps, the subfamily and the product grid. The smallness condition uses Lebesgue measure
and the integrals use `dμ = w dx`, as in `Zygmund.DependentSides.Soria.DigitConstruction.SmallOverlap`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

open Zygmund.RectangleGeometry Zygmund.Weighted LabelCounting Zygmund.DyadicFamilies

noncomputable section

/-- **The graph families on their domains** (the endpoint with two distinguished coordinates, last sentence, with
the common exclusion for successive monotone dependence). Let `d` have positive block dimensions, `s > 1` and `A` be given. There
are `0 < ρ < 1/2` and constants `c > 0`, `C`, such that for every weight `w` with
`[w]_{A_s} ≤ A`, every product grid `D`, all maps `Φ, Ψ` nondecreasing on domains
`A₁, A₂ ⊆ ℝ²` and every set `Γ ⊆ ℤ⁴` of integer tuples among
`(a, b, Φ(a, b), Ψ(Φ(a, b), b))`, the four estimates of `SoriaConclusions` hold for the
dyadic rectangles of `D` with scale tuples in `Γ`. -/
def DyadicSoriaRestrictedGraphs : Prop :=
  ∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A : ℝ,
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ ∃ c C : ℝ, 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, CubeGrid (d i)) (A₁ A₂ : Set (ℝ × ℝ)) (Phi Psi : ℝ × ℝ → ℝ),
      MonotoneOn Phi A₁ → MonotoneOn Psi A₂ →
      ∀ Γ : Set (Fin 4 → ℤ), (∀ γ ∈ Γ, (fun i => (γ i : ℝ)) ∈ coupledTuples A₁ A₂ Phi Psi) →
        SoriaConclusions w (scaleRectangles D Γ) ρ c C

/-! ## Proof -/

/-- A family given by scale tuples consists of rectangles of the product grid. -/
theorem scaleRectangles_subset_gridRectangles {d : Fin 4 → ℕ} (D : ∀ i, CubeGrid (d i))
    (Γ : Set (Fin 4 → ℤ)) : scaleRectangles D Γ ⊆ gridRectangles D := by
  rintro R ⟨κ, -, hκ⟩ i
  exact ⟨κ i, hκ i⟩

/-- **The graph families on their domains** (the endpoint with two distinguished coordinates, last sentence). By
the common exclusion for successive monotone dependence on the domains (`scaleRectangles_coupled`), the family is a coupled weakly
incomparable family of rectangles of `D`. The dyadic Soria estimate (`dyadicSoria`) gives the
endpoint, strong and sparse estimates and `dyadicSoriaSmallOverlap` the small-overlap
estimate. One pair of constants serves for all four, since each estimate persists when `c`
decreases and `C` increases; neither depends on `D`, `Φ`, `Ψ` or `Γ`. -/
theorem dyadicSoriaRestrictedGraphs : DyadicSoriaRestrictedGraphs := by
  intro d hd s hs A
  obtain ⟨c₁, C₁, hc₁, h₁⟩ := dyadicSoria d hd s hs A
  obtain ⟨ρ, hρ0, hρ12, c₂, C₂, hc₂, h₂⟩ := dyadicSoriaSmallOverlap d hd s hs A
  refine ⟨ρ, hρ0, hρ12, min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂,
    fun w hw hchar D A₁ A₂ Phi Psi hPhi hPsi Γ hΓ => ?_⟩
  have hsub := scaleRectangles_subset_gridRectangles D Γ
  have hcoup := scaleRectangles_coupled D hd hPhi hPsi hΓ
  obtain ⟨hend, hstr, hsp⟩ := h₁ w hw hchar D _ hsub hcoup
  have hC₁ : ENNReal.ofReal C₁ ≤ ENNReal.ofReal (max C₁ C₂) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hC₂ : ENNReal.ofReal C₂ ≤ ENNReal.ofReal (max C₁ C₂) :=
    ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hc₁' : ENNReal.ofReal (min c₁ c₂) ≤ ENNReal.ofReal c₁ :=
    ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hc₂' : ENNReal.ofReal (min c₁ c₂) ≤ ENNReal.ofReal c₂ :=
    ENNReal.ofReal_le_ofReal (min_le_right _ _)
  refine ⟨fun f hf lam hlam => (hend f hf lam hlam).trans (mul_le_mul' hC₁ le_rfl),
    fun p hp1 hp2 f hf => ?_, fun eta G hGE heta hsp' => ?_, fun G hGE hov => ?_⟩
  · refine (hstr p hp1 hp2 f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (div_pos (by linarith) (by linarith)).le _)
  · refine le_trans ?_ ((hsp eta G hGE heta hsp').trans (mul_le_mul' hC₁ le_rfl))
    exact lintegral_mono fun x => exp_monotone_ennreal (mul_le_mul' hc₁' le_rfl)
  · refine le_trans ?_ ((h₂ w hw hchar D _ hsub hcoup G hGE hov).trans (mul_le_mul' hC₂ le_rfl))
    exact lintegral_mono fun x => exp_monotone_ennreal (mul_le_mul' hc₂' le_rfl)

end

end Zygmund.DyadicFamilies.Soria
