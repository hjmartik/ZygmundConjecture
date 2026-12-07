module

public import Zygmund.Endpoint.EndpointExhaustion
public import Zygmund.Endpoint.Specification.RectangleAndWeightIdentities

/-!
# Boundary conventions for absolutely continuous measures

For `dμ = w dx`, the choice of boundary convention for rectangles makes no difference
(dyadic slicing, after the definition of `M_{R_φ, μ}`). The boundary of a rectangle is
Lebesgue-null, so for `μ ≪ dx` the `[lower, upper)` rectangle `rectangleIco R`, the
`(lower, upper]` rectangle `rectangle R` and the open rectangle `interior (rectangle R)`
agree up to a `μ`-null set. Hence their `μ`-measures and `μ`-averages agree, and for a
countable family the two level sets `{M_{G,μ} f > λ}` differ by a `μ`-null set. In particular
a weighted endpoint estimate for the `(lower, upper]` rectangles of a countable family gives
the same estimate for its `[lower, upper)` rectangles.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

section Rectangles

variable {m : ℕ} {d : Fin m → ℕ}

/-- `rectangleIco R` is the coordinate product of half-open intervals `[lower, upper)`. -/
theorem rectangleIco_eq_pi (R : Rectangle d) :
    rectangleIco R = univ.pi fun k => Ico (lowerCoord R k) (upperCoord R k) := by
  ext x
  simp only [rectangleIco, mem_ofPred_eq, mem_pi, mem_univ, true_implies, mem_Ico,
    lowerCoord, upperCoord]
  constructor
  · intro h k
    simpa using h (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2
  · intro h i j
    have := h (finSigmaFinEquiv ⟨i, j⟩)
    rw [Equiv.symm_apply_apply] at this
    exact this

/-- The `[lower, upper)` and `(lower, upper]` rectangles agree up to a Lebesgue-null set,
hence up to a `μ`-null set for every `μ ≪ dx`. -/
theorem rectangleIco_ae_eq_rectangle {μ : Measure (Point d)} (hμ : μ ≪ volume)
    (R : Rectangle d) : rectangleIco R =ᵐ[μ] rectangle R := by
  have h : rectangleIco R =ᵐ[(volume : Measure (Point d))] rectangle R := by
    rw [rectangleIco_eq_pi, rectangle_eq_pi, volume_pi]
    exact Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm
  exact h.filter_mono hμ.ae_le

/-- The open and the `(lower, upper]` rectangles agree up to a `μ`-null set for `μ ≪ dx`. -/
theorem interior_rectangle_ae_eq_rectangle {μ : Measure (Point d)} (hμ : μ ≪ volume)
    (R : Rectangle d) : interior (rectangle R) =ᵐ[μ] rectangle R := by
  have h : interior (rectangle R) =ᵐ[(volume : Measure (Point d))] rectangle R := by
    rw [interior_rectangle, rectangle_eq_pi, volume_pi]
    exact Measure.univ_pi_Ioo_ae_eq_Icc.trans Measure.univ_pi_Ioc_ae_eq_Icc.symm
  exact h.filter_mono hμ.ae_le

theorem measure_rectangleIco {μ : Measure (Point d)} (hμ : μ ≪ volume) (R : Rectangle d) :
    μ (rectangleIco R) = μ (rectangle R) :=
  measure_congr (rectangleIco_ae_eq_rectangle hμ R)

theorem setLIntegral_rectangleIco {μ : Measure (Point d)} (hμ : μ ≪ volume) (R : Rectangle d)
    (g : Point d → ℝ≥0∞) :
    ∫⁻ y in rectangleIco R, g y ∂μ = ∫⁻ y in rectangle R, g y ∂μ := by
  rw [Measure.restrict_congr_set (rectangleIco_ae_eq_rectangle hμ R)]

/-- The `μ`-averages over `rectangleIco R` and `rectangle R` agree for `μ ≪ dx`. -/
theorem average_rectangleIco {μ : Measure (Point d)} (hμ : μ ≪ volume) (R : Rectangle d)
    (f : Point d → ℝ) :
    (∫⁻ y in rectangleIco R, ENNReal.ofReal |f y| ∂μ) / μ (rectangleIco R) =
      (∫⁻ y in rectangle R, ENNReal.ofReal |f y| ∂μ) / μ (rectangle R) := by
  rw [setLIntegral_rectangleIco hμ, measure_rectangleIco hμ]

/-- For a countable family and `μ ≪ dx`, the level sets of the maximal functions over the
`[lower, upper)` and the `(lower, upper]` rectangles agree up to a `μ`-null set: both are
unions over the same rectangles, and the two unions differ by a subset of the countable union
of the null boundary differences. -/
theorem setAverageMaximal_levelSet_Ico_ae_eq {μ : Measure (Point d)} (hμ : μ ≪ volume)
    {G : Set (Rectangle d)} (hG : G.Countable) (f : Point d → ℝ) (lam : ℝ) :
    {x | ENNReal.ofReal lam < setAverageMaximal μ rectangleIco G f x} =ᵐ[μ]
      {x | ENNReal.ofReal lam < setAverageMaximal μ rectangle G f x} := by
  rw [setAverageMaximal_levelSet, setAverageMaximal_levelSet]
  simp only [average_rectangleIco hμ]
  refine Filter.EventuallyEqSet.countable_bUnion ?_ fun R _ => rectangleIco_ae_eq_rectangle hμ R
  exact hG.mono fun R hR => hR.1

end Rectangles

/-- A weighted endpoint estimate for the `(lower, upper]` rectangles of a countable family
gives the same estimate, with the same constant, for its `[lower, upper)` rectangles, when
`μ ≪ dx`. -/
theorem logEndpointBound_Ico_of_Ioc {n : ℕ} {d : Fin (n + 1) → ℕ} {μ : Measure (Point d)}
    (hμ : μ ≪ volume) {G : Set (Rectangle d)} (hG : G.Countable) {C : ℝ}
    (h : LogEndpointBound μ rectangle G C) : LogEndpointBound μ rectangleIco G C := by
  intro f hf lam hlam
  rw [measure_congr (setAverageMaximal_levelSet_Ico_ae_eq hμ hG f lam)]
  exact h f hf lam hlam

end Zygmund.Endpoint
