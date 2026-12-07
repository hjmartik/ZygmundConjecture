module

public import Zygmund.FixedFamily.HalfOpen.Moments

/-!
# From the strong bound to sparse overlap, with explicit constants

Strong maximal bounds imply sparse overlap estimates. The moment
bound `‖η h_G‖_{L^q(μ)} ≤ B q^β μ(sh G)^{1/q}`, `q ≥ 2`, is the duality argument
`fixedStrongOverlap` of `Zygmund.FixedFamily.Forward`. The exponential bound
applies the moments and exponential integrability (1), in the form `lintegral_exp_le_of_eLpNorm_le_sharp`, to
`H = η h_G` with `μ` restricted to the shadow `sh G`: the overlap of a finite family is
measurable, and its `L^q` norm on the shadow is at most its `L^q(μ)` norm.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.DyadicFamilies.FixedFamily

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

noncomputable section

/-- **Strong bound to sparse overlap** (the passage from strong L^p to sparse overlap), with
`c = ½ (eB)^{-1/β}` and the factor `e + 1` in the exponential bound. -/
theorem fixedStrongOverlapSharp : FixedStrongOverlapSharp := by
  intro β B hβ hB m d μ S E hloc hE hexh hstrong eta heta heta1
  -- The moments: duality against the strong bound.
  have hmom : SparseMomentEstimate μ S E eta β B :=
    fixedStrongOverlap β B hβ m d μ S E hloc hE hexh hstrong eta heta heta1
  refine ⟨hmom, fun G hGE hG hsp => ?_⟩
  -- Exponential integrability: the moments and exponential integrability (1) for `H = η h_G` on `sh G`.
  have hSG : ∀ R ∈ G, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤ := fun R hR => hE R (hGE hR)
  have hH : Measurable fun x => ENNReal.ofReal eta * setOverlap S G x :=
    (measurable_setOverlap hG fun R hR => (hSG R hR).1).const_mul _
  have huniv : (μ.restrict (setShadow S G)) univ = μ (setShadow S G) :=
    Measure.restrict_apply_univ _
  have : IsFiniteMeasure (μ.restrict (setShadow S G)) :=
    ⟨by rw [huniv]; exact measure_setShadow_lt_top hG fun R hR => (hSG R hR).2⟩
  have h := lintegral_exp_le_of_eLpNorm_le_sharp (ν := μ.restrict (setShadow S G)) hH hβ hB
    fun q hq => by
      rw [huniv]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hmom G hGE hG hsp q hq)
  rw [huniv] at h
  exact h

end

end Zygmund.DyadicFamilies.FixedFamily
