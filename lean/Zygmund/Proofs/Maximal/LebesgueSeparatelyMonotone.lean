module

public import Zygmund.Specification.Main.Monotone
import Zygmund.MaximalEstimates.SeparatelyMonotone
import Zygmund.Continuous.OneDependentSide
import Mathlib.Tactic

/-! # Lebesgue estimates for separately monotone side-length maps -/

namespace Zygmund.Proofs.FamilyEstimates

open Zygmund.Specification MeasureTheory Filter
open scoped BigOperators Classical ENNReal

/-- The continuous separately monotone bounds and sharpness clauses of the Zygmund estimates for separately monotone maps. -/
public theorem continuousMonotone :
    Zygmund.Specification.LebesgueSeparatelyMonotoneMaximalBounds := by
  classical
  -- The two representations of the graph family `𝓡_φ` agree.
  have hzr : ∀ {n : ℕ} (d : Fin (n + 1) → ℕ) (φ : Zygmund.Specification.SideLengthMap n),
      Zygmund.Specification.zygmundRectangles d φ = Zygmund.RectangleGeometry.zygmundRectangles d φ := by
    intro n d φ
    ext R
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, hs⟩
      exact ⟨s, hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨_, ⟨s, rfl⟩, hs⟩
  -- Separate monotonicity prescribes the direction of monotonicity in each variable.
  have hsep : ∀ {n : ℕ} (φ : Zygmund.Specification.SideLengthMap n), Zygmund.Specification.SeparatelyMonotone φ →
      ∀ i, Zygmund.DyadicFamilies.Continuous.MonotoneIn φ i ∨
        Zygmund.DyadicFamilies.Continuous.AntitoneIn φ i :=
    fun φ hφ i => hφ i
  have hT := Zygmund.Sharpness.separatelyMonotoneMaximal
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Strong bound, for every a.e.-measurable `f`.
    intro n N hn
    obtain ⟨c, Cs, Ce, Ca, hc, hCs, hCe, hCa, hT'⟩ := hT n N hn
    refine ⟨Cs, hCs, fun d hd hN φ hφ => ?_⟩
    intro p hp f hf
    have hS := ((hT' d hd hN).1 φ (hsep φ hφ) p hp).1
    have hpos : 0 < Cs * (p / (p - 1)) ^ n :=
      mul_pos hCs (pow_pos (div_pos (by linarith) (by linarith)) _)
    rw [hzr d φ, Real.rpow_natCast]
    by_cases hmem : MemLp f (ENNReal.ofReal p) volume
    · exact hS f hmem
    · -- An a.e.-measurable function outside `Lᵖ` has infinite norm.
      have hinf : eLpNorm f (ENNReal.ofReal p) volume = ⊤ := by
        by_contra hne
        have hfin : eLpNorm f (ENNReal.ofReal p) volume < ⊤ := lt_top_iff_ne_top.mpr hne
        apply hmem
        exact hfin
      rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
      exact le_top
  · -- Strong norm lower bound.
    intro n N hn
    obtain ⟨c, Cs, Ce, Ca, hc, hCs, hCe, hCa, hT'⟩ := hT n N hn
    refine ⟨c, hc, fun d hd hN φ hφ p hp => ?_⟩
    rw [hzr d φ, Real.rpow_natCast]
    exact ((hT' d hd hN).1 φ (hsep φ hφ) p hp).2
  · -- Endpoint with a nondecreasing variable.
    intro n N hn
    obtain ⟨c, Cs, Ce, Ca, hc, hCs, hCe, hCa, hT'⟩ := hT n N hn
    refine ⟨Ce, hCe, fun d hd hN φ hφ hmono => ?_⟩
    obtain ⟨i, hi⟩ := hmono
    rw [hzr d φ]
    exact ((hT' d hd hN).2.1 φ (hsep φ hφ) ⟨i, hi⟩).1
  · -- Endpoint power lower bound with a nondecreasing variable.
    intro n hn d hd φ hφ hmono α B hα _ hE
    obtain ⟨i, hi⟩ := hmono
    obtain ⟨c, Cs, Ce, Ca, hc, hCs, hCe, hCa, hT'⟩ := hT n (∑ j, d j) hn
    rw [hzr d φ] at hE
    exact ((hT' d hd rfl).2.1 φ (hsep φ hφ) ⟨i, hi⟩).2 α B hα hE
  · -- Endpoint for the all-nonincreasing class.
    intro n N hn
    obtain ⟨c, Cs, Ce, Ca, hc, hCs, hCe, hCa, hT'⟩ := hT n N hn
    refine ⟨Ca, hCa, fun d hd hN φ hφ => ?_⟩
    rw [hzr d φ]
    exact (hT' d hd hN).2.2.1 φ (fun i => hφ i)
  · -- The volume-one map is nonincreasing in every variable.
    intro n hn d hd i
    obtain ⟨c, Cs, Ce, Ca, hc, hCs, hCe, hCa, hT'⟩ := hT n (∑ j, d j) hn
    exact (hT' d hd rfl).2.2.2.1 i
  · -- The volume-one family is the family of cube products of volume one.
    intro n hn d hd R
    obtain ⟨c, Cs, Ce, Ca, hc, hCs, hCe, hCa, hT'⟩ := hT n (∑ j, d j) hn
    rw [hzr d (Zygmund.Specification.volumeOnePhiReal d)]
    exact (hT' d hd rfl).2.2.2.2.1 R
  · -- The volume-one family requires `n` logarithms.
    intro n hn d hd α B hα _ hE
    obtain ⟨c, Cs, Ce, Ca, hc, hCs, hCe, hCa, hT'⟩ := hT n (∑ j, d j) hn
    rw [hzr d (Zygmund.Specification.volumeOnePhiReal d)] at hE
    exact (hT' d hd rfl).2.2.2.2.2 α B hα hE

end Zygmund.Proofs.FamilyEstimates
