module

public import Zygmund.Counting.FiniteFamilies.Maximal
public import Zygmund.FixedFamily.Forward
public import Zygmund.Endpoint.SparseOverlap

/-! # The fixed-family implication for dyadic label counts -/

@[expose] public section

namespace Zygmund.DyadicFamilies.LabelCounting

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted
open scoped ENNReal

/-- Apply the fixed-family estimate to the countable family of half-open grid rectangles. -/
theorem gridOverlapImpliesStrong {m : ℕ} (d : Fin m → ℕ) : GridOverlapImpliesStrong d := by
  classical
  intro β hβ L
  obtain ⟨C, hC⟩ := FixedFamily.fixedOverlapStrong β L hβ
  refine ⟨C, ?_⟩
  intro μ D E hED hfinite hL B hB hmom p hp hp₂
  rcases hB.eq_or_lt with hzero | hpos
  · subst B
    -- A singleton is half-sparse. With moment constant zero every rectangle is null.
    have hnull (R : Rectangle d) (hR : R ∈ E) : μ (rectangle R) = 0 := by
      have hs : MeasureSparse μ (1/2) (↑({R} : Finset _) : Set _) := by
        refine ⟨rectangle, fun I _ => ⟨(measurableSet_rectangle I).nullMeasurableSet,
          Set.Subset.rfl, ?_⟩, ?_⟩
        · exact mul_le_of_le_one_left' (by norm_num)
        · simp
      have h := hmom {R} (by simpa) hs 2 le_rfl
      have he : overlap (↑({R} : Finset _) : Set _) =
          (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext x
        rw [Zygmund.Endpoint.overlap_finset]
        simp
      rw [he, eLpNorm_indicator_const (measurableSet_rectangle R).nullMeasurableSet
        (by norm_num) ENNReal.ofReal_ne_top] at h
      by_contra hne
      have hpos' : 0 < μ (rectangle R) ^ ((ENNReal.ofReal 2).toReal)⁻¹ :=
        ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hne) (by positivity)
      simpa using (not_lt_of_ge h (by simpa using hpos'))
    intro f _
    have hM : measureMaximal μ E f = 0 := by
      funext x
      apply le_antisymm _ bot_le
      exact iSup_le fun R => iSup_le fun hR => iSup_le fun _ =>
        (measureAverage_of_measure_eq_zero (hnull R hR) _).le
    simp [hM]
  · have hloc : IsLocallyFiniteMeasure μ :=
      ⟨fun x => ⟨rectangle (centredCube x), rectangle_centredCube_mem_nhds x,
        (hfinite _).lt_top⟩⟩
    apply hC m d μ rectangle E B hpos hloc (fun R _ => ⟨measurableSet_rectangle R, hfinite R⟩)
      (FixedFamily.finiteExhaustion_of_countable ((gridRectangles_countable D).mono hED)) hL
      _ p hp hp₂
    intro G hG hfin hs q hq
    change eLpNorm (overlap G) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (B * q ^ β) * μ (shadow G) ^ (1 / q)
    simpa only [Set.Finite.coe_toFinset] using
      hmom hfin.toFinset (by simpa using hG) (by rw [Set.Finite.coe_toFinset]; exact hs) q hq

/-- The distinct-label count gives the strong estimate. -/
theorem labelCountStrong {m : ℕ} (d : Fin m → ℕ) : LabelCountStrong d :=
  labelCountStrong_of_fixedOverlapStrong (gridOverlapImpliesStrong d)

/-- The distinct-label count gives exponential integrability for sparse subfamilies. -/
theorem labelCountExponential {m : ℕ} (d : Fin m → ℕ) : LabelCountExponential d :=
  labelCountExponential_of_fixedOverlapStrong (gridOverlapImpliesStrong d)

end Zygmund.DyadicFamilies.LabelCounting
