module

public import Zygmund.DependentSides.CoupledAndSeveralSideStatements
import Zygmund.DependentSides.MonomialSides.UniformWeightBounds
import Zygmund.FixedFamily.SparseOverlap.OpenFamilies
import Zygmund.MaximalEstimates.GraphFamilies.FullProductEstimates
import Zygmund.DependentSides.LowerBounds.Statement
import Zygmund.Continuous.Slicing.SlicingUpper
import Zygmund.DependentSides.IndependentFactors.Exponents
import Zygmund.DyadicFamilies.Estimates.FixedOverlapAndVolumeOne

namespace Zygmund.DyadicFamilies.HalfOpen.MeasureComparison

/-- Sparse bounds on the open families of the continuous estimates for monotone maps and dependent sides and the sharp Lebesgue powers. -/
public theorem sparseOverlapForContinuousFamilies : SparseApplications := by
  -- Natural-exponent strong bounds as `FullStrongEstimate` with real exponent `(k : ℝ)`.
  have fullStrongEstimate_of_natPow : ∀ {m : ℕ} {d : Fin m → ℕ}
      {μ : MeasureTheory.Measure (Zygmund.RectangleGeometry.Point d)}
      {E : Set (Zygmund.RectangleGeometry.Rectangle d)} {C : ℝ} {k : ℕ},
      (∀ p : ℝ, 1 < p →
        Zygmund.DyadicFamilies.FixedFamily.StrongBound μ
          Zygmund.DyadicFamilies.Continuous.openRectangle E p (C * (p / (p - 1)) ^ k)) →
      Exhaustion.StrongRange.FullStrongEstimate μ
        Zygmund.DyadicFamilies.Continuous.openRectangle E (k : ℝ) C := by
    intro m d μ E C k h p hp
    rw [Real.rpow_natCast]
    exact h p hp
  -- Strong-to-sparse duality (`StrongToSparseOpen`): a uniform weighted strong
  -- bound with power `β > 0` yields `SparseUpper` after enlarging the constant to `max C₀ 1 > 0`.
  have sparseUpper_of_fullStrong : ∀ {m : ℕ} {d : Fin m → ℕ}
      {families : Set (Set (Zygmund.RectangleGeometry.Rectangle d))} {β : ℝ},
      0 < β →
      (∀ s A : ℝ, 1 < s → ∃ C₀ : ℝ,
        ∀ E ∈ families, ∀ w : Zygmund.RectangleGeometry.Point d → ℝ,
          Zygmund.Weighted.IsWeight w →
          Zygmund.Weighted.rectangularCharacteristic s w ≤ ENNReal.ofReal A →
            Exhaustion.StrongRange.FullStrongEstimate (Zygmund.Weighted.weightedMeasure w)
              Zygmund.DyadicFamilies.Continuous.openRectangle E β C₀) →
      SparseUpper d families β := by
    intro m d families β hβ hstrong s A hs
    obtain ⟨C₀, hC₀⟩ := hstrong s A hs
    set B : ℝ := max C₀ 1
    have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_right C₀ 1)
    refine ⟨1 / 2 * (Real.exp 1 * B) ^ (-1 / β), Real.exp 1 + 1,
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos 1) hB) _),
      add_pos (Real.exp_pos 1) one_pos, ?_⟩
    intro E hE w hw hA G hGE η hη hη1 hsp
    exact Exhaustion.Applications.openSparseDeductions.1 m d
      (Zygmund.Weighted.weightedMeasure w)
      (Zygmund.DyadicFamilies.HalfOpen.isLocallyFiniteMeasure_weightedMeasure hw)
      E β B hβ hB
      (Exhaustion.FixedFamily.fullStrongEstimate_const_mono (le_max_left C₀ 1) (hC₀ E hE w hw hA))
      G hGE η hη hη1 hsp
  -- Sparse-to-strong duality for Lebesgue measure (`SparseToStrongOpenVolume`):
  -- the full maximal `L²` bound discharges the halo condition on every `𝓡(S)` with positive
  -- sides, so any finite `1/2`-sparse exponential power `1 / γ` (`γ < k`) contradicts `c₀ (p')^k`.
  have sparseLower_scaleRectangles_nat : ∀ {m : ℕ}, 1 ≤ m → ∀ {d : Fin m → ℕ},
      (∀ i, 0 < d i) → ∀ {S : Set (Fin m → ℝ)}, (∀ s ∈ S, ∀ i, 0 < s i) →
      ∀ {k : ℕ} {c₀ : ℝ}, 0 < c₀ →
      (∀ p : ℝ, 1 < p → p ≤ 2 →
        Zygmund.DyadicFamilies.Continuous.NormLowerBound MeasureTheory.volume
          Zygmund.DyadicFamilies.Continuous.openRectangle
          (Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) S) p
          (c₀ * (p / (p - 1)) ^ k)) →
      SparseLower (Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) S) k := by
    intro m hm d hd S hpos k c₀ hc₀ hlow γ c C hγ hγk hc hC hexp
    have hEF : Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) S ⊆
        Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) {s | ∀ i, 0 < s i} :=
      fun _ ⟨s, hs, hR⟩ => ⟨s, hpos s hs, hR⟩
    obtain ⟨_, _, _, _, hconv⟩ := Exhaustion.Applications.openSparseDeductions.2 m hm d hd
    obtain ⟨B, _, hfull⟩ := hconv γ c C hγ hc hC
    have hstrong : Zygmund.DyadicFamilies.Continuous.StrongBound MeasureTheory.volume
        Zygmund.DyadicFamilies.Continuous.openRectangle
        (Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) S) γ B :=
      (Zygmund.DyadicFamilies.Continuous.strongBound_iff_strongEstimate _ _ _ _ _).2
        (Exhaustion.FixedFamily.strongEstimate_of_fullStrongEstimate (hfull _ hEF hexp))
    exact not_lt_of_ge
      (Zygmund.DyadicFamilies.Continuous.le_of_strongBound_of_normLowerBound hc₀ hstrong
        (fun p hp1 hp2 => normLowerBound_natCast (hlow p hp1 hp2))) hγk
  -- Positivity of side-length tuples when adjoining an independent side or using `uncoupledScales`.
  have adjoinFreeSide_pos : ∀ {m : ℕ} {S : Set (Fin m → ℝ)},
      (∀ u ∈ S, ∀ i, 0 < u i) → ∀ s ∈ adjoinFreeSide S, ∀ i, 0 < s i := by
    intro m S hS s hs i
    induction i using Fin.lastCases with
    | last => exact hs.2
    | cast j => exact hS (Fin.init s) hs.1 j
  have uncoupledScales_pos : ∀ φ ψ : PositivePairMap,
      ∀ s ∈ uncoupledScales φ ψ, ∀ i, 0 < s i := by
    rintro φ ψ _ ⟨st, rfl⟩ i
    fin_cases i
    · exact st.1.property
    · exact st.2.property
    · exact (φ st).property
    · exact (ψ st).property
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the four-parameter successive monotone bounds: coupled four-factor Soria families, `β = 2`.
    intro d hd
    refine ⟨?_, ?_⟩
    · refine sparseUpper_of_fullStrong (by norm_num) fun s A hs => ?_
      obtain ⟨C₀, hC₀⟩ := nonlinearSoriaAllExponents d hd s A hs
      refine ⟨C₀, ?_⟩
      rintro E ⟨φ, χ, hφ, hχ, rfl⟩ w hw hA
      simpa using fullStrongEstimate_of_natPow (hC₀ φ χ hφ hχ w hw hA).1
    · obtain ⟨c₀, hc₀, hlow⟩ := Zygmund.DyadicFamilies.Continuous.nonlinearSoriaStrongLower d hd
      rintro E ⟨φ, χ, -, -, rfl⟩
      simpa using sparseLower_scaleRectangles_nat (by omega) hd
        Zygmund.DyadicFamilies.Continuous.soriaScales_pos hc₀ (hlow φ χ)
  · -- the continuous estimates with an independent side: coupled Soria families with an adjoined fifth free side, `β = 3`.
    intro d hd
    refine ⟨?_, ?_⟩
    · refine sparseUpper_of_fullStrong (by norm_num) fun s A hs => ?_
      obtain ⟨C₀, hC₀⟩ := _root_.Zygmund.DyadicFamilies.HalfOpen.MonomialSides.sideApplications.2.1 d hd s A hs
      refine ⟨C₀, ?_⟩
      rintro E ⟨φ, χ, hφ, hχ, rfl⟩ w hw hA
      simpa using fullStrongEstimate_of_natPow (hC₀ φ χ hφ hχ w hw hA)
    · obtain ⟨c₀, hc₀, hlow⟩ := _root_.Zygmund.DyadicFamilies.HalfOpen.DependentSideLowerBounds.freeScaleLowerApplications.2.2.2 (∑ i, d i)
      rintro E ⟨φ, χ, hφ, hχ, rfl⟩
      simpa using sparseLower_scaleRectangles_nat (by omega) hd
        (adjoinFreeSide_pos Zygmund.DyadicFamilies.Continuous.soriaScales_pos) hc₀
        (fun p hp1 _ => hlow d hd rfl φ χ hφ hχ p hp1)
  · -- the monomial family estimates: open real-exponent monomial families with `1 ≤ k < m` free sides, `β = k`.
    intro m d hd k hk1 hkm
    obtain ⟨hUp, ⟨c₀, hc₀, hLow⟩, -⟩ :=
      _root_.Zygmund.DyadicFamilies.HalfOpen.MonomialSides.sideApplications.2.2.2.2.1 m d hd k hk1 hkm
    refine ⟨?_, ?_⟩
    · have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
      refine sparseUpper_of_fullStrong hk0 fun s A hs => ?_
      obtain ⟨C₀, hC₀⟩ := hUp s A hs
      refine ⟨C₀, ?_⟩
      rintro E ⟨a, rfl⟩ w hw hA
      exact fullStrongEstimate_of_natPow (hC₀ a w hw hA)
    · rintro E ⟨a, rfl⟩
      exact sparseLower_scaleRectangles_nat (by omega) hd
        (Zygmund.DyadicFamilies.Continuous.monomialScales_pos a) hc₀
        (fun p hp1 _ => hLow a p hp1)
  · -- the continuous estimates for separately monotone maps: open Zygmund families `𝓡_φ` for separately monotone `φ`, `β = n`.
    intro n hn d hd
    refine ⟨?_, ?_⟩
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
      refine sparseUpper_of_fullStrong hn0 fun s A hs => ?_
      obtain ⟨C₀, hC₀⟩ := zygmundStrong n hn d hd s A hs
      refine ⟨C₀, ?_⟩
      rintro E ⟨φ, hφ, rfl⟩ w hw hA
      exact fullStrongEstimate_of_natPow (hC₀ φ hφ w hw hA)
    · obtain ⟨c₀, hc₀, hlow⟩ :=
        Zygmund.DyadicFamilies.Continuous.continuousZygmundStrongLower n (by omega) d hd
      rintro E ⟨φ, -, rfl⟩
      rw [← Zygmund.DyadicFamilies.Continuous.scaleRectangles_graphScales]
      refine sparseLower_scaleRectangles_nat (by omega) hd
        (Zygmund.DyadicFamilies.Continuous.graphScales_pos φ) hc₀ fun p hp1 hp2 => ?_
      rw [Zygmund.DyadicFamilies.Continuous.scaleRectangles_graphScales]
      exact hlow φ p hp1 hp2
  · -- the example with two dependent sides sharing a free side (four factors): uncoupled dependent sides and Soria's pair, `β = 3`.
    intro d hd
    refine ⟨?_, ?_⟩
    · refine sparseUpper_of_fullStrong (by norm_num) fun s A hs => ?_
      obtain ⟨C₀, hC₀⟩ := Uncoupled.uncoupledSoriaUpper d hd s A hs
      refine ⟨C₀, ?_⟩
      rintro E ⟨φ, ψ, hφ, hψ, rfl⟩ w hw hA
      exact (hC₀ φ ψ hφ hψ w hw hA).2
    · obtain ⟨c₀, hc₀, hlow⟩ := Uncoupled.uncoupledSoria.2.2.2.2.1.1 d hd
      simpa using sparseLower_scaleRectangles_nat (by omega) hd
        (uncoupledScales_pos Uncoupled.soriaPhi Uncoupled.soriaPsi) hc₀ hlow
  · -- the example with two dependent sides sharing a free side (five factors): uncoupled dependent sides with a fifth free side, `β = 4`.
    intro d hd
    refine ⟨?_, ?_⟩
    · refine sparseUpper_of_fullStrong (by norm_num) fun s A hs => ?_
      obtain ⟨C₀, hC₀⟩ := Uncoupled.uncoupledSoriaFreeUpper d hd s A hs
      refine ⟨C₀, ?_⟩
      rintro E ⟨φ, ψ, hφ, hψ, rfl⟩ w hw hA
      exact (hC₀ φ ψ hφ hψ w hw hA).2
    · obtain ⟨c₀, hc₀, hlow⟩ := Uncoupled.uncoupledSoria.2.2.2.2.1.2.1 d hd
      simpa using sparseLower_scaleRectangles_nat (by omega) hd
        (adjoinFreeSide_pos (uncoupledScales_pos Uncoupled.soriaPhi Uncoupled.soriaPsi)) hc₀ hlow
  · -- the continuous endpoint under the slice-weight hypothesis: singleton-sign graphs under slice `A_s` and family doubling, `β = n`.
    intro n hn N s A Dc hs
    obtain ⟨_, C₂, hC₂⟩ := Continuous.SlicingUpper.continuousSlicing_both n hn N s A Dc hs
    set B : ℝ := max C₂ 1
    have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_right C₂ 1)
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    refine ⟨1 / 2 * (Real.exp 1 * B) ^ (-1 / (n : ℝ)), Real.exp 1 + 1,
      mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos 1) hB) _),
      add_pos (Real.exp_pos 1) one_pos, ?_⟩
    intro d hd hsum φ j hj w hw hslice hD G hG η hη hη1 hsp
    exact Exhaustion.Applications.openSparseDeductions.1 (n + 1) d
      (Zygmund.Weighted.weightedMeasure w)
      (Zygmund.DyadicFamilies.HalfOpen.isLocallyFiniteMeasure_weightedMeasure hw)
      (Zygmund.RectangleGeometry.zygmundRectangles d φ) (n : ℝ) B hn0 hB
      (Exhaustion.FixedFamily.fullStrongEstimate_const_mono (le_max_left C₂ 1)
        (hC₂ d hd hsum φ j hj w hw hslice hD).2)
      G hG η hη hη1 hsp

end Zygmund.DyadicFamilies.HalfOpen.MeasureComparison
