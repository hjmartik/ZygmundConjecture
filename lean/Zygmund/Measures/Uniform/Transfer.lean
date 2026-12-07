module

public import Zygmund.Measures.Uniform.WeightedMaximalStatements
public import Zygmund.Measures.Weighted
public import Zygmund.Slicing.Endpoint

namespace Zygmund.DyadicFamilies.HalfOpen.Measures

/-- Uniform change of measure on the same dyadic rectangle family, with real power β ≥ 0. -/
public theorem uniformWeightedTransfer : UniformWeightedTransfer := by
  intro m N hm s hs A C₀ β hβ
  let P : (Fin m → ℕ) → ℝ → Prop := fun d C =>
    ∀ (D : ∀ i, Zygmund.RectangleGeometry.CubeGrid (d i))
      (G : Set (Zygmund.RectangleGeometry.Rectangle d)),
      G ⊆ Zygmund.RectangleGeometry.gridRectangles D →
      (∀ p : ℝ, 1 < p → p ≤ 2 →
        Zygmund.Weighted.MaximalBound MeasureTheory.volume G p
          (C₀ * (p / (p - 1)) ^ β)) →
      ∀ w : Zygmund.RectangleGeometry.Point d → ℝ,
        Zygmund.Weighted.IsWeight w →
        Zygmund.Weighted.rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ p : ℝ, 1 < p →
          Zygmund.Weighted.MaximalBound (Zygmund.Weighted.weightedMeasure w) G p
            (C * (p / (p - 1)) ^ β)
  have hmono : ∀ d C C', C ≤ C' → P d C → P d C' := by
    intro d C C' hCC' h D G hG hunw w hw hA p hp f hf
    have hpdiv : 0 ≤ p / (p - 1) := div_nonneg (by linarith) (by linarith)
    have hmul : C * (p / (p - 1)) ^ β ≤ C' * (p / (p - 1)) ^ β :=
      mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg hpdiv β)
    exact (h D G hG hunw w hw hA p hp f hf).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hmul) le_rfl)
  obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims N P hmono
    (fun d hd => weightedTransfer m hm d hd s hs A C₀ β hβ)
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun d hd hsum =>
    hmono d C (max C 1) (le_max_left C 1) (hC d hd hsum)⟩

end Zygmund.DyadicFamilies.HalfOpen.Measures
