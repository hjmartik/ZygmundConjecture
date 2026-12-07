module

public import Zygmund.Measures.Uniform.WeightedMaximalStatements
public import Zygmund.Measures.Weighted
public import Zygmund.Slicing.Endpoint

namespace Zygmund.DyadicFamilies.HalfOpen.Measures

/-- Uniform comparison with the Lebesgue maximal operator on the same rectangle family. -/
public theorem uniformWeightedComparison : UniformWeightedComparison := by
  intro m N hm s hs A
  obtain ⟨C, hC⟩ := Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims (k := m) N
    (h := fun d hd => weightedComparison m hm d hd s hs A)
    (hmono := fun _ _ _ hCC' h w hw hA D G hG p hp f hf =>
      (h w hw hA D G hG p hp f hf).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCC') le_rfl))
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun d hd hsum w hw hA D G hG p hp f hf => ?_⟩
  exact (hC d hd hsum w hw hA D G hG p hp f hf).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left C 1)) le_rfl)

end Zygmund.DyadicFamilies.HalfOpen.Measures
