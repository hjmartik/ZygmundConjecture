module

public import Zygmund.DependentSides.MonomialSides.Statement
import Zygmund.Slicing.Endpoint

open MeasureTheory
open Zygmund.RectangleGeometry Zygmund.Weighted
open scoped ENNReal BigOperators

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.MonomialSides

/-- An all-exponent strong bound and the endpoint bound under its stated hypothesis. -/
def upperEstimates {m : ℕ} {d : Fin m → ℕ} (μ : Measure (Point d))
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d))
    (k : ℕ) (endpoint : Prop) (C : ℝ) : Prop :=
  (∀ p : ℝ, 1 < p → FixedFamily.StrongBound μ S E p (C * (p / (p - 1)) ^ k)) ∧
    (endpoint → FixedFamily.EndpointEstimate μ S E ((k : ℝ) - 1) C)

private theorem enlarge {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)}
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)} {k : ℕ} {P : Prop}
    {a b C : ℝ} (ha : a ≤ C) (hb : b ≤ C)
    (hStrong : ∀ p : ℝ, 1 < p → FixedFamily.StrongBound μ S E p (a * (p / (p - 1)) ^ k))
    (hEnd : P → FixedFamily.EndpointEstimate μ S E ((k : ℝ) - 1) b) :
    upperEstimates μ S E k P C := by
  constructor
  · intro p hp f hf
    apply (hStrong p hp f hf).trans
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ha (pow_nonneg (div_nonneg (by linarith) (by linarith)) _))) _
  · intro h f hf t ht
    exact (hEnd h f hf t ht).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hb) _)

/-- Weighted upper estimates for continuous families with an independent side with the constant fixed by the total dimension
and rectangular weight data, uniformly over the block dimensions and both maps. -/
theorem soriaIndependentUniform (N : ℕ) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi → ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      upperEstimates (weightedMeasure w) _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
        (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (adjoinFreeSide (_root_.Zygmund.DyadicFamilies.Continuous.soriaScales phi chi)))
        3 True C := by
  apply Slicing.exists_uniform_of_dims
  · intro d C C' hCC' h phi chi hphi hchi w hw hA
    obtain ⟨hS, hE⟩ := h phi chi hphi hchi w hw hA
    exact enlarge hCC' hCC' hS hE
  · intro d hd
    obtain ⟨a, ha⟩ := sideApplications.2.1 d hd s A hs
    obtain ⟨b, hb⟩ := sideApplications.1 d hd s A hs
    exact ⟨max a b, fun phi chi hp hc w hw hA =>
      enlarge (le_max_left ..) (le_max_right ..) (ha phi chi hp hc w hw hA)
        (fun _ => by
          convert hb phi chi hp hc w hw hA using 1
          norm_num)⟩

/-- The real and integer conclusions of the monomial family estimates for one matrix size and block vector. -/
def monomialUpperAt {m : ℕ} (d : Fin m → ℕ) (k : ℕ) (s A C : ℝ) : Prop :=
  (∀ (a : Fin m → Fin m → ℝ) (w : Point d → ℝ), IsWeight w →
    rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    upperEstimates (weightedMeasure w) _root_.Zygmund.DyadicFamilies.Continuous.openRectangle
      (_root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (_root_.Zygmund.DyadicFamilies.Continuous.monomialScales k a)) k
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) C) ∧
  (∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)) (w : Point d → ℝ), IsWeight w →
    rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    upperEstimates (weightedMeasure w) rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D (integerMonomialTuples k a)) k
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) C)

private theorem monoMonomial {m : ℕ} {d : Fin m → ℕ} {k : ℕ} {s A C C' : ℝ}
    (hle : C ≤ C') (h : monomialUpperAt d k s A C) : monomialUpperAt d k s A C' :=
  ⟨fun a w hw hA => enlarge hle hle (h.1 a w hw hA).1 (h.1 a w hw hA).2,
    fun a D w hw hA => enlarge hle hle (h.2 a D w hw hA).1 (h.2 a D w hw hA).2⟩

/-- Both weighted estimates of the monomial family estimates, uniform also over the number of free sides. -/
theorem monomialUniform (m N : ℕ) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ k : ℕ, 1 ≤ k → k < m → monomialUpperAt d k s A C := by
  apply Slicing.exists_uniform_of_dims
  · intro d C C' hle h k hk hkm
    exact monoMonomial hle (h k hk hkm)
  · intro d hd
    have h : ∀ k : Fin m, ∃ C, 1 ≤ k.val → monomialUpperAt d k s A C := by
      intro k
      by_cases hk : 1 ≤ k.val
      · obtain ⟨hRS, _, hRE, _⟩ := sideApplications.2.2.2.2.1 m d hd k hk k.isLt
        obtain ⟨r, hr⟩ := hRS s A hs
        obtain ⟨e, he⟩ := hRE s A hs
        obtain ⟨z, hz⟩ := (sideApplications.2.2.2.2.2.2.2 m d hd k hk k.isLt).1 s A hs
        obtain ⟨v, hv⟩ := sideApplications.2.2.2.2.2.2.1 m d hd k hk k.isLt s A hs
        refine ⟨max (max r e) (max z v), fun _ => ⟨?_, ?_⟩⟩
        · intro a w hw hA
          exact enlarge ((le_max_left ..).trans (le_max_left ..))
            ((le_max_right ..).trans (le_max_left ..)) (hr a w hw hA) (fun h0 => he a h0 w hw hA)
        · intro a D w hw hA
          exact enlarge ((le_max_left ..).trans (le_max_right ..))
            ((le_max_right ..).trans (le_max_right ..)) (hz a D w hw hA) (fun h0 => hv a D h0 w hw hA)
      · exact ⟨0, fun h' => False.elim (hk h')⟩
    classical
    choose c hc using h
    refine ⟨∑ j, max (c j) 0, fun k hk hkm => ?_⟩
    let j : Fin m := ⟨k, hkm⟩
    exact monoMonomial ((le_max_left (c j) 0).trans
      (Finset.single_le_sum (f := fun l => max (c l) 0) (fun _ _ => le_max_right ..) (Finset.mem_univ j)))
      (hc j hk)

end Zygmund.DyadicFamilies.HalfOpen.MonomialSides
