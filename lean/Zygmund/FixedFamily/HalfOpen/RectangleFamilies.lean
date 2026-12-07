module

public import Zygmund.FixedFamily.HalfOpen.EndpointStrong
public import Zygmund.FixedFamily.HalfOpen.SparseMoments
public import Zygmund.FixedFamily.HalfOpen.StrongConverse
public import Zygmund.FixedFamily.HalfOpen.EndpointConverse

/-! # The fixed-family estimates for countable families of half-open rectangles and families of open rectangles -/

open MeasureTheory Set
open scoped ENNReal

public section
namespace Zygmund.DyadicFamilies.FixedFamily

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

/-- A countable family of half-open rectangles may contain rectangles from different grids.
For open rectangles, Lindelöf gives a countable cover. -/
def CountableOrOpenRectangles {m : ℕ} {d : Fin m → ℕ}
    (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)) : Prop :=
  (S = rectangleIco ∧ E.Countable) ∨ S = fun R => interior (rectangle R)

/-- The geometric and exhaustion assumptions used by the fixed-family proofs. -/
theorem CountableOrOpenRectangles.measureData {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}
    (h : CountableOrOpenRectangles S E) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ] :
    (∀ R ∈ E, MeasurableSet (S R) ∧ μ (S R) ≠ ⊤) ∧ FiniteExhaustion μ S E := by
  rcases h with ⟨rfl, hc⟩ | rfl
  · exact ⟨fun R _ => ⟨measurableSet_rectangleIco R,
      ((measure_mono (rectangleIco_subset_Icc R)).trans_lt isCompact_Icc.measure_lt_top).ne⟩,
      finiteExhaustion_of_countable hc⟩
  · exact ⟨fun R _ => ⟨isOpen_interior.measurableSet,
      ((measure_mono (interior_subset.trans (rectangle_subset_Icc R))).trans_lt
        isCompact_Icc.measure_lt_top).ne⟩, finiteExhaustion_of_isOpen fun _ _ => isOpen_interior⟩

/-- The passage from the endpoint to strong L^p for the two rectangle families, uniformly in the family and measure. -/
theorem endpointStrongPower_rectangles {α : ℝ} (hα : 0 ≤ α) :
    ∃ Cα : ℝ, ∀ (A : ℝ), 0 ≤ A → ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d))
      [IsLocallyFiniteMeasure μ] (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
      CountableOrOpenRectangles S E → EndpointEstimate μ S E α A →
      ∀ p : ℝ, 1 < p → p ≤ 2 →
      StrongBound μ S E p (Cα * A ^ (1 / p) * (p / (p - 1)) ^ (α + 1)) := by
  obtain ⟨C, hC⟩ := fixedEndpointStrongPower α hα
  refine ⟨C, ?_⟩
  intro A hA m d μ inst S E h
  obtain ⟨hS, hF⟩ := h.measureData μ
  exact hC A hA m d μ S E inst hS hF

variable {m : ℕ} {d : Fin m → ℕ} {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)}

/-- The strong bound controls both the sparse overlap moments and the exponential integral. -/
theorem strongOverlap_rectangles (h : CountableOrOpenRectangles S E)
    {β B : ℝ} (hβ : 0 < β) (hB : 0 < B) (hb : StrongEstimate μ S E β B)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    SparseMomentEstimate μ S E η β B ∧
    SparseExponentialEstimate μ S E η β (1 / 2 * (Real.exp 1 * B) ^ (-1 / β)) (Real.exp 1 + 1) :=
  fixedStrongOverlapSharp β B hβ hB m d μ S E inferInstance
    (h.measureData μ).1 (h.measureData μ).2 hb η hη hη'

/-- The sufficient condition for the half-level halo in the fixed-family estimates. -/
theorem haloOfStrongBound_rectangles (h : CountableOrOpenRectangles S E)
    {A : ℝ} (hA : StrongBound μ S E 2 A) : HaloEstimate μ S E (4 * A ^ 2) :=
  haloOfStrongBound m d μ S E A (h.measureData μ).1 (h.measureData μ).2 hA

/-- The passage from sparse overlap to strong L^p, with its constant chosen before the family, measure and moment constant. -/
theorem overlapStrong_rectangles {β : ℝ} (hβ : 0 < β) (K : ℝ) :
    ∃ C : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
      (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)) (B : ℝ), 0 < B →
      CountableOrOpenRectangles S E → HaloEstimate μ S E K →
      (∀ G ⊆ E, G.Finite → SetSparse μ S (1 / 2) G → ∀ q : ℝ, 2 ≤ q →
        eLpNorm (setOverlap S G) (ENNReal.ofReal q) μ ≤
          ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)) →
      StrongEstimate μ S E β (C * B) := by
  obtain ⟨C, hC⟩ := haloOverlapStrong β K hβ
  refine ⟨C, ?_⟩
  intro m d μ inst S E B hB h
  exact hC m d μ S E B hB inst (h.measureData μ).1 (h.measureData μ).2

/-- The endpoint estimate from sparse overlap for the two rectangle families under the finite-union halo bound. -/
theorem overlapEndpoint_rectangles {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (C K : ℝ) :
    ∃ C' : ℝ, ∀ (m : ℕ) (d : Fin m → ℕ) (μ : Measure (Point d)) [IsLocallyFiniteMeasure μ]
      (S : Rectangle d → Set (Point d)) (E : Set (Rectangle d)),
      CountableOrOpenRectangles S E → HaloEstimate μ S E K →
      HalfSparseExponential μ S E γ c C → EndpointEstimate μ S E γ C' := by
  obtain ⟨A, hA⟩ := haloOverlapEndpoint γ c C K hγ hc
  refine ⟨A, ?_⟩
  intro m d μ inst S E h
  exact hA m d μ S E inst (h.measureData μ).1 (h.measureData μ).2

end Zygmund.DyadicFamilies.FixedFamily
