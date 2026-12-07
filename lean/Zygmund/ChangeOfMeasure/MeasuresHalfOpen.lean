module

public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaStatements
public import Zygmund.Counting.SignedCounts.Intersection
public import Zygmund.Measures.Constants

import Zygmund.ChangeOfMeasure.Measures
import Zygmund.ChangeOfMeasure.MeasureBoundary
import Zygmund.Measures.Reflection
import Zygmund.Continuous.GridTransport
import Zygmund.Continuous.Monomial
import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaBounds

/-!
# Maximal estimates for half-open rectangles

For densities, absolute continuity identifies the estimates for the two
boundary conventions. The product-measure estimate uses half-open grids.
-/

open MeasureTheory
open scoped ENNReal BigOperators

namespace Zygmund.DyadicFamilies.HalfOpen.MeasureComparison

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection

@[expose] public section

/-- Dyadic maximal and sparse overlap bounds for density measures. The maximal
operator and the sparse witnesses use the half-open grid rectangles. -/
def MeasuresDyadicHalfOpen : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), 2 ≤ m → (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s →
    (∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      ((∃ P : Finset (Fin m), SignedWeaklyIncomparable G P) ∨ Measures.WeaklyIncomparableIco G) →
      ∀ p : ℝ, 1 < p →
        StrongBound (weightedMeasure w) rectangleIco G p
          (C * (p / (p - 1)) ^ ((m : ℝ) - 1))) ∧
    (∃ c C : ℝ, 0 < c ∧ ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      Measures.WeaklyIncomparableIco G → SetSparse (weightedMeasure w) rectangleIco (1 / 2) G →
        ∫⁻ x in setShadow rectangleIco G,
          exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (1 / ((m : ℝ) - 1)))
            ∂(weightedMeasure w) ≤
          ENNReal.ofReal C * weightedMeasure w (setShadow rectangleIco G)) ∧
    (3 ≤ m → ∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      ∀ P : Finset (Fin m), SignedWeaklyIncomparable E P →
        EndpointEstimate (weightedMeasure w) rectangleIco E ((m : ℝ) - 2) C)

/-- Rectangular-weight bounds for monomial families on open rectangles and,
for integer exponents, on half-open dyadic grids. -/
def MeasuresMonomialUpperHalfOpen : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
    (∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ a : Fin m → Fin m → ℝ,
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ p : ℝ, 1 < p →
        StrongBound (weightedMeasure w) Continuous.openRectangle
          (Continuous.scaleRectangles (Continuous.monomialScales k a))
          p (C * (p / (p - 1)) ^ k)) ∧
    (∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ a : Fin m → Fin m → ℝ,
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointEstimate (weightedMeasure w) Continuous.openRectangle
          (Continuous.scaleRectangles (Continuous.monomialScales k a)) ((k : ℝ) - 1) C) ∧
    (∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, HalfOpenGrid (d i)),
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ p : ℝ, 1 < p →
        StrongBound (weightedMeasure w) rectangleIco
          (Continuous.dyadicScaleRectangles (fun i => (D i).toCubeGrid)
            (Continuous.monomialScales k fun j i => (a j i : ℝ)))
          p (C * (p / (p - 1)) ^ k)) ∧
    (∀ s A : ℝ, 1 < s → ∃ C : ℝ, ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, HalfOpenGrid (d i)),
      (∃ i : Fin m, (i : ℕ) < k ∧ ∀ j : Fin m, k ≤ (j : ℕ) → a j i = 0) →
      ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        EndpointEstimate (weightedMeasure w) rectangleIco
          (Continuous.dyadicScaleRectangles (fun i => (D i).toCubeGrid)
            (Continuous.monomialScales k fun j i => (a j i : ℝ)))
          ((k : ℝ) - 1) C)

/-- The rectangular-weight bounds for Zygmund and dependent-side families together with the
weighted monomial estimates. -/
def MeasuresContinuousHalfOpen : Prop :=
  Continuous.ContinuousZygmund ∧
  (∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ((∀ i, Continuous.MonotoneIn phi i ∨ Continuous.AntitoneIn phi i) → ∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound (weightedMeasure w) Continuous.openRectangle
          (zygmundRectangles d phi) p (C * (p / (p - 1)) ^ n)) ∧
      ((∀ i, Continuous.AntitoneIn phi i) →
        FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
          (zygmundRectangles d phi) (n : ℝ) C)) ∧
  (∀ d : Fin 4 → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      (Monotone phi → Monotone chi →
        (∀ p : ℝ, 1 < p →
          FixedFamily.StrongBound (weightedMeasure w) Continuous.openRectangle
            (Continuous.scaleRectangles (Continuous.soriaScales phi chi)) p
            (C * (p / (p - 1)) ^ 2)) ∧
        FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
          (Continuous.scaleRectangles (Continuous.soriaScales phi chi)) (3 / 2) C) ∧
      (Monotone phi → Monotone chi →
        (∀ p : ℝ, 1 < p →
          FixedFamily.StrongBound (weightedMeasure w) Continuous.openRectangle
            (Continuous.scaleRectangles (uncoupledScales phi chi)) p
            (C * (p / (p - 1)) ^ 3)) ∧
        FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
          (Continuous.scaleRectangles (uncoupledScales phi chi)) 2 C)) ∧
  (∀ d : Fin 5 → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ phi chi : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ),
      Monotone phi → Monotone chi →
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      (∀ p : ℝ, 1 < p →
        FixedFamily.StrongBound (weightedMeasure w) Continuous.openRectangle
          (Continuous.scaleRectangles (adjoinFreeSide (Continuous.soriaScales phi chi))) p
          (C * (p / (p - 1)) ^ 3)) ∧
      FixedFamily.EndpointEstimate (weightedMeasure w) Continuous.openRectangle
        (Continuous.scaleRectangles (adjoinFreeSide (Continuous.soriaScales phi chi))) 2 C) ∧
  MeasuresMonomialUpperHalfOpen

/-- The weighted counting principle. Its counts range over finite pairwise intersecting
subfamilies of the half-open grid. The sparse estimate applies to every sparse
subfamily and uses the same measure for its witnesses, integral and shadow. -/
def LabelCountsHalfOpen {m : ℕ} (d : Fin m → ℕ) : Prop :=
  (2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A B α : ℝ, 0 ≤ α → ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    (∀ T : ℕ, (pairwiseWidthCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ α) →
      EndpointEstimate (weightedMeasure w) rectangleIco E α C) ∧
  (2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A B β : ℝ, 0 ≤ β → ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    (∀ T : ℕ, (pairwiseDistinctCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ β) →
    ∀ p : ℝ, 1 < p → StrongBound (weightedMeasure w) rectangleIco E p (C * (p / (p - 1)) ^ β)) ∧
  (2 ≤ m → (∀ i, 0 < d i) → ∀ s : ℝ, 1 < s → ∀ A B β : ℝ, 0 < β →
    ∃ c C : ℝ, 0 < c ∧
    ∀ w : Point d → ℝ, IsWeight w → rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
    (∀ T : ℕ, (pairwiseDistinctCount E T : ℝ) ≤ B * ((T : ℝ) + 1) ^ β) →
    ∀ (eta : ℝ) (G : Set (Rectangle d)), G ⊆ E → 0 < eta → eta ≤ 1 →
      SetSparse (weightedMeasure w) rectangleIco eta G →
      ∫⁻ x in setShadow rectangleIco G,
        exp (ENNReal.ofReal c * (ENNReal.ofReal eta * setOverlap rectangleIco G x) ^ (1 / β))
          ∂(weightedMeasure w) ≤
        ENNReal.ofReal C * weightedMeasure w (setShadow rectangleIco G))

/-- The endpoint by slicing in the singleton sign coordinate. The rectangular
weight condition is imposed uniformly on almost every slice of the other coordinates. -/
def MeasuresSlicingDyadicHalfOpen : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∀ s A : ℝ, 1 < s → ∃ C : ℝ,
    ∀ w : Point d → ℝ, IsWeight w → ∀ j : Fin (n + 1), Continuous.SliceApBoundAt j s A w →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (E : Set (Rectangle d)), E ⊆ halfOpenGridRectangles D →
      (SignedWeaklyIncomparable E ({j} : Finset (Fin (n + 1))) ∨
        SignedWeaklyIncomparable E ({j}ᶜ : Finset (Fin (n + 1)))) →
      EndpointEstimate (weightedMeasure w) rectangleIco E ((n : ℝ) - 1) C

/-- The dyadic maximal estimate of Rey’s conjecture for locally finite product measures.
The constant depends only on the number of factors. -/
def MeasuresProductMaximalHalfOpen : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ (μs : ∀ i, Measure (Fin (d i) → ℝ)) [∀ i, IsLocallyFiniteMeasure (μs i)],
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Set (Rectangle d)), G ⊆ halfOpenGridRectangles D →
      Measures.WeaklyIncomparableIco G → ∀ p : ℝ, 1 < p →
        StrongBound (Measures.productMeasure μs) rectangleIco G p
          (C * (p / (p - 1)) ^ ((m : ℝ) - 1))

/-- Measure estimates for half-open dyadic families and open continuous families.
-/
def HalfOpenAndContinuousDensityEstimates : Prop :=
  MeasuresDyadicHalfOpen ∧ MeasuresContinuousHalfOpen ∧
    (∀ m : ℕ, ∀ d : Fin m → ℕ, LabelCountsHalfOpen d) ∧
    MeasuresSlicingDyadicHalfOpen ∧ MeasuresSlicingContinuous ∧ MeasuresProductMaximalHalfOpen

end

variable {m : ℕ} {d : Fin m → ℕ} {G : Set (Rectangle d)}

/-- Weak incomparability is determined by strict inclusion of the cube factors. -/
private theorem weaklyIncomparable_of_ico (h : Measures.WeaklyIncomparableIco G) :
    WeaklyIncomparable G :=
  fun R hR S hS hRS => h R hR S hS fun i =>
    _root_.Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.2 (hRS i)

private theorem weightedStrongBound_halfOpen {D : ∀ i, CubeGrid (d i)}
    (hG : G ⊆ gridRectangles D) (w : Point d → ℝ) {p C : ℝ}
    (h : StrongBound (weightedMeasure w) rectangle G p C) :
    StrongBound (weightedMeasure w) rectangleIco G p C := by
  intro f hf
  rw [eLpNorm_congr_ae (_root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangleIco_ae_eq
    (_root_.Zygmund.DyadicFamilies.Continuous.weightedMeasure_absolutelyContinuous w)
    ((FixedFamily.gridRectangles_countable D).mono hG) f)]
  exact h f hf

private theorem weightedEndpointEstimate_halfOpen {D : ∀ i, CubeGrid (d i)}
    (hG : G ⊆ gridRectangles D) (w : Point d → ℝ) {α C : ℝ}
    (h : EndpointEstimate (weightedMeasure w) rectangle G α C) :
    EndpointEstimate (weightedMeasure w) rectangleIco G α C :=
  (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_rectangleIco_iff_of_grid hG w).2 h

private theorem measuresDyadicHalfOpen : MeasuresDyadicHalfOpen := by
  intro m d hm hd s A hs
  obtain ⟨⟨C₁, hstrong⟩, ⟨c, C₂, hc, hsparse⟩, hend⟩ := measuresDyadic m d hm hd s A hs
  refine ⟨⟨C₁, ?_⟩, ⟨c, C₂, hc, ?_⟩, ?_⟩
  · intro w hw hA D G hG hcls p hp
    apply weightedStrongBound_halfOpen (D := fun i => (D i).toCubeGrid) hG w
    exact hstrong w hw hA (fun i => (D i).toCubeGrid) G hG
      (hcls.imp id weaklyIncomparable_of_ico) p hp
  · intro w hw hA D G hG hW hsp
    have hμ := _root_.Zygmund.DyadicFamilies.Continuous.weightedMeasure_absolutelyContinuous w
    have hcount : G.Countable :=
      (FixedFamily.gridRectangles_countable fun i => (D i).toCubeGrid).mono hG
    rw [lintegral_setOverlap_rectangleIco_eq hμ hcount
      (fun h => exp (ENNReal.ofReal c * h ^ (1 / ((m : ℝ) - 1)))),
      measure_congr (setShadow_rectangleIco_ae_eq hμ hcount)]
    exact hsparse w hw hA (fun i => (D i).toCubeGrid) G hG
      (weaklyIncomparable_of_ico hW) (measureSparse_of_setSparse_rectangleIco hμ hsp)
  · intro hm'
    obtain ⟨C₃, hC₃⟩ := hend hm'
    refine ⟨C₃, fun w hw hA D E hE P hP => ?_⟩
    exact weightedEndpointEstimate_halfOpen (D := fun i => (D i).toCubeGrid) hE w
      (hC₃ w hw hA (fun i => (D i).toCubeGrid) E hE P hP)

private theorem measuresContinuousHalfOpen (h : MeasuresContinuous) : MeasuresContinuousHalfOpen := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  intro m d hd k hk1 hkm
  obtain ⟨hStrong, _, hEnd, _, hStrongInt, _, hEndInt, _⟩ := h.2.2.2.2 m d hd k hk1 hkm
  refine ⟨hStrong, hEnd, ?_, ?_⟩
  · intro s A hs
    obtain ⟨C, hC⟩ := hStrongInt s A hs
    refine ⟨C, fun a D w hw hA p hp => ?_⟩
    have hbound := hC a (fun i => (D i).toCubeGrid) w hw hA p hp
    exact weightedStrongBound_halfOpen (D := fun i => (D i).toCubeGrid)
      (_root_.Zygmund.DyadicFamilies.Continuous.dyadicScaleRectangles_subset _ _) w hbound
  · intro s A hs
    obtain ⟨C, hC⟩ := hEndInt s A hs
    refine ⟨C, fun a D hFree w hw hA => ?_⟩
    have hbound := hC a (fun i => (D i).toCubeGrid) hFree w hw hA
    exact weightedEndpointEstimate_halfOpen (D := fun i => (D i).toCubeGrid)
      (_root_.Zygmund.DyadicFamilies.Continuous.dyadicScaleRectangles_subset _ _) w hbound

private theorem labelCountsHalfOpen (d : Fin m → ℕ) (h : LabelCounts d) : LabelCountsHalfOpen d := by
  obtain ⟨hend, hstrong, hsparse⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hm hd s hs A B α hα
    obtain ⟨C, hC⟩ := hend hm hd s hs A B α hα
    refine ⟨C, fun w hw hA D E hE hW => ?_⟩
    have hgrid : E ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hE
    apply weightedEndpointEstimate_halfOpen hgrid w
    exact hC w hw hA _ E hgrid fun T =>
      pairwiseWidthCount_eq_widthCount hgrid T ▸ hW T
  · intro hm hd s hs A B β hβ
    obtain ⟨C, hC⟩ := hstrong hm hd s hs A B β hβ
    refine ⟨C, fun w hw hA D E hE hN p hp => ?_⟩
    have hgrid : E ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hE
    apply weightedStrongBound_halfOpen hgrid w
    exact hC w hw hA _ E hgrid (fun T =>
      pairwiseDistinctCount_eq_distinctCount hgrid T ▸ hN T) p hp
  · intro hm hd s hs A B β hβ
    obtain ⟨c, C, hc, hC⟩ := hsparse hm hd s hs A B β hβ
    refine ⟨c, C, hc, fun w hw hA D E hE hN eta G hGE heta heta1 hsp => ?_⟩
    have hgrid : E ⊆ gridRectangles (fun i => (D i).toCubeGrid) := hE
    have hμ := _root_.Zygmund.DyadicFamilies.Continuous.weightedMeasure_absolutelyContinuous w
    have hcount : G.Countable :=
      (FixedFamily.gridRectangles_countable fun i => (D i).toCubeGrid).mono (hGE.trans hgrid)
    rw [lintegral_setOverlap_rectangleIco_eq hμ hcount
      (fun h => exp (ENNReal.ofReal c * (ENNReal.ofReal eta * h) ^ (1 / β))),
      measure_congr (setShadow_rectangleIco_ae_eq hμ hcount)]
    exact hC w hw hA _ E hgrid (fun T =>
      pairwiseDistinctCount_eq_distinctCount hgrid T ▸ hN T) eta G hGE heta heta1
      (measureSparse_of_setSparse_rectangleIco hμ hsp)

private theorem measuresSlicingDyadicHalfOpen (h : MeasuresSlicingDyadic) :
    MeasuresSlicingDyadicHalfOpen := by
  intro n hn d hd s A hs
  obtain ⟨C, hC⟩ := h n hn d hd s A hs
  refine ⟨C, fun w hw j hslice D E hE hj => ?_⟩
  exact weightedEndpointEstimate_halfOpen (D := fun i => (D i).toCubeGrid) hE w
    (hC w hw j hslice (fun i => (D i).toCubeGrid) E hE hj)

private theorem measuresProductMaximalHalfOpen : MeasuresProductMaximalHalfOpen := by
  intro m hm
  obtain ⟨C, hC, hInterval⟩ := Measures.exists_intervalFactorBound hm
  refine ⟨C, hC, fun d hd μs _ D G hG hW p hp f hf => ?_⟩
  change eLpNorm (Measures.measureMaximalIco (Measures.productMeasure μs) G f)
      (ENNReal.ofReal p) (Measures.productMeasure μs) ≤
    ENNReal.ofReal (C * (p / (p - 1)) ^ ((m : ℝ) - 1)) *
      eLpNorm f (ENNReal.ofReal p) (Measures.productMeasure μs)
  by_cases hnorm : eLpNorm f (ENNReal.ofReal p) (Measures.productMeasure μs) = ⊤
  · have hpdiv : 0 < p / (p - 1) := div_pos (by linarith) (by linarith)
    have hcoef : 0 < C * (p / (p - 1)) ^ ((m : ℝ) - 1) :=
      mul_pos hC (Real.rpow_pos_of_pos hpdiv _)
    rw [hnorm, ENNReal.mul_top (ENNReal.ofReal_pos.2 hcoef).ne']
    exact le_top
  · have hmem : MemLp f (ENNReal.ofReal p) (Measures.productMeasure μs) :=
      lt_top_iff_ne_top.2 hnorm
    have hexp : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      norm_num
    rw [hexp, Real.rpow_natCast]
    exact Measures.productMeasureMaximal_halfOpenGrid hm hInterval hd μs D G hG hW hp f hmem

/-- Dyadic and continuous estimates for rectangular weights, slice weights and product measures.
-/
public theorem halfOpenAndContinuousDensityEstimates : HalfOpenAndContinuousDensityEstimates := by
  obtain ⟨_, hContinuous, hLabels, hSlice, hSliceContinuous, _⟩ := halfClosedAndOpenDensityEstimates
  exact ⟨measuresDyadicHalfOpen, measuresContinuousHalfOpen hContinuous,
    fun m d => labelCountsHalfOpen (m := m) d (hLabels m d), measuresSlicingDyadicHalfOpen hSlice,
    hSliceContinuous, measuresProductMaximalHalfOpen⟩

end Zygmund.DyadicFamilies.HalfOpen.MeasureComparison
