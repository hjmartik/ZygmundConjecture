module

public import Zygmund.ChangeOfMeasure.Sparse
import Zygmund.Slicing.Endpoint
import Zygmund.Weights.ExponentialIntegral

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.DyadicFamilies.HalfOpen.MeasureComparison

open Zygmund.RectangleGeometry Zygmund.Weighted
open Zygmund.DyadicFamilies.Continuous (ExponentialOverlap OpenSparse soriaScales monomialScales)

/-- Positive constants for each block decomposition and finite index can be chosen
uniformly at fixed total dimension. The estimate must survive decreasing the first
constant and increasing the second. -/
public theorem exists_uniform_positive_pair_iff {m : ℕ} {ι : Type*} [Finite ι]
    (P : (Fin m → ℕ) → ι → ℝ → ℝ → Prop)
    (hmono : ∀ d i {c C c' C'}, c' ≤ c → C ≤ C' → P d i c C → P d i c' C') :
    (∀ d : Fin m → ℕ, (∀ j, 0 < d j) → ∀ i : ι,
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ P d i c C) ↔
    (∀ N : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ d : Fin m → ℕ, (∀ j, 0 < d j) → ∑ j, d j = N →
        ∀ i : ι, P d i c C) := by
  classical
  constructor
  · intro h N
    let dimensions := (Slicing.boundedDims m N).filter (fun d => ∀ j, 0 < d j)
    let _ := Fintype.ofFinite ι
    have hlocal : ∀ u : ↥dimensions × ι,
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ P u.1.val u.2 c C :=
      fun u => h u.1.val (Finset.mem_filter.mp u.1.property).2 u.2
    choose c C hc hC hP using hlocal
    let M := 1 + ∑ u, (c u)⁻¹
    let B := 1 + ∑ u, C u
    have hM : 0 < M := by
      exact add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg (fun u _ => inv_nonneg.mpr (hc u).le))
    have hB : 0 < B := by
      exact add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg (fun u _ => (hC u).le))
    refine ⟨M⁻¹, B, inv_pos.mpr hM, hB, fun d hd hsum i => ?_⟩
    let u : ↥dimensions × ι :=
      (⟨d, Finset.mem_filter.mpr ⟨Slicing.mem_boundedDims_of_sum hsum, hd⟩⟩, i)
    have hMc : (c u)⁻¹ ≤ M :=
      (Finset.single_le_sum (f := fun v => (c v)⁻¹)
        (fun v _ => inv_nonneg.mpr (hc v).le) (Finset.mem_univ u)).trans (by dsimp [M]; linarith)
    have hBC : C u ≤ B :=
      (Finset.single_le_sum (f := C) (fun v _ => (hC v).le)
        (Finset.mem_univ u)).trans (by dsimp [B]; linarith)
    have hcoeff : M⁻¹ ≤ c u := by
      simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (hc u)) hMc
    exact hmono d i hcoeff hBC (hP u)
  · intro h d hd i
    obtain ⟨c, C, hc, hC, hP⟩ := h (∑ j, d j)
    exact ⟨c, C, hc, hC, hP d hd rfl i⟩

/-- The sparse upper estimate for fixed weight data and fixed constants. -/
@[expose] public def SparseUpperBound {m : ℕ} (d : Fin m → ℕ)
    (families : Set (Set (Rectangle d))) (β s A c C : ℝ) : Prop :=
  ∀ E ∈ families, ∀ w : Point d → ℝ, IsWeight w →
    rectangularCharacteristic s w ≤ ENNReal.ofReal A →
    ∀ G ⊆ E, ∀ η : ℝ, 0 < η → η ≤ 1 → OpenSparse (weightedMeasure w) η G →
      ExponentialOverlap (weightedMeasure w) G β c C η

/-- Sparse upper bounds with constants chosen at fixed total dimension and weight data. -/
@[expose] public def SparseUpperUniform {m : ℕ} {ι : Type*}
    (families : (d : Fin m → ℕ) → ι → Set (Set (Rectangle d))) (β : ι → ℝ) : Prop :=
  ∀ N : ℕ, ∀ s A : ℝ, 1 < s → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ d : Fin m → ℕ, (∀ j, 0 < d j) → ∑ j, d j = N →
      ∀ i : ι, SparseUpperBound d (families d i) (β i) s A c C

/-- For finitely many exponents or families, the uniform and per-decomposition forms
of the sparse upper estimate are equivalent. -/
public theorem sparseUpperUniform_iff {m : ℕ} {ι : Type*} [Finite ι]
    (families : (d : Fin m → ℕ) → ι → Set (Set (Rectangle d))) (β : ι → ℝ) :
    SparseUpperUniform families β ↔
      ∀ d : Fin m → ℕ, (∀ j, 0 < d j) → ∀ i : ι, SparseUpper d (families d i) (β i) := by
  constructor
  · intro h d hd i s A hs
    obtain ⟨c, C, hc, hC, hbound⟩ := h (∑ j, d j) s A hs
    exact ⟨c, C, hc, hC, hbound d hd rfl i⟩
  · intro h N s A hs
    refine (exists_uniform_positive_pair_iff
      (fun d i c C => SparseUpperBound d (families d i) (β i) s A c C) ?_).mp
      (fun d hd i => h d hd i s A hs) N
    intro d i c C c' C' hc hC hbound E hE w hw hA G hGE η hη hη' hsp
    have h := hbound E hE w hw hA G hGE η hη hη' hsp
    unfold ExponentialOverlap at h ⊢
    refine le_trans (lintegral_mono fun x => ?_) (h.trans ?_)
    · exact exp_monotone_ennreal (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl)
    · exact mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl

/-- Continuous upper estimates for monotone maps and dependent sides with constants chosen uniformly at fixed total
dimension. The monomial estimate uses one pair for all admissible numbers of free sides. -/
public theorem sparseUpperUniformForContinuousFamilies :
    SparseUpperUniform (ι := Unit) (m := 4)
      (fun d _ => {E | ∃ φ χ : PositivePairMap, Monotone φ ∧ Monotone χ ∧
        E = _root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) (soriaScales φ χ)}) (fun _ => 2) ∧
    SparseUpperUniform (ι := Unit) (m := 5)
      (fun d _ => {E | ∃ φ χ : PositivePairMap, Monotone φ ∧ Monotone χ ∧
        E = _root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) (adjoinFreeSide (soriaScales φ χ))})
      (fun _ => 3) ∧
    (∀ m : ℕ, SparseUpperUniform (ι := ↥(Finset.Ico 1 m)) (m := m)
      (fun d k => {E | ∃ a : Fin m → Fin m → ℝ,
        E = _root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) (monomialScales k.val a)})
      (fun k => k.val)) ∧
    (∀ n : ℕ, 2 ≤ n → SparseUpperUniform (ι := Unit) (m := n + 1)
      (fun d _ => {E | ∃ φ : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
        (∀ i, _root_.Zygmund.DyadicFamilies.Continuous.MonotoneIn φ i ∨ _root_.Zygmund.DyadicFamilies.Continuous.AntitoneIn φ i) ∧
        E = zygmundRectangles d φ})
      (fun _ => n)) ∧
    SparseUpperUniform (ι := Unit) (m := 4)
      (fun d _ => {E | ∃ φ ψ : PositivePairMap, Monotone φ ∧ Monotone ψ ∧
        E = _root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) (uncoupledScales φ ψ)}) (fun _ => 3) ∧
    SparseUpperUniform (ι := Unit) (m := 5)
      (fun d _ => {E | ∃ φ ψ : PositivePairMap, Monotone φ ∧ Monotone ψ ∧
        E = _root_.Zygmund.DyadicFamilies.Continuous.scaleRectangles (d := d) (adjoinFreeSide (uncoupledScales φ ψ))})
      (fun _ => 4) ∧
    SparseSlicing := by
  obtain ⟨hCoupled, hIndependent, hMonomial, hGraph, hUncoupled, hFree, hSlicing⟩ :=
    sparseOverlapForContinuousFamilies
  refine ⟨(sparseUpperUniform_iff _ _).mpr fun d hd _ => (hCoupled d hd).1,
    (sparseUpperUniform_iff _ _).mpr fun d hd _ => (hIndependent d hd).1,
    ?_, ?_, (sparseUpperUniform_iff _ _).mpr fun d hd _ => (hUncoupled d hd).1,
    (sparseUpperUniform_iff _ _).mpr fun d hd _ => (hFree d hd).1, hSlicing⟩
  · intro m
    refine (sparseUpperUniform_iff _ _).mpr fun d hd k => ?_
    obtain ⟨hk, hkm⟩ := Finset.mem_Ico.mp k.property
    exact (hMonomial m d hd k.val hk hkm).1
  · intro n hn
    exact (sparseUpperUniform_iff _ _).mpr fun d hd _ => (hGraph n hn d hd).1

end Zygmund.DyadicFamilies.HalfOpen.MeasureComparison
