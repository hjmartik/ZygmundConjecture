module

public import Zygmund.Endpoint.FamilyDoubling
public import Zygmund.Endpoint.PrescribedCover

/-!
# Domination of the continuous maximal function by the rounded ones

Domination by the shifted-grid maximal operators. Fix `R ∈ R_φ` and the rounded rectangle `I ∈ E_φ^τ` supplied by
the dyadic covering at a prescribed scale (`exists_roundedRectangle_cover`). Then `R ⊆ I ⊆ 16R`, since
`ℓ(I^i) < 8 ℓ(R^i)`. If `μ(16R) ≤ K μ(R)` (the family doubling condition), then `μ(I) ≤ K μ(R)` and
`⟨|f|⟩_R^μ ≤ K ⟨|f|⟩_I^μ`. Consequently
`M_{R_φ,μ} f ≤ K max_τ M_{E_φ^τ,μ} f`, and
`{M_{R_φ,μ} f > λ} ⊆ ⋃_τ {M_{E_φ^τ,μ} f > λ/K}`.

The rectangles of `R_φ` are open and those of `E_φ^τ` are `[lower, upper)` products.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.Endpoint

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification

section Geometry

variable {m : ℕ} {d : Fin m → ℕ}

/-- `R ⊆ I`: the open rectangle `R` lies in the `[lower, upper)` rectangle `I` when the
corners of `I` lie strictly outside those of `R`. -/
theorem interior_rectangle_subset_rectangleIco {R I : Rectangle d}
    (h : ∀ i j, (I i).lower j < (R i).lower j ∧ (R i).upper j < (I i).upper j) :
    interior (rectangle R) ⊆ rectangleIco I := by
  intro x hx
  rw [mem_interior_rectangle_iff] at hx
  intro i j
  have h1 := hx i j
  have h2 := h i j
  rw [abs_lt] at h1
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `I ⊆ 16R`: if moreover `ℓ(I^i) < 8 ℓ(R^i)`, then every point of `I` is within
`(15/2) ℓ(R^i) < 16 ℓ(R^i)/2` of the centre of `R` in each scalar coordinate. -/
theorem rectangleIco_subset_concentricDilate_sixteen {R I : Rectangle d}
    (h : ∀ i j, ((I i).lower j < (R i).lower j ∧ (R i).upper j < (I i).upper j) ∧
      (I i).upper j - (I i).lower j < 8 * ((R i).upper j - (R i).lower j)) :
    rectangleIco I ⊆ concentricDilate 16 R := by
  intro x hx
  simp only [rectangleIco, mem_ofPred_eq] at hx
  intro i j
  obtain ⟨⟨h1, h2⟩, h3⟩ := h i j
  obtain ⟨h4, h5⟩ := hx i j
  have h6 := (R i).lower_lt_upper j
  rw [abs_lt]
  constructor <;> linarith

end Geometry

/-- Averages over nested sets: if `A ⊆ B` and `μ(B) ≤ K μ(A)` with `K > 0`, then
`(∫_A g dμ)/μ(A) ≤ K (∫_B g dμ)/μ(B)` for `g ≥ 0`, with the convention `a/0 = ∞` for
`a > 0` and `0/0 = 0` of `ℝ≥0∞`. -/
theorem setAverage_le_mul_setAverage {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A B : Set X} (hAB : A ⊆ B) {K : ℝ} (hK : 0 < K)
    (hμ : μ B ≤ ENNReal.ofReal K * μ A) (g : X → ℝ≥0∞) :
    (∫⁻ y in A, g y ∂μ) / μ A ≤ ENNReal.ofReal K * ((∫⁻ y in B, g y ∂μ) / μ B) := by
  have hK0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK).ne'
  have hKt : ENNReal.ofReal K ≠ ∞ := ENNReal.ofReal_ne_top
  have hinv : (μ A)⁻¹ ≤ ENNReal.ofReal K * (μ B)⁻¹ := by
    have h1 : (ENNReal.ofReal K * μ A)⁻¹ ≤ (μ B)⁻¹ := ENNReal.inv_le_inv.2 hμ
    rw [ENNReal.mul_inv (Or.inl hK0) (Or.inl hKt)] at h1
    calc (μ A)⁻¹ = ENNReal.ofReal K * ((ENNReal.ofReal K)⁻¹ * (μ A)⁻¹) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hK0 hKt, one_mul]
      _ ≤ ENNReal.ofReal K * (μ B)⁻¹ := by gcongr
  calc (∫⁻ y in A, g y ∂μ) / μ A ≤ (∫⁻ y in B, g y ∂μ) / μ A :=
        ENNReal.div_le_div_right (lintegral_mono_set hAB) _
    _ = (∫⁻ y in B, g y ∂μ) * (μ A)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (∫⁻ y in B, g y ∂μ) * (ENNReal.ofReal K * (μ B)⁻¹) := by gcongr
    _ = ENNReal.ofReal K * ((∫⁻ y in B, g y ∂μ) / μ B) := by rw [div_eq_mul_inv]; ring

section Domination

variable {n : ℕ} {d : Fin (n + 1) → ℕ} {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)}

/-- Domination by the shifted-grid maximal operators: `M_{R_φ,μ} f ≤ K max_τ M_{E_φ^τ,μ} f` whenever
`μ(16R) ≤ K μ(R)` for all `R ∈ R_φ`. -/
theorem setAverageMaximal_zygmund_le (μ : Measure (Point d)) {K : ℝ} (hK : 0 < K)
    (hdil : ∀ R ∈ zygmundRectangles d phi,
      μ (concentricDilate 16 R) ≤ ENNReal.ofReal K * μ (interior (rectangle R)))
    (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal μ (fun R => interior (rectangle R)) (zygmundRectangles d phi) f x ≤
      ENNReal.ofReal K * ⨆ tau : (∀ i, Fin (d i) → Fin 3),
        setAverageMaximal μ rectangleIco (roundedRectangles tau phi) f x := by
  refine iSup₂_le fun R hR => iSup_le fun hx => ?_
  obtain ⟨tau, I, hI, hRI⟩ := exists_roundedRectangle_cover phi hR
  have hsub : interior (rectangle R) ⊆ rectangleIco I :=
    interior_rectangle_subset_rectangleIco fun i j => (hRI i j).1
  have hIR : rectangleIco I ⊆ concentricDilate 16 R :=
    rectangleIco_subset_concentricDilate_sixteen hRI
  calc (∫⁻ y in interior (rectangle R), ENNReal.ofReal |f y| ∂μ) / μ (interior (rectangle R))
      ≤ ENNReal.ofReal K *
          ((∫⁻ y in rectangleIco I, ENNReal.ofReal |f y| ∂μ) / μ (rectangleIco I)) :=
        setAverage_le_mul_setAverage μ hsub hK ((measure_mono hIR).trans (hdil R hR)) _
    _ ≤ ENNReal.ofReal K * ⨆ tau : (∀ i, Fin (d i) → Fin 3),
        setAverageMaximal μ rectangleIco (roundedRectangles tau phi) f x := by
        gcongr
        refine le_iSup_of_le tau ?_
        exact le_iSup₂_of_le I hI (le_iSup_of_le (hsub hx) le_rfl)

/-- The level-set form of domination by the shifted-grid maximal operators:
`{M_{R_φ,μ} f > λ} ⊆ ⋃_τ {M_{E_φ^τ,μ} f > λ/K}`. -/
theorem levelSet_zygmund_subset (μ : Measure (Point d)) {K : ℝ} (hK : 0 < K)
    (hdil : ∀ R ∈ zygmundRectangles d phi,
      μ (concentricDilate 16 R) ≤ ENNReal.ofReal K * μ (interior (rectangle R)))
    (f : Point d → ℝ) (lam : ℝ) :
    {x | ENNReal.ofReal lam <
        setAverageMaximal μ (fun R => interior (rectangle R)) (zygmundRectangles d phi) f x} ⊆
      ⋃ tau : (∀ i, Fin (d i) → Fin 3),
        {x | ENNReal.ofReal (lam / K) <
          setAverageMaximal μ rectangleIco (roundedRectangles tau phi) f x} := by
  intro x hx
  have hx' : ENNReal.ofReal lam <
      setAverageMaximal μ (fun R => interior (rectangle R)) (zygmundRectangles d phi) f x := hx
  have h1 := hx'.trans_le (setAverageMaximal_zygmund_le μ hK hdil f x)
  have h2 : ENNReal.ofReal (lam / K) < ⨆ tau : (∀ i, Fin (d i) → Fin 3),
      setAverageMaximal μ rectangleIco (roundedRectangles tau phi) f x := by
    rw [ENNReal.ofReal_div_of_pos hK, ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hK).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h1
  obtain ⟨tau, htau⟩ := lt_iSup_iff.1 h2
  exact mem_iUnion.2 ⟨tau, htau⟩

end Domination

end Zygmund.Endpoint
