module

public import Zygmund.FixedFamily.Implications.FullGridEndpoint
public import Zygmund.Rey.Maximal
public import Zygmund.Slicing.Endpoint

/-!
# Upper bounds in the rows of the table

The strong estimate for weakly incomparable families (the maximal estimate for weakly incomparable families) read in the
normalization of the estimates for the dyadic classes: Lebesgue measure, half-open rectangles of a product
of half-open grids, and the range `1 < p ≤ 2`. Together with the full-grid estimates it
gives the rows of the table for all dyadic rectangles, incomparable families and weakly
incomparable families.

The constant of the maximal estimate for weakly incomparable families depends only on `m` and the total dimension; the fixed-family
implications of the fixed-family estimates then give the endpoint and sparse columns from the strong power.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.EstimateImplications

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- **The maximal estimate for weakly incomparable families** in the
normalization of the table: `‖M_E f‖_p ≤ C (p')^{m-1} ‖f‖_p` for `1 < p ≤ 2`, uniformly in
the half-open grids and the weakly incomparable families. The half-open averages agree
almost everywhere with the `(lower, upper]` averages of the Core estimate, and an input
with infinite `Lᵖ` norm makes the inequality trivial. -/
theorem weaklyIncomparableStrong : WeaklyIncomparableStrong := by
  intro m d hm hd
  obtain ⟨C, hC, hest⟩ :=
    Zygmund.Dyadic.Specification.weakly_incomparable_maximal_estimate m (∑ i, d i) hm
  refine ⟨C, fun G E hE hWI p hp _ => ?_⟩
  have hEc : E.Countable := (halfOpenGridRectangles_countable G).mono hE
  rw [strongBound_rectangleIco_iff Measure.AbsolutelyContinuous.rfl hEc]
  intro f hf
  have hexp : (p / (p - 1)) ^ ((m : ℝ) - 1) = (p / (p - 1)) ^ (m - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  rw [hexp]
  by_cases hfin : eLpNorm f (ENNReal.ofReal p) volume = ⊤
  · have hpos : 0 < C * (p / (p - 1)) ^ (m - 1) :=
      mul_pos hC (pow_pos (div_pos (by linarith) (by linarith)) _)
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
    exact le_top
  · have hmem : MemLp f (ENNReal.ofReal p) volume :=
      lt_top_iff_ne_top.mpr hfin
    have h := hest d hd rfl (fun i => (G i).toCubeGrid) E
      (by rwa [← halfOpenGridRectangles_eq_gridRectangles]) hWI p hp f hmem
    rwa [maximal_eq_setAverageMaximal] at h

/-- **The weakly incomparable row**: endpoint power `m - 1`, strong power `m - 1` and
sparse exponential power `1/(m - 1)`. The strong power comes from the maximal estimate for weakly incomparable families; the
sparse column from the passage from strong L^p to sparse overlap; the endpoint from
the passage from sparse overlap to the endpoint, with the `L²` bound given by the strong estimate at
`p = 2`. -/
theorem weaklyIncomparableRow (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) :
    TableRow (weaklyIncomparableClass d) ((m : ℝ) - 1) ((m : ℝ) - 1) ((m : ℝ) - 1) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  exact tableRow_of_strong hm1 (weaklyIncomparableStrong m d hm hd)

/-- **The incomparable row**: incomparable families are weakly incomparable, so they have
the same powers. -/
theorem incomparableRow (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) :
    TableRow (incomparableClass d) ((m : ℝ) - 1) ((m : ℝ) - 1) ((m : ℝ) - 1) := by
  have hrow := weaklyIncomparableRow hm hd
  obtain ⟨h1, h2, h3, -⟩ := classInclusionTransfer m d (weaklyIncomparableClass d)
    (incomparableClass d) (incomparableClass_le_weaklyIncomparableClass (by omega))
    ((m : ℝ) - 1) ((m : ℝ) - 1) ((m : ℝ) - 1)
  exact ⟨h1 hrow.1, h2 hrow.2.1, h3 hrow.2.2⟩

/-- **The strong and sparse columns for all dyadic rectangles**: strong power `m`
(the product of one-parameter dyadic maximal bounds) and sparse exponential power `1/m` (the passage from strong L^p to sparse overlap). -/
theorem fullGridStrongExponential (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) :
    UniformStrong (allRectangles d) m ∧ UniformExponential (allRectangles d) m := by
  have hS := fullGridStrong m d hm hd
  exact ⟨hS, uniformExponential_of_uniformStrong (by exact_mod_cast (by omega : 0 < m)) hS⟩

/-- **The row of all dyadic rectangles**: endpoint power `m - 1` (the
Jessen–Marcinkiewicz–Zygmund endpoint), strong power `m` and sparse exponential power
`1/m`. -/
theorem fullGridRow (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) :
    TableRow (allRectangles d) ((m : ℝ) - 1) m m :=
  tableRow_of_endpoint_strong (by exact_mod_cast (by omega : 0 < m)) (jmzEndpoint m d hm hd)
    (fullGridStrong m d hm hd)

/-! ## A singleton sign group

When one sign group is a single coordinate, the dyadic slicing estimate
(the weighted dyadic Zygmund endpoint) gives the signed endpoint power `m - 2` for `m ≥ 3`
. Here it is read for Lebesgue measure, the constant weight `1`. -/

/-- Strict inclusion of half-open cubes is strict inclusion of the `(lower, upper]` boxes:
both are the strict comparison of corners. -/
theorem cubeIco_ssubset_iff_coe {n : ℕ} {Q R : BoxIntegral.Box (Fin n)} :
    cubeIco Q ⊂ cubeIco R ↔ (Q : Set (Fin n → ℝ)) ⊂ R := by
  rw [cubeIco_ssubset_iff, coe_ssubset_coe_iff]

/-- Weak incomparability with signs `(P, Pᶜ)` in the sense of the dyadic containment conditions is the
same condition read with the `(lower, upper]` boxes of the slicing statements. -/
theorem slicingSigned_of_signed {E : Set (Rectangle d)} {P : Finset (Fin m)}
    (h : SignedWeaklyIncomparable E P) :
    Slicing.SignedWeaklyIncomparable (P : Set (Fin m)) E := by
  obtain ⟨hP, hPc, hE⟩ := h
  refine ⟨Finset.coe_nonempty.2 hP, ?_, fun R hR S hS hRS => hE R hR S hS ?_⟩
  · rw [← Finset.coe_compl]
    exact Finset.coe_nonempty.2 hPc
  · exact ⟨fun i hi => cubeIco_ssubset_iff_coe.2 (hRS.1 i (Finset.mem_coe.2 hi)),
      fun i hi => cubeIco_ssubset_iff_coe.2 (hRS.2 i (by simpa using hi))⟩

/-- Families weakly incomparable with signs for a partition one of whose groups is a
single coordinate. -/
def singletonSignedClass {m : ℕ} (d : Fin m → ℕ) : FamilyClass d :=
  fun E => ∃ j : Fin m, SignedWeaklyIncomparable E {j} ∨ SignedWeaklyIncomparable E {j}ᶜ

/-- **The signed endpoint for a singleton sign group**, `m ≥ 3`: endpoint power `m - 2`,
uniformly in the half-open grids and the families. This is the Lebesgue case of the dyadic
slicing estimate (the weighted dyadic Zygmund endpoint) with the constant weight `1`; its constant depends
only on `m` and the total dimension. -/
theorem singletonSignedEndpoint :
    ∀ (m : ℕ) (d : Fin m → ℕ), 3 ≤ m → (∀ i, 0 < d i) →
      UniformEndpoint (singletonSignedClass d) ((m : ℝ) - 2) := by
  intro m d hm hd
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C, hC⟩ := Slicing.slicingEndpoint n (by omega) (∑ i, d i) 2 1 one_lt_two
  refine ⟨C, fun G E hE hcls => ?_⟩
  obtain ⟨j, hj⟩ := hcls
  have hEc : E.Countable := (halfOpenGridRectangles_countable G).mono hE
  have hEg : E ⊆ gridRectangles fun i => (G i).toCubeGrid := by
    rwa [← halfOpenGridRectangles_eq_gridRectangles]
  -- the constant weight satisfies the slice hypothesis with `A = 1`
  have hslice : Slicing.SliceCoordinateWeight j 2 1 (fun _ : Point d => (1 : ℝ)) :=
    Filter.Eventually.of_forall fun _ => by
      rw [ENNReal.ofReal_one]
      exact Weighted.rectangularCharacteristic_one_le 2
  have hsign : Slicing.SignedWeaklyIncomparable {j} E ∨
      Slicing.SignedWeaklyIncomparable ({j}ᶜ) E := by
    rcases hj with h | h
    · have h' := slicingSigned_of_signed h
      rw [Finset.coe_singleton] at h'
      exact Or.inl h'
    · have h' := slicingSigned_of_signed h
      rw [Finset.coe_compl, Finset.coe_singleton] at h'
      exact Or.inr h'
  have h := hC d hd rfl j (fun i => (G i).toCubeGrid) (fun _ => 1) Weighted.isWeight_one
    hslice E hEg hsign
  rw [Weighted.weightedMeasure_one] at h
  have h' := Endpoint.logEndpointBound_Ico_of_Ioc Measure.AbsolutelyContinuous.rfl hEc h
  -- the logarithmic power `m - 2 = n - 1` is a natural number
  have hexp : ((n + 1 : ℕ) : ℝ) - 2 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  intro f hf lam hlam
  have hfun : (fun x => ENNReal.ofReal (logPowerOrlicz (((n + 1 : ℕ) : ℝ) - 2) (|f x| / lam))) =
      fun x => ENNReal.ofReal (Endpoint.Specification.logOrlicz (n - 1) (|f x| / lam)) := by
    funext x
    rw [hexp, logPowerOrlicz, Endpoint.Specification.logOrlicz, Real.rpow_natCast]
  rw [hfun]
  exact h' f hf lam hlam

end

end Zygmund.DyadicFamilies.EstimateImplications
