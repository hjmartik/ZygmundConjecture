module

public import Zygmund.DyadicGeometry.StandardGrid
public import Zygmund.Counting.FiniteFamilies.ProjectionEstimates
public import Zygmund.Counting.SignedCounts.Intersection
public import Zygmund.DependentSides.Soria.DigitConstruction.LocalScales
public import Zygmund.DependentSides.Soria.RectangleCounts

/-!
# Coordinate projection counts and four-parameter Soria counts

For binary labels, shattering a coordinate set `S` means that the
projection onto `S` contains every vector in `{0,1}^S`. More generally,
let `1 ≤ k ≤ m` and suppose a family in an `m`-parameter product grid
shatters no `k+1` coordinates. The count then obeys
`N_E(T) ≤ ∑_{j=0}^k (m choose j) T^j` for `T ≥ 0`.

For four parameters, coupled weak incomparability in the order
`(1,3,4,2)` gives `W_E(T) ≤ 2T + 1 + T √(2T+1)` and
`N_E(T) ≤ 1+4T+6T²`. For Soria's standard dyadic family of side lengths
`(s,t,st,st²)`, the lower bound is `W_E(N²-1) ≥ N³` for integers
`N ≥ 2`. The optimal logarithmic endpoint power remains open.
-/

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
  Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection
open scoped Classical BigOperators

namespace Zygmund.DyadicFamilies.HalfOpen.Counts.Polynomial

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## Binary shattering and projection counts (the label count under exclusions on every set of k + 1 coordinates) -/

/-- When `k = m`, the projection polynomial equals the full-grid count `(T + 1)^m`. -/
public theorem projectionCount_self (m T : ℕ) :
    LabelCounting.projectionCount m m T = (T + 1) ^ m := by
  induction m with
  | zero => simp [LabelCounting.projectionCount_zero_left]
  | succ m ih =>
    have hsucc : LabelCounting.projectionCount (m + 1) (m + 1) T =
        LabelCounting.projectionCount m (m + 1) T + T * LabelCounting.projectionCount m m T :=
      LabelCounting.projectionCount_succ_succ m m T
    have htop : LabelCounting.projectionCount m (m + 1) T = LabelCounting.projectionCount m m T := by
      simp [LabelCounting.projectionCount, Finset.sum_range_succ]
    rw [hsucc, htop, ih, pow_succ]
    ring

/-- For `T = 1`, the projection count is the Sauer–Shelah sum `∑_{j=0}^{k} C(m, j)`. -/
public theorem projectionCount_one (m k : ℕ) :
    LabelCounting.projectionCount m k 1 = ∑ j ∈ Finset.range (k + 1), m.choose j := by
  simp [LabelCounting.projectionCount]

/-- For binary labels `{0, 1}^m`, a set `V` realizes a sign pattern `σ` on `S` if and only
if its restriction to `S` contains both the binary pattern encoding `σ` (`0` for `-`, `1`
for `+`) and its bitwise complement. -/
public theorem binary_realizesSigns_iff {V : Set (Fin m → Fin 2)}
    {S : Finset (Fin m)} {σ : Fin m → Bool} :
    (∃ u ∈ V, ∃ v ∈ V, LabelCounting.RealizesSigns S σ u v) ↔
      (∃ u ∈ V, ∀ i ∈ S, u i = if σ i then 0 else 1) ∧
      (∃ v ∈ V, ∀ i ∈ S, v i = if σ i then 1 else 0) := by
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    refine ⟨⟨u, hu, fun i hi => ?_⟩, ⟨v, hv, fun i hi => ?_⟩⟩
    · have h := huv i hi
      cases hσ : σ i <;> simp only [LabelCounting.StrictSign, hσ, ↓reduceIte, Bool.false_eq_true] at h ⊢
      · have hu2 := (u i).isLt; have hv2 := (v i).isLt; rw [Fin.lt_def] at h
        apply Fin.ext; simp only [Fin.val_one]; omega
      · have hu2 := (u i).isLt; have hv2 := (v i).isLt; rw [Fin.lt_def] at h
        apply Fin.ext; simp only [Fin.val_zero]; omega
    · have h := huv i hi
      cases hσ : σ i <;> simp only [LabelCounting.StrictSign, hσ, ↓reduceIte, Bool.false_eq_true] at h ⊢
      · have hu2 := (u i).isLt; have hv2 := (v i).isLt; rw [Fin.lt_def] at h
        apply Fin.ext; simp only [Fin.val_zero]; omega
      · have hu2 := (u i).isLt; have hv2 := (v i).isLt; rw [Fin.lt_def] at h
        apply Fin.ext; simp only [Fin.val_one]; omega
  · rintro ⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩
    refine ⟨u, hu, v, hv, fun i hi => ?_⟩
    rw [huS i hi, hvS i hi]
    cases σ i <;> simp only [LabelCounting.StrictSign, ↓reduceIte, Bool.false_eq_true] <;> decide

/-- For binary labels `{0, 1}^m`, `V` shatters a coordinate set `S` (realizes every sign
pattern on `S`) if and only if the projection of `V` onto `S` is all of `{0, 1}^S`. -/
public theorem binary_shatters_iff_proj_surj {V : Set (Fin m → Fin 2)}
    {S : Finset (Fin m)} :
    (∀ σ : Fin m → Bool, ¬ LabelCounting.ExcludesSigns V S σ) ↔
      ∀ ε : Fin m → Fin 2, ∃ v ∈ V, ∀ i ∈ S, v i = ε i := by
  constructor
  · intro h ε
    have hreal : ∃ u ∈ V, ∃ v ∈ V,
        LabelCounting.RealizesSigns S (fun i => decide (ε i = 1)) u v := by
      by_contra hno
      exact h (fun i => decide (ε i = 1)) fun u hu v hv hr => hno ⟨u, hu, v, hv, hr⟩
    obtain ⟨-, ⟨v, hv, hvS⟩⟩ := binary_realizesSigns_iff.1 hreal
    refine ⟨v, hv, fun i hi => ?_⟩
    rw [hvS i hi]
    have hε := (ε i).isLt
    by_cases h1 : ε i = 1
    · simp [h1]
    · have h0 : ε i = 0 := by
        apply Fin.ext
        have hne1 : (ε i).val ≠ 1 := fun hval => h1 (Fin.ext (by simpa using hval))
        simp only [Fin.val_zero]; omega
      simp [h0]
  · intro h σ hex
    obtain ⟨u, hu, huS⟩ := h (fun i => if σ i then 0 else 1)
    obtain ⟨v, hv, hvS⟩ := h (fun i => if σ i then 1 else 0)
    obtain ⟨u', hu', v', hv', huv⟩ := binary_realizesSigns_iff.2 ⟨⟨u, hu, huS⟩, ⟨v, hv, hvS⟩⟩
    exact hex u' hu' v' hv' huv

/-- Label-projection count for arbitrary `k : ℕ`: if `E ⊆ 𝒟` shatters no `k + 1`
coordinates, then `N_E(T) ≤ ∑_{j=0}^{k} C(m, j) T^j`. -/
public theorem pairwiseDistinctCount_le_projectionCount_of_excludesOnSubsets
    {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    {k : ℕ} (hk : _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k) (T : ℕ) :
    pairwiseDistinctCount E T ≤ ∑ j ∈ Finset.range (k + 1), m.choose j * T ^ j := by
  exact pairwiseDistinctCount_le fun H r hadm =>
    LabelCounting.card_le_projectionCount k (LabelCounting.labelImage r H)
      (excludesOnSubsets_labelImage_of_pairwise hE hadm hk)

/-- **Exclusions on coordinate projections** (the label count under exclusions on every set of k + 1 coordinates): for `1 ≤ k ≤ m`,
if `E ⊆ 𝒟` shatters no `k + 1` coordinates when `k < m`, then for every integer `T ≥ 0`,
`N_E(T) ≤ ∑_{j=0}^{k} C(m, j) T^j`. -/
public theorem pairwiseDistinctCount_le_projectionCount {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hk : k < m → _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k) (T : ℕ) :
    pairwiseDistinctCount E T ≤ ∑ j ∈ Finset.range (k + 1), m.choose j * T ^ j := by
  have _ := hk1
  rcases lt_or_eq_of_le hkm with hlt | rfl
  · exact pairwiseDistinctCount_le_projectionCount_of_excludesOnSubsets hE (hk hlt) T
  · have hfull : pairwiseDistinctCount E T ≤ (T + 1) ^ k :=
      pairwiseDistinctCount_le fun H r _ => LabelCounting.card_labelImage_le r H
    exact hfull.trans (projectionCount_self k T).symm.le

/-- Projection count bound of the label count under exclusions on every set of k + 1 coordinates in the `LabelCounting.distinctCount`
convention. -/
public theorem distinctCount_le_projectionCount {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hk : k < m → _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k) (T : ℕ) :
    LabelCounting.distinctCount E T ≤ ∑ j ∈ Finset.range (k + 1), m.choose j * T ^ j := by
  rw [← pairwiseDistinctCount_eq_distinctCount hE T]
  exact pairwiseDistinctCount_le_projectionCount hE hk1 hkm hk T

/-- Polynomial growth form of the label count under exclusions on every set of k + 1 coordinates:
`N_E(T) ≤ (∑_{j=0}^{k} C(m, j)) (T + 1)^k` for every `T ≥ 0`. -/
public theorem pairwiseDistinctCount_real_le_projectionCount {D : ∀ i, CubeGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hk : k < m → _root_.Zygmund.DyadicFamilies.ExcludesOnSubsets E k) (T : ℕ) :
    (pairwiseDistinctCount E T : ℝ) ≤
      (∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ)) * ((T : ℝ) + 1) ^ (k : ℝ) := by
  exact (Nat.cast_le.2 (pairwiseDistinctCount_le_projectionCount hE hk1 hkm hk T)).trans
    (LabelCounting.projectionCount_le_mul_pow m k T)

/-! ## Four-parameter Soria upper counts (the incomparable vectors with two distinguished coordinates) -/

/-- For a four-parameter dyadic family `E ⊆ 𝒟` with `CoupledWeaklyIncomparable E`, the
label image of every admissible pairwise labelling satisfies `Soria.CoupledExcludes`. -/
public theorem coupledExcludes_labelImage_of_pairwise {d : Fin 4 → ℕ}
    {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    (hC : CoupledWeaklyIncomparable E) {T : ℕ}
    {H : Finset (Rectangle d)} {r : ∀ i, BoxIntegral.Box (Fin (d i)) → Fin (T + 1)}
    (hadm : AdmissiblePairwiseLabels E T H r) :
    Soria.CoupledExcludes (LabelCounting.labelImage r H : Set (Fin 4 → Fin (T + 1))) := by
  exact Soria.coupledExcludes_labelImage hE
    ((admissiblePairwiseLabels_iff_admissibleLabels hE T H r).1 hadm) hC

/-- **One sign change in four parameters** (the incomparable vectors with two distinguished coordinates, coupled form): if
`E ⊆ 𝒟` is coupled weakly incomparable in the order `(1, 3, 4, 2)`, then for every
integer `T ≥ 0`, `W_E(T) ≤ 2T + 1 + T √(2T + 1)` and `N_E(T) ≤ 1 + 4T + 6T²`. -/
public theorem soria_upper_counts_of_coupled {d : Fin 4 → ℕ}
    {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    (hC : CoupledWeaklyIncomparable E) (T : ℕ) :
    (pairwiseWidthCount E T : ℝ) ≤ 2 * T + 1 + T * Real.sqrt (2 * T + 1) ∧
      pairwiseDistinctCount E T ≤ 1 + 4 * T + 6 * T ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [pairwiseWidthCount_eq_widthCount hE T]
    exact Soria.soriaCount d D E hE hC T
  · rw [pairwiseDistinctCount_eq_distinctCount hE T]
    exact Soria.soriaDistinctCount d D E hE hC T

/-- **One sign change in four parameters** (the incomparable vectors with two distinguished coordinates, sign-variation form):
if `E ⊆ 𝒟` has at most one sign change in the order `(1, 3, 4, 2)`, then for every
integer `T ≥ 0`, `W_E(T) ≤ 2T + 1 + T √(2T + 1)` and `N_E(T) ≤ 1 + 4T + 6T²`. -/
public theorem soria_upper_counts {d : Fin 4 → ℕ}
    {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    (hC : ∀ I ∈ E, ∀ J ∈ E, RectanglesIntersect I J →
      (_root_.Zygmund.DyadicFamilies.coupledOrder.map (factorSign I J)).signVariations ≤ 1)
    (T : ℕ) :
    (pairwiseWidthCount E T : ℝ) ≤ 2 * T + 1 + T * Real.sqrt (2 * T + 1) ∧
      pairwiseDistinctCount E T ≤ 1 + 4 * T + 6 * T ^ 2 := by
  exact soria_upper_counts_of_coupled hE ((coupledCharacterization d E).1.2 hC) T

/-- Polynomial growth forms of the incomparable vectors with two distinguished coordinates:
`W_E(T) ≤ 4 (T + 1)^{3/2}` and `N_E(T) ≤ 6 (T + 1)^2` for every `T ≥ 0`. -/
public theorem soria_upper_counts_real_growth {d : Fin 4 → ℕ}
    {D : ∀ i, CubeGrid (d i)} {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles D)
    (hC : CoupledWeaklyIncomparable E) (T : ℕ) :
    (pairwiseWidthCount E T : ℝ) ≤ 4 * ((T : ℝ) + 1) ^ (3 / 2 : ℝ) ∧
      (pairwiseDistinctCount E T : ℝ) ≤ 6 * ((T : ℝ) + 1) ^ (2 : ℝ) := by
  obtain ⟨hW, hN⟩ := soria_upper_counts_of_coupled hE hC T
  refine ⟨?_, ?_⟩
  · have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    have hu1 : (1 : ℝ) ≤ (T : ℝ) + 1 := le_add_of_nonneg_left hT0
    have hu0 : (0 : ℝ) < (T : ℝ) + 1 := lt_of_lt_of_le zero_lt_one hu1
    have hrpow : ((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1) ≤ ((T : ℝ) + 1) ^ (3 / 2 : ℝ) := by
      have hsq : (((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1)) ^ 2 =
          (((T : ℝ) + 1) ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hu0.le, ← Real.rpow_natCast (((T : ℝ) + 1) ^ (3 / 2 : ℝ)),
          ← Real.rpow_mul hu0.le, show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        ring
      exact (pow_le_pow_iff_left₀ (mul_nonneg hu0.le (Real.sqrt_nonneg _))
        (Real.rpow_nonneg hu0.le _) two_ne_zero).1 (le_of_eq hsq)
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((T : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((T : ℝ) + 1) := Real.sqrt_le_sqrt hu1
    have h2T : 2 * (T : ℝ) + 1 ≤ 2 * ((T : ℝ) + 1) := by
      rw [mul_add, mul_one]
      exact add_le_add le_rfl (by norm_num)
    have h4T : 2 * (T : ℝ) + 1 ≤ (2 : ℝ) ^ 2 * ((T : ℝ) + 1) := by
      have heq : 2 * (T : ℝ) + 1 + (2 * (T : ℝ) + 3) = (2 : ℝ) ^ 2 * ((T : ℝ) + 1) := by ring
      rw [← heq]
      exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (by norm_num) hT0) (by norm_num))
    have hsqrt2 : Real.sqrt (2 * (T : ℝ) + 1) ≤ 2 * Real.sqrt ((T : ℝ) + 1) := by
      calc Real.sqrt (2 * (T : ℝ) + 1)
          ≤ Real.sqrt ((2 : ℝ) ^ 2 * ((T : ℝ) + 1)) := Real.sqrt_le_sqrt h4T
        _ = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt ((T : ℝ) + 1) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt ((T : ℝ) + 1) := by rw [Real.sqrt_sq (by norm_num)]
    have hp1 : 2 * (T : ℝ) + 1 ≤ 2 * (((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1)) := by
      calc 2 * (T : ℝ) + 1
          ≤ 2 * ((T : ℝ) + 1) := h2T
        _ = 2 * (((T : ℝ) + 1) * 1) := by ring
        _ ≤ 2 * (((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt1 hu0.le) (by norm_num)
    have hp2 : (T : ℝ) * Real.sqrt (2 * (T : ℝ) + 1) ≤
        2 * (((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1)) := by
      calc (T : ℝ) * Real.sqrt (2 * (T : ℝ) + 1)
          ≤ ((T : ℝ) + 1) * (2 * Real.sqrt ((T : ℝ) + 1)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) hsqrt2 (Real.sqrt_nonneg _) hu0.le
        _ = 2 * (((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1)) := by ring
    calc (pairwiseWidthCount E T : ℝ)
        ≤ 2 * (T : ℝ) + 1 + (T : ℝ) * Real.sqrt (2 * (T : ℝ) + 1) := hW
      _ ≤ 2 * (((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1)) +
          2 * (((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1)) := add_le_add hp1 hp2
      _ = 4 * (((T : ℝ) + 1) * Real.sqrt ((T : ℝ) + 1)) := by ring
      _ ≤ 4 * ((T : ℝ) + 1) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_left hrpow (by norm_num)
  · have hN' : pairwiseDistinctCount E T ≤ 6 * (T + 1) ^ 2 := by
      calc pairwiseDistinctCount E T ≤ 1 + 4 * T + 6 * T ^ 2 := hN
        _ ≤ 6 * (T + 1) ^ 2 := by
            have : 6 * (T + 1) ^ 2 = 6 * T ^ 2 + 12 * T + 6 := by ring
            omega
    have hNr : (pairwiseDistinctCount E T : ℝ) ≤ ((6 * (T + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.2 hN'
    rw [show ((T : ℝ) + 1) ^ (2 : ℝ) = ((T : ℝ) + 1) ^ (2 : ℕ) from by
      rw [← Real.rpow_natCast]; norm_num]
    push_cast at hNr
    exact hNr

/-! ## Four-parameter Soria lower count (the sharpness of the incomparable count for (s,t,st,st^2)) -/

/-- Zero-shift dyadic cubes coincide with the cubes of `Zygmund.Dyadic.Geometry.standardDyadicGrid`. -/
public theorem shiftedCubes_zero_eq_standardDyadicGrid {n : ℕ} (k : ℤ) :
    shiftedCubes (fun _ : Fin n => (0 : Fin 3)) k =
      (Zygmund.Dyadic.Geometry.standardDyadicGrid n).cubes k := by
  ext Q
  simp only [shiftedCubes, Set.mem_ofPred_eq, Fin.val_zero, Nat.cast_zero, zero_div, mul_zero,
    add_zero]
  change (∃ z : Fin n → ℤ, ∀ j, Q.lower j = (2 : ℝ) ^ k * (z j : ℝ) ∧
      Q.upper j = Q.lower j + (2 : ℝ) ^ k) ↔
    Q ∈ Set.range (Zygmund.Dyadic.Geometry.standardDyadicCube (d := n) (-k))
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply BoxIntegral.Box.ext
    intro x
    simp only [BoxIntegral.Box.mem_def, Zygmund.Dyadic.Geometry.standardDyadicCube,
      Zygmund.Dyadic.Geometry.rootBox, neg_neg]
    refine forall_congr' fun j => ?_
    rw [(hz j).2, (hz j).1]
  · rintro ⟨z, rfl⟩
    refine ⟨z, fun j => ?_⟩
    simp [Zygmund.Dyadic.Geometry.standardDyadicCube, Zygmund.Dyadic.Geometry.rootBox]

/-- Soria's standard dyadic family equals the scale-rectangle family of `(s, t, st, st²)`
on the standard dyadic product grid in `ℝ⁴`. -/
public theorem soriaStandardFamily_eq_scaleRectangles :
    Soria.soriaStandardFamily =
      scaleRectangles (fun _ : Fin 4 => Zygmund.Dyadic.Geometry.standardDyadicGrid 1)
        Soria.soriaScales := by
  ext R
  simp only [Soria.soriaStandardFamily, scaleRectangles, Set.mem_ofPred_eq,
    shiftedCubes_zero_eq_standardDyadicGrid]

/-- Soria's standard dyadic family lies in the standard dyadic product grid in `ℝ⁴`. -/
public theorem soriaStandardFamily_subset_standardGrid :
    Soria.soriaStandardFamily ⊆
      gridRectangles (fun _ : Fin 4 => Zygmund.Dyadic.Geometry.standardDyadicGrid 1) := by
  rw [soriaStandardFamily_eq_scaleRectangles]
  rintro R ⟨κ, -, hκ⟩ i
  exact ⟨κ i, hκ i⟩

/-- Soria's standard dyadic family is coupled weakly incomparable in the order `(1, 3, 4, 2)`. -/
public theorem soriaStandardFamily_coupled :
    CoupledWeaklyIncomparable Soria.soriaStandardFamily := by
  rw [soriaStandardFamily_eq_scaleRectangles]
  exact soriaCoupled Soria.scalarDims (fun _ => Zygmund.Dyadic.Geometry.standardDyadicGrid 1)
    (fun _ => Nat.zero_lt_one)

/-- **A lower count for Soria's family** (the sharpness of the incomparable count for (s,t,st,st^2)): for the standard
dyadic rectangles `Soria.soriaStandardFamily` in `ℝ⁴` with side lengths `(s, t, st, st²)`,
`W_E(N² - 1) ≥ N³` for every integer `N ≥ 2`. -/
public theorem soria_lower_count {N : ℕ} (hN : 2 ≤ N) :
    N ^ 3 ≤ pairwiseWidthCount Soria.soriaStandardFamily (N ^ 2 - 1) := by
  let L : ℤ := 4 * N
  let gen : Soria.ScaleIndex N → Fin 4 → ℤ := fun z =>
    ![((N : ℤ) + 2 * (z.1 : ℤ)) * L ^ 2 - L * (z.2.1 : ℤ) + 3 * (z.2.2 : ℤ),
      ((N : ℤ) - (z.1 : ℤ)) * L ^ 2 + L * (z.2.1 : ℤ) - 2 * (z.2.2 : ℤ),
      (2 * (N : ℤ) + (z.1 : ℤ)) * L ^ 2 + (z.2.2 : ℤ),
      3 * (N : ℤ) * L ^ 2 + L * (z.2.1 : ℤ) - (z.2.2 : ℤ)]
  let rect : Soria.ScaleIndex N → Rectangle Soria.scalarDims :=
    fun z i => Soria.cornerInterval (gen z i)
  -- The generation table satisfies `n₃ = n₁ + n₂` and `n₄ = n₂ + n₃`, so `I_z ∈ E`.
  have hrect_mem : ∀ z : Soria.ScaleIndex N, rect z ∈ Soria.soriaStandardFamily := by
    intro z
    refine ⟨fun i => -gen z i, ⟨(-gen z 0, -gen z 1), ?_⟩,
      fun i => Soria.cornerInterval_mem_shiftedCubes (gen z i)⟩
    funext i
    fin_cases i
    · rfl
    · rfl
    · change -(((N : ℤ) + 2 * (z.1 : ℤ)) * L ^ 2 - L * (z.2.1 : ℤ) + 3 * (z.2.2 : ℤ)) +
          -(((N : ℤ) - (z.1 : ℤ)) * L ^ 2 + L * (z.2.1 : ℤ) - 2 * (z.2.2 : ℤ)) =
        -((2 * (N : ℤ) + (z.1 : ℤ)) * L ^ 2 + (z.2.2 : ℤ))
      ring
    · change -(((N : ℤ) + 2 * (z.1 : ℤ)) * L ^ 2 - L * (z.2.1 : ℤ) + 3 * (z.2.2 : ℤ)) +
          2 * -(((N : ℤ) - (z.1 : ℤ)) * L ^ 2 + L * (z.2.1 : ℤ) - 2 * (z.2.2 : ℤ)) =
        -(3 * (N : ℤ) * L ^ 2 + L * (z.2.1 : ℤ) - (z.2.2 : ℤ))
      ring
  -- Scale separation in the Soria example (`b = 1`): `kᵢ(z) < kᵢ(z') → nᵢ(z) + 1 ≤ nᵢ(z')`.
  have hsep : ∀ (z z' : Soria.ScaleIndex N) (i : Fin 4),
      Soria.soriaGroup N z i < Soria.soriaGroup N z' i → gen z i + 1 ≤ gen z' i := by
    intro z z' i h
    have hu := z.1.is_lt; have hv := z.2.1.is_lt; have hj := z.2.2.is_lt
    have hu' := z'.1.is_lt; have hv' := z'.2.1.is_lt; have hj' := z'.2.2.is_lt
    obtain ⟨hu0, hu1⟩ := Soria.fin_cast_bounds z.1
    obtain ⟨hv0, hv1⟩ := Soria.fin_cast_bounds z.2.1
    obtain ⟨hj0, hj1⟩ := Soria.fin_cast_bounds z.2.2
    obtain ⟨hu0', hu1'⟩ := Soria.fin_cast_bounds z'.1
    obtain ⟨hv0', hv1'⟩ := Soria.fin_cast_bounds z'.2.1
    obtain ⟨hj0', hj1'⟩ := Soria.fin_cast_bounds z'.2.2
    have hn : (2 : ℤ) ≤ N := by exact_mod_cast hN
    fin_cases i
    · change (z.1 : ℕ) * N + (N - 1 - (z.2.1 : ℕ)) + 1 <
        (z'.1 : ℕ) * N + (N - 1 - (z'.2.1 : ℕ)) + 1 at h
      have hlex := (Soria.digit_lt_iff (N := N) (p := z.1) (q := N - 1 - z.2.1)
        (p' := z'.1) (q' := N - 1 - z'.2.1) (by omega) (by omega)).1 (by omega)
      have hlexZ : (z.1 : ℤ) < z'.1 ∨ ((z.1 : ℤ) = z'.1 ∧ (z'.2.1 : ℤ) < z.2.1) := by omega
      have h1 := Soria.soria_sep_first hn hv0 hv1' hj1 hj0' hlexZ
      have e1 : gen z 0 = (N : ℤ) * (4 * N) ^ 2 +
          (2 * (4 * N) ^ 2 * (z.1 : ℤ) - 4 * N * (z.2.1 : ℤ) + 3 * (z.2.2 : ℤ)) := by
        change ((N : ℤ) + 2 * (z.1 : ℤ)) * L ^ 2 - L * (z.2.1 : ℤ) + 3 * (z.2.2 : ℤ) = _
        dsimp only [L]; ring
      have e2 : gen z' 0 = (N : ℤ) * (4 * N) ^ 2 +
          (2 * (4 * N) ^ 2 * (z'.1 : ℤ) - 4 * N * (z'.2.1 : ℤ) + 3 * (z'.2.2 : ℤ)) := by
        change ((N : ℤ) + 2 * (z'.1 : ℤ)) * L ^ 2 - L * (z'.2.1 : ℤ) + 3 * (z'.2.2 : ℤ) = _
        dsimp only [L]; ring
      show gen z 0 + 1 ≤ gen z' 0
      rw [e1, e2]
      omega
    · change (N - 1 - (z.1 : ℕ)) * N + (z.2.1 : ℕ) + 1 <
        (N - 1 - (z'.1 : ℕ)) * N + (z'.2.1 : ℕ) + 1 at h
      have hlex := (Soria.digit_lt_iff (p := N - 1 - z.1) (q := z.2.1)
        (p' := N - 1 - z'.1) (q' := z'.2.1) hv hv').1 (by omega)
      have hlexZ : (z'.1 : ℤ) < z.1 ∨ ((z.1 : ℤ) = z'.1 ∧ (z.2.1 : ℤ) < z'.2.1) := by omega
      have h2 := Soria.soria_sep_second hn hv1 hv0' hj0 hj1' hlexZ
      have e1 : gen z 1 = (N : ℤ) * (4 * N) ^ 2 +
          (-((4 * N) ^ 2 * (z.1 : ℤ)) + 4 * N * (z.2.1 : ℤ) - 2 * (z.2.2 : ℤ)) := by
        change ((N : ℤ) - (z.1 : ℤ)) * L ^ 2 + L * (z.2.1 : ℤ) - 2 * (z.2.2 : ℤ) = _
        dsimp only [L]; ring
      have e2 : gen z' 1 = (N : ℤ) * (4 * N) ^ 2 +
          (-((4 * N) ^ 2 * (z'.1 : ℤ)) + 4 * N * (z'.2.1 : ℤ) - 2 * (z'.2.2 : ℤ)) := by
        change ((N : ℤ) - (z'.1 : ℤ)) * L ^ 2 + L * (z'.2.1 : ℤ) - 2 * (z'.2.2 : ℤ) = _
        dsimp only [L]; ring
      show gen z 1 + 1 ≤ gen z' 1
      rw [e1, e2]
      omega
    · change (z.1 : ℕ) * N + (z.2.2 : ℕ) + 1 <
        (z'.1 : ℕ) * N + (z'.2.2 : ℕ) + 1 at h
      have hlex := (Soria.digit_lt_iff (p := z.1) (q := z.2.2)
        (p' := z'.1) (q' := z'.2.2) hj hj').1 (by omega)
      have hlexZ : (z.1 : ℤ) < z'.1 ∨ ((z.1 : ℤ) = z'.1 ∧ (z.2.2 : ℤ) < z'.2.2) := by omega
      have h3 := Soria.soria_sep_third hn hj1 hj0' hlexZ
      have e1 : gen z 2 = 2 * (N : ℤ) * (4 * N) ^ 2 + ((4 * N) ^ 2 * (z.1 : ℤ) + (z.2.2 : ℤ)) := by
        change (2 * (N : ℤ) + (z.1 : ℤ)) * L ^ 2 + (z.2.2 : ℤ) = _
        dsimp only [L]; ring
      have e2 : gen z' 2 = 2 * (N : ℤ) * (4 * N) ^ 2 + ((4 * N) ^ 2 * (z'.1 : ℤ) + (z'.2.2 : ℤ)) := by
        change (2 * (N : ℤ) + (z'.1 : ℤ)) * L ^ 2 + (z'.2.2 : ℤ) = _
        dsimp only [L]; ring
      show gen z 2 + 1 ≤ gen z' 2
      rw [e1, e2]
      omega
    · change (z.2.1 : ℕ) * N + (N - 1 - (z.2.2 : ℕ)) + 1 <
        (z'.2.1 : ℕ) * N + (N - 1 - (z'.2.2 : ℕ)) + 1 at h
      have hlex := (Soria.digit_lt_iff (N := N) (p := z.2.1) (q := N - 1 - z.2.2)
        (p' := z'.2.1) (q' := N - 1 - z'.2.2) (by omega) (by omega)).1 (by omega)
      have hlexZ : (z.2.1 : ℤ) < z'.2.1 ∨ ((z.2.1 : ℤ) = z'.2.1 ∧ (z'.2.2 : ℤ) < z.2.2) := by omega
      have h4 := Soria.soria_sep_fourth hn hj0 hj1' hlexZ
      have e1 : gen z 3 = 3 * (N : ℤ) * (4 * N) ^ 2 + (4 * N * (z.2.1 : ℤ) - (z.2.2 : ℤ)) := by
        change 3 * (N : ℤ) * L ^ 2 + L * (z.2.1 : ℤ) - (z.2.2 : ℤ) = _
        dsimp only [L]; ring
      have e2 : gen z' 3 = 3 * (N : ℤ) * (4 * N) ^ 2 + (4 * N * (z'.2.1 : ℤ) - (z'.2.2 : ℤ)) := by
        change 3 * (N : ℤ) * L ^ 2 + L * (z'.2.1 : ℤ) - (z'.2.2 : ℤ) = _
        dsimp only [L]; ring
      show gen z 3 + 1 ≤ gen z' 3
      rw [e1, e2]
      omega
  have hgroup_le : ∀ {z z' : Soria.ScaleIndex N} {i : Fin 4},
      gen z' i ≤ gen z i → Soria.soriaGroup N z' i ≤ Soria.soriaGroup N z i := by
    intro z z' i hle
    by_contra hlt
    have := hsep z z' i (not_le.1 hlt)
    omega
  -- Identities `k₁ + k₂ = N² + 1` and `k₃ + k₄ = (u + v + 1)N + 1` give incomparability.
  have hk12 : ∀ z : Soria.ScaleIndex N,
      Soria.soriaGroup N z 0 + Soria.soriaGroup N z 1 = N ^ 2 + 1 := by
    intro z
    have hu := z.1.is_lt; have hv := z.2.1.is_lt
    show ((z.1 : ℕ) * N + (N - 1 - (z.2.1 : ℕ)) + 1) +
        ((N - 1 - (z.1 : ℕ)) * N + (z.2.1 : ℕ) + 1) = N ^ 2 + 1
    have h1 : (z.1 : ℕ) * N + (N - 1 - (z.1 : ℕ)) * N = (N - 1) * N := by
      rw [← add_mul, show (z.1 : ℕ) + (N - 1 - (z.1 : ℕ)) = N - 1 by omega]
    have h2 : (N - 1) * N + N = N ^ 2 := by
      rw [sq, ← Nat.succ_mul]; congr 1; omega
    omega
  have hk34 : ∀ z : Soria.ScaleIndex N,
      Soria.soriaGroup N z 2 + Soria.soriaGroup N z 3 =
        ((z.1 : ℕ) + (z.2.1 : ℕ) + 1) * N + 1 := by
    intro z
    have hj := z.2.2.is_lt
    show ((z.1 : ℕ) * N + (z.2.2 : ℕ) + 1) +
        ((z.2.1 : ℕ) * N + (N - 1 - (z.2.2 : ℕ)) + 1) =
      ((z.1 : ℕ) + (z.2.1 : ℕ) + 1) * N + 1
    have h1 : ((z.1 : ℕ) + (z.2.1 : ℕ) + 1) * N =
        (z.1 : ℕ) * N + (z.2.1 : ℕ) * N + N := by ring
    omega
  have hk_incomp : ∀ {z z' : Soria.ScaleIndex N}, z ≠ z' →
      ∃ i : Fin 4, Soria.soriaGroup N z i < Soria.soriaGroup N z' i := by
    intro z z' hne
    by_cases huv : (z.1 : ℕ) = z'.1 ∧ (z.2.1 : ℕ) = z'.2.1
    · obtain ⟨hu, hv⟩ := huv
      have hjne : (z.2.2 : ℕ) ≠ z'.2.2 := fun hj =>
        hne (Prod.ext (Fin.ext hu) (Prod.ext (Fin.ext hv) (Fin.ext hj)))
      have h34 : Soria.soriaGroup N z 2 + Soria.soriaGroup N z 3 =
          Soria.soriaGroup N z' 2 + Soria.soriaGroup N z' 3 := by
        rw [hk34 z, hk34 z', hu, hv]
      have h3ne : Soria.soriaGroup N z 2 ≠ Soria.soriaGroup N z' 2 := by
        show (z.1 : ℕ) * N + (z.2.2 : ℕ) + 1 ≠ (z'.1 : ℕ) * N + (z'.2.2 : ℕ) + 1
        rw [hu]; omega
      rcases lt_or_gt_of_ne h3ne with h3 | h3
      · exact ⟨2, h3⟩
      · exact ⟨3, by omega⟩
    · have h12 : Soria.soriaGroup N z 0 + Soria.soriaGroup N z 1 =
          Soria.soriaGroup N z' 0 + Soria.soriaGroup N z' 1 := by
        rw [hk12 z, hk12 z']
      have h1ne : Soria.soriaGroup N z 0 ≠ Soria.soriaGroup N z' 0 := by
        intro heq
        have hv := z.2.1.is_lt; have hv' := z'.2.1.is_lt
        change (z.1 : ℕ) * N + (N - 1 - (z.2.1 : ℕ)) + 1 =
          (z'.1 : ℕ) * N + (N - 1 - (z'.2.1 : ℕ)) + 1 at heq
        have hd := (Soria.digit_eq_iff (N := N) (p := z.1) (q := N - 1 - z.2.1)
          (p' := z'.1) (q' := N - 1 - z'.2.1) (by omega) (by omega)).1 (by omega)
        exact huv ⟨hd.1, by omega⟩
      rcases lt_or_gt_of_ne h1ne with h1 | h1
      · exact ⟨0, h1⟩
      · exact ⟨1, by omega⟩
  -- Define `H = {I_z}` and the labels `rᵢ(I_zⁱ) = N² - kᵢ(z)`.
  let H : Finset (Rectangle Soria.scalarDims) := Finset.univ.image rect
  let r : ∀ i : Fin 4, BoxIntegral.Box (Fin (Soria.scalarDims i)) → Fin (N ^ 2 - 1 + 1) :=
    fun i Q => if h : ∃ z : Soria.ScaleIndex N, rect z i = Q then
      ⟨N ^ 2 - Soria.soriaGroup N h.choose i, by
        have ⟨h1, h2⟩ := Soria.soriaGroup_mem_Icc h.choose i; omega⟩
    else 0
  have hr_val : ∀ (z : Soria.ScaleIndex N) (i : Fin 4),
      (r i (rect z i) : ℕ) = N ^ 2 - Soria.soriaGroup N z i := by
    intro z i
    have hex : ∃ w : Soria.ScaleIndex N, rect w i = rect z i := ⟨z, rfl⟩
    simp only [r, dite_eq_left hex]
    have hgen : gen hex.choose i = gen z i := Soria.cornerInterval_injective hex.choose_spec
    have hk : Soria.soriaGroup N hex.choose i = Soria.soriaGroup N z i :=
      le_antisymm (hgroup_le hgen.le) (hgroup_le hgen.ge)
    rw [hk]
  have h0_mem : ∀ z : Soria.ScaleIndex N, (0 : Point Soria.scalarDims) ∈ rectangleIco (rect z) := by
    intro z i j
    exact ⟨le_of_eq (Soria.cornerInterval_lower _ _), by
      rw [show (rect z i).upper j = (2 : ℝ) ^ (-gen z i) from Soria.cornerInterval_upper _ _]
      exact zpow_pos (by norm_num) _⟩
  have hadm : AdmissiblePairwiseLabels Soria.soriaStandardFamily (N ^ 2 - 1) H r := by
    refine ⟨?_, ?_, ?_⟩
    · intro I hI
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hI)
      exact hrect_mem z
    · intro I hI J hJ
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hI
      obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 hJ
      exact ⟨0, h0_mem z, h0_mem z'⟩
    · intro i Q hQ Q' hQ' hsub
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 hQ
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hQ'
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hI
      obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 hJ
      have hgen : gen z' i ≤ gen z i :=
        Soria.le_of_cornerInterval_subset (BoxIntegral.Box.coe_subset_coe.2 (cubeIco_subset_iff.1 hsub))
      have hk := hgroup_le hgen
      change (r i (rect z i) : ℕ) ≤ (r i (rect z' i) : ℕ)
      rw [hr_val z i, hr_val z' i]
      omega
  have hinj : Function.Injective (fun z : Soria.ScaleIndex N => LabelCounting.labelVector r (rect z)) := by
    intro z z' h
    by_contra hne
    obtain ⟨i, hi⟩ := hk_incomp hne
    have h1 := congrArg (fun v => ((v i : Fin _) : ℕ)) h
    simp only [LabelCounting.labelVector] at h1
    rw [hr_val z i, hr_val z' i] at h1
    have b1 := (Soria.soriaGroup_mem_Icc z' i).2
    omega
  have hanti : IsIncomparable (LabelCounting.labelImage r H) := by
    intro a ha c hc hne hac
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hI
    obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 hJ
    have hzz : z ≠ z' := fun h => hne (by rw [h])
    obtain ⟨i, hi⟩ := hk_incomp hzz
    have h1 : ((LabelCounting.labelVector r (rect z) i : Fin _) : ℕ) ≤
        ((LabelCounting.labelVector r (rect z') i : Fin _) : ℕ) := hac i
    simp only [LabelCounting.labelVector] at h1
    rw [hr_val z i, hr_val z' i] at h1
    have b1 := (Soria.soriaGroup_mem_Icc z' i).2
    omega
  have hcard : (LabelCounting.labelImage r H).card = N ^ 3 := by
    dsimp only [H]
    rw [LabelCounting.labelImage, Finset.image_image,
      Finset.card_image_of_injective (f := LabelCounting.labelVector r ∘ rect) _ hinj,
      Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    ring
  calc N ^ 3 = (LabelCounting.labelImage r H).card := hcard.symm
    _ ≤ ambientWidth (LabelCounting.labelImage r H) := card_le_ambientWidth Finset.Subset.rfl hanti
    _ ≤ pairwiseWidthCount Soria.soriaStandardFamily (N ^ 2 - 1) :=
        ambientWidth_labelImage_le_pairwiseWidthCount hadm

/-- The width lower bound of the sharpness of the incomparable count for (s,t,st,st^2) for the pairwise-intersecting count.
-/
public theorem soria_lower_count_iff_soriaWidthLower :
    (∀ N : ℕ, 2 ≤ N → N ^ 3 ≤ pairwiseWidthCount Soria.soriaStandardFamily (N ^ 2 - 1)) ↔
      Soria.SoriaWidthLower := by
  unfold Soria.SoriaWidthLower
  exact forall₂_congr fun N _ => by
    rw [pairwiseWidthCount_eq_widthCount soriaStandardFamily_subset_standardGrid (N ^ 2 - 1)]

end Zygmund.DyadicFamilies.HalfOpen.Counts.Polynomial
