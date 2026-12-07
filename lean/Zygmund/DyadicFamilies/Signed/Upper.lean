module

public import Zygmund.DyadicFamilies.SignedEstimates.RectangleEstimates
public import Zygmund.Continuous.BoundsFromDyadicCounts

/-!
# Dyadic endpoint bounds by counting labels

This module specifies the upper endpoint estimates for dyadic families weakly incomparable
with mixed signs (the dyadic endpoint under weak incomparability with mixed signs, the `m = 2` nested-family remark,
the dyadic Zygmund estimate by counting) and for continuous separately monotone Zygmund graph families
nondecreasing in at least one variable (the maximal estimates for separately monotone maps), proved via the label-count
route (the weak incomparability with mixed signs and the width part of the counting principle for geometric maximal operators).

The conditional forms (`*_of_countTheorem`) assume `LabelCounting.LabelCountEndpoint`
explicitly so that the endpoint estimate follows from the width count, while the
unconditional theorems instantiate them with `LabelCounting.labelCountEndpoint`.
-/

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Weighted
open scoped ENNReal

namespace Zygmund.DyadicFamilies.HalfOpen.Signed.Upper

/-! ## Separate monotonicity predicates -/

/-- A discrete scale map `Φ : ℤⁿ → ℤ` is separately monotone when in each coordinate `i` it
is either nondecreasing or nonincreasing with the remaining coordinates fixed. -/
@[expose] public def SeparatelyMonotoneInt {n : ℕ} (Phi : (Fin n → ℤ) → ℤ) : Prop :=
  ∀ i : Fin n, _root_.Zygmund.DyadicFamilies.MonotoneIn Phi i ∨ _root_.Zygmund.DyadicFamilies.AntitoneIn Phi i

/-- A continuous scale map `φ : (0, ∞)ⁿ → (0, ∞)` is separately monotone when in each
coordinate `i` it is either nondecreasing or nonincreasing with the remaining coordinates
fixed. -/
@[expose] public def SeparatelyMonotoneReal {n : ℕ}
    (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) : Prop :=
  ∀ i : Fin n, _root_.Zygmund.DyadicFamilies.Continuous.MonotoneIn phi i ∨ _root_.Zygmund.DyadicFamilies.Continuous.AntitoneIn phi i

/-! ## Dyadic endpoint under weak incomparability with mixed signs -/

/-- Real-power form of the weak incomparability with mixed signs: for `m ≥ 2` and a grid family `E` weakly
incomparable with mixed signs `(P, Pᶜ)`, the width count satisfies
`W_E(T) ≤ 2^{m - 2} (T + 1)^{m - 2}` for every `T : ℕ`. -/
public theorem signedWidthCount_rpow {m : ℕ} (d : Fin m → ℕ) (hm : 2 ≤ m)
    (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m))
    (hE : E ⊆ gridRectangles D) (hP : _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P) (T : ℕ) :
    (_root_.Zygmund.DyadicFamilies.LabelCounting.widthCount E T : ℝ) ≤
      (2 : ℝ) ^ (m - 2) * ((T : ℝ) + 1) ^ ((m : ℝ) - 2) := by
  have hcast : (m : ℝ) - 2 = ((m - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm]
    norm_num
  rw [hcast, Real.rpow_natCast]
  calc (_root_.Zygmund.DyadicFamilies.LabelCounting.widthCount E T : ℝ)
      ≤ (((2 * T + 1) ^ (m - 2) : ℕ) : ℝ) := by
        exact_mod_cast _root_.Zygmund.DyadicFamilies.Signed.signedWidthCount d D E P hE hP T
    _ = (2 * (T : ℝ) + 1) ^ (m - 2) := by push_cast; ring
    _ ≤ (2 * ((T : ℝ) + 1)) ^ (m - 2) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (m - 2)
    _ = (2 : ℝ) ^ (m - 2) * ((T : ℝ) + 1) ^ (m - 2) := mul_pow _ _ _

/-- **Dyadic endpoint under weak incomparability with mixed signs**,
parameterized by the width part of the counting principle for geometric maximal operators (`LabelCountEndpoint`). Holds for all
`m ≥ 2` and `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`, with constant depending only on `m, d, s, A`. -/
public theorem signedDyadic_of_countTheorem {m : ℕ} (d : Fin m → ℕ)
    (hcount : _root_.Zygmund.DyadicFamilies.LabelCounting.LabelCountEndpoint d)
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m)),
        E ⊆ gridRectangles D → _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P →
        _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate (weightedMeasure w) rectangle E
          ((m : ℝ) - 2) C := by
  have hα : (0 : ℝ) ≤ (m : ℝ) - 2 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨C, hC⟩ := hcount hm hd s hs A ((2 : ℝ) ^ (m - 2)) ((m : ℝ) - 2) hα
  refine ⟨C, fun w hw hchar D E P hE hP f hf lam hlam => ?_⟩
  have hbound := hC w hw hchar D E hE (signedWidthCount_rpow d hm D E P hE hP) f hf lam hlam
  simpa only [_root_.Zygmund.DyadicFamilies.FixedFamily.logPowerOrlicz,
    _root_.Zygmund.DyadicFamilies.Continuous.setAverageMaximal_rectangle_eq_measureMaximal] using hbound

/-- **Dyadic endpoint under weak incomparability with mixed signs**,
for all `m ≥ 2` and `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`, via the weak incomparability with mixed signs and
the counting principle for geometric maximal operators. -/
public theorem signedDyadic {m : ℕ} (d : Fin m → ℕ)
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m)),
        E ⊆ gridRectangles D → _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P →
        _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate (weightedMeasure w) rectangle E
          ((m : ℝ) - 2) C := by
  exact signedDyadic_of_countTheorem d (_root_.Zygmund.DyadicFamilies.LabelCounting.labelCountEndpoint d) hm hd s hs A

/-- **Dyadic endpoint under weak incomparability with mixed signs**,
stated in the half-open `[lower, upper)` rectangle convention. -/
public theorem signedDyadic_rectangleIco {m : ℕ} (d : Fin m → ℕ)
    (hm : 2 ≤ m) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m)),
        E ⊆ gridRectangles D → _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P →
        _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate (weightedMeasure w) rectangleIco E
          ((m : ℝ) - 2) C := by
  obtain ⟨C, hC⟩ := signedDyadic d hm hd s hs A
  refine ⟨C, fun w hw hchar D E P hE hP => ?_⟩
  rw [← _root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate,
    _root_.Zygmund.DyadicFamilies.Continuous.endpointBound_rectangleIco_iff_of_grid hE w,
    _root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate]
  exact hC w hw hchar D E P hE hP

/-- **Dyadic endpoint under weak incomparability with mixed signs**,
with a single constant depending only on `m`, the total dimension `∑ i, d i`, `s` and `A`. -/
public theorem signedDyadic_uniform (m : ℕ) (hm : 2 ≤ m) (totalDim : ℕ)
    (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ w : Point d → ℝ, IsWeight w →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ (D : ∀ i, CubeGrid (d i)) (E : Set (Rectangle d)) (P : Finset (Fin m)),
          E ⊆ gridRectangles D → _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P →
          _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate (weightedMeasure w) rectangle E
            ((m : ℝ) - 2) C := by
  exact _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims totalDim _
    (fun d C C' hCC' h w hw hchar D E P hE hP =>
      (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate _ _ _ _ _).1
        (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_of_le_const
          ((_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate _ _ _ _ _).2
            (h w hw hchar D E P hE hP)) hCC'))
    (fun d hd => signedDyadic d hm hd s hs A)

/-- For two parameters, intersecting members of the signed family are nested.

-/
public theorem signedNestedWeak_two (d : Fin 2 → ℕ) (D : ∀ i, CubeGrid (d i))
    (E : Set (Rectangle d)) (P : Finset (Fin 2))
    (hE : E ⊆ gridRectangles D) (hP : _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable E P)
    (μ : Measure (Point d)) :
    _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate μ rectangleIco E 0 1 ∧
      _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate μ rectangle E 0 1 := by
  exact ⟨_root_.Zygmund.DyadicFamilies.Signed.signedNestedWeak d D E P hE hP μ,
    _root_.Zygmund.DyadicFamilies.Signed.signedNestedWeak_rectangle hE hP μ⟩

/-! ## Dyadic Zygmund estimate by counting -/

/-- Applying the one monotone relation with nonempty `A₊`: if `Φ : ℤⁿ → ℤ` is separately monotone
and nondecreasing in at least one variable, then `𝒵_Φ` is weakly incomparable with mixed
signs `(A₊, A₋ ∪ {m})`. -/
public theorem exists_signedWeaklyIncomparable_dyadicZygmund {n : ℕ}
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    (Phi : (Fin n → ℤ) → ℤ) (hsep : SeparatelyMonotoneInt Phi)
    (hinc : ∃ i : Fin n, _root_.Zygmund.DyadicFamilies.MonotoneIn Phi i) :
    ∃ P : Finset (Fin (n + 1)),
      _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable (dyadicZygmundRectangles D Phi) P := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun i => _root_.Zygmund.DyadicFamilies.MonotoneIn Phi i
  obtain ⟨i₀, hi₀⟩ := hinc
  have hAne : A.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hmono : ∀ i ∈ A, _root_.Zygmund.DyadicFamilies.MonotoneIn Phi i := fun i hi => (Finset.mem_filter.1 hi).2
  have hanti : ∀ i ∉ A, _root_.Zygmund.DyadicFamilies.AntitoneIn Phi i := fun i hi => by
    have hnot : ¬ _root_.Zygmund.DyadicFamilies.MonotoneIn Phi i := fun hm =>
      hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hm⟩)
    exact (hsep i).resolve_left hnot
  exact ⟨A.map Fin.castSuccEmb, _root_.Zygmund.DyadicFamilies.signedGraph n d D Phi A hd hAne hmono hanti⟩

/-- **Dyadic Zygmund estimate by counting**, parameterized by
`LabelCountEndpoint`: for `m = n + 1 ≥ 2`, `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`, and separately
monotone `Φ : ℤⁿ → ℤ` nondecreasing in at least one variable, `𝒵_Φ` satisfies the weak
`L(log L)^{m-2}` endpoint estimate uniformly in `Φ`. -/
public theorem dyadicZygmundCounting_of_countTheorem {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hcount : _root_.Zygmund.DyadicFamilies.LabelCounting.LabelCountEndpoint d)
    (hn : 1 ≤ n) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ),
        SeparatelyMonotoneInt Phi → (∃ i : Fin n, _root_.Zygmund.DyadicFamilies.MonotoneIn Phi i) →
        _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate (weightedMeasure w) rectangle
          (dyadicZygmundRectangles D Phi) ((n : ℝ) - 1) C := by
  obtain ⟨C, hC⟩ := signedDyadic_of_countTheorem d hcount (by omega) hd s hs A
  refine ⟨C, fun w hw hchar D Phi hsep hinc => ?_⟩
  obtain ⟨P, hP⟩ := exists_signedWeaklyIncomparable_dyadicZygmund d hd D Phi hsep hinc
  have hsub : dyadicZygmundRectangles D Phi ⊆ gridRectangles D :=
    _root_.Zygmund.DyadicFamilies.Slicing.dyadicZygmundRectangles_subset_gridRectangles D Phi
  have hres := hC w hw hchar D (dyadicZygmundRectangles D Phi) P hsub hP
  have hexp : (((n + 1 : ℕ) : ℝ) - 2) = (n : ℝ) - 1 := by push_cast; ring
  rwa [hexp] at hres

/-- **Dyadic Zygmund estimate by counting**, for `m = n + 1 ≥ 2`
and `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`, uniform in `Φ`. -/
public theorem dyadicZygmundCounting {n : ℕ} (d : Fin (n + 1) → ℕ)
    (hn : 1 ≤ n) (hd : ∀ i, 0 < d i) (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, ∀ w : Point d → ℝ, IsWeight w →
      rectangularCharacteristic s w ≤ ENNReal.ofReal A →
      ∀ (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ),
        SeparatelyMonotoneInt Phi → (∃ i : Fin n, _root_.Zygmund.DyadicFamilies.MonotoneIn Phi i) →
        _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate (weightedMeasure w) rectangle
          (dyadicZygmundRectangles D Phi) ((n : ℝ) - 1) C := by
  exact dyadicZygmundCounting_of_countTheorem d (_root_.Zygmund.DyadicFamilies.LabelCounting.labelCountEndpoint d)
    hn hd s hs A

/-- **Dyadic Zygmund estimate by counting**, with a single
constant depending only on `n` (so `m = n + 1`), the total dimension `∑ i, d i`, `s` and `A`. -/
public theorem dyadicZygmundCounting_uniform (n : ℕ) (hn : 1 ≤ n) (totalDim : ℕ)
    (s : ℝ) (hs : 1 < s) (A : ℝ) :
    ∃ C : ℝ, ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ w : Point d → ℝ, IsWeight w →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        ∀ (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ),
          SeparatelyMonotoneInt Phi → (∃ i : Fin n, _root_.Zygmund.DyadicFamilies.MonotoneIn Phi i) →
          _root_.Zygmund.DyadicFamilies.FixedFamily.EndpointEstimate (weightedMeasure w) rectangle
            (dyadicZygmundRectangles D Phi) ((n : ℝ) - 1) C := by
  exact _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims totalDim _
    (fun d C C' hCC' h w hw hchar D Phi hsep hinc =>
      (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate _ _ _ _ _).1
        (_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_of_le_const
          ((_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate _ _ _ _ _).2
            (h w hw hchar D Phi hsep hinc)) hCC'))
    (fun d hd => dyadicZygmundCounting d hn hd s hs A)

/-! ## The continuous Zygmund endpoint (the maximal estimates for separately monotone maps) -/

/-- Separate monotonicity with at least one nondecreasing coordinate coincides with the
nonempty-plus-group predicate `Continuous.SeparatelyMonotone`. -/
public theorem continuousSeparatelyMonotone_iff {n : ℕ}
    (phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)) :
    (SeparatelyMonotoneReal phi ∧ ∃ i : Fin n, _root_.Zygmund.DyadicFamilies.Continuous.MonotoneIn phi i) ↔
      _root_.Zygmund.DyadicFamilies.Continuous.SeparatelyMonotone phi := by
  constructor
  · rintro ⟨hsep, i₀, hi₀⟩
    refine ⟨{i | _root_.Zygmund.DyadicFamilies.Continuous.MonotoneIn phi i}, ⟨i₀, hi₀⟩,
      fun i hi => hi, fun i hi => (hsep i).resolve_left hi⟩
  · rintro ⟨P, ⟨i₀, hi₀⟩, hP, hN⟩
    refine ⟨fun i => ?_, ⟨i₀, hP i₀ hi₀⟩⟩
    by_cases hi : i ∈ P
    · exact Or.inl (hP i hi)
    · exact Or.inr (hN i hi)

/-- Estimates for the rounded families on every shifted grid `𝒟_τ`,
obtained from `LabelCountEndpoint`. -/
public theorem signedShiftedGridEstimates_of_countTheorem {n : ℕ} (hn : 2 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (hcount : _root_.Zygmund.DyadicFamilies.LabelCounting.LabelCountEndpoint d) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, _root_.Zygmund.DyadicFamilies.Continuous.SignedShiftedGridEstimates d s A C := by
  classical
  obtain ⟨C, hC⟩ := signedDyadic_of_countTheorem d hcount (by omega) hd s hs A
  refine ⟨C, fun tau σ G hG hσ w hw hA => ?_⟩
  let P : Finset (Fin (n + 1)) := Finset.univ.filter fun i => σ i = true
  have hP : ∀ i, i ∈ P ↔ σ i = true := fun i => by simp [P]
  obtain ⟨hp, hn', hex⟩ := _root_.Zygmund.DyadicFamilies.Continuous.signedWeaklyIncomparable_iff_slicing.1 hσ
  have hsigned : _root_.Zygmund.DyadicFamilies.SignedWeaklyIncomparable G P := by
    obtain ⟨i, hi⟩ := hp
    obtain ⟨j, hj⟩ := hn'
    refine ⟨⟨i, (hP i).2 hi⟩, ⟨j, Finset.mem_compl.2 (fun h => hj ((hP j).1 h))⟩, ?_⟩
    rintro I hI J hJ ⟨h₁, h₂⟩
    exact hex I hI J hJ
      ⟨fun l hl => _root_.Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 (h₁ l ((hP l).2 hl)),
       fun l hl => _root_.Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 (h₂ l (fun h => hl ((hP l).1 h)))⟩
  have hgrid : G ⊆ gridRectangles fun i => Zygmund.Endpoint.shiftedGrid (tau i) := by
    rwa [← _root_.Zygmund.DyadicFamilies.Continuous.shiftedRectangles_eq_gridRectangles]
  rw [_root_.Zygmund.DyadicFamilies.Continuous.endpointBound_rectangleIco_iff_of_grid hgrid w,
    _root_.Zygmund.DyadicFamilies.Continuous.endpointBound_iff_endpointEstimate]
  have hres := hC w hw hA (fun i => Zygmund.Endpoint.shiftedGrid (tau i)) G P hgrid hsigned
  have hexp : (((n + 1 : ℕ) : ℝ) - 2) = (n : ℝ) - 1 := by push_cast; ring
  rwa [hexp] at hres

/-- **The Zygmund endpoint for `𝓡_φ`** (the maximal estimates for separately monotone maps), parameterized by
`LabelCountEndpoint`: for `m = n + 1 ≥ 3`, separately monotone `φ` nondecreasing in at least
one variable, and `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`, `M_{𝓡_φ,μ}` satisfies the weak
`L(log L)^{m-2}` endpoint uniformly in `φ`. -/
public theorem continuousZygmund_of_countTheorem {n : ℕ} (hn : 2 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (hcount : _root_.Zygmund.DyadicFamilies.LabelCounting.LabelCountEndpoint d) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      SeparatelyMonotoneReal phi → (∃ i : Fin n, _root_.Zygmund.DyadicFamilies.Continuous.MonotoneIn phi i) →
      ∀ w : Point d → ℝ, IsWeight w →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound (weightedMeasure w)
          _root_.Zygmund.DyadicFamilies.Continuous.openRectangle (zygmundRectangles d phi) ((n : ℝ) - 1) C := by
  obtain ⟨C₀, hC₀⟩ := signedShiftedGridEstimates_of_countTheorem hn d hd hcount s A hs
  obtain ⟨C, hC⟩ := _root_.Zygmund.DyadicFamilies.Continuous.continuousZygmundFromDyadicBounds n hn d hd s A C₀ hs hC₀
  exact ⟨C, fun phi hsep hinc w hw hA =>
    hC phi ((continuousSeparatelyMonotone_iff phi).1 ⟨hsep, hinc⟩) w hw hA⟩

/-- **The Zygmund endpoint for `𝓡_φ`** (the maximal estimates for separately monotone maps), unconditional via
the weak incomparability with mixed signs, the counting principle for geometric maximal operators and the transfer of dyadic maximal estimates. -/
public theorem continuousZygmund {n : ℕ} (hn : 2 ≤ n)
    (d : Fin (n + 1) → ℕ) (hd : ∀ i, 0 < d i) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      SeparatelyMonotoneReal phi → (∃ i : Fin n, _root_.Zygmund.DyadicFamilies.Continuous.MonotoneIn phi i) →
      ∀ w : Point d → ℝ, IsWeight w →
        rectangularCharacteristic s w ≤ ENNReal.ofReal A →
        _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound (weightedMeasure w)
          _root_.Zygmund.DyadicFamilies.Continuous.openRectangle (zygmundRectangles d phi) ((n : ℝ) - 1) C := by
  exact continuousZygmund_of_countTheorem hn d hd (_root_.Zygmund.DyadicFamilies.LabelCounting.labelCountEndpoint d)
    s A hs

/-- **The Zygmund endpoint for `𝓡_φ`** (the maximal estimates for separately monotone maps), with a single constant
depending only on `n` (so `m = n + 1`), the total dimension `∑ i, d i`, `s` and `A`. -/
public theorem continuousZygmund_uniform (n : ℕ) (hn : 2 ≤ n) (totalDim : ℕ)
    (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = totalDim →
      ∀ phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
        SeparatelyMonotoneReal phi → (∃ i : Fin n, _root_.Zygmund.DyadicFamilies.Continuous.MonotoneIn phi i) →
        ∀ w : Point d → ℝ, IsWeight w →
          rectangularCharacteristic s w ≤ ENNReal.ofReal A →
          _root_.Zygmund.DyadicFamilies.Continuous.EndpointBound (weightedMeasure w)
            _root_.Zygmund.DyadicFamilies.Continuous.openRectangle (zygmundRectangles d phi) ((n : ℝ) - 1) C := by
  exact _root_.Zygmund.DyadicFamilies.Slicing.exists_uniform_of_dims totalDim _
    (fun d C C' hCC' h phi hsep hinc w hw hA =>
      _root_.Zygmund.DyadicFamilies.Continuous.endpointBound_of_le_const (h phi hsep hinc w hw hA) hCC')
    (fun d hd => continuousZygmund hn d hd s A hs)

end Zygmund.DyadicFamilies.HalfOpen.Signed.Upper
