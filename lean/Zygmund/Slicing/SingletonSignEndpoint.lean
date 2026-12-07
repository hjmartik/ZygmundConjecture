module

public import Zygmund.Slicing.WeightedEndpoint
public import Zygmund.Slicing.SingletonAndIndependentSideStatements
public import Zygmund.FixedFamily.SparseOverlap.WeightedOverlap
public import Zygmund.ChangeOfMeasure.MeasureBoundary

/-!
# The weighted dyadic Zygmund endpoint

The proof of the weighted dyadic Zygmund endpoint from the endpoint from overlap on the selected slices, for half-open dyadic
rectangles `rectangleIco I` of grids `D i : CubeGrid (d i)` whose half-open cubes partition and
nest (`IcoGrid`), and `dμ = ϱ dx` with `ϱ` locally integrable and positive almost everywhere.

Write `x = (x', t)` with `t` in the last factor and `μ_t = ϱ(·, t) dx'`.

* `sliceCoordinateWeight_last_iff_sliceApBound`: for `j = m` the uniform rectangular
  weight condition on the complementary slices is exactly the hypothesis used
  in the selected-slice endpoint estimate.
* `signedWeaklyIncomparable_iff_excludes`: `Slicing.SignedWeaklyIncomparable P E` is the
  exclusion of the pattern `(P, Pᶜ)` by intersecting ordered pairs, with strict inclusion of
  the half-open factor cubes (the dyadic containment conditions).
* `weaklyIncomparable_sliceFamilyIco` gives weak incomparability on each half-open slice: if `E` is
  weakly incomparable with signs `({1, …, m-1}, {m})` and `G ⊆ E` is incomparable, then every
  slice `G_t = {I' : I ∈ G, t ∈ I^m}` is weakly incomparable. Two members whose half-open last
  factors contain `t` have nested last factors, by the half-open nesting of the grid.
* `OverlapMomentBound` is the moment bound of the sparse overlap,
  `‖h_H‖_{L^q(v dx)} ≤ C η⁻¹ q^{n-1} (v dx)(sh H)^{1/q}`, for the weights `v` on the first
  `m - 1 = n` factors with `[v]_{A_s} ≤ A`. `exists_overlapMomentBound_slices` supplies one
  constant for all block dimensions of a given total dimension.
* `sliceMomentBound_of_signed` verifies the overlap moment estimate on selected slices with `β = m - 2` and
  `B = C 2^s A` for every Córdoba–Fefferman selection `G`: for almost every `t` the slice
  `G_t` is weakly incomparable and `η`-sparse for `μ_t`, `η = 2^{-s} A^{-1}`
  (`selectedSliceSparse`), and the sparse overlap in `m - 1` parameters applies to `μ_t`.
* `weightedDyadicZygmundEndpoint_last` is the case `j = m`, `P₋ = {m}`, from
  `selectedSliceEndpoint`.
* `weightedDyadicZygmundEndpoint` is the weighted dyadic Zygmund endpoint: a block permutation moves `j` to
  the last position, and exchanging the two sign groups gives `P₋ = {m}`.

The sparse overlap is `Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Applications.weightedOverlapOfWeightedMaximal`
applied to the weighted maximal estimate `Zygmund.DyadicFamilies.Maximal.weightedMaximal`
by strong-to-sparse duality with `β = m - 1`, for `(lower, upper]`
rectangles. On the slices, whose measures are absolutely continuous, the half-open and
`(lower, upper]` overlaps agree almost everywhere and the shadows have the same measure.
-/

open BoxIntegral MeasureTheory Set
open scoped ENNReal

public section

namespace Zygmund.SingletonSlices

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.FixedFamily Zygmund.DyadicFamilies

noncomputable section

/-! ## The slice hypothesis in the last factor -/

section LastFactor

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- For `j = m`, the uniform rectangular weight condition on complementary slices in the form `Slicing.SliceCoordinateWeight`
(slices written with `insertBlock`) is the form `SliceApBound` (slices written with
`appendLastPoint`) used by the endpoint from overlap on the selected slices: both say `[ϱ(·, t)]_{A_s} ≤ A` for
almost every `t`. -/
theorem sliceCoordinateWeight_last_iff_sliceApBound {s A : ℝ} {w : Point d → ℝ} :
    Slicing.SliceCoordinateWeight (Fin.last n) s A w ↔ SliceApBound s A w := by
  constructor
  · exact Slicing.sliceApBound_of_sliceCoordinateWeight_last
  · intro h
    filter_upwards [h] with t ht
    rw [Slicing.rectangularCharacteristic_slice_last]
    exact Endpoint.apBound_iff_characteristic.mp ht

end LastFactor

/-! ## Signs and boundary conventions

Weak incomparability with signs `(P, Pᶜ)` excludes the corresponding strict
containments between intersecting ordered pairs of half-open rectangles. -/

section Signs

/-- Strict inclusion of boxes is strict inclusion of the half-open cubes. -/
theorem coe_ssubset_coe_iff_cubeIco_ssubset {k : ℕ} {Q P : Box (Fin k)} :
    (Q : Set (Fin k → ℝ)) ⊂ P ↔ cubeIco Q ⊂ cubeIco P := by
  rw [ssubset_iff_subset_ne, ssubset_iff_subset_ne, Box.coe_subset_coe,
    Endpoint.cubeIco_subset_cubeIco_iff]
  refine and_congr_right fun _ => not_congr ?_
  rw [Box.coe_inj]
  constructor
  · rintro rfl
    rfl
  · intro h
    exact le_antisymm (Endpoint.cubeIco_subset_cubeIco_iff.1 h.subset)
      (Endpoint.cubeIco_subset_cubeIco_iff.1 h.symm.subset)

/-- Two rectangles whose factors are nested in every coordinate have intersecting half-open
rectangles: the lower corner of the smaller factor in each coordinate is a common point. -/
theorem rectangleIco_inter_nonempty_of_nested {m : ℕ} {d : Fin m → ℕ} {I J : Rectangle d}
    (h : ∀ i, I i ≤ J i ∨ J i ≤ I i) : (rectangleIco I ∩ rectangleIco J).Nonempty := by
  classical
  let Q : ∀ i, Box (Fin (d i)) := fun i => if I i ≤ J i then I i else J i
  have hQI : ∀ i, Q i ≤ I i := fun i => by
    by_cases hi : I i ≤ J i
    · simp only [Q, hi, ↓reduceIte, le_refl]
    · simp only [Q, hi, ↓reduceIte]
      exact (h i).resolve_left hi
  have hQJ : ∀ i, Q i ≤ J i := fun i => by
    by_cases hi : I i ≤ J i
    · simp only [Q, hi, ↓reduceIte]
    · simp only [Q, hi, ↓reduceIte, le_refl]
  -- The point whose coordinates in the factor `i` are those of the lower corner of `Q i`.
  let f : (Σ i, Fin (d i)) → ℝ := fun p => (Q p.1).lower p.2
  have hf : ∀ p, f ((finSigmaFinEquiv (n := d)).symm (finSigmaFinEquiv p)) = f p :=
    fun p => congrArg f (Equiv.symm_apply_apply _ p)
  have hmem : ∀ R : Rectangle d, (∀ i, Q i ≤ R i) →
      (fun k => f ((finSigmaFinEquiv (n := d)).symm k)) ∈ rectangleIco R := by
    intro R hR i l
    change (R i).lower l ≤ f ((finSigmaFinEquiv (n := d)).symm (finSigmaFinEquiv ⟨i, l⟩)) ∧
      f ((finSigmaFinEquiv (n := d)).symm (finSigmaFinEquiv ⟨i, l⟩)) < (R i).upper l
    rw [hf]
    have hle := Box.le_iff_bounds.1 (hR i)
    exact ⟨hle.1 l, ((Q i).lower_lt_upper l).trans_le (hle.2 l)⟩
  exact ⟨_, hmem I hQI, hmem J hQJ⟩

/-- `Slicing.SignedWeaklyIncomparable P E` is the exclusion of the pattern `(P, Pᶜ)` by the
intersecting ordered pairs of `E`, with strict inclusion of the half-open factor cubes. -/
theorem signedWeaklyIncomparable_iff_excludes {m : ℕ} {d : Fin m → ℕ} {P : Set (Fin m)}
    {E : Set (Rectangle d)} :
    Slicing.SignedWeaklyIncomparable P E ↔ P.Nonempty ∧ Pᶜ.Nonempty ∧
      ∀ I ∈ E, ∀ J ∈ E, (rectangleIco I ∩ rectangleIco J).Nonempty →
        ¬ ((∀ i ∈ P, cubeIco (I i) ⊂ cubeIco (J i)) ∧
          ∀ i ∈ Pᶜ, cubeIco (J i) ⊂ cubeIco (I i)) := by
  simp only [← coe_ssubset_coe_iff_cubeIco_ssubset]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun I hI J hJ _ => h3 I hI J hJ⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun I hI J hJ hpat => h3 I hI J hJ ?_ hpat⟩
    refine rectangleIco_inter_nonempty_of_nested fun i => ?_
    by_cases hi : i ∈ P
    · exact Or.inl (Box.coe_subset_coe.1 (hpat.1 i hi).subset)
    · exact Or.inr (Box.coe_subset_coe.1 (hpat.2 i hi).subset)

end Signs

/-! ## Weak incomparability of half-open slices -/

section RoundedSlices

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- Two grid rectangles whose half-open last factors contain the same point `t` have nested
last factors: the cube of the smaller scale lies in the other, by the half-open nesting of the
grid. -/
theorem last_le_or_le_of_mem_Ico {D : ∀ i, CubeGrid (d i)} (hD : ∀ i, IcoGrid (D i))
    {I J : Rectangle d} (hI : I ∈ gridRectangles D) (hJ : J ∈ gridRectangles D)
    {t : Fin (d (Fin.last n)) → ℝ} (htI : t ∈ cubeIco (I (Fin.last n)))
    (htJ : t ∈ cubeIco (J (Fin.last n))) :
    I (Fin.last n) ≤ J (Fin.last n) ∨ J (Fin.last n) ≤ I (Fin.last n) := by
  obtain ⟨a, ha⟩ := hI (Fin.last n)
  obtain ⟨b, hb⟩ := hJ (Fin.last n)
  rcases le_total a b with hab | hba
  · exact Or.inl (Endpoint.le_of_mem_cubes_of_scale_le_Ico _ (hD _) ha hb hab htI htJ)
  · exact Or.inr (Endpoint.le_of_mem_cubes_of_scale_le_Ico _ (hD _) hb ha hba htJ htI)

/-- **Weak incomparability of slices**, for half-open slices. Let `E` be
weakly incomparable with signs `({1, …, m-1}, {m})` and `G ⊆ E` incomparable. Let `I, J ∈ G`
with `t ∈ I^m ∩ J^m`, so that their last factors are nested. If `I^i ⊊ J^i` for every `i < m`,
the excluded pattern rules out `J^m ⊊ I^m`; hence `I^m ⊆ J^m` and `I ⊆ J`, so `I = J` by
incomparability, contradicting `I^1 ⊊ J^1`. -/
theorem weaklyIncomparable_sliceFamilyIco (hn : 1 ≤ n) {D : ∀ i, CubeGrid (d i)}
    (hD : ∀ i, IcoGrid (D i)) {E : Set (Rectangle d)} (hED : E ⊆ gridRectangles D)
    (hE : Slicing.SignedWeaklyIncomparable ({Fin.last n}ᶜ) E) {G : Set (Rectangle d)}
    (hGE : G ⊆ E) (hinc : Incomparable G) (t : Fin (d (Fin.last n)) → ℝ) :
    WeaklyIncomparable (sliceFamilyIco G t) := by
  rintro _ ⟨I, ⟨hI, htI⟩, rfl⟩ _ ⟨J, ⟨hJ, htJ⟩, rfl⟩ hall
  -- `I^i ⊊ J^i` for every `i < m`.
  have hfree : ∀ i : Fin n, (I i.castSucc : Set (Fin (d i.castSucc) → ℝ)) ⊂ J i.castSucc :=
    fun i => hall i
  -- The excluded pattern rules out `J^m ⊊ I^m`.
  have hnot : ¬ (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) ⊂ I (Fin.last n) := by
    intro hlast
    refine hE.2.2 I (hGE hI) J (hGE hJ) ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hi' : i ≠ Fin.last n := hi
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hi'
      exact hfree k
    · rw [Slicing.mem_compl_compl_last_iff] at hi
      subst hi
      exact hlast
  -- Nesting of the last factors then gives `I^m ⊆ J^m`.
  have hlast : I (Fin.last n) ≤ J (Fin.last n) := by
    rcases last_le_or_le_of_mem_Ico hD (hED (hGE hI)) (hED (hGE hJ)) htI htJ with h | h
    · exact h
    · by_cases heq : (J (Fin.last n) : Set (Fin (d (Fin.last n)) → ℝ)) = I (Fin.last n)
      · exact Box.coe_subset_coe.1 heq.symm.subset
      · exact absurd (ssubset_of_subset_of_ne (Box.coe_subset_coe.2 h) heq) hnot
  have hIJ : I = J := hinc I hI J hJ
    (Slicing.rectangle_subset_of_initial_of_last
      (fun i => Box.coe_subset_coe.1 (hfree i).subset) hlast)
  subst hIJ
  exact ssubset_irrefl _ (hfree ⟨0, hn⟩)

end RoundedSlices

/-! ## Sparse overlap on the slices -/

section SliceOverlap

/-- The moment bound of the sparse overlap with constant `C`, for the factors `d'`: for every weight
`v` with `[v]_{A_s} ≤ A`, every weakly incomparable family `H` of grid rectangles that is
`η`-sparse for `v dx` (`0 < η ≤ 1`), and `1 ≤ q < ∞`,
`‖h_H‖_{L^q(v dx)} ≤ C η⁻¹ q^{n-1} (v dx)(sh H)^{1/q}`. -/
def OverlapMomentBound {n : ℕ} (d' : Fin n → ℕ) (s A C : ℝ) : Prop :=
  ∀ v : Point d' → ℝ, Weighted.IsWeight v →
    Weighted.rectangularCharacteristic s v ≤ ENNReal.ofReal A →
  ∀ (D' : ∀ i, CubeGrid (d' i)) (H : Set (Rectangle d')), H ⊆ gridRectangles D' →
    WeaklyIncomparable H →
  ∀ eta : ℝ, 0 < eta → eta ≤ 1 → Weighted.MeasureSparse (Weighted.weightedMeasure v) eta H →
  ∀ q : ℝ, 1 ≤ q →
    eLpNorm (overlap H) (ENNReal.ofReal q) (Weighted.weightedMeasure v) ≤
      ENNReal.ofReal (C * eta⁻¹ * q ^ ((n : ℝ) - 1)) *
        Weighted.weightedMeasure v (shadow H) ^ (1 / q)

theorem OverlapMomentBound.mono {n : ℕ} {d' : Fin n → ℕ} {s A C C' : ℝ}
    (h : OverlapMomentBound d' s A C) (hCC' : C ≤ C') : OverlapMomentBound d' s A C' := by
  intro v hv hchar D' H hH hweak eta heta0 heta1 hsp q hq
  refine (h v hv hchar D' H hH hweak eta heta0 heta1 hsp q hq).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  have hq0 : 0 ≤ q ^ ((n : ℝ) - 1) := Real.rpow_nonneg (by linarith) _
  have heta : 0 ≤ eta⁻¹ := inv_nonneg.2 heta0.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' heta) hq0

/-- The moment part of the sparse overlap with explicit constants. -/
theorem overlapMomentBound_of_weightedOverlapBound {n : ℕ} {d' : Fin n → ℕ} {s A C c : ℝ}
    (h : Weighted.WeightedOverlapBound d' s A C c) : OverlapMomentBound d' s A C :=
  fun v hv hchar D' H hH hweak eta heta0 heta1 hsp =>
    (h v hv hchar D' H hH hweak eta heta0 heta1 hsp).1

/-- **Sparse overlap** in the `n ≥ 2` parameters of the slices: one constant
for the first `n` factors of all block dimensions `d` of total dimension `N`, depending only on
`n`, `N`, `s` and `A`. Apply the passage from strong L^p to sparse overlap with `β = n - 1` to
the uniform weighted maximal bound. The slice dimensions are among finitely
many dimension vectors. -/
theorem exists_overlapMomentBound_slices {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      OverlapMomentBound (fun i : Fin n => d i.castSucc) s A C := by
  obtain ⟨C, hC⟩ := Slicing.exists_uniform_of_dims N
    (fun (d : Fin (n + 1) → ℕ) (C : ℝ) => OverlapMomentBound (fun i : Fin n => d i.castSucc) s A C)
    (fun _ _ _ hle h => h.mono hle)
    (fun d hd => by
      obtain ⟨C, c, -, -, h⟩ :=
        _root_.Zygmund.DyadicFamilies.HalfOpen.Exhaustion.Applications.weightedOverlapOfWeightedMaximal
          Zygmund.DyadicFamilies.Maximal.weightedMaximal n (∑ i : Fin n, d i.castSucc) hn s hs A
      exact ⟨C, overlapMomentBound_of_weightedOverlapBound (h _ (fun i => hd i.castSucc) rfl)⟩)
  exact ⟨max C 1, lt_max_of_lt_right one_pos, fun d hd hN => (hC d hd hN).mono (le_max_left _ _)⟩

end SliceOverlap

/-! ## The selected-slice moments for the singleton sign group -/

section SelectedMoments

variable {n : ℕ} {d : Fin (n + 1) → ℕ}

/-- The selected slices satisfy the moment bound with `β = m - 2` when `P₋ = {m}`.
Let `G` be a Córdoba–Fefferman selection from a finite `F ⊆ E`. For almost
every `t`, the slice density agrees almost everywhere with the slice `v = ϱ'(·, t)` of a
positive representative `ϱ'`, which is locally integrable with `[v]_{A_s} ≤ A` (so `A ≥ 1`);
`μ_t = v dx'`. The slice `G_t` is weakly incomparable and `η`-sparse for
`μ_t`, `η = 2^{-s} A^{-1}` (`selectedSliceSparse`), and the sparse overlap in `m - 1` parameters
gives `‖h_{G_t}‖_{L^q(μ_t)} ≤ C η⁻¹ q^{m-2} μ_t(sh G_t)^{1/q} = C 2^s A q^{m-2} μ_t(sh G_t)^{1/q}`.
The half-open and `(lower, upper]` overlaps and shadows of the finite slice agree
`μ_t`-almost everywhere. -/
theorem sliceMomentBound_of_signed (hn : 2 ≤ n) (hd : ∀ i, 0 < d i) {s A C : ℝ} (hs : 1 < s)
    (hOB : OverlapMomentBound (fun i : Fin n => d i.castSucc) s A C)
    {D : ∀ i, CubeGrid (d i)} (hD : ∀ i, IcoGrid (D i))
    {w : Point d → ℝ} (hwpos : ∀ᵐ x ∂volume, 0 < w x) (hw : LocallyIntegrable w volume)
    (hslice : SliceApBound s A w) {E : Set (Rectangle d)} (hED : E ⊆ gridRectangles D)
    (hE : Slicing.SignedWeaklyIncomparable ({Fin.last n}ᶜ) E)
    {F G : Set (Rectangle d)} (hFE : F ⊆ E) (hF : F.Finite) (hsel : IsSliceSelection D F G) :
    SliceMomentBound w G (C * 2 ^ s * max A 1) ((n : ℝ) - 1) := by
  intro q hq
  have hq1 : (1 : ℝ) ≤ q := by linarith
  obtain ⟨hr, hsr, -⟩ := Endpoint.positiveRepresentative_slice_data hwpos hw hslice
  have he : Weighted.positiveRepresentative w =ᵐ[volume] w :=
    Weighted.positiveRepresentative_ae_eq hwpos
  have hsparse := selectedSliceSparse n (by omega) d hd s A hs D hD w hwpos hw hslice F G
    (hFE.trans hED) hsel
  obtain ⟨hGF, hinc, -, -⟩ := hsel
  have hGfin : G.Finite := hF.subset hGF
  have hGE : G ⊆ E := hGF.trans hFE
  filter_upwards [hsr, Endpoint.ae_locallyIntegrable_slice hr.2, Endpoint.ae_slice_ae_eq he,
    hsparse] with t hAp hloc heq hsp
  have hv0 : ∀ x' : Point (fun i : Fin n => d i.castSucc),
      0 < Weighted.positiveRepresentative w (appendLastPoint x' t) := fun x' => hr.1 _
  -- `μ_t = v dx'` for the slice `v` of the positive representative.
  have hμt : sliceMeasure w t = Weighted.weightedMeasure
      fun x' => Weighted.positiveRepresentative w (appendLastPoint x' t) :=
    (withDensity_congr_ae (heq.fun_comp ENNReal.ofReal)).symm
  have hac : Weighted.weightedMeasure
      (fun x' : Point (fun i : Fin n => d i.castSucc) =>
        Weighted.positiveRepresentative w (appendLastPoint x' t)) ≪ volume :=
    withDensity_absolutelyContinuous _ _
  have hHc : (sliceFamilyIco G t).Countable := (sliceFamilyIco_finite hGfin t).countable
  have hHD : sliceFamilyIco G t ⊆ gridRectangles fun i : Fin n => D i.castSucc := by
    rintro _ ⟨R, ⟨hR, -⟩, rfl⟩ i
    exact hED (hGE hR) i.castSucc
  -- The weak incomparability of slices.
  have hweak : WeaklyIncomparable (sliceFamilyIco G t) :=
    weaklyIncomparable_sliceFamilyIco (by omega) hD hED hE hGE hinc t
  -- `[v]_{A_s} ≤ A` forces `A ≥ 1`, so `0 < η ≤ 1`.
  have hA1 : 1 ≤ A := Slicing.one_le_of_apBound' hs hv0 hloc hAp
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA1
  have heta0 : 0 < (2 : ℝ) ^ (-s) * A⁻¹ :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (inv_pos.2 hA0)
  have heta1 : (2 : ℝ) ^ (-s) * A⁻¹ ≤ 1 := by
    have hpow : (2 : ℝ) ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have hinv : A⁻¹ ≤ 1 := (inv_le_one₀ hA0).2 hA1
    calc (2 : ℝ) ^ (-s) * A⁻¹ ≤ 1 * 1 :=
          mul_le_mul hpow hinv (inv_nonneg.2 hA0.le) zero_le_one
      _ = 1 := one_mul 1
  rw [hμt] at hsp ⊢
  -- The selected slice is `η`-sparse for `μ_t` with pieces inside the `(lower, upper]` rectangles.
  have hsp' := _root_.Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.measureSparse_of_setSparse_rectangleIco hac hsp
  -- The sparse overlap in `m - 1` parameters.
  have hbound := hOB _ ⟨hv0, hloc⟩ (Endpoint.apBound_iff_characteristic.mp hAp) _ _ hHD hweak
    _ heta0 heta1 hsp' q hq1
  rw [eLpNorm_congr_ae (_root_.Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.setOverlap_rectangleIco_ae_eq hac hHc),
    measure_congr (_root_.Zygmund.DyadicFamilies.HalfOpen.MeasureComparison.setShadow_rectangleIco_ae_eq hac hHc)]
  refine hbound.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) le_rfl)
  -- `C η⁻¹ = C 2^s A`.
  rw [max_eq_left hA1, mul_inv, Real.rpow_neg zero_le_two, inv_inv, inv_inv]
  ring

end SelectedMoments

/-! ## The last factor -/

/-- **The weighted dyadic Zygmund endpoint in the last factor.** For `j = m` and
`P₋ = {m}`, the selected-slice endpoint estimate with `β = m - 2` and `B = C 2^s A`,
where `C` is the constant of the sparse overlap in `m - 1` parameters, applies by
`sliceMomentBound_of_signed`. The constant depends only on `m`, the total dimension, `s` and
`A`. -/
theorem weightedDyadicZygmundEndpoint_last {n : ℕ} (hn : 2 ≤ n) (N : ℕ) (s A : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, ∀ d : Fin (n + 1) → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
      ∀ D : ∀ i, CubeGrid (d i), (∀ i, IcoGrid (D i)) →
      ∀ w : Point d → ℝ, (∀ᵐ x ∂volume, 0 < w x) → LocallyIntegrable w volume →
        SliceApBound s A w →
        ∀ E ⊆ gridRectangles D, Slicing.SignedWeaklyIncomparable ({Fin.last n}ᶜ) E →
          EndpointEstimate (Weighted.weightedMeasure w) rectangleIco E ((n : ℝ) - 1) C := by
  obtain ⟨Cov, hCov0, hCov⟩ := exists_overlapMomentBound_slices hn N s A hs
  have hB : 0 < Cov * 2 ^ s * max A 1 :=
    mul_pos (mul_pos hCov0 (Real.rpow_pos_of_pos two_pos s)) (lt_max_of_lt_right one_pos)
  have hβ : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨C, hC⟩ := selectedSliceEndpoint n (by omega) N s A (Cov * 2 ^ s * max A 1)
    ((n : ℝ) - 1) hs hB hβ
  refine ⟨C, fun d hd hN D hD w hwpos hw hslice E hED hE => ?_⟩
  exact hC d hd hN D hD w hwpos hw hslice E hED fun F hFE hF G hsel =>
    sliceMomentBound_of_signed hn hd hs (hCov d hd hN) hD hwpos hw hslice hED hE hFE hF hsel

/-! ## Permuting the factors

The block permutation `x ↦ (x_{σ 1}, …, x_{σ m})` of `Zygmund.DyadicFamilies.Slicing.permPoint` preserves
Lebesgue measure and carries the half-open rectangle `I` to the half-open rectangle with factors
`I^{σ 1}, …, I^{σ m}`. -/

section Permutation

variable {n : ℕ} {d : Fin (n + 1) → ℕ} (σ : Equiv.Perm (Fin (n + 1)))

theorem permPoint_mem_rectangleIco_iff {R : Rectangle d} {x : Point d} :
    Slicing.permPoint σ x ∈ rectangleIco (Slicing.permRect σ R) ↔ x ∈ rectangleIco R := by
  simp only [rectangleIco, Set.mem_ofPred_eq, Slicing.permPoint_finSigmaFinEquiv,
    Slicing.permRect]
  exact (σ.surjective.forall (p := fun k => ∀ l : Fin (d k),
    (R k).lower l ≤ x (finSigmaFinEquiv (n := d) ⟨k, l⟩) ∧
      x (finSigmaFinEquiv (n := d) ⟨k, l⟩) < (R k).upper l)).symm

theorem preimage_permPoint_rectangleIco (R : Rectangle d) :
    Slicing.permPoint σ ⁻¹' rectangleIco (Slicing.permRect σ R) = rectangleIco R :=
  Set.ext fun _ => permPoint_mem_rectangleIco_iff σ

/-- Integrals over a permuted half-open rectangle for the image measure. -/
theorem setLIntegral_map_permPoint_Ico (μ : Measure (Point d)) (R : Rectangle d)
    (F : Point (fun i => d (σ i)) → ℝ≥0∞) :
    ∫⁻ y in rectangleIco (Slicing.permRect σ R), F y ∂(μ.map (Slicing.permPoint σ)) =
      ∫⁻ x in rectangleIco R, F (Slicing.permPoint σ x) ∂μ := by
  rw [← lintegral_indicator (measurableSet_rectangleIco _), lintegral_map_equiv,
    ← lintegral_indicator (measurableSet_rectangleIco _)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ rectangleIco R
  · rw [indicator_of_mem hx, indicator_of_mem ((permPoint_mem_rectangleIco_iff σ).2 hx)]
  · rw [indicator_of_notMem hx,
      indicator_of_notMem (fun h => hx ((permPoint_mem_rectangleIco_iff σ).1 h))]

/-- `M_{E,μ}` over half-open rectangles is carried to the maximal function of the permuted
family and the image measure. -/
theorem setAverageMaximal_map_permPoint_Ico (μ : Measure (Point d)) (E : Set (Rectangle d))
    (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal (μ.map (Slicing.permPoint σ)) rectangleIco (Slicing.permRect σ '' E)
        (f ∘ (Slicing.permPoint σ).symm) (Slicing.permPoint σ x) =
      setAverageMaximal μ rectangleIco E f x := by
  unfold setAverageMaximal
  rw [iSup_image]
  refine iSup_congr fun R => iSup_congr fun _ => ?_
  rw [setLIntegral_map_permPoint_Ico, MeasurableEquiv.map_apply, preimage_permPoint_rectangleIco]
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  exact iSup_congr_Prop (permPoint_mem_rectangleIco_iff σ) fun _ => rfl

/-- The endpoint estimate for the permuted half-open family and weight gives the endpoint
estimate for the original family and weight, with the same constant. -/
theorem endpointEstimate_of_perm {w : Point d → ℝ} {E : Set (Rectangle d)} {α C : ℝ}
    (h : EndpointEstimate (Weighted.weightedMeasure (w ∘ (Slicing.permPoint σ).symm))
      rectangleIco (Slicing.permRect σ '' E) α C) :
    EndpointEstimate (Weighted.weightedMeasure w) rectangleIco E α C := by
  intro f hf lam hlam
  rw [Slicing.weightedMeasure_comp_permPoint_symm] at h
  have h' := h (f ∘ (Slicing.permPoint σ).symm)
    (Slicing.locallyIntegrable_comp_permPoint_symm σ hf) lam hlam
  rw [MeasurableEquiv.map_apply, lintegral_map_equiv] at h'
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] at h'
  have hset : Slicing.permPoint σ ⁻¹' {y | ENNReal.ofReal lam <
      setAverageMaximal ((Weighted.weightedMeasure w).map (Slicing.permPoint σ)) rectangleIco
        (Slicing.permRect σ '' E) (f ∘ (Slicing.permPoint σ).symm) y} =
      {x | ENNReal.ofReal lam <
        setAverageMaximal (Weighted.weightedMeasure w) rectangleIco E f x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, setAverageMaximal_map_permPoint_Ico]
  rw [← hset]
  exact h'

/-- Positivity almost everywhere is preserved by the block permutation. -/
theorem ae_pos_comp_permPoint_symm {w : Point d → ℝ} (hw : ∀ᵐ x ∂volume, 0 < w x) :
    ∀ᵐ y ∂volume, 0 < (w ∘ (Slicing.permPoint σ).symm) y :=
  (MeasurePreserving.symm _ (Slicing.measurePreserving_permPoint (d := d) σ)).quasiMeasurePreserving.ae
    hw

/-- Local integrability for Lebesgue measure is preserved by the block permutation. -/
theorem locallyIntegrable_comp_permPoint_symm_volume {w : Point d → ℝ}
    (hw : LocallyIntegrable w volume) :
    LocallyIntegrable (w ∘ (Slicing.permPoint σ).symm) volume := by
  have h := Slicing.locallyIntegrable_comp_permPoint_symm σ (μ := volume) hw
  rwa [(Slicing.measurePreserving_permPoint σ).map_eq] at h

end Permutation

/-! ## The weighted dyadic Zygmund endpoint -/

/-- **The weighted dyadic Zygmund endpoint**. Permute the factors so
that `j = m`: the permutation `σ` with `σ m = j` keeping the order of the other factors carries
`ϱ dx` to `ϱ ∘ σ⁻¹ dx`, the half-open grids `D^i` to `D^{σ i}`, the slice hypothesis in the
factor `j` to the slice hypothesis in the last factor, and the signs `({j}ᶜ, {j})` to
`({m}ᶜ, {m})`. Interchanging the two sign sets if necessary gives `P₋ = {m}`, and
`weightedDyadicZygmundEndpoint_last` applies. -/
theorem weightedDyadicZygmundEndpoint : WeightedDyadicZygmundEndpoint := by
  intro n hn N s A hs
  obtain ⟨C, hC⟩ := weightedDyadicZygmundEndpoint_last hn N s A hs
  refine ⟨C, fun d hd hN j D hD w hwpos hw hslice E hED hE => ?_⟩
  obtain ⟨σ, hσl, hσ⟩ := Slicing.exists_perm_last j
  subst hσl
  have hpre : σ ⁻¹' {σ (Fin.last n)} = {Fin.last n} := by
    ext i
    simp
  have hpre' : σ ⁻¹' ({σ (Fin.last n)}ᶜ) = {Fin.last n}ᶜ := by
    rw [Set.preimage_compl, hpre]
  refine endpointEstimate_of_perm σ (hC (fun i => d (σ i)) (fun i => hd _) ?_
    (Slicing.permGrid σ D) (fun i => hD (σ i)) _ (ae_pos_comp_permPoint_symm σ hwpos)
    (locallyIntegrable_comp_permPoint_symm_volume σ hw)
    (sliceCoordinateWeight_last_iff_sliceApBound.1 (Slicing.sliceCoordinateWeight_perm σ hσ hslice))
    _ ?_ ?_)
  · rw [Equiv.sum_comp σ d]
    exact hN
  · rintro _ ⟨R, hR, rfl⟩
    exact Slicing.permRect_mem_gridRectangles σ (hED hR)
  · -- Exchange the sign groups to `({j}ᶜ, {j})`, then permute.
    have h' := (Slicing.signedWeaklyIncomparable_compl_singleton hE).perm σ
    rwa [hpre'] at h'

end

end Zygmund.SingletonSlices
