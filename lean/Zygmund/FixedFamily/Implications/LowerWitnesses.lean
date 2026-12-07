module

public import Zygmund.FixedFamily.Implications.FullGridStrong
public import Zygmund.Continuous.PrescribedCover
public import Zygmund.Continuous.FreeScaleLower
public import Zygmund.DyadicFamilies.SignedEstimates.VolumeOne
public import Zygmund.SparseOverlap.Sharpness.Statements

/-!
# Lower-bound witnesses for the sharpness of the estimates for the dyadic classes

The witnesses for the sharpness assertions after the estimates for the dyadic classes, for
Lebesgue measure and half-open dyadic rectangles:

* the strong lower bounds for all dyadic rectangles and for the signed, coupled and
  coordinate-subset classes (`fullGridStrongLower`, `signedStrongLower`, `coupledStrongLower`,
  `subsetExclusionStrongLower`), by fixing cube factors. They rest on the classical lower
  bound `≳ p'` for the one-parameter dyadic maximal operator, tested on tensor products
  with the one-parameter lower bound supplied by `Continuous.fixedFactorLower`
  (`Zygmund/Continuous/FreeScaleLower.lean`);
* the endpoint lower bound for incomparable families with scalar factors, from the
  fixed-volume example of the volume-one rectangle example (`incomparableEndpointLower`);
* the sparse exponential lower bound for incomparable families, `m ≥ 3`, from the sparse
  examples of the sparse-overlap sharpness argument (`incomparableExponentialLower`);
* the endpoint lower bound for the coordinate-subset class when all block dimensions are `1`,
  from the fixed-volume example in `k + 1` factors with the other factors fixed
  (`subsetExclusionEndpointLower`).

Two general facts are used for the strong lower bounds.

* **Powers of `p'` as `p → 1`.** As `p` ranges over `(1, 2]`, the dual exponent
  `p' = p/(p-1)` ranges over `[2, ∞)`. Hence `c (p')^k ≤ K (p')^β` for all `1 < p ≤ 2`, with
  `c > 0`, forces `k ≤ β`: otherwise `c t^{k-β} ≤ K` for all `t ≥ 2`. Consequently a family
  whose maximal operator has norm at least `c (p')^k` on `Lᵖ` for every `1 < p ≤ 2` satisfies
  no strong estimate with power `β < k`, and a class containing such a
  family of a product of half-open grids has no uniform strong power below `k`.
* **Fixed factors.** If all members of a family have the same factor in coordinate `i`, no
  pair of members is strictly nested in that coordinate, so the comparison sign of every
  pair vanishes there. Such a family excludes every pattern that is strict at `i`. In
  particular it is weakly incomparable with signs for any partition into two nonempty groups;
  if the factors in all coordinates `i ≥ k` are fixed, it excludes a strict pattern on every
  set of `k + 1` coordinates; and in four parameters, with the factors in the coordinates
  `3, 4` fixed, it is coupled weakly incomparable, since every ordered triple of the order
  `(1, 3, 4, 2)` meets one of these coordinates.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.EstimateImplications

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily
  Zygmund.Endpoint.Specification

variable {m : ℕ} {d : Fin m → ℕ}

/-! ## Powers of the dual exponent as `p → 1` -/

/-- Every `t ≥ 2` is the dual exponent `p/(p-1)` of `p = t/(t-1) ∈ (1, 2]`. -/
theorem exists_dual_exponent_eq {t : ℝ} (ht : 2 ≤ t) :
    ∃ p : ℝ, 1 < p ∧ p ≤ 2 ∧ p / (p - 1) = t := by
  have ht1 : 0 < t - 1 := by linarith
  refine ⟨t / (t - 1), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ ht1]
    linarith
  · rw [div_le_iff₀ ht1]
    linarith
  · have hp1 : t / (t - 1) - 1 = 1 / (t - 1) := by
      rw [div_sub_one ht1.ne']
      congr 1
      ring
    rw [hp1, one_div, div_inv_eq_mul, div_mul_cancel₀ t ht1.ne']

/-- If `c > 0` and `β < k`, then `c (p')^k ≤ K (p')^β` fails for some `1 < p ≤ 2`, where
`p' = p/(p-1)`: as `p → 1`, `p' → ∞` and `c (p')^{k-β} → ∞`. -/
theorem not_forall_mul_rpow_le {c K k β : ℝ} (hc : 0 < c) (hβk : β < k) :
    ¬ ∀ p : ℝ, 1 < p → p ≤ 2 → c * (p / (p - 1)) ^ k ≤ K * (p / (p - 1)) ^ β := by
  intro h
  have hev : ∀ᶠ t : ℝ in atTop, 2 ≤ t ∧ K < c * t ^ (k - β) :=
    (eventually_ge_atTop 2).and
      (((tendsto_rpow_atTop (sub_pos.2 hβk)).const_mul_atTop hc).eventually_gt_atTop K)
  obtain ⟨t, ht2, htK⟩ := hev.exists
  have ht0 : 0 < t := by linarith
  obtain ⟨p, hp1, hp2, hpt⟩ := exists_dual_exponent_eq ht2
  have hle := h p hp1 hp2
  rw [hpt] at hle
  have hβ : 0 < t ^ β := Real.rpow_pos_of_pos ht0 β
  have hle' : c * t ^ (k - β) ≤ K := by
    rw [Real.rpow_sub ht0, ← mul_div_assoc, div_le_iff₀ hβ]
    exact hle
  linarith

/-! ## Norm lower bounds against strong bounds -/

/-- A norm lower bound `c` is at most every constant of a strong bound. -/
theorem le_of_normLowerBound_of_strongBound {μ : Measure (Point d)}
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)} {p c B : ℝ}
    (hlow : Continuous.NormLowerBound μ S E p c) (hup : StrongBound μ S E p B) : c ≤ B :=
  hlow B fun f hf => hup f hf.aestronglyMeasurable.aemeasurable

/-- A norm lower bound `c (p')^k` for all `1 < p ≤ 2`, with `c > 0`, excludes the strong
estimate with every power `β < k`. -/
theorem false_of_normLowerBound_of_strongEstimate {μ : Measure (Point d)}
    {S : Rectangle d → Set (Point d)} {E : Set (Rectangle d)} {c K k β : ℝ} (hc : 0 < c)
    (hβk : β < k)
    (hlow : ∀ p : ℝ, 1 < p → p ≤ 2 →
      Continuous.NormLowerBound μ S E p (c * (p / (p - 1)) ^ k))
    (hup : StrongEstimate μ S E β K) : False :=
  not_forall_mul_rpow_le hc hβk fun p hp1 hp2 =>
    le_of_normLowerBound_of_strongBound (hlow p hp1 hp2) (hup p hp1 hp2)

/-- For a countable family, a Lebesgue norm lower bound `c (p')^k` for the rectangles
`rectangle R`, for all `1 < p ≤ 2` and with `c > 0`, excludes the strong estimate with power
`β < k` for the half-open rectangles `rectangleIco R`. -/
theorem false_of_normLowerBound_of_strongEstimate_Ico {E : Set (Rectangle d)}
    (hE : E.Countable) {c K k β : ℝ} (hc : 0 < c) (hβk : β < k)
    (hlow : ∀ p : ℝ, 1 < p → p ≤ 2 →
      Continuous.NormLowerBound volume rectangle E p (c * (p / (p - 1)) ^ k))
    (hup : StrongEstimate volume rectangleIco E β K) : False :=
  false_of_normLowerBound_of_strongEstimate hc hβk hlow
    ((strongEstimate_rectangleIco_iff Measure.AbsolutelyContinuous.rfl hE).1 hup)

/-- **No uniform strong power below `k`.** If a class contains one family of rectangles of a
product of half-open grids whose maximal operator, with the boundary convention
`(lower, upper]`, has `Lᵖ` norm at least `c (p')^k` for every `1 < p ≤ 2`, with `c > 0`, then
the class has no uniform strong power `β < k`. -/
theorem not_uniformStrong_of_normLowerBound {C : FamilyClass d} {c k : ℝ} (hc : 0 < c)
    (G : ∀ i, HalfOpenGrid (d i)) {E : Set (Rectangle d)} (hE : E ⊆ halfOpenGridRectangles G)
    (hCE : C E)
    (hlow : ∀ p : ℝ, 1 < p → p ≤ 2 →
      Continuous.NormLowerBound volume rectangle E p (c * (p / (p - 1)) ^ k)) :
    ∀ β < k, ¬ UniformStrong C β := by
  rintro β hβk ⟨K, hK⟩
  exact false_of_normLowerBound_of_strongEstimate_Ico
    ((halfOpenGridRectangles_countable G).mono hE) hc hβk hlow (hK G E hE hCE)

/-- A family of rectangles of the cube grids underlying a product of half-open grids is a
family of rectangles of the half-open grids. -/
theorem subset_halfOpenGridRectangles_of_subset_gridRectangles {G : ∀ i, HalfOpenGrid (d i)}
    {E : Set (Rectangle d)} (hE : E ⊆ gridRectangles fun i => (G i).toCubeGrid) :
    E ⊆ halfOpenGridRectangles G :=
  hE

/-! ## Fixed factors -/

section FixedFactors

variable {E : Set (Rectangle d)} {Q : Rectangle d} {F : Set (Fin m)}

/-- Equal factors in coordinate `i` are not strictly nested there. -/
theorem not_factorSSubset_of_eq {I J : Rectangle d} {i : Fin m} (h : I i = J i) :
    ¬ FactorSSubset I J i := by
  unfold FactorSSubset
  rw [h]
  exact ssubset_irrefl _

/-- Equal factors in coordinate `i` have comparison sign `0` there. -/
theorem factorSign_eq_zero_of_eq {I J : Rectangle d} {i : Fin m} (h : I i = J i) :
    factorSign I J i = 0 := by
  simp [factorSign, not_factorSSubset_of_eq h, not_factorSSubset_of_eq h.symm]

/-- If every member of `E` has the factor `Q i` in each coordinate `i ∈ F`, no two members
are strictly nested in a coordinate of `F`. -/
theorem not_factorSSubset_of_fixedFactor (hE : ∀ R ∈ E, ∀ i ∈ F, R i = Q i)
    {I J : Rectangle d} (hI : I ∈ E) (hJ : J ∈ E) {i : Fin m} (hi : i ∈ F) :
    ¬ FactorSSubset I J i :=
  not_factorSSubset_of_eq ((hE I hI i hi).trans (hE J hJ i hi).symm)

/-- If every member of `E` has the factor `Q i` in each coordinate `i ∈ F`, then `E` excludes
every pattern `σ` on `A` that is strict at some coordinate of `A ∩ F`: the comparison signs of
the members vanish on `F`. -/
theorem excludesPattern_of_fixedFactor (hE : ∀ R ∈ E, ∀ i ∈ F, R i = Q i)
    {A : Finset (Fin m)} {σ : Fin m → SignType} (hA : ∃ i ∈ A, i ∈ F ∧ σ i ≠ 0) :
    ExcludesPattern E A σ := by
  obtain ⟨i, hiA, hiF, hσ⟩ := hA
  intro I hI J hJ _ h
  apply hσ
  rw [← h i hiA, factorSign_eq_zero_of_eq ((hE I hI i hiF).trans (hE J hJ i hiF).symm)]

/-- A family with a fixed factor in some coordinate is weakly incomparable with signs for
every partition of the coordinates into two nonempty groups: the strict signed order would
need a strict containment in the fixed coordinate. -/
theorem signedWeaklyIncomparable_of_fixedFactor (hE : ∀ R ∈ E, ∀ i ∈ F, R i = Q i)
    (hF : F.Nonempty) {P : Finset (Fin m)} (hP : P.Nonempty) (hPc : Pᶜ.Nonempty) :
    SignedWeaklyIncomparable E P := by
  refine ⟨hP, hPc, fun I hI J hJ h => ?_⟩
  obtain ⟨i, hi⟩ := hF
  by_cases hiP : i ∈ P
  · exact not_factorSSubset_of_fixedFactor hE hI hJ hi (h.1 i hiP)
  · exact not_factorSSubset_of_fixedFactor hE hJ hI hi (h.2 i hiP)

/-- A family whose members have the factors `Q i` in all coordinates `i ≥ k` excludes a
strict pattern on every set of `k + 1` coordinates: such a set contains a coordinate
`i ≥ k`, since only `k` coordinates lie below `k`, and the all-plus pattern is excluded there. -/
theorem excludesOnSubsets_of_fixedFactor {k : ℕ}
    (hE : ∀ R ∈ E, ∀ i : Fin m, k ≤ (i : ℕ) → R i = Q i) : ExcludesOnSubsets E k := by
  intro A hA
  have h10 : (1 : SignType) ≠ 0 := by decide
  refine ⟨fun _ => 1, fun _ _ => h10, ?_⟩
  obtain ⟨i, hiA, hik⟩ : ∃ i ∈ A, k ≤ (i : ℕ) := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have hsub : A.image (fun i : Fin m => (i : ℕ)) ⊆ Finset.range k := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (hcon i hi)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range, hA] at hcard
    omega
  exact excludesPattern_of_fixedFactor (F := {i | k ≤ (i : ℕ)}) (fun R hR i hi => hE R hR i hi)
    ⟨i, hiA, hik, h10⟩

end FixedFactors

/-- In four parameters, a family whose members have the factors `Q i` in the coordinates
`3, 4` (indices `2, 3` of `Fin 4`) is coupled weakly incomparable. An ordered triple of
positions `a < b < c` in the order `(1, 3, 4, 2)` has its middle position `b ∈ {1, 2}`, which
carries coordinate `3` or `4`; the alternating pattern is strict there. -/
theorem coupledWeaklyIncomparable_of_fixedFactor {d : Fin 4 → ℕ} {E : Set (Rectangle d)}
    {Q : Rectangle d} (hE : ∀ R ∈ E, ∀ i : Fin 4, 2 ≤ (i : ℕ) → R i = Q i) :
    CoupledWeaklyIncomparable E := by
  intro a b c hab hbc hc
  refine excludesPattern_of_fixedFactor (F := {i | 2 ≤ (i : ℕ)})
    (fun R hR i hi => hE R hR i hi) ⟨coupledOrder[b]'(hbc.trans hc), ?_, ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · have hc4 : c < 4 := hc
    obtain rfl | rfl : b = 1 ∨ b = 2 := by omega
    · exact (by decide : coupledOrder[1]'(by decide) ∈ ({i | 2 ≤ (i : ℕ)} : Set (Fin 4)))
    · exact (by decide : coupledOrder[2]'(by decide) ∈ ({i | 2 ≤ (i : ℕ)} : Set (Fin 4)))
  · unfold alternatingPattern
    split_ifs <;> decide

/-! ## Strong lower bounds by fixed factors

The strong lower bounds of the full grid and of the signed, coupled and coordinate-subset
classes. In the standard half-open grid, fix grid cubes `Q i` in
the coordinates `i ≥ k` and let the first `k` factors range over their full grids. By
`Continuous.fixedFactorLower` the maximal operator of this family has `Lᵖ` norm at least
`c (p')^k` for `1 < p ≤ 2`. That lower bound rests on the classical lower bound `≳ p'` for the
one-parameter dyadic maximal operator, tested on tensor products in the free coordinates.
The fixed
factors place the family in the signed (`k = m - 1`), coupled (`m = 4`, `k = 2`) and
coordinate-subset (`k`) classes, and `k = m` is the full product of the grids. -/

/-- **No uniform strong power below `k` by fixed factors.** Let `1 ≤ k ≤ m`. If the class
contains, for every choice of the fixed factors `Q i` (`i ≥ k`), the family of rectangles of
the standard half-open grid whose factors in the coordinates `i ≥ k` are `Q i`, then it has no
uniform strong power `β < k`. -/
theorem not_uniformStrong_of_fixedFactorFamily {C : FamilyClass d} (hd : ∀ i, 0 < d i)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hC : ∀ Q : Rectangle d, C {R | R ∈ gridRectangles (fun i => (standardHalfOpenGrid (d i)).toCubeGrid) ∧
      ∀ i : Fin m, k ≤ (i : ℕ) → R i = Q i}) :
    ∀ β < (k : ℝ), ¬ UniformStrong C β := by
  obtain ⟨c, hc, hlow⟩ := Zygmund.DyadicFamilies.Continuous.fixedFactorLower m d hd k hk1 hkm
  have hQ : ∀ i, ∃ Q : BoxIntegral.Box (Fin (d i)), ∃ l : ℤ, Q ∈ (standardHalfOpenGrid (d i)).cubes l :=
    fun i => by
      obtain ⟨Q, hQ, -⟩ := (standardHalfOpenGrid (d i)).covers 0 0
      exact ⟨Q, 0, hQ⟩
  choose Q l hQ using hQ
  refine not_uniformStrong_of_normLowerBound hc (fun i => standardHalfOpenGrid (d i))
    (E := {R | R ∈ gridRectangles (fun i => (standardHalfOpenGrid (d i)).toCubeGrid) ∧
      ∀ i : Fin m, k ≤ (i : ℕ) → R i = Q i})
    (fun R hR => hR.1) (hC Q) fun p hp1 hp2 => ?_
  have h := hlow (fun i => (standardHalfOpenGrid (d i)).toCubeGrid) Q (fun i _ => ⟨l i, hQ i⟩)
    p hp1 hp2
  rwa [Real.rpow_natCast]

/-- **All dyadic rectangles**: no strong power below `m`. The full product
of the grids (`k = m`); the norm lower bound `c (p')^m` is the classical tensor-product lower
bound. -/
theorem fullGridStrongLower : FullGridStrongLower := by
  intro m d hm hd β hβ
  exact not_uniformStrong_of_fixedFactorFamily hd (k := m) (by omega) le_rfl
    (fun _ => trivial) β hβ

/-- **Weakly incomparable with signs**: no strong power below `m - 1`. Fixing
the last factor leaves the full `(m - 1)`-parameter product of the grids, with the classical
norm lower bound `c (p')^{m-1}`; the family is weakly incomparable with the signs
`({1}, {2, …, m})`. -/
theorem signedStrongLower : SignedStrongLower := by
  intro m d hm hd β hβ
  have hk : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  refine not_uniformStrong_of_fixedFactorFamily hd (k := m - 1) (by omega) (by omega)
    (fun Q => ?_) β (hk ▸ hβ)
  refine ⟨{⟨0, by omega⟩}, signedWeaklyIncomparable_of_fixedFactor
    (F := {i : Fin m | m - 1 ≤ (i : ℕ)}) (Q := Q) ?_
    ⟨⟨m - 1, by omega⟩, show m - 1 ≤ m - 1 from le_rfl⟩ (Finset.singleton_nonempty _)
    ⟨⟨m - 1, by omega⟩, ?_⟩⟩
  · intro R hR i hi
    exact hR.2 i hi
  · simp only [Finset.mem_compl, Finset.mem_singleton, Fin.ext_iff]
    omega

/-- **Coupled weakly incomparable families**: no strong power below `2`.
Fixing the factors in the coordinates `3, 4` leaves two free factors, with the classical norm
lower bound `c (p')^2`. -/
theorem coupledStrongLower : CoupledStrongLower := by
  intro d hd β hβ
  refine not_uniformStrong_of_fixedFactorFamily hd (k := 2) (by norm_num) (by norm_num)
    (fun Q => coupledWeaklyIncomparable_of_fixedFactor (Q := Q) ?_) β (by exact_mod_cast hβ)
  intro R hR i hi
  exact hR.2 i hi

/-- **An exclusion on every `k + 1` coordinates**: no strong power
below `k`. Fixing the last `m - k` factors leaves the full `k`-parameter product of the grids,
with the classical norm lower bound `c (p')^k`. -/
theorem subsetExclusionStrongLower : SubsetExclusionStrongLower := by
  intro m d k hk1 hkm hd β hβ
  refine not_uniformStrong_of_fixedFactorFamily hd hk1 hkm.le
    (fun Q => excludesOnSubsets_of_fixedFactor (Q := Q) ?_) β hβ
  intro R hR i hi
  exact hR.2 i hi

/-! ## The fixed-volume endpoint witness -/

/-- **The fixed-volume example** (the volume-one rectangle example): with
scalar factors, no endpoint power below `m - 1` for incomparable families. The volume-one dyadic rectangles of
the standard grid are incomparable, and the test function `f = 1_{[0, 2^{-J})^m}`,
`λ = 2^{-mJ-1}` forces `α ≥ m - 1` (`Signed.endpointPower_ge_of_volumeOneDyadic`). -/
theorem incomparableEndpointLower : IncomparableEndpointLower := by
  intro m hm α _ hα ⟨K, hK⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hE : Signed.volumeOneDyadic n ⊆
      halfOpenGridRectangles fun i => standardHalfOpenGrid (Signed.scalarDims n i) := by
    rintro R ⟨k, hk⟩ i
    exact ⟨_, hk i⟩
  have hest := hK (fun i => standardHalfOpenGrid (Signed.scalarDims n i)) _ hE
    (Signed.incomparable_volumeOneDyadic n)
  have hn := Signed.endpointPower_ge_of_volumeOneDyadic (by omega : 1 ≤ n) α
    ⟨K, fun f hf lam hlam => hest f hf lam hlam⟩
  push_cast at hα
  linarith

/-! ## The sparse witnesses of the sparse-overlap sharpness argument

The families of sharpness of sparse overlap under weak incomparability are stated for the rectangles `rectangle R` with
the boundary convention `(lower, upper]`, Lebesgue sparseness `Sparse` and a real integral
over the shadow. The boundaries of the rectangles are Lebesgue-null, so for a finite family
the half-open shadow, overlap and sparse witnesses agree with these up to null sets. -/

/-- For a countable family, almost every point lies in the same members for the two boundary
conventions. -/
theorem ae_mem_rectangleIco_iff {E : Set (Rectangle d)} (hE : E.Countable) :
    ∀ᵐ x ∂(volume : Measure (Point d)), ∀ R ∈ E, (x ∈ rectangleIco R ↔ x ∈ rectangle R) :=
  (ae_ball_iff hE).2 fun R _ =>
    (Endpoint.rectangleIco_ae_eq_rectangle Measure.AbsolutelyContinuous.rfl R).mono
      fun _ hx => hx

/-- For a countable family, the half-open shadow agrees with `shadow` up to a null set. -/
theorem setShadow_rectangleIco_ae_eq {E : Set (Rectangle d)} (hE : E.Countable) :
    setShadow rectangleIco E =ᵐ[volume] shadow E := by
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [ae_mem_rectangleIco_iff hE] with x hx
  simp only [setShadow, shadow, Set.mem_iUnion, Subtype.exists]
  exact exists₂_congr fun R hR => hx R hR

/-- For a finite family, the half-open overlap is almost everywhere the real overlap
`∑_{R} 1_R`. -/
theorem setOverlap_rectangleIco_ae_eq (s : Finset (Rectangle d)) :
    ∀ᵐ x ∂(volume : Measure (Point d)), setOverlap rectangleIco (s : Set (Rectangle d)) x =
      ENNReal.ofReal (∑ R ∈ s, (rectangle R).indicator (fun _ => (1 : ℝ)) x) := by
  filter_upwards [ae_mem_rectangleIco_iff s.countable_toSet] with x hx
  rw [setOverlap, Finset.tsum_subtype' s fun R => (rectangleIco R).indicator (fun _ => (1 : ℝ≥0∞)) x,
    ENNReal.ofReal_sum_of_nonneg fun R _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x]
  refine Finset.sum_congr rfl fun R hR => ?_
  by_cases h : x ∈ rectangle R
  · rw [Set.indicator_of_mem ((hx R hR).2 h), Set.indicator_of_mem h, ENNReal.ofReal_one]
  · rw [Set.indicator_of_notMem (mt (hx R hR).1 h), Set.indicator_of_notMem h,
      ENNReal.ofReal_zero]

/-- Lebesgue sparseness for the rectangles `rectangle R` gives sparseness for the half-open
rectangles: intersect the disjoint witnesses with `rectangleIco R`, which changes them by null
sets only. -/
theorem setSparse_rectangleIco_of_sparse {E : Set (Rectangle d)} {eta : ℝ}
    (h : Sparse eta E) : SetSparse volume rectangleIco eta E := by
  obtain ⟨W, hW, hdisj⟩ := h
  refine ⟨fun R => W R ∩ rectangleIco R, fun R hR => ?_, fun R hR S hS hRS =>
    (hdisj hR hS hRS).mono Set.inter_subset_left Set.inter_subset_left⟩
  obtain ⟨hm, hsub, hvol⟩ := hW R hR
  have hae : (W R ∩ rectangleIco R : Set (Point d)) =ᵐ[volume] W R := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [ae_mem_rectangleIco_iff (Set.countable_singleton R)] with x hx
    exact ⟨fun h => h.1, fun h => ⟨h, (hx R rfl).2 (hsub h)⟩⟩
  refine ⟨hm.congr hae.symm, Set.inter_subset_right, ?_⟩
  rw [measure_congr hae, Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl R]
  exact hvol

/-- **The sparse examples** (sharpness of sparse overlap under weak incomparability), `m ≥ 3`: no exponential power `1/γ` with `γ < m - 1` for incomparable families. In the standard half-open grid the
finite incomparable `1/2`-sparse families `G_N` of the sparse-overlap sharpness argument have shadows of measure `1` and
`∫_{sh(G_N)} [exp(c h_{G_N}^{1/γ}) - 1] → ∞`, since `1/γ > 1/(m - 1)`; a uniform bound
`∫_{sh G} exp(c h_G^{1/γ}) ≤ K |sh G| = K` fails for large `N`.
-/
theorem incomparableExponentialLower : IncomparableExponentialLower := by
  intro m d hm hd γ hγ0 hγ ⟨c, K, hc, hK⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hγn : γ < n := by
    push_cast at hγ
    linarith
  obtain ⟨F, hF, hlim⟩ := _root_.Zygmund.DyadicFamilies.SparseOverlapSharpness.phiSparseSharpness n (by omega) d hd
    (fun i => (standardHalfOpenGrid (d i)).toCubeGrid) (1 / 2) (by norm_num) (by norm_num)
  have hβ : 1 / (n : ℝ) < 1 / γ := one_div_lt_one_div_of_lt hγ0 hγn
  obtain ⟨N, hN2, hNK⟩ := ((eventually_ge_atTop 2).and
    ((hlim c (1 / γ) hc hβ).eventually_gt_atTop (max K 0))).exists
  obtain ⟨hFZ, hFinc, hFsp, hFvol⟩ := hF N hN2
  have hNK' : max K 0 < ∫ x in shadow (F N : Set (Rectangle d)),
      (Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ))
        - 1) := hNK
  have hEG : (F N : Set (Rectangle d)) ⊆
      halfOpenGridRectangles fun i => standardHalfOpenGrid (d i) := by
    intro R hR i
    obtain ⟨k, hk⟩ := hFZ hR
    exact ⟨_, hk i⟩
  have hcount : (F N : Set (Rectangle d)).Countable := (F N).countable_toSet
  have hest := hK _ _ hEG hFinc _ le_rfl (F N).finite_toSet (setSparse_rectangleIco_of_sparse hFsp)
  rw [measure_congr (setShadow_rectangleIco_ae_eq hcount), hFvol, mul_one,
    setLIntegral_congr (setShadow_rectangleIco_ae_eq hcount)] at hest
  -- The real overlap and its exponential integrand.
  have hh0 : ∀ x, 0 ≤ ∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x := fun x =>
    Finset.sum_nonneg fun R _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hpos : ∀ x, 0 ≤ c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ) :=
    fun x => mul_nonneg hc.le (Real.rpow_nonneg (hh0 x) _)
  have hint : ∫⁻ x in shadow (F N : Set (Rectangle d)),
      exp (ENNReal.ofReal c * setOverlap rectangleIco (F N : Set (Rectangle d)) x ^ (1 / γ)) =
      ∫⁻ x in shadow (F N : Set (Rectangle d)), ENNReal.ofReal
        (Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ))) := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [setOverlap_rectangleIco_ae_eq (F N)] with x hx
    rw [hx, ENNReal.ofReal_rpow_of_nonneg (hh0 x) (by positivity), ← ENNReal.ofReal_mul hc.le,
      Zygmund.RectangleGeometry.exp, EReal.coe_ennreal_ofReal, max_eq_left (hpos x),
      EReal.exp_coe]
  have hmeas : Measurable fun x : Point d =>
      Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ)) - 1 := by
    have hsum : Measurable fun x : Point d =>
        ∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x :=
      Finset.measurable_sum _ fun R _ =>
        measurable_const.indicator (Weighted.measurableSet_rectangle R)
    exact (Real.measurable_exp.comp (measurable_const.mul (hsum.pow_const _))).sub_const 1
  have hnn : ∀ x : Point d, 0 ≤
      Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ)) - 1 :=
    fun x => by
      have h1 := Real.add_one_le_exp (c * (∑ R ∈ F N, (rectangle R).indicator
        (fun _ => (1 : ℝ)) x) ^ (1 / γ))
      linarith [hpos x]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
    hmeas.aestronglyMeasurable] at hNK'
  have hle : ∫⁻ x in shadow (F N : Set (Rectangle d)), ENNReal.ofReal
      (Real.exp (c * (∑ R ∈ F N, (rectangle R).indicator (fun _ => (1 : ℝ)) x) ^ (1 / γ))
        - 1) ≤ ENNReal.ofReal K :=
    (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (by linarith)).trans (hint ▸ hest)
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal'] at h2
  linarith

/-! ## The fixed-volume example in `k + 1` factors with the other factors fixed

For the endpoint lower bound of the last row, write `m = (k + 1) + n` with scalar
factors. The family consists of the rectangles `R' × Q''`, with `R'` a volume-one dyadic
rectangle of the volume-one rectangle example in the first `k + 1` coordinates and a fixed product
`Q''` of grid cubes of side `1` in the last `n`. For an indicator `f = 1_T`, test
`1_{T × Q''}`: its maximal function dominates `M f ⊗ 1_{Q''}`, and its logarithmic integral is
that of `f` times `|Q''|`. Hence an endpoint estimate for the family gives the same estimate
for indicators and the volume-one family in `k + 1` parameters, and the volume-one rectangle example
forces power `≥ k`. -/

section VolumeOneSlab

open Zygmund.DyadicFamilies.Continuous (firstDims lastDims splitPoint joinRect
  splitPoint_fst splitPoint_snd joinRect_castAdd joinRect_natAdd volume_splitPoint_preimage)

/-- The integral of `|1_T|` over `A` is `μ(T ∩ A)`. -/
theorem setLIntegral_abs_indicator_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A T : Set X} (hT : MeasurableSet T) :
    ∫⁻ y in A, ENNReal.ofReal |T.indicator (fun _ => (1 : ℝ)) y| ∂μ = μ (T ∩ A) := by
  have h : (fun y => ENNReal.ofReal |T.indicator (fun _ => (1 : ℝ)) y|) =
      T.indicator fun _ => 1 := by
    funext y
    by_cases hy : y ∈ T <;> simp [hy]
  rw [h, lintegral_indicator_const hT, one_mul, Measure.restrict_apply hT]

/-- The logarithmic integral of an indicator: `∫ Φ(|1_T|/λ) dμ = Φ(1/λ) μ(T)`, where
`Φ(u) = u [log(e + u)]^α` vanishes at `0`. -/
theorem lintegral_logPowerOrlicz_indicator_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {T : Set X} (hT : MeasurableSet T) (α lam : ℝ) :
    ∫⁻ x, ENNReal.ofReal (logPowerOrlicz α (|T.indicator (fun _ => (1 : ℝ)) x| / lam)) ∂μ =
      ENNReal.ofReal (logPowerOrlicz α (1 / lam)) * μ T := by
  have h : (fun x => ENNReal.ofReal (logPowerOrlicz α (|T.indicator (fun _ => (1 : ℝ)) x| /
      lam))) = T.indicator fun _ => ENNReal.ofReal (logPowerOrlicz α (1 / lam)) := by
    funext x
    by_cases hx : x ∈ T <;> simp [hx, logPowerOrlicz]
  rw [h, lintegral_indicator_const hT]

variable {k n : ℕ}

/-- The half-open rectangle `R' × R''` is the preimage of `R' × R''` under the splitting
`x ↦ (x', y)`. -/
theorem rectangleIco_joinRect {d : Fin (k + n) → ℕ} (R' : Rectangle (firstDims d))
    (R'' : Rectangle (lastDims d)) :
    rectangleIco (joinRect d R' R'') = splitPoint d ⁻¹' (rectangleIco R' ×ˢ rectangleIco R'') := by
  ext x
  simp only [rectangleIco, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, splitPoint_fst,
    splitPoint_snd]
  constructor
  · intro h
    exact ⟨fun i j => by simpa only [joinRect_castAdd] using h (Fin.castAdd n i) j,
      fun i j => by simpa only [joinRect_natAdd] using h (Fin.natAdd k i) j⟩
  · rintro ⟨h1, h2⟩ i
    exact Fin.addCases (fun i j => by simpa only [joinRect_castAdd] using h1 i j)
      (fun i j => by simpa only [joinRect_natAdd] using h2 i j) i

/-- The rectangles `R' × Q''` lie in the product of standard half-open grids when the factors
of `Q''` are grid cubes. -/
theorem volumeOneSlab_subset (Q'' : Rectangle (lastDims fun _ : Fin (k + 1 + n) => 1))
    (hQ : ∀ j, ∃ l : ℤ, Q'' j ∈ (standardHalfOpenGrid 1).cubes l) :
    (fun R' => joinRect (fun _ : Fin (k + 1 + n) => 1) R' Q'') '' Signed.volumeOneDyadic k ⊆
      halfOpenGridRectangles fun _ : Fin (k + 1 + n) => standardHalfOpenGrid 1 := by
  rintro _ ⟨R', ⟨e, he⟩, rfl⟩ i
  induction i using Fin.addCases with
  | left i =>
    refine ⟨(Fin.snoc e (-∑ a, e a) : Fin (k + 1) → ℤ) i, ?_⟩
    simp only [joinRect_castAdd]
    exact he i
  | right j =>
    simp only [joinRect_natAdd]
    exact hQ j

/-- The rectangles `R' × Q''` exclude a strict pattern on every set of `k + 1` coordinates.
A set meeting one of the last `n` coordinates excludes the all-plus pattern there, since the
factor `Q''` is fixed. The only other set is that of the first `k + 1` coordinates; strict
containment in all of them would contain one volume-one rectangle in another, distinct one,
but these are incomparable. -/
theorem excludesOnSubsets_volumeOneSlab (Q'' : Rectangle (lastDims fun _ : Fin (k + 1 + n) => 1)) :
    ExcludesOnSubsets ((fun R' => joinRect (fun _ : Fin (k + 1 + n) => 1) R' Q'') ''
      Signed.volumeOneDyadic k) k := by
  intro A hA
  have h10 : (1 : SignType) ≠ 0 := by decide
  refine ⟨fun _ => 1, fun _ _ => h10, ?_⟩
  by_cases hfix : ∃ i ∈ A, k + 1 ≤ (i : ℕ)
  · obtain ⟨i, hiA, hik⟩ := hfix
    refine excludesPattern_of_fixedFactor (F := {i | k + 1 ≤ (i : ℕ)})
      (Q := joinRect _ (fun _ => default) Q'') ?_ ⟨i, hiA, hik, h10⟩
    rintro _ ⟨R', -, rfl⟩ i hi
    induction i using Fin.addCases with
    | left i =>
      have := i.2
      simp only [Set.mem_ofPred_eq, Fin.val_castAdd] at hi
      omega
    | right j => simp only [joinRect_natAdd]
  · push Not at hfix
    -- Every one of the first `k + 1` coordinates lies in `A`.
    have hall : ∀ i : Fin (k + 1), Fin.castAdd n i ∈ A := by
      intro i
      by_contra hi
      have hsub : A.image (fun i : Fin (k + 1 + n) => (i : ℕ)) ⊆
          (Finset.range (k + 1)).erase i := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
        refine Finset.mem_erase.2 ⟨fun h => hi ?_, Finset.mem_range.2 (hfix j hj)⟩
        have hj' : j = Fin.castAdd n i := Fin.ext h
        exact hj' ▸ hj
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective,
        Finset.card_erase_of_mem (Finset.mem_range.2 i.2), Finset.card_range, hA] at hcard
      omega
    rintro _ ⟨R', hR', rfl⟩ _ ⟨S', hS', rfl⟩ - h
    have hplus : ∀ i : Fin (k + 1), cubeIco (R' i) ⊂ cubeIco (S' i) := by
      intro i
      have h1 := h _ (hall i)
      simp only [factorSign] at h1
      split_ifs at h1 with h2 h3
      · unfold FactorSSubset at h2
        rwa [joinRect_castAdd, joinRect_castAdd] at h2
    have hRS : R' = S' := Signed.incomparable_volumeOneDyadic k R' hR' S' hS'
      (rectangle_subset_iff.2 fun i => cubeIco_subset_iff.1 (hplus i).subset)
    subst hRS
    exact ssubset_irrefl _ (hplus 0)

/-- **Transfer to `k + 1` parameters for indicators.** An endpoint estimate with power `α` and
constant `K` for the rectangles `R' × Q''` gives the same estimate for indicators `1_T` and the
volume-one family in `k + 1` parameters. The test function is `1_{T × Q''}`: for `R'` of the
volume-one family the average of `1_{T × Q''}` over `R' × Q''` is the average of `1_T` over
`R'`, so `|{M 1_T > λ}| |Q''| ≤ |{M 1_{T × Q''} > λ}|`, and the logarithmic integral of
`1_{T × Q''}` is that of `1_T` times `|Q''|`. -/
theorem levelSet_indicator_le_of_slab {Q'' : Rectangle (lastDims fun _ : Fin (k + 1 + n) => 1)}
    {α K : ℝ}
    (hK : EndpointEstimate volume rectangleIco
      ((fun R' => joinRect (fun _ : Fin (k + 1 + n) => 1) R' Q'') ''
        Signed.volumeOneDyadic k) α K)
    {T : Set (Point (Signed.scalarDims k))} (hT : MeasurableSet T) {lam : ℝ} (hlam : 0 < lam) :
    volume {x | ENNReal.ofReal lam <
        maximalIco (Signed.volumeOneDyadic k) (T.indicator fun _ => (1 : ℝ)) x} ≤
      ENNReal.ofReal K *
        ∫⁻ x, ENNReal.ofReal (logPowerOrlicz α (|T.indicator (fun _ => (1 : ℝ)) x| / lam)) := by
  have hB : MeasurableSet (rectangleIco Q'') := measurableSet_rectangleIco Q''
  have hB0 : volume (rectangleIco Q'') ≠ 0 := by
    rw [Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_zero Q''
  have hBtop : volume (rectangleIco Q'') ≠ ⊤ := by
    rw [Endpoint.measure_rectangleIco Measure.AbsolutelyContinuous.rfl]
    exact Weighted.volume_rectangle_ne_top Q''
  have hP : MeasurableSet (splitPoint (fun _ : Fin (k + 1 + n) => 1) ⁻¹' (T ×ˢ rectangleIco Q'')) :=
    (splitPoint (fun _ : Fin (k + 1 + n) => 1)).measurable (hT.prod hB)
  have hF : LocallyIntegrable ((splitPoint (fun _ : Fin (k + 1 + n) => 1) ⁻¹'
      (T ×ˢ rectangleIco Q'')).indicator fun _ => (1 : ℝ)) volume :=
    (locallyIntegrable_const 1).indicator hP
  -- The level set of `M 1_T`, times `Q''`, lies in the level set of `M 1_{T × Q''}`.
  have hlevel : splitPoint (fun _ : Fin (k + 1 + n) => 1) ⁻¹'
      ({x | ENNReal.ofReal lam <
        maximalIco (Signed.volumeOneDyadic k) (T.indicator fun _ => (1 : ℝ)) x} ×ˢ
        rectangleIco Q'') ⊆
      {x | ENNReal.ofReal lam < setAverageMaximal volume rectangleIco
        ((fun R' => joinRect (fun _ : Fin (k + 1 + n) => 1) R' Q'') ''
          Signed.volumeOneDyadic k)
        ((splitPoint (fun _ : Fin (k + 1 + n) => 1) ⁻¹'
          (T ×ˢ rectangleIco Q'')).indicator fun _ => (1 : ℝ)) x} := by
    rintro x ⟨hx1, hx2⟩
    simp only [Set.mem_ofPred_eq, Signed.maximalIco_eq_setAverageMaximal,
      setAverageMaximal] at hx1 ⊢
    obtain ⟨R', hR'⟩ := lt_iSup_iff.1 hx1
    obtain ⟨hR'V, hR'2⟩ := lt_iSup_iff.1 hR'
    obtain ⟨hxR', hlt⟩ := lt_iSup_iff.1 hR'2
    refine hlt.trans_le (le_iSup₂_of_le (joinRect _ R' Q'') ⟨R', hR'V, rfl⟩
      (le_iSup_of_le ?_ (le_of_eq ?_)))
    · rw [rectangleIco_joinRect]
      exact ⟨hxR', hx2⟩
    · rw [rectangleIco_joinRect, setLIntegral_abs_indicator_one _ hT,
        setLIntegral_abs_indicator_one _ hP, ← Set.preimage_inter, Set.prod_inter_prod,
        Set.inter_self, volume_splitPoint_preimage, volume_splitPoint_preimage,
        ENNReal.mul_div_mul_right _ _ hB0 hBtop]
  have h := (measure_mono hlevel).trans (hK _ hF _ hlam)
  rw [volume_splitPoint_preimage, lintegral_logPowerOrlicz_indicator_one _ hP,
    volume_splitPoint_preimage] at h
  rw [lintegral_logPowerOrlicz_indicator_one _ hT]
  rw [show ENNReal.ofReal K * (ENNReal.ofReal (logPowerOrlicz α (1 / lam)) *
      (volume T * volume (rectangleIco Q''))) =
      ENNReal.ofReal K * (ENNReal.ofReal (logPowerOrlicz α (1 / lam)) * volume T) *
        volume (rectangleIco Q'') by ring, mul_comm _ (volume (rectangleIco Q'')),
    mul_comm _ (volume (rectangleIco Q''))] at h
  exact (ENNReal.mul_le_mul_iff_right hB0 hBtop).1 h

/-- The transfer for the small cube indicator `1_{[0, 2^{-J})^{k+1}}` and the level
`λ = 2^{-(k+1)J-1}` of the volume-one rectangle example. -/
theorem volumeOne_levelSet_le_of_slab {Q'' : Rectangle (lastDims fun _ : Fin (k + 1 + n) => 1)}
    {α K : ℝ}
    (hK : EndpointEstimate volume rectangleIco
      ((fun R' => joinRect (fun _ : Fin (k + 1 + n) => 1) R' Q'') ''
        Signed.volumeOneDyadic k) α K)
    (J : ℕ) :
    volume {x | ENNReal.ofReal (Signed.volumeOneLevel k J) <
        maximalIco (Signed.volumeOneDyadic k) (Signed.smallCubeIndicator k J) x} ≤
      ENNReal.ofReal K *
        Signed.logIntegral α (Signed.volumeOneLevel k J) (Signed.smallCubeIndicator k J) := by
  rw [Signed.smallCubeIndicator_eq]
  exact levelSet_indicator_le_of_slab hK (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    (Signed.volumeOneLevel_pos k J)

end VolumeOneSlab

/-- **An exclusion on every `k + 1` coordinates, endpoint**, the all-scalar case, in which every block dimension is `1`: no
endpoint power below `k` for families excluding a strict pattern on every set of `k + 1`
coordinates, `1 ≤ k < m`. The fixed-volume example in the first `k + 1` factors with the
remaining factors fixed to grid cubes of side `1` (`excludesOnSubsets_volumeOneSlab`,
`volumeOne_levelSet_le_of_slab`), and the asymptotic comparison of the volume-one rectangle example.
For `k = m - 1` no factor is fixed and this is the fixed-volume example itself. -/
theorem subsetExclusionEndpointLower : SubsetExclusionEndpointLower := by
  intro m k hk1 hkm α _ hα ⟨K, hK⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = k + 1 + n := ⟨m - (k + 1), by omega⟩
  have hQ : ∀ _ : Fin n, ∃ Q : BoxIntegral.Box (Fin 1), ∃ l : ℤ,
      Q ∈ (standardHalfOpenGrid 1).cubes l := fun _ => by
    obtain ⟨Q, hQ, -⟩ := (standardHalfOpenGrid 1).covers 0 0
    exact ⟨Q, 0, hQ⟩
  choose Q'' l hQ'' using hQ
  have hest := hK (fun _ => standardHalfOpenGrid 1) _
    (volumeOneSlab_subset (n := n) Q'' fun j => ⟨l j, hQ'' j⟩)
    (excludesOnSubsets_volumeOneSlab Q'')
  have hkα : (k : ℝ) ≤ α := by
    refine Signed.le_of_choose_le_log_rpow (n := k) hk1 (c := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
      (K := max K 0 * 2) (by positivity) fun J hJ => ?_
    have h1 := (Signed.volumeOne_levelSet_lower k J hJ).trans
      (volumeOne_levelSet_le_of_slab hest J)
    rw [Signed.volumeOne_logIntegral] at h1
    have h2 := Signed.le_max_mul_of_ofReal_le (mul_nonneg zero_le_two (Real.rpow_nonneg
      (zero_le_one.trans (Signed.one_le_log_exp_add (by positivity))) _)) h1
    exact h2.trans_eq (by ring)
  linarith

end Zygmund.DyadicFamilies.EstimateImplications
