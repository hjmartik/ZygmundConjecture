module

public import Zygmund.Continuous.PrescribedCover
public import Zygmund.Continuous.Comparison
public import Zygmund.Continuous.FreeScaleLower
public import Zygmund.Continuous.Zygmund

/-!
# Monomial families with `k` free scales 

An affine relation on logarithmic side lengths excludes a strict sign pattern.
For monomial families this yields the coordinate exclusions needed for the strong bound.

The proof writes `u i = log₂ s i` for the free scales; every logarithmic side is then a
linear form in `u`, and any `k + 1` of them are linearly dependent, which gives a strict
sign exclusion on each set of `k + 1` coordinates. It holds also on the rounded scales
(`roundedStrictOrder`), so the strong estimate from projection exclusions (the label count under exclusions on every set of k + 1 coordinates) gives strong
power `k` in each shifted grid, and the adjacent-grid comparison for rectangular `A_s` weights
gives the continuous upper bound. For the dyadic family with integer exponents the
criterion applies directly: a strict inclusion of cubes forces a strictly smaller side
length. The matching Lebesgue lower bounds follow from the lower bound from the free sides: the free
dyadic scales `2^{z_i}` have the monomial completion `s_j = ∏_{i<k} (2^{z_i})^{a_{ji}}`,
which is dyadic for integer exponents.

Suppose `m` logarithmic side lengths are linear functions
`ℓ j u = ∑ i, r j i * u i` of `k` free real parameters `u`. Any `k + 1` of the vectors
`r j` are linearly dependent, so on each set `T` of `k + 1` coordinates there are
coefficients `c`, not all zero, with `∑ j ∈ T, c j * ℓ j u = 0` for every `u`.
Prescribe `+` where `c j > 0` and `-` where `c j < 0`. A pair of tuples realizing these
signs would strictly increase the weighted sum, which is impossible. Here coordinate
`j` realizes `+` from `x` to `y` if `x j < y j` and `-` if `y j < x j`; a sign pattern
is a map `σ : Fin m → Bool`, with `true` for `+`.

For monomial side lengths `s j = ∏_{i < k} s i ^ a j i` with free positive scales
`s 0, …, s (k-1)`, the logarithms are of this form, and the exclusion transfers to the
side lengths because `Real.exp` is strictly increasing.
-/

public section

namespace Zygmund.DyadicFamilies.Continuous

open Finset

variable {m k : ℕ}

/-- Any `k + 1` vectors in `ℝ^k` satisfy a nontrivial linear relation: for a set `T` of
`k + 1` indices there are coefficients `c`, vanishing off `T` and not all zero on `T`,
with `∑ j ∈ T, c j • r j = 0`. -/
theorem exists_linear_relation (r : Fin m → Fin k → ℝ) {T : Finset (Fin m)}
    (hT : T.card = k + 1) :
    ∃ c : Fin m → ℝ, (∀ j ∉ T, c j = 0) ∧ (∃ j ∈ T, c j ≠ 0) ∧
      ∑ j ∈ T, c j • r j = 0 := by
  classical
  have hli : ¬ LinearIndependent ℝ (fun j : T => r j) := by
    intro h
    have hle := h.fintype_card_le_finrank
    rw [Fintype.card_coe, hT, Module.finrank_fin_fun] at hle
    omega
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨fun i => if h : i ∈ T then g ⟨i, h⟩ else 0, ?_, ⟨j, j.2, by simpa using hj⟩, ?_⟩
  · intro i hi
    simp [hi]
  · rw [← Finset.sum_coe_sort T]
    simpa using hg

/-- A pair realizing the prescribed signs strictly increases the weighted sum: if the
pattern `σ` is `+` where `c j > 0` and `-` where `c j < 0`, some `c j` with `j ∈ T` is
nonzero, and `x, y` realize `σ` on `T`, then
`∑ j ∈ T, c j * x j < ∑ j ∈ T, c j * y j`. -/
theorem weighted_sum_lt_of_realizes {T : Finset (Fin m)} {c x y : Fin m → ℝ}
    {σ : Fin m → Bool}
    (hσpos : ∀ j ∈ T, 0 < c j → σ j = true) (hσneg : ∀ j ∈ T, c j < 0 → σ j = false)
    (hc : ∃ j ∈ T, c j ≠ 0)
    (h : ∀ j ∈ T, (σ j = true → x j < y j) ∧ (σ j = false → y j < x j)) :
    ∑ j ∈ T, c j * x j < ∑ j ∈ T, c j * y j := by
  apply Finset.sum_lt_sum
  · intro j hj
    rcases lt_trichotomy (c j) 0 with hneg | hz | hpos
    · exact mul_le_mul_of_nonpos_left ((h j hj).2 (hσneg j hj hneg)).le hneg.le
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left ((h j hj).1 (hσpos j hj hpos)).le hpos.le
  · obtain ⟨j, hj, hcj⟩ := hc
    refine ⟨j, hj, ?_⟩
    rcases lt_or_gt_of_ne hcj with hneg | hpos
    · exact mul_lt_mul_of_neg_left ((h j hj).2 (hσneg j hj hneg)) hneg
    · exact mul_lt_mul_of_pos_left ((h j hj).1 (hσpos j hj hpos)) hpos

/-- If two tuples have the same weighted sum over `T`, they cannot realize the signs of
the nonzero weights strictly on `T`. -/
theorem not_realizes_of_weighted_sum_eq {T : Finset (Fin m)} {c x y : Fin m → ℝ}
    {σ : Fin m → Bool}
    (hσpos : ∀ j ∈ T, 0 < c j → σ j = true) (hσneg : ∀ j ∈ T, c j < 0 → σ j = false)
    (hc : ∃ j ∈ T, c j ≠ 0) (hsum : ∑ j ∈ T, c j * x j = ∑ j ∈ T, c j * y j) :
    ¬ ∀ j ∈ T, (σ j = true → x j < y j) ∧ (σ j = false → y j < x j) := fun h =>
  (weighted_sum_lt_of_realizes hσpos hσneg hc h).ne hsum

/-- A linear relation among the vectors `r j` gives the same relation among the linear
forms `ℓ j u = ∑ i, r j i * u i` at every point `u`. -/
lemma weighted_linear_forms_eq_zero {r : Fin m → Fin k → ℝ} {T : Finset (Fin m)}
    {c : Fin m → ℝ} (hrel : ∑ j ∈ T, c j • r j = 0) (u : Fin k → ℝ) :
    ∑ j ∈ T, c j * ∑ i, r j i * u i = 0 := by
  have hcoord : ∀ i, ∑ j ∈ T, c j * r j i = 0 := by
    intro i
    simpa [Finset.sum_apply] using congrFun hrel i
  calc ∑ j ∈ T, c j * ∑ i, r j i * u i
      = ∑ i, (∑ j ∈ T, c j * r j i) * u i := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 0 := by simp [hcoord]

/-- The affine relation criterion for linear logarithmic sides, with an explicit
relation: if `c` vanishes off `T`, is not identically zero on `T`, and
`∑ j ∈ T, c j • r j = 0`, then the pattern `σ j = decide (0 < c j)` cannot be realized
strictly on `T` by the linear forms `ℓ j u = ∑ i, r j i * u i` at two points. -/
theorem linear_forms_not_realizes_of_relation {r : Fin m → Fin k → ℝ}
    {T : Finset (Fin m)} {c : Fin m → ℝ} (hc : ∃ j ∈ T, c j ≠ 0)
    (hrel : ∑ j ∈ T, c j • r j = 0) (u u' : Fin k → ℝ) :
    ¬ ∀ j ∈ T,
      (decide (0 < c j) = true → ∑ i, r j i * u i < ∑ i, r j i * u' i) ∧
      (decide (0 < c j) = false → ∑ i, r j i * u' i < ∑ i, r j i * u i) :=
  not_realizes_of_weighted_sum_eq (c := c)
    (fun j _ hpos => by simpa using hpos)
    (fun j _ hneg => by simpa using hneg.le)
    hc
    (by rw [weighted_linear_forms_eq_zero hrel u, weighted_linear_forms_eq_zero hrel u'])

/-- Strict sign exclusion for linear logarithmic sides (the criterion following
the label count under exclusions on every set of k + 1 coordinates): for any `k + 1` coordinates `T` of `m` linear forms in `k`
real variables, some strict sign pattern on `T` is realized by no pair of points. -/
theorem linear_forms_not_realizes (r : Fin m → Fin k → ℝ) {T : Finset (Fin m)}
    (hT : T.card = k + 1) :
    ∃ σ : Fin m → Bool, ∀ u u' : Fin k → ℝ,
      ¬ ∀ j ∈ T,
        (σ j = true → ∑ i, r j i * u i < ∑ i, r j i * u' i) ∧
        (σ j = false → ∑ i, r j i * u' i < ∑ i, r j i * u i) := by
  obtain ⟨c, -, hc, hrel⟩ := exists_linear_relation r hT
  exact ⟨fun j => decide (0 < c j), linear_forms_not_realizes_of_relation hc hrel⟩

/-- The same exclusion for the positive side lengths `s j = exp (ℓ j u)` whose logarithms
are the linear forms: strict inequalities between sides are strict inequalities between
their logarithms. -/
theorem exp_linear_forms_not_realizes (r : Fin m → Fin k → ℝ) {T : Finset (Fin m)}
    (hT : T.card = k + 1) :
    ∃ σ : Fin m → Bool, ∀ u u' : Fin k → ℝ,
      ¬ ∀ j ∈ T,
        (σ j = true →
          Real.exp (∑ i, r j i * u i) < Real.exp (∑ i, r j i * u' i)) ∧
        (σ j = false →
          Real.exp (∑ i, r j i * u' i) < Real.exp (∑ i, r j i * u i)) := by
  obtain ⟨σ, hσ⟩ := linear_forms_not_realizes r hT
  refine ⟨σ, fun u u' h => hσ u u' fun j hj => ?_⟩
  simp only [Real.exp_lt_exp] at h
  exact h j hj

/-- The logarithm of a monomial side length is a linear form in the logarithms of the
free scales: if `s j = ∏_{i < k} s i ^ a j i` with positive factors, then
`log s j = ∑_{i < k} a j i * log s i`, written as a sum over `Fin k`. -/
lemma log_monomial_eq (hk : k ≤ m) {a : Fin m → Fin m → ℝ} {s : Fin m → ℝ}
    (hpos : ∀ j, 0 < s j) {j : Fin m}
    (hj : s j = ∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), s i ^ a j i) :
    Real.log (s j) = ∑ i : Fin k, a j (Fin.castLE hk i) * Real.log (s (Fin.castLE hk i)) := by
  -- The free coordinates `i < k` are the images of `Fin k` under `Fin.castLE`.
  have hfilter : Finset.univ.filter (fun i : Fin m => (i : ℕ) < k) =
      Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hi
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i', rfl⟩
      exact i'.2
  rw [hj, Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hpos i) _).ne'), hfilter,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.log_rpow (hpos _)]

/-- Strict sign exclusion for monomial families (the exclusion step of
the monomial families with k free sides). Let the first `k` side lengths be free positive scales and the
others be monomials `s j = ∏_{i < k} s i ^ a j i` with real exponents. For every set `T`
of `k + 1` coordinates there is a strict sign pattern `σ` on `T` realized by no pair
of such side-length tuples. -/
theorem monomial_not_realizes (a : Fin m → Fin m → ℝ) {T : Finset (Fin m)}
    (hT : T.card = k + 1) :
    ∃ σ : Fin m → Bool, ∀ s s' : Fin m → ℝ,
      (∀ j, 0 < s j) →
      (∀ j : Fin m, k ≤ (j : ℕ) →
        s j = ∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), s i ^ a j i) →
      (∀ j, 0 < s' j) →
      (∀ j : Fin m, k ≤ (j : ℕ) →
        s' j = ∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), s' i ^ a j i) →
      ¬ ∀ j ∈ T, (σ j = true → s j < s' j) ∧ (σ j = false → s' j < s j) := by
  classical
  -- A set of `k + 1` coordinates exists only when `k < m`.
  have hk : k ≤ m := by
    have := Finset.card_le_univ T
    rw [hT, Fintype.card_fin] at this
    omega
  -- The coefficient vectors of the logarithmic sides in the free variables
  -- `u i = log s (castLE i)`: a coordinate vector for a free side, the exponents otherwise.
  let r : Fin m → Fin k → ℝ := fun j i =>
    if hj : (j : ℕ) < k then (if i = ⟨j, hj⟩ then 1 else 0) else a j (Fin.castLE hk i)
  have hlog : ∀ s : Fin m → ℝ, (∀ j, 0 < s j) →
      (∀ j : Fin m, k ≤ (j : ℕ) →
        s j = ∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), s i ^ a j i) →
      ∀ j, s j = Real.exp (∑ i, r j i * Real.log (s (Fin.castLE hk i))) := by
    intro s hpos hmon j
    rw [← Real.exp_log (hpos j)]
    congr 1
    by_cases hj : (j : ℕ) < k
    · -- A free side: the coordinate vector picks out `log s j`.
      have hc : Fin.castLE hk ⟨(j : ℕ), hj⟩ = j := Fin.ext rfl
      simp [r, hj, hc]
    · -- A monomial side.
      rw [log_monomial_eq hk hpos (hmon j (not_lt.mp hj))]
      simp [r, hj]
  obtain ⟨σ, hσ⟩ := exp_linear_forms_not_realizes r hT
  refine ⟨σ, fun s s' hs hsm hs' hsm' h => hσ (fun i => Real.log (s (Fin.castLE hk i)))
    (fun i => Real.log (s' (Fin.castLE hk i))) fun j hj => ?_⟩
  rw [← hlog s hs hsm j, ← hlog s' hs' hsm' j]
  exact h j hj

/-! ## The exclusion on the rounded and dyadic monomial families -/

open MeasureTheory Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
  Zygmund.Weighted

/-- The rounded monomial families inherit the exclusion of the monomial tuples: on every set
of `k + 1` coordinates, `𝓔^τ(S)` for `S` the monomial side lengths excludes a strict sign
pattern. A realizing intersecting pair would give, by `roundedStrictOrder`, two monomial
tuples realizing the same strict pattern, which `monomial_not_realizes` excludes. -/
theorem excludesOnEverySubset_roundedFamily_monomial {d : Fin m → ℕ}
    (tau : ∀ i, Fin (d i) → Fin 3) (a : Fin m → Fin m → ℝ) :
    ExcludesOnEverySubset k (roundedFamily (d := d) tau (monomialScales k a)) := by
  intro T hT
  obtain ⟨σ, hσ⟩ := monomial_not_realizes a hT
  refine ⟨σ, ?_⟩
  rintro I ⟨s, ⟨hspos, hsmon⟩, hI⟩ J ⟨t, ⟨htpos, htmon⟩, hJ⟩ hIJ hsign
  refine hσ s t hspos hsmon htpos htmon fun j hj => ⟨fun hσj => ?_, fun hσj => ?_⟩
  · have h := hsign j (Finset.mem_coe.2 hj)
    simp only [RealizesSign, hσj, ↓reduceIte] at h
    exact roundedStrictOrder m d tau I J s t hspos htpos hI hJ hIJ j h
  · have h := hsign j (Finset.mem_coe.2 hj)
    simp only [RealizesSign, hσj, Bool.false_eq_true, ↓reduceIte] at h
    exact roundedStrictOrder m d tau J I t s htpos hspos hJ hI (by rwa [Set.inter_comm]) j h

/-- A strict inclusion of cubes forces a strictly smaller side length: if every side of `I`
has length `s`, every side of `J` has length `t`, and `I ⊊ J`, then `s < t`. Otherwise
`t ≤ s`, and `I ⊆ J` forces `I` and `J` to have the same bounds. -/
theorem side_lt_of_ssubset {n : ℕ} {I J : BoxIntegral.Box (Fin n)} {s t : ℝ}
    (hI : ∀ j, I.upper j - I.lower j = s) (hJ : ∀ j, J.upper j - J.lower j = t)
    (h : (I : Set (Fin n → ℝ)) ⊂ (J : Set (Fin n → ℝ))) : s < t := by
  by_contra hst
  rw [not_lt] at hst
  obtain ⟨hlo, hup⟩ := BoxIntegral.Box.le_iff_bounds.1 (BoxIntegral.Box.coe_subset_coe.1 h.1)
  refine h.2 (BoxIntegral.Box.coe_subset_coe.2
    (BoxIntegral.Box.le_iff_bounds.2 ⟨fun j => ?_, fun j => ?_⟩))
  · have := hup j
    linarith [hI j, hJ j]
  · have := hlo j
    linarith [hI j, hJ j]

/-- The dyadic monomial families satisfy the projection criterion directly: on every set `T`
of `k + 1` coordinates some strict sign pattern is realized by no intersecting pair of dyadic
rectangles with monomial side lengths. A strict inclusion in coordinate `i` forces a strict
inequality of the `i`th side lengths (`side_lt_of_ssubset`), and `monomial_not_realizes`
excludes the resulting pattern of the side-length tuples. -/
theorem dyadic_monomial_excludes {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i))
    (a : Fin m → Fin m → ℝ) {T : Finset (Fin m)} (hT : T.card = k + 1) :
    ∃ σ : Fin m → Bool, ∀ I ∈ dyadicScaleRectangles D (monomialScales k a),
      ∀ J ∈ dyadicScaleRectangles D (monomialScales k a), (rectangle I ∩ rectangle J).Nonempty →
        ¬ ∀ i ∈ T, if σ i then (I i : Set (Fin (d i) → ℝ)) ⊂ (J i : Set (Fin (d i) → ℝ))
          else (J i : Set (Fin (d i) → ℝ)) ⊂ (I i : Set (Fin (d i) → ℝ)) := by
  obtain ⟨σ, hσ⟩ := monomial_not_realizes a hT
  refine ⟨σ, ?_⟩
  rintro I ⟨-, s, ⟨hspos, hsmon⟩, hsI⟩ J ⟨-, t, ⟨htpos, htmon⟩, htJ⟩ - hsign
  refine hσ s t hspos hsmon htpos htmon fun j hj => ⟨fun hσj => ?_, fun hσj => ?_⟩
  · have h := hsign j hj
    simp only [hσj, ↓reduceIte] at h
    exact side_lt_of_ssubset (hsI j) (htJ j) h
  · have h := hsign j hj
    simp only [hσj, Bool.false_eq_true, ↓reduceIte] at h
    exact side_lt_of_ssubset (htJ j) (hsI j) h

/-- The monomial side lengths are positive. -/
theorem monomialScales_pos (a : Fin m → Fin m → ℝ) :
    ∀ t ∈ monomialScales k a, ∀ i, 0 < t i := fun _ ht => ht.1

/-- The dyadic rectangles with side lengths in `S` are rectangles of the grid. -/
theorem dyadicScaleRectangles_subset {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i))
    (S : Set (Fin m → ℝ)) : dyadicScaleRectangles D S ⊆ gridRectangles D := fun _ hR => hR.1

/-! ## The monomial families with k free sides, upper bounds -/

/-- The monomial families with k free sides upper bounds from the strong estimate from projection exclusions. For the continuous family,
each rounded family `𝓔^τ(S)` excludes a strict pattern on every `k + 1` coordinates, the
strong estimate from projection exclusions gives strong power `k` on it, and the `A_s` transfer after
the transfer of dyadic maximal estimates gives the bound for `𝓡(S)`. For the dyadic family with integer
exponents, the projection criterion applies directly to the prescribed scales. -/
theorem monomialStrongFromProjectionBounds : MonomialStrongFromProjectionBounds := by
  intro m d hd k hk1 hkm s A C₀ hs
  refine ⟨fun hsup => ?_, fun hsup a D w hw hA => ?_⟩
  · obtain ⟨C, hC⟩ := continuousTransferAp m d hd s A 0 (k : ℝ) C₀ hs le_rfl
    refine ⟨C, fun a w hw hA => ?_⟩
    exact (hC w hw hA (monomialScales k a) (monomialScales_pos a)).2 fun tau =>
      hsup tau _ (roundedFamily_subset_shiftedRectangles tau _)
        (excludesOnEverySubset_roundedFamily_monomial tau a) w hw hA
  · exact hsup D _ (dyadicScaleRectangles_subset D _)
      (fun T hT => dyadic_monomial_excludes D _ hT) w hw hA

/-! ## The monomial families with k free sides, Lebesgue lower bounds -/

/-- Every tuple of dyadic free scales `2^{z_i}` (`i < k`) has the monomial completion
`s_j = ∏_{i<k} (2^{z_i})^{a j i}` for `j ≥ k`. -/
theorem monomialScales_completion (a : Fin m → Fin m → ℝ) (z : Fin m → ℤ) :
    ∃ s ∈ monomialScales k a, ∀ i : Fin m, (i : ℕ) < k → s i = (2 : ℝ) ^ z i := by
  let s : Fin m → ℝ := fun j => if (j : ℕ) < k then (2 : ℝ) ^ z j else
    ∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), ((2 : ℝ) ^ z i) ^ a j i
  refine ⟨s, ⟨fun j => ?_, fun j hj => ?_⟩, fun i hi => by simp [s, hi]⟩
  · by_cases hj : (j : ℕ) < k
    · simp only [s, hj, ↓reduceIte]
      exact zpow_pos two_pos _
    · simp only [s, hj, ↓reduceIte]
      exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (zpow_pos two_pos _) _
  · have hj' : ¬ (j : ℕ) < k := not_lt.2 hj
    simp only [s, hj', ↓reduceIte]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [(Finset.mem_filter.1 hi).2, ↓reduceIte]

/-- With integer exponents the completion is dyadic: the free scales `2^{z_i}` (`i < k`)
are completed by `2^{b_j}` with `b_j = ∑_{i<k} a j i z_i` for `j ≥ k`, since
`(2^{z_i})^{a j i} = 2^{a j i z_i}`. -/
theorem monomialScales_dyadic_completion (a : Fin m → Fin m → ℤ) (z : Fin m → ℤ) :
    ∃ b : Fin m → ℤ, (∀ i : Fin m, (i : ℕ) < k → b i = z i) ∧
      (fun i => (2 : ℝ) ^ b i) ∈ monomialScales k (fun j i => (a j i : ℝ)) := by
  let b : Fin m → ℤ := fun j => if (j : ℕ) < k then z j else
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), a j i * z i
  refine ⟨b, fun i hi => by simp [b, hi], fun j => zpow_pos two_pos _, fun j hj => ?_⟩
  have hj' : ¬ (j : ℕ) < k := not_lt.2 hj
  simp only [b, hj', ↓reduceIte]
  rw [← Real.rpow_intCast, Int.cast_sum, Real.rpow_sum_of_pos two_pos]
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [(Finset.mem_filter.1 hi).2, ↓reduceIte]
  rw [← Real.rpow_intCast 2 (z i), ← Real.rpow_mul zero_le_two]
  congr 1
  push_cast
  ring

/-- The monomial families with k free sides, Lebesgue lower bound for the continuous family, from
the lower bound from the free sides with the monomial completions of the dyadic free scales. -/
theorem monomialStrong_lower (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (hk1 : 1 ≤ k) (hkm : k < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : Fin m → Fin m → ℝ) (p : ℝ), 1 < p → p ≤ 2 →
      NormLowerBound volume openRectangle (scaleRectangles (d := d) (monomialScales k a)) p
        (c * (p / (p - 1)) ^ k) := by
  obtain ⟨c, hc, hlow⟩ := freeScaleLower m d hd k hk1 hkm
  exact ⟨c, hc, fun a p hp1 hp2 =>
    hlow _ (monomialScales_pos a) (monomialScales_completion a) p hp1 hp2⟩

/-- The monomial families with k free sides, Lebesgue lower bound for the dyadic family with integer exponents,
from the lower bound from the free sides with the dyadic monomial completions. -/
theorem monomialStrongDyadic_lower (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (hk1 : 1 ≤ k)
    (hkm : k < m) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : Fin m → Fin m → ℤ) (D : ∀ i, CubeGrid (d i)) (p : ℝ),
      1 < p → p ≤ 2 →
      NormLowerBound volume rectangle
        (dyadicScaleRectangles D (monomialScales k fun j i => (a j i : ℝ))) p
        (c * (p / (p - 1)) ^ k) := by
  obtain ⟨c, hc, hlow⟩ := freeScaleLowerDyadic m d hd k hk1 hkm
  exact ⟨c, hc, fun a D p hp1 hp2 =>
    hlow _ (monomialScales_dyadic_completion a) D p hp1 hp2⟩

/-! ## The monomial families with k free sides -/

/-- The monomial families with k free sides for the continuous family, given the strong estimate from projection exclusions on the
shifted grids for every `s > 1` and `A`. -/
theorem monomialStrong_of_projectionBounds
    (hsup : ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
      ∀ s A : ℝ, 1 < s → ∃ C₀ : ℝ, ShiftedGridProjectionStrongBound d k s A C₀) :
    MonomialStrong := by
  intro m d hd k hk1 hkm
  refine ⟨fun s A hs => ?_, monomialStrong_lower d hd hk1 hkm⟩
  obtain ⟨C₀, hC₀⟩ := hsup m d hd k hk1 hkm s A hs
  exact (monomialStrongFromProjectionBounds m d hd k hk1 hkm s A C₀ hs).1 hC₀

/-- The monomial families with k free sides for the dyadic family with integer exponents, given the strong estimate from projection exclusions on every product grid for every `s > 1` and `A`.
-/
theorem monomialStrongDyadic_of_projectionBounds
    (hsup : ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ k : ℕ, 1 ≤ k → k < m →
      ∀ s A : ℝ, 1 < s → ∃ C₀ : ℝ, DyadicProjectionStrongBound d k s A C₀) :
    MonomialStrongDyadic := by
  intro m d hd k hk1 hkm
  refine ⟨fun s A hs => ?_, monomialStrongDyadic_lower d hd hk1 hkm⟩
  obtain ⟨C₀, hC₀⟩ := hsup m d hd k hk1 hkm s A hs
  exact ⟨C₀, (monomialStrongFromProjectionBounds m d hd k hk1 hkm s A C₀ hs).2 hC₀⟩

/-! ## Sparse overlap for monomial families

The continuous strong estimate with power `k` holds with one constant for all exponents and
all weights with `[ϱ]_{A_s} ≤ A`. The forward half of the passage from strong L^p to sparse overlap then gives the
exponential overlap estimate with power `1/k` on finite sparse subfamilies. For Lebesgue
measure this power cannot be improved: the strong estimate at `p = 2` bounds `M_𝓡` on `L²`,
and an exponential power `1/γ` with `γ < k` would give overlap moments of order `q^γ`
by the equivalence of moments and exponential integrability. Sparse-to-strong duality would then give strong power `γ`, contradicting the lower bound
`(p')^k` of the monomial families with k free sides. -/

/-- Monomial families: finite `η`-sparse subfamilies of `𝓡(S)` satisfy the
exponential overlap estimate with power `1/k` for `dμ = ϱ dx` with `[ϱ]_{A_s} ≤ A`. The
strong constant of the monomial families with k free sides is chosen before the exponents and the weight, so the
constants of the passage from strong L^p to sparse overlap are uniform as well. -/
theorem monomialSparseFromProjectionBounds : MonomialSparseFromProjectionBounds := by
  intro m d hd k hk1 hkm s A C₀ hs hsup hSS
  obtain ⟨C, hC⟩ := (monomialStrongFromProjectionBounds m d hd k hk1 hkm s A C₀ hs).1 hsup
  obtain ⟨c, C', hc, hcC⟩ := hSS (k : ℝ) C (Nat.cast_pos.mpr (by omega))
  refine ⟨c, C', hc, fun a w hw hA H hH hfin eta heta0 heta1 hsp => ?_⟩
  exact hcC (weightedMeasure w) (isLocallyFiniteMeasure_weightedMeasure hw.2) _
    (hC a w hw hA) H hH hfin eta heta0 heta1 hsp

/-- Monomial families: for Lebesgue measure and sparsity `1/2`, no exponential
power `1/γ` with `γ < k` holds on all finite sparse subfamilies of `𝓡(S)`. The `L²` bound is
the strong estimate at `p = 2` for the constant weight `1`, whose measure is Lebesgue measure
and whose characteristic is at most `1`; the lower bound is that of the monomial families with k free sides. -/
theorem monomialSparseSharpFromStrongGrowth : MonomialSparseSharpFromStrongGrowth := by
  intro m d hd k hk1 hkm s C₀ hs hsup hEM hOS a γ c C hγ hγk hc
  obtain ⟨Cs, hCs⟩ := (monomialStrongFromProjectionBounds m d hd k hk1 hkm s 1 C₀ hs).1 hsup
  -- The strong estimate for Lebesgue measure.
  have hstrong := hCs a (fun _ => 1) isWeight_one
    (by rw [ENNReal.ofReal_one]; exact rectangularCharacteristic_one_le s)
  rw [weightedMeasure_one] at hstrong
  obtain ⟨c₀, hc₀, hlow⟩ := monomialStrong_lower (k := k) d hd hk1 hkm
  refine not_exponentialOverlap_of_normLowerBound (K := Cs * (2 / (2 - 1)) ^ (k : ℝ))
    hγ hγk hc hc₀ hEM hOS (fun f hf => ?_) (fun p hp1 hp2 => ?_)
  · -- The `L²` bound: the strong estimate at `p = 2`.
    have h := hstrong 2 one_lt_two le_rfl f hf
    rwa [ENNReal.ofReal_ofNat] at h
  · -- The lower bound `c₀ (p')^k`, with the natural power written as a real power.
    rw [Real.rpow_natCast]
    exact hlow a p hp1 hp2

end Zygmund.DyadicFamilies.Continuous
