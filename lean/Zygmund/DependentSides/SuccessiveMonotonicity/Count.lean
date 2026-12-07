module

public import Zygmund.DependentSides.SuccessiveMonotonicity.CountStatements
public import Zygmund.Counting.FiniteFamilies.Projections
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Incomparable vectors with two distinguished coordinates: the count

The proof of the incomparable vectors with two distinguished coordinates for vectors (`soriaCount : SoriaCountStatement`). Group the incomparable set `𝒜` by the entries `v` in the coordinates of
`F = {1, …, m} ∖ {i, j}`, with fibres `𝒜_v` of size `n_v` and projection `G`. Then
`|𝒜| ≤ |G| + (|G| ∑_v (n_v - 1)²)^{1/2}`. Exclusion (1) and incomparability show that `G`
excludes the all-plus pattern, so the label count under exclusions on every set of k + 1 coordinates with `k = m - 3` bounds `|G|`.
In each fibre the two extremal pairs span a half-open box `B_v` of area at least
`(n_v - 1)²`; exclusion (2), applied to the extremal pairs, shows that the vectors `v`
whose boxes contain a fixed cell exclude a pattern on every `m - 3` coordinates of `F`,
so the label count under exclusions on every set of k + 1 coordinates with `k = m - 4` bounds them. Counting cells gives
`∑_v (n_v - 1)² ≤ T² (1 + T)^{m-4}` up to a constant.

The finite ingredients are proved first:

* The polynomial size `∑_{j ≤ k} C(n, j) T^j ≲_{n,k} (1 + T)^k` of the bound of
  the label count under exclusions on every set of k + 1 coordinates (`LabelCounting.projectionCount`).
* The Cauchy–Schwarz step `∑_{v ∈ G} n_v ≤ |G| + (|G| ∑_{v ∈ G} (n_v - 1)²)^{1/2}`.
* A fibre `𝒜_v` of an incomparable set is an incomparable set of pairs `(x, y)`:
  as `x` increases, `y` strictly decreases. It contains the two extremal pairs
  `(x_v^-, y_v^+)` and `(x_v^+, y_v^-)`, and `(n_v - 1)² ≤ (x_v^+ - x_v^-)(y_v^+ - y_v^-)`.
* The integer cells of the half-open boxes `B_v = [x_v^-, x_v^+) × [y_v^-, y_v^+)` give
  the double count `∑_v |B_v| = ∑_{z ∈ [0,T)²} #{v : z ∈ B_v}`, the integer form of
  `∑_v |B_v| = ∫_{[0,T)²} |G_z| dz`.
-/

open scoped BigOperators

namespace Zygmund.SuccessiveMonotonicity

open Zygmund.DyadicFamilies

/-! ## Polynomial size of the projection count -/

/-- The bound of the label count under exclusions on every set of k + 1 coordinates is polynomial of degree `k` in `T`:
`∑_{j ≤ k} C(n, j) T^j ≤ (k + 1) 2^n (1 + T)^k`. -/
public theorem projectionCount_le_pow (n k T : ℕ) :
    (LabelCounting.projectionCount n k T : ℝ) ≤ ((k : ℝ) + 1) * 2 ^ n * (1 + (T : ℝ)) ^ k := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  unfold LabelCounting.projectionCount
  push_cast
  calc ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * (T : ℝ) ^ j
      ≤ ∑ _j ∈ Finset.range (k + 1), (2 : ℝ) ^ n * (1 + (T : ℝ)) ^ k := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have h1 : (n.choose j : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n j
        have h2 : (T : ℝ) ^ j ≤ (1 + (T : ℝ)) ^ k :=
          (pow_le_pow_left₀ hT (by linarith) j).trans (pow_le_pow_right₀ (by linarith) hj')
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ((k : ℝ) + 1) * 2 ^ n * (1 + (T : ℝ)) ^ k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-! ## The Cauchy–Schwarz step -/

/-- Writing `∑_{v ∈ G} n_v = |G| + ∑_{v ∈ G} (n_v - 1)` and applying Cauchy–Schwarz to the
second sum: `∑_{v ∈ G} n_v ≤ |G| + (|G| ∑_{v ∈ G} (n_v - 1)²)^{1/2}`. -/
public theorem sum_le_card_add_sqrt {ι : Type*} (G : Finset ι) (n : ι → ℕ) :
    ((∑ v ∈ G, n v : ℕ) : ℝ) ≤
      G.card + Real.sqrt (G.card * ∑ v ∈ G, ((n v : ℝ) - 1) ^ 2) := by
  have hsplit : ((∑ v ∈ G, n v : ℕ) : ℝ) = G.card + ∑ v ∈ G, ((n v : ℝ) - 1) := by
    push_cast
    rw [Finset.sum_sub_distrib]
    simp
  rw [hsplit]
  gcongr
  exact (le_abs_self _).trans (Real.abs_le_sqrt sq_sum_le_card_mul_sum_sq)

/-! ## A fibre of an incomparable set

The pairs `(x, y)` of a fibre are pairwise incomparable: two distinct pairs satisfy
`(x' - x)(y' - y) < 0`. -/

section Fibre

variable {P : Finset (ℕ × ℕ)}

/-- `P` is incomparable for the coordinatewise order of pairs. -/
def PairsIncomparable (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p.1 ≤ q.1 → p.2 ≤ q.2 → p = q

/-- In an incomparable set of pairs the first entries are distinct. -/
theorem PairsIncomparable.injOn_fst (hP : PairsIncomparable P) :
    Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) := by
  intro p hp q hq hpq
  rcases le_total p.2 q.2 with h | h
  · exact hP p hp q hq hpq.le h
  · exact (hP q hq p hp hpq.ge h).symm

/-- In an incomparable set of pairs the second entries are distinct. -/
theorem PairsIncomparable.injOn_snd (hP : PairsIncomparable P) :
    Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) := by
  intro p hp q hq hpq
  rcases le_total p.1 q.1 with h | h
  · exact hP p hp q hq h hpq.le
  · exact (hP q hq p hp h hpq.ge).symm

/-- The pair with the least first entry has the greatest second entry: it is
`(x^-, y^+)`. -/
theorem PairsIncomparable.exists_min_fst_max_snd (hP : PairsIncomparable P) (hne : P.Nonempty) :
    (P.inf' hne Prod.fst, P.sup' hne Prod.snd) ∈ P := by
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_mem_eq_inf' hne Prod.fst
  have hmax : ∀ q ∈ P, q.2 ≤ p.2 := by
    intro q hq
    by_contra hlt'
    have hlt := not_le.1 hlt'
    have hle : p.1 ≤ q.1 := hpmin ▸ Finset.inf'_le _ hq
    have := hP p hp q hq hle hlt.le
    rw [this] at hlt
    exact lt_irrefl _ hlt
  have hsup : P.sup' hne Prod.snd = p.2 :=
    le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' Prod.snd hp)
  rw [hpmin, hsup]
  exact hp

/-- The pair with the greatest first entry has the least second entry: it is
`(x^+, y^-)`. -/
theorem PairsIncomparable.exists_max_fst_min_snd (hP : PairsIncomparable P) (hne : P.Nonempty) :
    (P.sup' hne Prod.fst, P.inf' hne Prod.snd) ∈ P := by
  obtain ⟨p, hp, hpmax⟩ := Finset.exists_mem_eq_sup' hne Prod.fst
  have hmin : ∀ q ∈ P, p.2 ≤ q.2 := by
    intro q hq
    by_contra hlt'
    have hlt := not_le.1 hlt'
    have hle : q.1 ≤ p.1 := hpmax ▸ Finset.le_sup' _ hq
    have := hP q hq p hp hle hlt.le
    rw [this] at hlt
    exact lt_irrefl _ hlt
  have hinf : P.inf' hne Prod.snd = p.2 :=
    le_antisymm (Finset.inf'_le Prod.snd hp) (Finset.le_inf' _ _ hmin)
  rw [hpmax, hinf]
  exact hp

/-- `n` distinct natural numbers in `[a, b]` satisfy `n - 1 ≤ b - a`. -/
theorem card_sub_one_le_of_subset_Icc {S : Finset ℕ} {a b : ℕ}
    (hS : S ⊆ Finset.Icc a b) : S.card - 1 ≤ b - a := by
  have := Finset.card_le_card hS
  rw [Nat.card_Icc] at this
  omega

/-- Each coordinate of an incomparable set of `n` pairs takes `n` distinct values, so the box
`[x^-, x^+) × [y^-, y^+)` has area at least `(n - 1)²`. -/
theorem PairsIncomparable.card_sub_one_sq_le (hP : PairsIncomparable P) (hne : P.Nonempty) :
    (P.card - 1) ^ 2 ≤
      (P.sup' hne Prod.fst - P.inf' hne Prod.fst) * (P.sup' hne Prod.snd - P.inf' hne Prod.snd) := by
  have hx : P.card - 1 ≤ P.sup' hne Prod.fst - P.inf' hne Prod.fst := by
    have h := card_sub_one_le_of_subset_Icc (S := P.image Prod.fst)
      (a := P.inf' hne Prod.fst) (b := P.sup' hne Prod.fst) (by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_Icc.2 ⟨Finset.inf'_le _ hp, Finset.le_sup' _ hp⟩)
    rwa [Finset.card_image_of_injOn hP.injOn_fst] at h
  have hy : P.card - 1 ≤ P.sup' hne Prod.snd - P.inf' hne Prod.snd := by
    have h := card_sub_one_le_of_subset_Icc (S := P.image Prod.snd)
      (a := P.inf' hne Prod.snd) (b := P.sup' hne Prod.snd) (by
        intro y hy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
        exact Finset.mem_Icc.2 ⟨Finset.inf'_le _ hp, Finset.le_sup' _ hp⟩)
    rwa [Finset.card_image_of_injOn hP.injOn_snd] at h
  rw [sq]
  exact Nat.mul_le_mul hx hy

end Fibre

/-! ## Double count of box cells -/

/-- The integer cells `z ∈ [0, T)²` of half-open boxes `[a_v, b_v) × [c_v, e_v)` with
`b_v, e_v ≤ T`, counted by boxes and by cells:
`∑_v (b_v - a_v)(e_v - c_v) = ∑_{z ∈ [0,T)²} #{v : z ∈ [a_v, b_v) × [c_v, e_v)}`. -/
public theorem sum_box_area_eq_sum_incidence {ι : Type*} (G : Finset ι) (a b c e : ι → ℕ)
    (T : ℕ) (hb : ∀ v ∈ G, b v ≤ T) (he : ∀ v ∈ G, e v ≤ T) :
    ∑ v ∈ G, (b v - a v) * (e v - c v) =
      ∑ z ∈ Finset.range T ×ˢ Finset.range T,
        (G.filter fun v => a v ≤ z.1 ∧ z.1 < b v ∧ c v ≤ z.2 ∧ z.2 < e v).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← Finset.card_filter]
  have hbv := hb v hv
  have hev := he v hv
  have hcells : (Finset.range T ×ˢ Finset.range T).filter
      (fun z : ℕ × ℕ => a v ≤ z.1 ∧ z.1 < b v ∧ c v ≤ z.2 ∧ z.2 < e v) =
      Finset.Ico (a v) (b v) ×ˢ Finset.Ico (c v) (e v) := by
    ext ⟨z₁, z₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hcells, Finset.card_product, Nat.card_Ico, Nat.card_Ico]

/-! ## Exponent arithmetic of the final estimate -/

/-- The final calculation of the incomparable vectors with two distinguished coordinates, with `n = m - 2` and `X = 1 + T`: from
`a ≤ g + (g s)^{1/2}`, `g ≤ K₁ X^{n-1}` and `s ≤ K₂ X^n` follows
`a ≤ (K₁ + (K₁ K₂)^{1/2}) X^{n - 1/2}`. -/
theorem le_of_le_add_sqrt {n : ℕ} (hn : 1 ≤ n) {X K₁ K₂ a g s : ℝ} (hX : 1 ≤ X)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hs0 : 0 ≤ s)
    (ha : a ≤ g + Real.sqrt (g * s)) (hg : g ≤ K₁ * X ^ (n - 1)) (hs : s ≤ K₂ * X ^ n) :
    a ≤ (K₁ + Real.sqrt (K₁ * K₂)) * X ^ ((n : ℝ) - 1 / 2) := by
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX
  set Y := X ^ ((n : ℝ) - 1 / 2) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hX0.le _
  -- `X^{n-1} ≤ X^{n - 1/2}`.
  have hpow : X ^ (n - 1) ≤ Y := by
    rw [← Real.rpow_natCast, hY]
    refine Real.rpow_le_rpow_of_exponent_le hX ?_
    rw [Nat.cast_sub hn]
    push_cast
    linarith
  -- `X^{n-1} X^n = (X^{n - 1/2})²`.
  have hsq : X ^ (n - 1) * X ^ n = Y ^ 2 := by
    rw [← pow_add, hY, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    congr 1
    rw [Nat.cast_add, Nat.cast_sub hn]
    push_cast
    ring
  have hgs : g * s ≤ K₁ * K₂ * Y ^ 2 := by
    calc g * s ≤ (K₁ * X ^ (n - 1)) * (K₂ * X ^ n) :=
          mul_le_mul hg hs hs0 (mul_nonneg hK₁ (pow_nonneg hX0.le _))
      _ = K₁ * K₂ * (X ^ (n - 1) * X ^ n) := by ring
      _ = K₁ * K₂ * Y ^ 2 := by rw [hsq]
  have hsqrt : Real.sqrt (g * s) ≤ Real.sqrt (K₁ * K₂) * Y := by
    calc Real.sqrt (g * s) ≤ Real.sqrt (K₁ * K₂ * Y ^ 2) := Real.sqrt_le_sqrt hgs
      _ = Real.sqrt (K₁ * K₂) * Y := by
          rw [Real.sqrt_mul (mul_nonneg hK₁ hK₂), Real.sqrt_sq hY0]
  calc a ≤ g + Real.sqrt (g * s) := ha
    _ ≤ K₁ * Y + Real.sqrt (K₁ * K₂) * Y :=
        add_le_add (hg.trans (mul_le_mul_of_nonneg_left hpow hK₁)) hsqrt
    _ = (K₁ + Real.sqrt (K₁ * K₂)) * Y := by ring

/-! ## Projection to the coordinates of `F` -/

section Projection

open Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions

variable {m T : ℕ} {i j : Fin m}

theorem mem_twoCoordinateRest {c : Fin m} :
    c ∈ twoCoordinateRest i j ↔ c ≠ i ∧ c ≠ j := by
  simp [twoCoordinateRest, not_or]

theorem card_twoCoordinateRest (hij : i ≠ j) : (twoCoordinateRest i j).card = m - 2 := by
  rw [twoCoordinateRest, Finset.card_univ_sdiff, Finset.card_pair hij, Fintype.card_fin]

/-- The coordinates of `F`, listed in increasing order. -/
noncomputable def restEmb (i j : Fin m) : Fin (twoCoordinateRest i j).card ↪o Fin m :=
  (twoCoordinateRest i j).orderEmbOfFin rfl

/-- The entries `v` of a vector in the coordinates of `F`. -/
noncomputable def restVec (i j : Fin m) (u : Fin m → Fin (T + 1)) :
    Fin (twoCoordinateRest i j).card → Fin (T + 1) :=
  fun q => u (restEmb i j q)

theorem restEmb_mem (q : Fin (twoCoordinateRest i j).card) :
    restEmb i j q ∈ twoCoordinateRest i j :=
  Finset.orderEmbOfFin_mem _ _ q

theorem exists_restEmb_eq {c : Fin m} (hc : c ∈ twoCoordinateRest i j) :
    ∃ q, restEmb i j q = c := by
  have : c ∈ Set.range (restEmb i j) := by
    rw [restEmb, Finset.range_orderEmbOfFin]
    exact hc
  exact this

/-- Every coordinate is `i`, `j` or a coordinate of `F`. -/
theorem coord_cases (c : Fin m) : c = i ∨ c = j ∨ ∃ q, restEmb i j q = c := by
  by_cases hci : c = i
  · exact Or.inl hci
  by_cases hcj : c = j
  · exact Or.inr (Or.inl hcj)
  exact Or.inr (Or.inr (exists_restEmb_eq (mem_twoCoordinateRest.2 ⟨hci, hcj⟩)))

/-- A vector is determined by its entries in `F` and in `i, j`; the order is determined
coordinatewise in the same way. -/
theorem le_of_restVec_le {u w : Fin m → Fin (T + 1)}
    (h : ∀ q, restVec i j u q ≤ restVec i j w q) (hi : u i ≤ w i) (hj : u j ≤ w j) :
    u ≤ w := by
  intro c
  rcases coord_cases (i := i) (j := j) c with rfl | rfl | ⟨q, rfl⟩
  · exact hi
  · exact hj
  · exact h q

theorem eq_of_restVec_eq {u w : Fin m → Fin (T + 1)} (h : restVec i j u = restVec i j w)
    (hi : u i = w i) (hj : u j = w j) : u = w :=
  le_antisymm (le_of_restVec_le (fun q => (congrFun h q).le) hi.le hj.le)
    (le_of_restVec_le (fun q => (congrFun h q).ge) hi.ge hj.ge)

/-- Interchanging the two vectors reverses every sign. -/
theorem tuplesExclude_swap {α : Type*} [LinearOrder α] {U : Set (Fin m → α)}
    {P N : Finset (Fin m)} (h : TuplesExclude U P N) : TuplesExclude U N P := by
  rintro ⟨u, hu, v, hv, hN, hP⟩
  exact h ⟨v, hv, u, hu, hP, hN⟩

/-- Exclusion (2), oriented with `+` on `i` and `-` on `j`. -/
theorem exists_oriented_pattern {V : Set (Fin m → Fin (T + 1))}
    (hV : TuplesTwoCoordinateExclusions V i j) {l : Fin m} (hl : l ∈ twoCoordinateRest i j) :
    ∃ P N : Finset (Fin m), IsPatternOn (Finset.univ.erase l) P N ∧ i ∈ P ∧ j ∈ N ∧
      TuplesExclude V P N := by
  obtain ⟨P, N, hPN, hij, hex⟩ := hV.2.2 l hl
  rcases hij with ⟨hi, hj⟩ | ⟨hj, hi⟩
  · exact ⟨P, N, hPN, hi, hj, hex⟩
  · exact ⟨N, P, ⟨hPN.1.symm, by rw [Finset.union_comm]; exact hPN.2⟩, hi, hj,
      tuplesExclude_swap hex⟩

end Projection

/-! ## The projected vectors exclude the all-plus pattern -/

section Proof

open Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions

variable {m T : ℕ} {i j : Fin m} {V : Set (Fin m → Fin (T + 1))}
  {A : Finset (Fin m → Fin (T + 1))}

/-- If `v, w ∈ G` satisfy `v_ℓ < w_ℓ` for every `ℓ ∈ F`, exclusion (1) forces `x ≤ x'` and
`y ≤ y'` for the entries in `i, j`, so the two vectors of `𝒜` are comparable. -/
theorem restVec_not_allPlus (hV : TuplesTwoCoordinateExclusions V i j)
    (hAV : (A : Set (Fin m → Fin (T + 1))) ⊆ V)
    (hA : IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1))))
    (hpos : 0 < (twoCoordinateRest i j).card) {u w : Fin m → Fin (T + 1)}
    (hu : u ∈ A) (hw : w ∈ A) (hlt : ∀ q, restVec i j u q < restVec i j w q) : False := by
  have hF : ∀ c ∈ twoCoordinateRest i j, u c < w c := by
    intro c hc
    obtain ⟨q, rfl⟩ := exists_restEmb_eq hc
    exact hlt q
  have hxi : u i ≤ w i := by
    by_contra h
    exact hV.1 ⟨u, hAV hu, w, hAV hw, hF, fun c hc => by
      rw [Finset.mem_singleton.1 hc]; exact not_le.1 h⟩
  have hxj : u j ≤ w j := by
    by_contra h
    exact hV.2.1 ⟨u, hAV hu, w, hAV hw, hF, fun c hc => by
      rw [Finset.mem_singleton.1 hc]; exact not_le.1 h⟩
  have hle : u ≤ w := le_of_restVec_le (fun q => (hlt q).le) hxi hxj
  have huw : u = w := by
    by_contra hne
    exact hA hu hw hne hle
  subst huw
  exact lt_irrefl _ (hlt ⟨0, hpos⟩)

/-- `|G| ≤ ∑_{q ≤ m-3} C(m-2, q) T^q`: the label count under exclusions on every set of k + 1 coordinates in dimension `m - 2` with
`k = m - 3`, since `G` excludes `(F, ∅)` on all of its coordinates. -/
theorem card_image_restVec_le (hV : TuplesTwoCoordinateExclusions V i j)
    (hAV : (A : Set (Fin m → Fin (T + 1))) ⊆ V)
    (hA : IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1))))
    (hpos : 0 < (twoCoordinateRest i j).card) :
    (A.image (restVec i j)).card ≤
      LabelCounting.projectionCount (twoCoordinateRest i j).card
        ((twoCoordinateRest i j).card - 1) T := by
  apply LabelCounting.card_le_projectionCount
  intro S hS
  have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hS, Fintype.card_fin]; omega)
  refine ⟨fun _ => true, ?_⟩
  intro v hv w hw hvw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
  refine restVec_not_allPlus hV hAV hA hpos hu hu' fun q => ?_
  have := hvw q (hSu ▸ Finset.mem_univ q)
  simpa [LabelCounting.StrictSign] using this

/-! ## Fibres and their boxes -/

/-- The fibre `𝒜_v = {u ∈ 𝒜 : u has entries v in F}`. -/
noncomputable def fibre (i j : Fin m) (A : Finset (Fin m → Fin (T + 1)))
    (v : Fin (twoCoordinateRest i j).card → Fin (T + 1)) : Finset (Fin m → Fin (T + 1)) :=
  A.filter fun u => restVec i j u = v

/-- The pairs `(x, y)` of entries in `i, j` of the fibre `𝒜_v`. -/
noncomputable def fibrePairs (i j : Fin m) (A : Finset (Fin m → Fin (T + 1)))
    (v : Fin (twoCoordinateRest i j).card → Fin (T + 1)) : Finset (ℕ × ℕ) :=
  (fibre i j A v).image fun u => ((u i : ℕ), (u j : ℕ))

theorem card_fibrePairs (v : Fin (twoCoordinateRest i j).card → Fin (T + 1)) :
    (fibrePairs i j A v).card = (fibre i j A v).card := by
  refine Finset.card_image_of_injOn fun u hu w hw huw => ?_
  simp only [fibre, Finset.coe_filter, Set.mem_ofPred_eq] at hu hw
  simp only [Prod.mk.injEq] at huw
  exact eq_of_restVec_eq (hu.2.trans hw.2.symm) (Fin.ext huw.1) (Fin.ext huw.2)

theorem fibrePairs_incomparable (hA : IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1))))
    (v : Fin (twoCoordinateRest i j).card → Fin (T + 1)) :
    PairsIncomparable (fibrePairs i j A v) := by
  intro p hp q hq h1 h2
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq
  simp only [fibre, Finset.mem_filter] at hu hw
  have hle : u ≤ w := le_of_restVec_le (fun q => by rw [hu.2, hw.2])
    (Fin.le_def.2 h1) (Fin.le_def.2 h2)
  have : u = w := by
    by_contra hne
    exact hA hu.1 hw.1 hne hle
  rw [this]

theorem fibrePairs_nonempty {v : Fin (twoCoordinateRest i j).card → Fin (T + 1)}
    (hv : v ∈ A.image (restVec i j)) : (fibrePairs i j A v).Nonempty := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hu, rfl⟩)⟩

theorem fibrePairs_le (v : Fin (twoCoordinateRest i j).card → Fin (T + 1))
    {p : ℕ × ℕ} (hp : p ∈ fibrePairs i j A v) : p.1 ≤ T ∧ p.2 ≤ T := by
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hp
  exact ⟨Nat.lt_succ_iff.1 (u i).isLt, Nat.lt_succ_iff.1 (u j).isLt⟩

/-- A pair of the fibre is realized by a vector of `𝒜` with entries `v` in `F`. -/
theorem exists_of_mem_fibrePairs {v : Fin (twoCoordinateRest i j).card → Fin (T + 1)}
    {p : ℕ × ℕ} (hp : p ∈ fibrePairs i j A v) :
    ∃ u ∈ A, restVec i j u = v ∧ (u i : ℕ) = p.1 ∧ (u j : ℕ) = p.2 := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
  exact ⟨u, (Finset.mem_filter.1 hu).1, (Finset.mem_filter.1 hu).2, rfl, rfl⟩

/-- `x_v^-`, the least first entry of the fibre (zero for an empty fibre). -/
noncomputable def xLo (i j : Fin m) (A : Finset (Fin m → Fin (T + 1)))
    (v : Fin (twoCoordinateRest i j).card → Fin (T + 1)) : ℕ :=
  if h : (fibrePairs i j A v).Nonempty then (fibrePairs i j A v).inf' h Prod.fst else 0

/-- `x_v^+`, the greatest first entry of the fibre. -/
noncomputable def xHi (i j : Fin m) (A : Finset (Fin m → Fin (T + 1)))
    (v : Fin (twoCoordinateRest i j).card → Fin (T + 1)) : ℕ :=
  if h : (fibrePairs i j A v).Nonempty then (fibrePairs i j A v).sup' h Prod.fst else 0

/-- `y_v^-`, the least second entry of the fibre. -/
noncomputable def yLo (i j : Fin m) (A : Finset (Fin m → Fin (T + 1)))
    (v : Fin (twoCoordinateRest i j).card → Fin (T + 1)) : ℕ :=
  if h : (fibrePairs i j A v).Nonempty then (fibrePairs i j A v).inf' h Prod.snd else 0

/-- `y_v^+`, the greatest second entry of the fibre. -/
noncomputable def yHi (i j : Fin m) (A : Finset (Fin m → Fin (T + 1)))
    (v : Fin (twoCoordinateRest i j).card → Fin (T + 1)) : ℕ :=
  if h : (fibrePairs i j A v).Nonempty then (fibrePairs i j A v).sup' h Prod.snd else 0

/-- The box `B_v` has area at least `(n_v - 1)²`. -/
theorem card_fibre_sub_one_sq_le (hA : IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1))))
    {v : Fin (twoCoordinateRest i j).card → Fin (T + 1)} (hv : v ∈ A.image (restVec i j)) :
    ((fibre i j A v).card - 1) ^ 2 ≤
      (xHi i j A v - xLo i j A v) * (yHi i j A v - yLo i j A v) := by
  have hne := fibrePairs_nonempty hv
  rw [← card_fibrePairs, xHi, xLo, yHi, yLo, dite_eq_left hne, dite_eq_left hne, dite_eq_left hne,
    dite_eq_left hne]
  exact (fibrePairs_incomparable hA v).card_sub_one_sq_le hne

theorem xHi_le {v : Fin (twoCoordinateRest i j).card → Fin (T + 1)} : xHi i j A v ≤ T := by
  unfold xHi
  split_ifs with h
  · exact Finset.sup'_le _ _ fun p hp => (fibrePairs_le v hp).1
  · exact Nat.zero_le _

theorem yHi_le {v : Fin (twoCoordinateRest i j).card → Fin (T + 1)} : yHi i j A v ≤ T := by
  unfold yHi
  split_ifs with h
  · exact Finset.sup'_le _ _ fun p hp => (fibrePairs_le v hp).2
  · exact Nat.zero_le _

/-- The extremal vector `(v, x_v^-, y_v^+)` of the fibre. -/
theorem exists_lo_hi (hA : IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1))))
    {v : Fin (twoCoordinateRest i j).card → Fin (T + 1)} (hv : v ∈ A.image (restVec i j)) :
    ∃ u ∈ A, restVec i j u = v ∧ (u i : ℕ) = xLo i j A v ∧ (u j : ℕ) = yHi i j A v := by
  have hne := fibrePairs_nonempty hv
  rw [xLo, yHi, dite_eq_left hne, dite_eq_left hne]
  exact exists_of_mem_fibrePairs ((fibrePairs_incomparable hA v).exists_min_fst_max_snd hne)

/-- The extremal vector `(v, x_v^+, y_v^-)` of the fibre. -/
theorem exists_hi_lo (hA : IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1))))
    {v : Fin (twoCoordinateRest i j).card → Fin (T + 1)} (hv : v ∈ A.image (restVec i j)) :
    ∃ u ∈ A, restVec i j u = v ∧ (u i : ℕ) = xHi i j A v ∧ (u j : ℕ) = yLo i j A v := by
  have hne := fibrePairs_nonempty hv
  rw [xHi, yLo, dite_eq_left hne, dite_eq_left hne]
  exact exists_of_mem_fibrePairs ((fibrePairs_incomparable hA v).exists_max_fst_min_snd hne)

/-! ## The vectors whose boxes contain a cell -/

/-- `G_z = {v ∈ G : z ∈ B_v}` for an integer cell `z`. -/
noncomputable def boxIncidence (i j : Fin m) (A : Finset (Fin m → Fin (T + 1))) (z : ℕ × ℕ) :
    Finset (Fin (twoCoordinateRest i j).card → Fin (T + 1)) :=
  (A.image (restVec i j)).filter fun v =>
    xLo i j A v ≤ z.1 ∧ z.1 < xHi i j A v ∧ yLo i j A v ≤ z.2 ∧ z.2 < yHi i j A v

/-- `G_z` excludes a pattern on every set of `m - 3` coordinates of `F`. Omitting `ℓ ∈ F`,
take the pattern of exclusion (2) with `+` on `i` and `-` on `j`. If `v, w ∈ G_z` realize
its restriction to `F ∖ {ℓ}`, the extremal vectors `(v, x_v^-, y_v^+)` and
`(w, x_w^+, y_w^-)` realize the whole pattern, since `x_v^- ≤ z₁ < x_w^+` and
`y_v^+ > z₂ ≥ y_w^-`. -/
theorem boxIncidence_excludes (hV : TuplesTwoCoordinateExclusions V i j)
    (hAV : (A : Set (Fin m → Fin (T + 1))) ⊆ V)
    (hA : IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1))))
    (hcard : 2 ≤ (twoCoordinateRest i j).card) (z : ℕ × ℕ) :
    LabelCounting.ExcludesOnSubsets ((twoCoordinateRest i j).card - 2)
      (boxIncidence i j A z : Set (Fin (twoCoordinateRest i j).card → Fin (T + 1))) := by
  intro S hS
  -- `S` is all coordinates of `F` but one, `q₀`.
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ ∉ S := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (fun q _ => h q : Finset.univ ⊆ S)
    rw [Finset.card_univ, Fintype.card_fin, hS] at this
    omega
  have hSq : ∀ q, q ≠ q₀ → q ∈ S := by
    have hsub : S ⊆ Finset.univ.erase q₀ := fun q hq =>
      Finset.mem_erase.2 ⟨fun h => hq₀ (h ▸ hq), Finset.mem_univ q⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ, Fintype.card_fin, hS]
      omega)
    intro q hq
    rw [heq]
    exact Finset.mem_erase.2 ⟨hq, Finset.mem_univ q⟩
  obtain ⟨P, N, hPN, hiP, hjN, hex⟩ := exists_oriented_pattern hV (restEmb_mem (i := i) (j := j) q₀)
  refine ⟨fun q => decide (restEmb i j q ∈ P), ?_⟩
  intro v hv w hw hvw
  simp only [boxIncidence, Finset.coe_filter, Set.mem_ofPred_eq] at hv hw
  obtain ⟨u, hu, hvu, hui, huj⟩ := exists_lo_hi hA hv.1
  obtain ⟨u', hu', hwu, hu'i, hu'j⟩ := exists_hi_lo hA hw.1
  have hdisj := hPN.1
  -- Coordinates of the pattern other than `i, j` are coordinates `restEmb q` with `q ∈ S`.
  have hrest : ∀ c ∈ Finset.univ.erase (restEmb i j q₀), c ≠ i → c ≠ j →
      ∃ q ∈ S, restEmb i j q = c := by
    intro c hc hci hcj
    obtain ⟨q, rfl⟩ := exists_restEmb_eq (mem_twoCoordinateRest.2 ⟨hci, hcj⟩)
    refine ⟨q, hSq q fun h => ?_, rfl⟩
    rw [h] at hc
    exact (Finset.mem_erase.1 hc).1 rfl
  have hmemS : ∀ c ∈ P ∪ N, c ∈ Finset.univ.erase (restEmb i j q₀) := fun c hc => hPN.2 ▸ hc
  apply hex
  refine ⟨u, hAV hu, u', hAV hu', fun c hc => ?_, fun c hc => ?_⟩
  · by_cases hci : c = i
    · subst hci
      rw [Fin.lt_def, hui, hu'i]
      exact lt_of_le_of_lt hv.2.1 hw.2.2.1
    have hcj : c ≠ j := fun h => Finset.disjoint_left.1 hdisj hc (h ▸ hjN)
    obtain ⟨q, hqS, rfl⟩ := hrest c (hmemS c (Finset.mem_union_left _ hc)) hci hcj
    have := hvw q hqS
    simp only [LabelCounting.StrictSign, hc, decide_true, ite_true] at this
    rw [← hvu, ← hwu] at this
    exact this
  · by_cases hcj : c = j
    · subst hcj
      rw [Fin.lt_def, huj, hu'j]
      exact lt_of_le_of_lt hw.2.2.2.1 hv.2.2.2.2
    have hci : c ≠ i := fun h => Finset.disjoint_left.1 hdisj (h ▸ hiP) hc
    obtain ⟨q, hqS, rfl⟩ := hrest c (hmemS c (Finset.mem_union_right _ hc)) hci hcj
    have hcP : restEmb i j q ∉ P := fun h => Finset.disjoint_left.1 hdisj h hc
    have := hvw q hqS
    simp only [LabelCounting.StrictSign, hcP, decide_false, Bool.false_eq_true, ite_false] at this
    rw [← hvu, ← hwu] at this
    exact this

/-- `∑_{v ∈ G} (n_v - 1)² ≤ ∑_v |B_v| = ∑_{z} |G_z| ≤ T² ∑_{q ≤ m-4} C(m-2, q) T^q`. -/
theorem sum_sq_le (hV : TuplesTwoCoordinateExclusions V i j)
    (hAV : (A : Set (Fin m → Fin (T + 1))) ⊆ V)
    (hA : IsAntichain (· ≤ ·) (A : Set (Fin m → Fin (T + 1))))
    (hcard : 2 ≤ (twoCoordinateRest i j).card) :
    ∑ v ∈ A.image (restVec i j), ((fibre i j A v).card - 1) ^ 2 ≤
      T * T * LabelCounting.projectionCount (twoCoordinateRest i j).card
        ((twoCoordinateRest i j).card - 2) T := by
  calc ∑ v ∈ A.image (restVec i j), ((fibre i j A v).card - 1) ^ 2
      ≤ ∑ v ∈ A.image (restVec i j),
          (xHi i j A v - xLo i j A v) * (yHi i j A v - yLo i j A v) :=
        Finset.sum_le_sum fun v hv => card_fibre_sub_one_sq_le hA hv
    _ = ∑ z ∈ Finset.range T ×ˢ Finset.range T, (boxIncidence i j A z).card :=
        sum_box_area_eq_sum_incidence _ _ _ _ _ T (fun _ _ => xHi_le) (fun _ _ => yHi_le)
    _ ≤ ∑ _z ∈ Finset.range T ×ˢ Finset.range T,
          LabelCounting.projectionCount (twoCoordinateRest i j).card
            ((twoCoordinateRest i j).card - 2) T := by
        refine Finset.sum_le_sum fun z _ => LabelCounting.card_le_projectionCount _ _ ?_
        have h := boxIncidence_excludes hV hAV hA hcard z
        have he : (twoCoordinateRest i j).card - 2 = (twoCoordinateRest i j).card - 2 := rfl
        exact h
    _ = T * T * LabelCounting.projectionCount (twoCoordinateRest i j).card
          ((twoCoordinateRest i j).card - 2) T := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]

end Proof

/-! ## The incomparable vectors with two distinguished coordinates -/

/-- **Incomparable vectors with two distinguished coordinates**. -/
public theorem soriaCount : SoriaCountStatement := by
  intro m hm
  set n := m - 2 with hn
  have hn2 : 2 ≤ n := by omega
  set K₁ : ℝ := ((n - 1 : ℕ) + 1) * 2 ^ n with hK₁
  set K₂ : ℝ := ((n - 2 : ℕ) + 1) * 2 ^ n with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨K₁ + Real.sqrt (K₁ * K₂) + 1, by positivity, ?_⟩
  intro T i j hij V hV A hAV hA
  have hcard : (twoCoordinateRest i j).card = n := card_twoCoordinateRest hij
  have hX : (1 : ℝ) ≤ 1 + T := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  set G := A.image (restVec i j) with hG
  -- `|𝒜| = ∑_{v ∈ G} n_v`.
  have hsum : A.card = ∑ v ∈ G, (fibre i j A v).card := Finset.card_eq_sum_card_image _ _
  -- Cauchy–Schwarz.
  have hCS := sum_le_card_add_sqrt G fun v => (fibre i j A v).card
  -- The two applications of the label count under exclusions on every set of k + 1 coordinates.
  have hGcard : (G.card : ℝ) ≤ K₁ * (1 + T) ^ (n - 1) := by
    have h1 := card_image_restVec_le hV hAV hA (by omega)
    calc (G.card : ℝ) ≤ LabelCounting.projectionCount (twoCoordinateRest i j).card
          ((twoCoordinateRest i j).card - 1) T := by exact_mod_cast h1
      _ ≤ _ := by rw [hcard]; exact projectionCount_le_pow n (n - 1) T
  have hsq : ∑ v ∈ G, (((fibre i j A v).card : ℝ) - 1) ^ 2 ≤ K₂ * (1 + T) ^ n := by
    have h2 := sum_sq_le hV hAV hA (by omega)
    have hfib : ∀ v ∈ G, (((fibre i j A v).card : ℝ) - 1) ^ 2 =
        (((fibre i j A v).card - 1 : ℕ) : ℝ) ^ 2 := by
      intro v hv
      have : 1 ≤ (fibre i j A v).card := by
        rw [← card_fibrePairs]
        exact Finset.card_pos.2 (fibrePairs_nonempty hv)
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [Finset.sum_congr rfl hfib]
    have h2' : ∑ v ∈ G, (((fibre i j A v).card - 1 : ℕ) : ℝ) ^ 2 ≤
        (T : ℝ) * T * LabelCounting.projectionCount (twoCoordinateRest i j).card
          ((twoCoordinateRest i j).card - 2) T := by exact_mod_cast h2
    have hPn : (LabelCounting.projectionCount (twoCoordinateRest i j).card
        ((twoCoordinateRest i j).card - 2) T : ℝ) = LabelCounting.projectionCount n (n - 2) T := by
      rw [hcard]
    rw [hPn] at h2'
    refine h2'.trans ?_
    have hP := projectionCount_le_pow n (n - 2) T
    have hT2 : (T : ℝ) * T ≤ (1 + T) ^ 2 := by nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
    calc (T : ℝ) * T * LabelCounting.projectionCount n (n - 2) T
        ≤ (1 + T) ^ 2 * (((n - 2 : ℕ) + 1) * 2 ^ n * (1 + T) ^ (n - 2)) :=
          mul_le_mul hT2 hP (by positivity) (by positivity)
      _ = K₂ * (1 + T) ^ n := by
          have hsplit : (1 + (T : ℝ)) ^ n = (1 + T) ^ (n - 2) * (1 + T) ^ 2 := by
            rw [← pow_add]
            congr 1
            omega
          rw [hK₂, hsplit]
          ring
  have hmain := le_of_le_add_sqrt (n := n) (by omega) hX hK₁0 hK₂0
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hCS hGcard hsq
  have hexp : (m : ℝ) - 5 / 2 = (n : ℝ) - 1 / 2 := by
    rw [hn, Nat.cast_sub (by omega : 2 ≤ m)]
    push_cast
    ring
  rw [hexp, hsum]
  calc ((∑ v ∈ G, (fibre i j A v).card : ℕ) : ℝ)
      ≤ (K₁ + Real.sqrt (K₁ * K₂)) * (1 + T) ^ ((n : ℝ) - 1 / 2) := hmain
    _ ≤ (K₁ + Real.sqrt (K₁ * K₂) + 1) * (1 + T) ^ ((n : ℝ) - 1 / 2) := by
        have : 0 ≤ (1 + (T : ℝ)) ^ ((n : ℝ) - 1 / 2) := Real.rpow_nonneg (by linarith) _
        nlinarith

end Zygmund.SuccessiveMonotonicity
