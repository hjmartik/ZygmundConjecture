module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Antichain

/-!
# Signed exclusions on coordinate projections

Label vectors are maps `Fin m → Fin (T + 1)`, that is, vectors with entries in
`{0, …, T}`, compared coordinatewise. For an ordered pair `(u, v)` of label
vectors, a sign `true` in coordinate `i` stands for `+`, meaning `u i < v i`,
and a sign `false` stands for `-`, meaning `v i < u i`.

A set of label vectors *excludes* a sign pattern on a coordinate set `S` when
no ordered pair of its members realizes all the prescribed strict signs on `S`.
Interchanging the pair reverses every sign.

The finite label count uses exclusions on every set of `k + 1` coordinates.
It bounds the number of label vectors when on every
set of `k + 1` coordinates some sign pattern, fixed for that set, is excluded:
`|V| ≤ ∑_{j=0}^{k} C(m, j) T^j`.

The source proposition bounds the distinct-label count of a family of
rectangles, and its strong estimate follows from that count. Passing from
rectangles to their labels is a separate step: at a common point, labels that
are monotone under inclusion carry the excluded patterns of intersecting pairs
to the label image.
-/

open scoped BigOperators

@[expose] public section

namespace Zygmund.DyadicFamilies.LabelCounting

variable {m T : ℕ}

/-- The strict comparison prescribed by a sign: `+` (`true`) means `a < b`
and `-` (`false`) means `b < a`. -/
def StrictSign {α : Type*} [LT α] (s : Bool) (a b : α) : Prop :=
  if s then a < b else b < a

/-- The ordered pair `(u, v)` realizes the signs `σ` on the coordinates in `S`. -/
def RealizesSigns {α : Type*} [LT α] (S : Finset (Fin m)) (σ : Fin m → Bool)
    (u v : Fin m → α) : Prop :=
  ∀ i ∈ S, StrictSign (σ i) (u i) (v i)

/-- No ordered pair of members of `V` realizes the signs `σ` on `S`. -/
def ExcludesSigns {α : Type*} [LT α] (V : Set (Fin m → α)) (S : Finset (Fin m))
    (σ : Fin m → Bool) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, ¬ RealizesSigns S σ u v

/-- On each set of `k + 1` coordinates there is a sign pattern, fixed for that
set, which `V` excludes. -/
def ExcludesOnSubsets {α : Type*} [LT α] (k : ℕ) (V : Set (Fin m → α)) : Prop :=
  ∀ S : Finset (Fin m), S.card = k + 1 → ∃ σ : Fin m → Bool, ExcludesSigns V S σ

/-- Pascal's rule summed against powers of `T`:
`∑_{j ≤ k+1} C(m+1, j) T^j = ∑_{j ≤ k+1} C(m, j) T^j + T ∑_{j ≤ k} C(m, j) T^j`. -/
theorem sum_choose_succ_mul_pow (m k T : ℕ) :
    ∑ j ∈ Finset.range (k + 2), (m + 1).choose j * T ^ j =
      ∑ j ∈ Finset.range (k + 2), m.choose j * T ^ j +
        T * ∑ j ∈ Finset.range (k + 1), m.choose j * T ^ j := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => m.choose j * T ^ j),
    Finset.mul_sum]
  simp only [Nat.choose_succ_succ', Nat.choose_zero_right, add_mul, Finset.sum_add_distrib]
  have h : ∀ j ∈ Finset.range (k + 1),
      m.choose j * T ^ (j + 1) = T * (m.choose j * T ^ j) := fun j _ => by ring
  rw [Finset.sum_congr rfl h]
  ring

/-- The projection count `∑_{j=0}^{k} C(m, j) T^j`. -/
def projectionCount (m k T : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), m.choose j * T ^ j

/-- With no coordinates the projection count is `1`. -/
theorem projectionCount_zero_left (k T : ℕ) : projectionCount 0 k T = 1 := by
  simp [projectionCount, Finset.sum_range_succ']

/-- With `k = 0` the projection count is `1`. -/
theorem projectionCount_zero (m T : ℕ) : projectionCount m 0 T = 1 := by
  simp [projectionCount]

/-- The recursion of the projection count behind the induction on `m`:
`N(m+1, k+1) = N(m, k+1) + T N(m, k)`. -/
theorem projectionCount_succ_succ (m k T : ℕ) :
    projectionCount (m + 1) (k + 1) T =
      projectionCount m (k + 1) T + T * projectionCount m k T :=
  sum_choose_succ_mul_pow m k T

/-- Exclusions pass to subsets. -/
theorem ExcludesSigns.mono {α : Type*} [LT α] {V W : Set (Fin m → α)}
    {S : Finset (Fin m)} {σ : Fin m → Bool} (hV : ExcludesSigns V S σ) (hWV : W ⊆ V) :
    ExcludesSigns W S σ :=
  fun u hu v hv => hV u (hWV hu) v (hWV hv)

/-- Exclusions on all `(k+1)`-sets of coordinates pass to subsets. -/
theorem ExcludesOnSubsets.mono {α : Type*} [LT α] {k : ℕ} {V W : Set (Fin m → α)}
    (hV : ExcludesOnSubsets k V) (hWV : W ⊆ V) : ExcludesOnSubsets k W := by
  intro S hS
  obtain ⟨σ, hσ⟩ := hV S hS
  exact ⟨σ, hσ.mono hWV⟩

/-- Two distinct vectors realize either sign in a coordinate where they differ,
upon interchanging them if necessary. Hence, if a pattern is excluded on a single
coordinate, `V` has at most one member (the case `k = 0`). -/
theorem card_le_one_of_excludesOnSubsets_zero {α : Type*} [LinearOrder α]
    (V : Finset (Fin m → α)) (hV : ExcludesOnSubsets 0 (V : Set (Fin m → α))) :
    V.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  by_contra hab
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  obtain ⟨σ, hσ⟩ := hV {i} (Finset.card_singleton i)
  have key : ∀ u v : Fin m → α, u ∈ V → v ∈ V → StrictSign (σ i) (u i) (v i) → False :=
    fun u v hu hv h => hσ u hu v hv (fun j hj => by
      rw [Finset.mem_singleton] at hj
      subst hj
      exact h)
  rcases lt_or_gt_of_ne hi with h | h <;> cases hs : σ i
  · exact key b a hb ha (by simp [StrictSign, hs, h])
  · exact key a b ha hb (by simp [StrictSign, hs, h])
  · exact key a b ha hb (by simp [StrictSign, hs, h])
  · exact key b a hb ha (by simp [StrictSign, hs, h])

/-- The projection to the first `m` coordinates inherits the exclusions:
a pattern excluded on `S ⊆ {1, …, m}` viewed inside `{1, …, m+1}` is excluded by
the projected vectors. -/
theorem ExcludesOnSubsets.image_init {α : Type*} [LT α] {k : ℕ}
    {V : Set (Fin (m + 1) → α)} (hV : ExcludesOnSubsets k V) :
    ExcludesOnSubsets k ((fun v : Fin (m + 1) → α => Fin.init v) '' V) := by
  intro S hS
  obtain ⟨σ, hσ⟩ := hV (S.map Fin.castSuccEmb) (by rw [Finset.card_map, hS])
  refine ⟨fun i => σ i.castSucc, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
  refine hσ u hu v hv fun i hi => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact huv j hj

/-- The exclusion step for the sets `D_t` of the label count under exclusions on every set of k + 1 coordinates. Suppose
every set of `k + 2` of the `m + 1` coordinates carries an excluded pattern. Then
the vectors `u` such that `(u, t)` and `(u, s)` lie in `V` for some `s < t` carry an
excluded pattern on every set `S` of `k + 1` of the first `m` coordinates: take the
pattern excluded on `S ∪ {m+1}`; two such points realizing it on `S` can be given
last coordinates `t` and some `s < t`, in the order realizing the prescribed sign in
the last coordinate, which would give a forbidden pair in `V`. -/
theorem ExcludesOnSubsets.lowerFiber {α : Type*} [LT α] {k : ℕ}
    {V : Set (Fin (m + 1) → α)} (hV : ExcludesOnSubsets (k + 1) V) (t : α) :
    ExcludesOnSubsets k
      {u : Fin m → α | Fin.snoc u t ∈ V ∧ ∃ s < t, (Fin.snoc u s : Fin (m + 1) → α) ∈ V} := by
  intro S hS
  have hlast : Fin.last m ∉ S.map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  obtain ⟨σ, hσ⟩ := hV (insert (Fin.last m) (S.map Fin.castSuccEmb))
    (by rw [Finset.card_insert_of_notMem hlast, Finset.card_map, hS])
  refine ⟨fun i => σ i.castSucc, ?_⟩
  rintro u ⟨hut, s, hst, hus⟩ w ⟨hwt, s', hs't, hws⟩ huw
  -- The pair realizes `σ` on the first `m` coordinates whatever the last entries are.
  have hfirst : ∀ a b : α, ∀ i ∈ S.map Fin.castSuccEmb,
      StrictSign (σ i) ((Fin.snoc u a : Fin (m + 1) → α) i) ((Fin.snoc w b : Fin (m + 1) → α) i) := by
    intro a b i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    simpa using huw j hj
  cases hσl : σ (Fin.last m)
  · -- sign `-` in the last coordinate: last entries `t` for `u` and `s' < t` for `w`
    refine hσ _ hut _ hws fun i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa [StrictSign, hσl] using hs't
    · exact hfirst t s' i hi
  · -- sign `+` in the last coordinate: last entries `s < t` for `u` and `t` for `w`
    refine hσ _ hus _ hwt fun i hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa [StrictSign, hσl] using hst
    · exact hfirst s t i hi

/-- The counting step of the label count under exclusions on every set of k + 1 coordinates. A vector `v ∈ V` is the least
lift of its projection `u = (v_1, …, v_m)` if no `(u, s)` with `s < v_{m+1}` lies in `V`.
The least lifts inject into the projection `P` of `V`; the remaining vectors with last
coordinate `t` inject into `D_t`, which is empty for `t = 0`. Hence
`|V| ≤ |P| + ∑_{t=1}^{T} |D_t|`, and the bounds for `P` and for each `D_t` give
`|V| ≤ A + T B`. -/
theorem card_le_of_projection_bounds {A B : ℕ} (V : Finset (Fin (m + 1) → Fin (T + 1)))
    (hP : ∀ W : Finset (Fin m → Fin (T + 1)),
      (W : Set (Fin m → Fin (T + 1))) ⊆ (fun v : Fin (m + 1) → Fin (T + 1) => Fin.init v) '' V →
        W.card ≤ A)
    (hD : ∀ (t : Fin (T + 1)) (W : Finset (Fin m → Fin (T + 1))),
      (W : Set (Fin m → Fin (T + 1))) ⊆
        {u | Fin.snoc u t ∈ V ∧ ∃ s < t, (Fin.snoc u s : Fin (m + 1) → Fin (T + 1)) ∈ V} →
        W.card ≤ B) :
    V.card ≤ A + T * B := by
  classical
  -- `v` is not a least lift: some `(u, s)` with `s` below the last entry of `v` lies in `V`.
  set R : Finset (Fin (m + 1) → Fin (T + 1)) :=
    V.filter (fun v => ∃ s < v (Fin.last m), (Fin.snoc (Fin.init v) s : Fin (m + 1) → _) ∈ V)
    with hR
  set F : Finset (Fin (m + 1) → Fin (T + 1)) :=
    V.filter (fun v => ¬ ∃ s < v (Fin.last m), (Fin.snoc (Fin.init v) s : Fin (m + 1) → _) ∈ V)
    with hF
  have hsplit : V.card = R.card + F.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  -- The least lifts: projection is injective on them.
  have hFcard : F.card ≤ A := by
    have hinj : Set.InjOn (fun v : Fin (m + 1) → Fin (T + 1) => Fin.init v) (F : Set _) := by
      intro v hv w hw hvw
      simp only [hF, Finset.coe_filter, Set.mem_ofPred_eq] at hv hw
      have hvw' : Fin.init v = Fin.init w := hvw
      have hl : v (Fin.last m) = w (Fin.last m) := by
        rcases lt_trichotomy (v (Fin.last m)) (w (Fin.last m)) with h | h | h
        · exact absurd ⟨_, h, by rw [← hvw', Fin.snoc_init_self]; exact hv.1⟩ hw.2
        · exact h
        · exact absurd ⟨_, h, by rw [hvw', Fin.snoc_init_self]; exact hw.1⟩ hv.2
      rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self w, hvw', hl]
    rw [← Finset.card_image_of_injOn hinj]
    apply hP
    intro u hu
    simp only [Finset.coe_image, Set.mem_image] at hu ⊢
    obtain ⟨v, hv, rfl⟩ := hu
    exact ⟨v, (Finset.mem_filter.mp hv).1, rfl⟩
  -- The remaining vectors, sorted by their last coordinate.
  have hRt : ∀ t : Fin (T + 1), (R.filter (fun v => v (Fin.last m) = t)).card ≤ B := by
    intro t
    have hinj : Set.InjOn (fun v : Fin (m + 1) → Fin (T + 1) => Fin.init v)
        ((R.filter (fun v => v (Fin.last m) = t) : Finset _) : Set _) := by
      intro v hv w hw hvw
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv hw
      have hvw' : Fin.init v = Fin.init w := hvw
      rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self w, hvw', hv.2, hw.2]
    rw [← Finset.card_image_of_injOn hinj]
    apply hD t
    intro u hu
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter, hR] at hu
    obtain ⟨v, ⟨⟨hvV, s, hs, hsV⟩, hvt⟩, rfl⟩ := hu
    refine ⟨?_, s, hvt ▸ hs, hsV⟩
    rw [← hvt, Fin.snoc_init_self]
    exact hvV
  have hR0 : (R.filter (fun v => v (Fin.last m) = 0)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv hv0
    obtain ⟨s, hs, -⟩ := (Finset.mem_filter.mp hv).2
    rw [hv0] at hs
    exact Fin.not_lt_zero s hs
  have hRcard : R.card ≤ T * B := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v => v (Fin.last m)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Fin.sum_univ_succ, hR0, zero_add]
    calc ∑ i : Fin T, (R.filter (fun v => v (Fin.last m) = i.succ)).card
        ≤ ∑ _i : Fin T, B := Finset.sum_le_sum fun i _ => hRt i.succ
      _ = T * B := by simp
  omega

/-- Finite core of the label count under exclusions on every set of k + 1 coordinates, for every `m` and `k`, by induction
on the number of coordinates. -/
theorem card_le_projectionCount_aux :
    ∀ (m k : ℕ) (V : Finset (Fin m → Fin (T + 1))),
      ExcludesOnSubsets k (V : Set (Fin m → Fin (T + 1))) → V.card ≤ projectionCount m k T := by
  intro m
  induction m with
  | zero =>
    intro k V _
    rw [projectionCount_zero_left]
    exact Finset.card_le_one_of_subsingleton V
  | succ m ih =>
    intro k V hV
    cases k with
    | zero =>
      rw [projectionCount_zero]
      exact card_le_one_of_excludesOnSubsets_zero V hV
    | succ k =>
      rw [projectionCount_succ_succ]
      exact card_le_of_projection_bounds V
        (fun W hW => ih (k + 1) W (hV.image_init.mono hW))
        (fun t W hW => ih k W ((hV.lowerFiber t).mono hW))

/-- Finite core of the label count under exclusions on every set of k + 1 coordinates, for every `k` (the induction also
uses `k = 0`): a set of label vectors excluding a sign pattern on every set of
`k + 1` coordinates has at most `∑_{j=0}^{k} C(m, j) T^j` members. -/
theorem card_le_projectionCount (k : ℕ) (V : Finset (Fin m → Fin (T + 1)))
    (hV : ExcludesOnSubsets k (V : Set (Fin m → Fin (T + 1)))) :
    V.card ≤ projectionCount m k T :=
  card_le_projectionCount_aux m k V hV

/-- The count of the label count under exclusions on every set of k + 1 coordinates in the source range `1 ≤ k ≤ m`. -/
theorem card_le_projectionCount_of_le {k : ℕ} (_hk : 1 ≤ k) (_hkm : k ≤ m)
    (V : Finset (Fin m → Fin (T + 1)))
    (hV : ExcludesOnSubsets k (V : Set (Fin m → Fin (T + 1)))) :
    V.card ≤ projectionCount m k T :=
  card_le_projectionCount k V hV

/-- The explicit count for exclusions on every triple of four coordinates. -/
theorem projectionCount_four_two (T : ℕ) :
    projectionCount 4 2 T = 1 + 4 * T + 6 * T ^ 2 := by
  simp [projectionCount, Finset.sum_range_succ, Nat.choose]

end Zygmund.DyadicFamilies.LabelCounting
