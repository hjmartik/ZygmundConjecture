module

public import Zygmund.DependentSides.MonotoneChains.Definitions

/-!
# One monotone relation and allowable sign partitions

A single monotone relation determines an excluded sign pattern.

Let `Φ` be a real-valued (or linearly ordered) function of `n = m - 1` variables,
nondecreasing in the variables of `A₊` and nonincreasing in those of
`A₋ = {1, …, n} \ A₊`. Changing one variable at a time shows that the graph
tuples `(a, Φ(a))` exclude the sign pattern `(P₊, P₋) = (A₊, A₋ ∪ {m})`.

The sign conditions give:

1. lifted sign partitions `(liftPos A₊, liftNeg A₋)`, including both boundary cases
   (`A₊ = ∅`, giving ordinary unmixed weak incomparability, and `A₋ = ∅`, giving
   the classical Zygmund signs `({1, …, n}, {m})`), mixed-sign characterization, and
   reassignment of variables on which `Φ` is constant;
2. the one monotone relation on arbitrary attained domains (using signed monotonicity only on attained
   inputs) as well as product domains, with explicit specializations to real-valued
   `Φ` on `ℤⁿ` and `(0, ∞)ⁿ`;
3. the identification `dyadicZygmundRectangles D Φ = scaleRectangles D (graphTuples id Φ)`
   (`𝒵_Φ = 𝒟_Γ`) and hereditary dyadic corollaries for `𝒵_Φ`, integer scale-tuple
   subfamilies of real graphs, and rounded scale families `roundedScales phi`.

-/

namespace Zygmund.DyadicFamilies.HalfOpen.Chains.Signs

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies
open Zygmund.DyadicFamilies.HalfOpen.Chains.Definitions

@[expose] public section

/-! ## Graph tuples, lifted sign partitions, and monotonicity predicates -/

/-- The `(n + 1)`-tuple `(ι (a 0), …, ι (a (n - 1)), Φ a)` formed by appending `Φ a`
to the embedded free coordinates `a`. -/
def graphTuple {n : ℕ} {α β : Type*} (ι : α → β) (Phi : (Fin n → α) → β)
    (a : Fin n → α) : Fin (n + 1) → β :=
  Fin.snoc (fun i => ι (a i)) (Phi a)

/-- The set of graph tuples `(a, Φ(a))` attained on a domain `S ⊆ (Fin n → α)`. -/
def graphTuplesOn {n : ℕ} {α β : Type*} (ι : α → β) (S : Set (Fin n → α))
    (Phi : (Fin n → α) → β) : Set (Fin (n + 1) → β) :=
  graphTuple ι Phi '' S

/-- The full set of graph tuples `{(a, Φ(a)) | a : Fin n → α}`. -/
def graphTuples {n : ℕ} {α β : Type*} (ι : α → β) (Phi : (Fin n → α) → β) :
    Set (Fin (n + 1) → β) :=
  Set.range (graphTuple ι Phi)

/-- Embed the positive free-variable set `A₊ ⊆ Fin n` into `Fin (n + 1)`. -/
def liftPos {n : ℕ} (Apos : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  Apos.map Fin.castSuccEmb

/-- Embed the negative free-variable set `A₋ ⊆ Fin n` into `Fin (n + 1)` and adjoin
the dependent last coordinate `Fin.last n`. -/
def liftNeg {n : ℕ} (Aneg : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (Aneg.map Fin.castSuccEmb)

/-- `Phi` is nondecreasing in coordinate `i` (holding all other coordinates fixed). -/
def CoordMonotoneIn {n : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (Phi : (Fin n → α) → β) (i : Fin n) : Prop :=
  ∀ a : Fin n → α, ∀ x y : α, x ≤ y →
    Phi (Function.update a i x) ≤ Phi (Function.update a i y)

/-- `Phi` is nonincreasing in coordinate `i` (holding all other coordinates fixed). -/
def CoordAntitoneIn {n : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (Phi : (Fin n → α) → β) (i : Fin n) : Prop :=
  ∀ a : Fin n → α, ∀ x y : α, x ≤ y →
    Phi (Function.update a i y) ≤ Phi (Function.update a i x)

/-- `Phi` does not depend on coordinate `i`. -/
def CoordConstantIn {n : ℕ} {α β : Type*} (Phi : (Fin n → α) → β) (i : Fin n) : Prop :=
  ∀ a : Fin n → α, ∀ x y : α, Phi (Function.update a i x) = Phi (Function.update a i y)

/-- `(Apos, Aneg)` is an allowable sign partition for `Phi` on the full product domain
`Fin n → α`: `Apos ⊔ Aneg = Finset.univ`, with `Phi` nondecreasing in each coordinate
of `Apos` and nonincreasing in each coordinate of `Aneg`. Both boundary cases
`Apos = ∅` and `Aneg = ∅` are permitted. -/
def IsAllowableSignPartition {n : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (Phi : (Fin n → α) → β) (Apos Aneg : Finset (Fin n)) : Prop :=
  IsPatternOn Finset.univ Apos Aneg ∧
    (∀ i ∈ Apos, CoordMonotoneIn Phi i) ∧ (∀ i ∈ Aneg, CoordAntitoneIn Phi i)

/-- Signed monotonicity of `Phi` restricted to attained inputs in `S ⊆ (Fin n → α)`:
for `a, b ∈ S`, if `a i ≤ b i` on `Apos` and `b i ≤ a i` on `Aneg`, then `Phi a ≤ Phi b`. -/
def SignedMonotoneOn {n : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (Phi : (Fin n → α) → β) (S : Set (Fin n → α)) (Apos Aneg : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S,
    (∀ i ∈ Apos, a i ≤ b i) → (∀ i ∈ Aneg, b i ≤ a i) → Phi a ≤ Phi b

end

/-! ## Lifted sign partitions, boundary cases, and constant variables -/

/-- Lifting a partition `(Apos, Aneg)` of `Fin n` yields a partition
`(liftPos Apos, liftNeg Aneg)` of `Fin (n + 1)`. -/
public theorem isPatternOn_lift {n : ℕ} {Apos Aneg : Finset (Fin n)}
    (hA : IsPatternOn Finset.univ Apos Aneg) :
    IsPatternOn Finset.univ (liftPos Apos) (liftNeg Aneg) := by
  refine ⟨Finset.disjoint_left.2 fun x hx1 hx2 => ?_, ?_⟩
  · simp only [liftPos, liftNeg, Finset.mem_map, Finset.mem_insert] at hx1 hx2
    obtain ⟨i, hi, rfl⟩ := hx1
    rcases hx2 with hlast | ⟨j, hj, heq⟩
    · exact Fin.castSucc_ne_last i hlast
    · have hij : j = i := Fin.castSuccEmb.injective heq
      subst hij
      exact Finset.disjoint_left.1 hA.1 hi hj
  · ext x
    simp only [liftPos, liftNeg, Finset.mem_union, Finset.mem_map, Finset.mem_insert,
      Finset.mem_univ, iff_true]
    refine Fin.lastCases (Or.inr (Or.inl rfl)) (fun i => ?_) x
    have hi : i ∈ Apos ∪ Aneg := hA.2.symm ▸ Finset.mem_univ i
    rcases Finset.mem_union.1 hi with h | h
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr (Or.inr ⟨i, h, rfl⟩)

/-- For a partition `(Apos, Aneg)` of `Fin n`, `liftNeg Aneg` is the complement of
`liftPos Apos` in `Fin (n + 1)`. -/
public theorem liftNeg_eq_compl {n : ℕ} {Apos Aneg : Finset (Fin n)}
    (hA : IsPatternOn Finset.univ Apos Aneg) :
    liftNeg Aneg = (liftPos Apos)ᶜ := by
  have hP := isPatternOn_lift hA
  ext x
  simp only [Finset.mem_compl]
  constructor
  · exact fun hx => Finset.disjoint_right.1 hP.1 hx
  · intro hnot
    have hx : x ∈ liftPos Apos ∪ liftNeg Aneg := hP.2.symm ▸ Finset.mem_univ x
    exact (Finset.mem_union.1 hx).resolve_left hnot

/-- Because the dependent coordinate `Fin.last n` always belongs to `liftNeg Aneg`,
the lifted pattern `(liftPos Apos, liftNeg Aneg)` is mixed if and only if `Apos` is
nonempty. -/
public theorem isMixedPattern_lift_iff {n : ℕ} {Apos Aneg : Finset (Fin n)} :
    IsMixedPattern (liftPos Apos) (liftNeg Aneg) ↔ Apos.Nonempty := by
  have hne : (liftNeg Aneg).Nonempty := ⟨Fin.last n, Finset.mem_insert_self _ _⟩
  rw [IsMixedPattern, and_iff_left hne, liftPos, Finset.map_nonempty]

/-- Unmixed boundary case `A₊ = ∅, A₋ = Finset.univ`: lifting produces `(∅, Finset.univ)`. -/
public theorem lift_empty_univ (n : ℕ) :
    liftPos (∅ : Finset (Fin n)) = ∅ ∧
      liftNeg (Finset.univ : Finset (Fin n)) = Finset.univ := by
  constructor
  · simp [liftPos]
  · ext x
    simp only [liftNeg, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) x

/-- Boundary case `A₊ = Finset.univ, A₋ = ∅`: lifting produces the classical Zygmund
partition `({Fin.last n}ᶜ, {Fin.last n})`. -/
public theorem lift_univ_empty (n : ℕ) :
    liftPos (Finset.univ : Finset (Fin n)) = ({Fin.last n} : Finset (Fin (n + 1)))ᶜ ∧
      liftNeg (∅ : Finset (Fin n)) = {Fin.last n} := by
  constructor
  · ext x
    simp only [liftPos, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_compl,
      Finset.mem_singleton]
    refine Fin.lastCases ?_ (fun i => ?_) x
    · constructor
      · rintro ⟨i, hi⟩
        exact absurd hi (Fin.castSucc_ne_last i)
      · intro h
        exact absurd rfl h
    · exact ⟨fun _ => Fin.castSucc_ne_last i, fun _ => ⟨i, rfl⟩⟩
  · simp [liftNeg]

/-- A variable on which `Phi` is constant is both nondecreasing and nonincreasing. -/
public theorem coordMonotoneIn_and_antitoneIn_of_constant {n : ℕ} {α β : Type*}
    [Preorder α] [Preorder β] {Phi : (Fin n → α) → β} {i : Fin n}
    (hc : CoordConstantIn Phi i) :
    CoordMonotoneIn Phi i ∧ CoordAntitoneIn Phi i := by
  exact ⟨fun a x y _ => (hc a x y).le, fun a x y _ => (hc a y x).le⟩

/-- A variable on which `Phi` is constant may be placed in `A₊` in any allowable sign
partition. -/
public theorem isAllowableSignPartition_move_constant_to_pos {n : ℕ} {α β : Type*}
    [Preorder α] [Preorder β] {Phi : (Fin n → α) → β} {Apos Aneg : Finset (Fin n)} {i : Fin n}
    (hA : IsAllowableSignPartition Phi Apos Aneg) (hc : CoordConstantIn Phi i) :
    IsAllowableSignPartition Phi (insert i Apos) (Aneg.erase i) := by
  have hcm := coordMonotoneIn_and_antitoneIn_of_constant hc
  refine ⟨⟨Finset.disjoint_left.2 fun j hj1 hj2 => ?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.mem_insert] at hj1
    rw [Finset.mem_erase] at hj2
    rcases hj1 with rfl | hj1
    · exact hj2.1 rfl
    · exact Finset.disjoint_left.1 hA.1.1 hj1 hj2.2
  · ext j
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, iff_true]
    by_cases hji : j = i
    · exact Or.inl (Or.inl hji)
    · have hj : j ∈ Apos ∪ Aneg := hA.1.2.symm ▸ Finset.mem_univ j
      rcases Finset.mem_union.1 hj with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨hji, h⟩
  · intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hcm.1
    · exact hA.2.1 j hj
  · intro j hj
    exact hA.2.2 j (Finset.mem_of_mem_erase hj)

/-- A variable on which `Phi` is constant may be placed in `A₋` in any allowable sign
partition. -/
public theorem isAllowableSignPartition_move_constant_to_neg {n : ℕ} {α β : Type*}
    [Preorder α] [Preorder β] {Phi : (Fin n → α) → β} {Apos Aneg : Finset (Fin n)} {i : Fin n}
    (hA : IsAllowableSignPartition Phi Apos Aneg) (hc : CoordConstantIn Phi i) :
    IsAllowableSignPartition Phi (Apos.erase i) (insert i Aneg) := by
  have hcm := coordMonotoneIn_and_antitoneIn_of_constant hc
  refine ⟨⟨Finset.disjoint_left.2 fun j hj1 hj2 => ?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.mem_erase] at hj1
    rw [Finset.mem_insert] at hj2
    rcases hj2 with rfl | hj2
    · exact hj1.1 rfl
    · exact Finset.disjoint_left.1 hA.1.1 hj1.2 hj2
  · ext j
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hji : j = i
    · exact Or.inr (Or.inl hji)
    · have hj : j ∈ Apos ∪ Aneg := hA.1.2.symm ▸ Finset.mem_univ j
      rcases Finset.mem_union.1 hj with h | h
      · exact Or.inl ⟨hji, h⟩
      · exact Or.inr (Or.inr h)
  · intro j hj
    exact hA.2.1 j (Finset.mem_of_mem_erase hj)
  · intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hcm.2
    · exact hA.2.2 j hj

/-! ## The one monotone relation at the tuple level -/

/-- Changing one variable at a time: an allowable sign partition on `Fin n → α` implies
`SignedMonotoneOn Phi S Apos Aneg` on every subset `S`. -/
public theorem signedMonotoneOn_of_allowable {n : ℕ} {α β : Type*}
    [Preorder α] [Preorder β] {Phi : (Fin n → α) → β} {Apos Aneg : Finset (Fin n)}
    (hA : IsAllowableSignPartition Phi Apos Aneg) (S : Set (Fin n → α)) :
    SignedMonotoneOn Phi S Apos Aneg := by
  intro a _ b _ hpos hneg
  have key : ∀ T : Finset (Fin n), Phi a ≤ Phi (fun i => if i ∈ T then b i else a i) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert j T hj ih =>
      refine ih.trans ?_
      set c : Fin n → α := fun i => if i ∈ T then b i else a i with hc
      have e1 : Function.update c j (a j) = c := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp [hc, hj]
        · simp [hij]
      have e2 : (fun i => if i ∈ insert j T then b i else a i) = Function.update c j (b j) := by
        funext i
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hc, hij]
      rw [e2]
      have hjmem : j ∈ Apos ∪ Aneg := hA.1.2.symm ▸ Finset.mem_univ j
      rcases Finset.mem_union.1 hjmem with hjp | hjn
      · have hstep := hA.2.1 j hjp c (a j) (b j) (hpos j hjp)
        rwa [e1] at hstep
      · have hstep := hA.2.2 j hjn c (b j) (a j) (hneg j hjn)
        rwa [e1] at hstep
  simpa using key Finset.univ

/-- **The one monotone relation on an attained domain**: if `Phi` is signed-monotone
on `S` for `(Apos, Aneg)` and `ι : α → β` is strictly increasing, then the attained graph
tuples `(ι(a), Phi(a))` (`a ∈ S`) exclude `(liftPos Apos, liftNeg Aneg)`. -/
public theorem graphTuplesOn_excludes {n : ℕ} {α β : Type*}
    [LinearOrder α] [LinearOrder β] {ι : α → β} {S : Set (Fin n → α)}
    {Phi : (Fin n → α) → β} {Apos Aneg : Finset (Fin n)}
    (hι : StrictMono ι) (hPhi : SignedMonotoneOn Phi S Apos Aneg) :
    TuplesExclude (graphTuplesOn ι S Phi) (liftPos Apos) (liftNeg Aneg) := by
  rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hpos, hneg⟩
  have ha_le : ∀ i ∈ Apos, a i ≤ b i := by
    intro i hi
    have hlt := hpos i.castSucc (Finset.mem_map_of_mem Fin.castSuccEmb hi)
    simp only [graphTuple, Fin.snoc_castSucc] at hlt
    exact (hι.lt_iff_lt.1 hlt).le
  have hb_le : ∀ i ∈ Aneg, b i ≤ a i := by
    intro i hi
    have hlt := hneg i.castSucc
      (Finset.mem_insert_of_mem (Finset.mem_map_of_mem Fin.castSuccEmb hi))
    simp only [graphTuple, Fin.snoc_castSucc] at hlt
    exact (hι.lt_iff_lt.1 hlt).le
  have hPhi_le : Phi a ≤ Phi b := hPhi a ha b hb ha_le hb_le
  have hlast := hneg (Fin.last n) (Finset.mem_insert_self _ _)
  simp only [graphTuple, Fin.snoc_last] at hlast
  exact not_lt_of_ge hPhi_le hlast

/-- **The one monotone relation on a product domain**: for any allowable sign
partition `(Apos, Aneg)` and strictly increasing `ι : α → β`, the full graph tuples
exclude `(liftPos Apos, liftNeg Aneg)`. -/
public theorem graphTuples_excludes_of_allowable {n : ℕ} {α β : Type*}
    [LinearOrder α] [LinearOrder β] {ι : α → β} {Phi : (Fin n → α) → β}
    {Apos Aneg : Finset (Fin n)} (hι : StrictMono ι)
    (hA : IsAllowableSignPartition Phi Apos Aneg) :
    TuplesExclude (graphTuples ι Phi) (liftPos Apos) (liftNeg Aneg) := by
  have hEq : graphTuples ι Phi = graphTuplesOn ι Set.univ Phi := by
    simp [graphTuples, graphTuplesOn]
  rw [hEq]
  exact graphTuplesOn_excludes hι (signedMonotoneOn_of_allowable hA Set.univ)

/-- The one monotone relation for real-valued `Phi : (Fin n → ℤ) → ℝ` on `ℤⁿ`. -/
public theorem realGraphTuples_int_excludes {n : ℕ} {Phi : (Fin n → ℤ) → ℝ}
    {Apos Aneg : Finset (Fin n)} (hA : IsAllowableSignPartition Phi Apos Aneg) :
    TuplesExclude (graphTuples (Int.cast : ℤ → ℝ) Phi) (liftPos Apos) (liftNeg Aneg) := by
  exact graphTuples_excludes_of_allowable (fun _ _ h => Int.cast_lt.2 h) hA

/-- The one monotone relation for real-valued `Phi : (Fin n → Set.Ioi (0 : ℝ)) → ℝ` on `(0, ∞)ⁿ`. -/
public theorem realGraphTuples_Ioi_excludes {n : ℕ}
    {Phi : (Fin n → Set.Ioi (0 : ℝ)) → ℝ} {Apos Aneg : Finset (Fin n)}
    (hA : IsAllowableSignPartition Phi Apos Aneg) :
    TuplesExclude (graphTuples (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) Phi)
      (liftPos Apos) (liftNeg Aneg) := by
  exact graphTuples_excludes_of_allowable (fun _ _ h => h) hA

/-- The one monotone relation for real-valued `Phi : (Fin n → ℝ) → ℝ` restricted to an attained domain
`S ⊆ (Fin n → ℝ)`. -/
public theorem realGraphTuplesOn_excludes {n : ℕ} {S : Set (Fin n → ℝ)}
    {Phi : (Fin n → ℝ) → ℝ} {Apos Aneg : Finset (Fin n)}
    (hPhi : SignedMonotoneOn Phi S Apos Aneg) :
    TuplesExclude (graphTuplesOn id S Phi) (liftPos Apos) (liftNeg Aneg) := by
  exact graphTuplesOn_excludes strictMono_id hPhi

/-! ## Identification `𝒵_Φ = 𝒟_Γ` and hereditary dyadic corollaries -/

/-- Exact identification `𝒵_Φ = 𝒟_Γ` for `Γ = {(a, Φ(a)) | a ∈ ℤⁿ}`. -/
public theorem dyadicZygmundRectangles_eq_scaleRectangles {n : ℕ} {d : Fin (n + 1) → ℕ}
    (D : ∀ i, CubeGrid (d i)) (Phi : (Fin n → ℤ) → ℤ) :
    dyadicZygmundRectangles D Phi = scaleRectangles D (graphTuples id Phi) := by
  ext R
  simp only [dyadicZygmundRectangles, scaleRectangles, graphTuples, graphTuple,
    Set.mem_ofPred_eq, Set.mem_range, id_eq]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨Fin.snoc k (Phi k), ⟨k, rfl⟩, hk⟩
  · rintro ⟨κ, ⟨k, rfl⟩, hk⟩
    exact ⟨k, hk⟩

/-- Hereditary dyadic corollary for integer scale tuples lying in the attained-domain
graph of a real-valued `Phi : (Fin n → ℝ) → ℝ`. -/
public theorem scaleRectangles_weaklyIncomparableWithSigns_of_signedMonotoneOn {n : ℕ}
    {d : Fin (n + 1) → ℕ} {D : ∀ i, CubeGrid (d i)} {S : Set (Fin n → ℝ)}
    {Phi : (Fin n → ℝ) → ℝ} {Apos Aneg : Finset (Fin n)} {Γ : Set (Fin (n + 1) → ℤ)}
    (hd : ∀ i, 0 < d i) (hP : IsPatternOn Finset.univ Apos Aneg)
    (hPhi : SignedMonotoneOn Phi S Apos Aneg)
    (hΓ : ∀ γ ∈ Γ, (fun i => (γ i : ℝ)) ∈ graphTuplesOn id S Phi) :
    ∀ E ⊆ scaleRectangles D Γ,
      WeaklyIncomparableWithSigns E (liftPos Apos) (liftNeg Aneg) := by
  exact scaleRectangles_weaklyIncomparableWithSigns_of_strictMono
    (f := fun _ (k : ℤ) => (k : ℝ)) hd
    (fun _ _ _ h => Int.cast_lt.2 h) hΓ (isPatternOn_lift hP)
    (realGraphTuplesOn_excludes hPhi)

/-- **Sign exclusions for dyadic subfamilies of a monotone graph**: for `Phi : (Fin n → ℤ) → ℤ` and any allowable sign
partition `(Apos, Aneg)` (including both boundary cases `Apos = ∅` and `Aneg = ∅`),
`𝒵_Φ` and every subfamily `E ⊆ 𝒵_Φ` are weakly incomparable with signs
`(liftPos Apos, liftNeg Aneg)`. -/
public theorem dyadicZygmundRectangles_weaklyIncomparableWithSigns {n : ℕ}
    {d : Fin (n + 1) → ℕ} {D : ∀ i, CubeGrid (d i)} {Phi : (Fin n → ℤ) → ℤ}
    {Apos Aneg : Finset (Fin n)} (hd : ∀ i, 0 < d i)
    (hA : IsAllowableSignPartition Phi Apos Aneg) :
    ∀ E ⊆ dyadicZygmundRectangles D Phi,
      WeaklyIncomparableWithSigns E (liftPos Apos) (liftNeg Aneg) := by
  rw [dyadicZygmundRectangles_eq_scaleRectangles]
  exact scaleRectangles_weaklyIncomparableWithSigns_of_strictMono
    (f := fun _ => (id : ℤ → ℤ)) hd (fun _ => strictMono_id)
    (fun _ hγ => hγ) (isPatternOn_lift hA.1)
    (graphTuples_excludes_of_allowable strictMono_id hA)

/-- Mixed-sign hereditary corollary: whenever at least one variable belongs to `A₊`,
`𝒵_Φ` and every subfamily are weakly incomparable with mixed signs. -/
public theorem dyadicZygmundRectangles_weaklyIncomparableWithMixedSigns {n : ℕ}
    {d : Fin (n + 1) → ℕ} {D : ∀ i, CubeGrid (d i)} {Phi : (Fin n → ℤ) → ℤ}
    {Apos Aneg : Finset (Fin n)} (hd : ∀ i, 0 < d i)
    (hA : IsAllowableSignPartition Phi Apos Aneg) (hpos : Apos.Nonempty) :
    ∀ E ⊆ dyadicZygmundRectangles D Phi, WeaklyIncomparableWithMixedSigns E := by
  intro E hE
  exact ⟨liftPos Apos, liftNeg Aneg, isMixedPattern_lift_iff.2 hpos,
    dyadicZygmundRectangles_weaklyIncomparableWithSigns hd hA E hE⟩

/-- Unmixed boundary corollary (`A₊ = ∅`): if `Phi` is nonincreasing in every variable,
`𝒵_Φ` and every subfamily are weakly incomparable. -/
public theorem dyadicZygmundRectangles_weaklyIncomparable_of_antitone {n : ℕ}
    {d : Fin (n + 1) → ℕ} {D : ∀ i, CubeGrid (d i)} {Phi : (Fin n → ℤ) → ℤ}
    (hd : ∀ i, 0 < d i) (hanti : ∀ i, CoordAntitoneIn Phi i) :
    ∀ E ⊆ dyadicZygmundRectangles D Phi, WeaklyIncomparable E := by
  have hA : IsAllowableSignPartition Phi ∅ Finset.univ :=
    ⟨⟨Finset.disjoint_empty_left _, Finset.empty_union _⟩,
      fun _ hi => by simp at hi, fun i _ => hanti i⟩
  intro E hE
  have hW := dyadicZygmundRectangles_weaklyIncomparableWithSigns hd hA E hE
  rw [(lift_empty_univ n).1, (lift_empty_univ n).2] at hW
  exact (weaklyIncomparableWithSigns_empty_univ_iff E).1 hW

/-- Boundary corollary (`A₋ = ∅`): if `Phi` is nondecreasing in every variable, `𝒵_Φ`
and every subfamily are weakly incomparable with the classical Zygmund signs
`({Fin.last n}ᶜ, {Fin.last n})`. -/
public theorem dyadicZygmundRectangles_zygmund_signs_of_monotone {n : ℕ}
    {d : Fin (n + 1) → ℕ} {D : ∀ i, CubeGrid (d i)} {Phi : (Fin n → ℤ) → ℤ}
    (hd : ∀ i, 0 < d i) (hmono : ∀ i, CoordMonotoneIn Phi i) :
    ∀ E ⊆ dyadicZygmundRectangles D Phi,
      WeaklyIncomparableWithSigns E ({Fin.last n} : Finset (Fin (n + 1)))ᶜ {Fin.last n} := by
  have hA : IsAllowableSignPartition Phi Finset.univ ∅ :=
    ⟨⟨Finset.disjoint_empty_right _, Finset.union_empty _⟩,
      fun i _ => hmono i, fun _ hi => by simp at hi⟩
  intro E hE
  have hW := dyadicZygmundRectangles_weaklyIncomparableWithSigns hd hA E hE
  rwa [(lift_univ_empty n).1, (lift_univ_empty n).2] at hW

/-- Rounding preserves the excluded pattern of the one monotone relation on `(0, ∞)ⁿ`: `roundedScales phi`
excludes `(liftPos Apos, liftNeg Aneg)` by monotonicity of `rounding`. -/
public theorem roundedScales_excludes {n : ℕ}
    {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)}
    {Apos Aneg : Finset (Fin n)} (hA : IsAllowableSignPartition phi Apos Aneg) :
    TuplesExclude (roundedScales phi) (liftPos Apos) (liftNeg Aneg) := by
  have hround_mono : Monotone (fun x : Set.Ioi (0 : ℝ) => rounding x.1) := by
    intro x y hxy
    dsimp only [rounding]
    have := Int.ceil_mono (Real.logb_le_logb_of_le one_lt_two x.2 hxy)
    omega
  have himg : (fun u : Fin (n + 1) → Set.Ioi (0 : ℝ) => fun i => rounding (u i).1) ''
      graphTuples id phi = roundedScales phi := by
    ext κ
    simp only [Set.mem_image, graphTuples, Set.mem_range, roundedScales]
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      refine ⟨s, ?_⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [graphTuple]
      · simp [graphTuple]
    · rintro ⟨s, rfl⟩
      refine ⟨graphTuple id phi s, ⟨s, rfl⟩, ?_⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [graphTuple]
      · simp [graphTuple]
  rw [← himg]
  exact tuplesExclude_image_monotone (g := fun _ (x : Set.Ioi (0 : ℝ)) => rounding x.1)
    (fun _ => hround_mono) (graphTuples_excludes_of_allowable strictMono_id hA)

/-- Hereditary dyadic corollary for rounded families: every subfamily of
`scaleRectangles D (roundedScales phi)` is weakly incomparable with signs
`(liftPos Apos, liftNeg Aneg)`. -/
public theorem scaleRectangles_roundedScales_weaklyIncomparableWithSigns {n : ℕ}
    {d : Fin (n + 1) → ℕ} {D : ∀ i, CubeGrid (d i)}
    {phi : (Fin n → Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ)}
    {Apos Aneg : Finset (Fin n)} (hd : ∀ i, 0 < d i)
    (hA : IsAllowableSignPartition phi Apos Aneg) :
    ∀ E ⊆ scaleRectangles D (roundedScales phi),
      WeaklyIncomparableWithSigns E (liftPos Apos) (liftNeg Aneg) := by
  exact scaleRectangles_weaklyIncomparableWithSigns_of_strictMono
    (f := fun _ => (id : ℤ → ℤ)) hd (fun _ => strictMono_id)
    (fun _ hγ => hγ) (isPatternOn_lift hA.1) (roundedScales_excludes hA)

end Zygmund.DyadicFamilies.HalfOpen.Chains.Signs
