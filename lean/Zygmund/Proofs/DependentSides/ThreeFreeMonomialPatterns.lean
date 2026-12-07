module

public import Zygmund.Specification.DependentSideExamples
import Mathlib.Tactic

/-! # The two different excluded patterns for three free monomial sides -/

namespace Zygmund.Proofs
open Zygmund.Specification
open scoped BigOperators

private def linearTuple {R : Type*} [CommRing R] (a b c : R) : Fin 5 → R :=
  ![a, b, c, a+b+c, a+2*b+3*c]

private noncomputable def tuple (a b c : ℝ) : Fin 5 → ℝ :=
  fun i => Real.exp (linearTuple a b c i)

private theorem monomialTuple_range :
    threeFreeMonomialSideLengths = Set.range (fun q : ℝ × ℝ × ℝ => tuple q.1 q.2.1 q.2.2) := by
  have hExp (s t u : ℝ) :
      (Fin.append (fun i : Fin 3 => (![Real.exp s, Real.exp t, Real.exp u] : Fin 3 → ℝ) i)
        (fun j : Fin 2 => ∏ i : Fin 3, (![Real.exp s, Real.exp t, Real.exp u] : Fin 3 → ℝ) i ^
          ((![![1,1,1], ![1,2,3]] : Fin 2 → Fin 3 → ℝ) j i))) = tuple s t u := by
    funext i
    fin_cases i <;> simp [Fin.append, Fin.addCases, tuple, linearTuple, Fin.prod_univ_succ,
      Real.exp_add, mul_assoc]
    rw [show (2 : ℝ) * t = t + t by ring, show (3 : ℝ) * u = u + u + u by ring]
    simp [Real.exp_add, pow_succ, mul_assoc]
  ext v
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨(Real.log (s 0), Real.log (s 1), Real.log (s 2)), ?_⟩
    change tuple (Real.log (s 0)) (Real.log (s 1)) (Real.log (s 2)) = _
    rw [← hExp, Real.exp_log (s 0).2, Real.exp_log (s 1).2, Real.exp_log (s 2).2]
    have hs : (![↑(s 0), ↑(s 1), ↑(s 2)] : Fin 3 → ℝ) = fun i => (s i : ℝ) := by
      funext i
      fin_cases i <;> rfl
    exact congrArg (fun t => Fin.append t
      (fun j => ∏ i : Fin 3, t i ^ ((![![1,1,1], ![1,2,3]] : Fin 2 → Fin 3 → ℝ) j i))) hs
  · rintro ⟨⟨s,t,u⟩, rfl⟩
    let x : Fin 3 → PositiveSide :=
      ![⟨Real.exp s, Real.exp_pos _⟩, ⟨Real.exp t, Real.exp_pos _⟩, ⟨Real.exp u, Real.exp_pos _⟩]
    refine ⟨x, ?_⟩
    have hx : (fun i => (x i : ℝ)) = ![Real.exp s, Real.exp t, Real.exp u] := by
      funext i
      fin_cases i <;> rfl
    change (Fin.append (fun i => (x i : ℝ)) (fun j => ∏ i : Fin 3, (x i : ℝ) ^
      ((![![1,1,1], ![1,2,3]] : Fin 2 → Fin 3 → ℝ) j i))) = _
    let F (t : Fin 3 → ℝ) := Fin.append t
      (fun j => ∏ i : Fin 3, t i ^ ((![![1,1,1], ![1,2,3]] : Fin 2 → Fin 3 → ℝ) j i))
    exact (congrArg F hx).trans (hExp s t u)

private theorem tuple_mem (a b c : ℝ) : tuple a b c ∈ threeFreeMonomialSideLengths := by
  rw [monomialTuple_range]
  exact ⟨(a,b,c), rfl⟩

private theorem excludes_swap {α : Type*} [LT α] {V : Set (Fin 5 → α)} {P N : Set (Fin 5)}
    (h : TuplesExclude V P N) : TuplesExclude V N P := by
  rintro ⟨u,hu,v,hv,h1,h2⟩
  exact h ⟨v,hv,u,hu,h2,h1⟩

private theorem noFirst : TuplesExclude threeFreeMonomialSideLengths {0,1,2} {3} := by
  rw [monomialTuple_range]
  rintro ⟨_, ⟨⟨a,b,c⟩, rfl⟩, _, ⟨⟨d,e,f⟩,rfl⟩, hP, hN⟩
  have h0 := Real.exp_lt_exp.1 (hP 0 (by simp))
  have h1 := Real.exp_lt_exp.1 (hP 1 (by simp))
  have h2 := Real.exp_lt_exp.1 (hP 2 (by simp))
  have h3 := Real.exp_lt_exp.1 (hN 3 rfl)
  change a < d at h0
  change b < e at h1
  change c < f at h2
  change d+e+f < a+b+c at h3
  linarith

private theorem noSecond : TuplesExclude threeFreeMonomialSideLengths {0,4} {2,3} := by
  rw [monomialTuple_range]
  rintro ⟨_, ⟨⟨a,b,c⟩, rfl⟩, _, ⟨⟨d,e,f⟩,rfl⟩, hP, hN⟩
  have h0 := Real.exp_lt_exp.1 (hP 0 (by simp))
  have h2 := Real.exp_lt_exp.1 (hN 2 (by simp))
  have h3 := Real.exp_lt_exp.1 (hN 3 (by simp))
  have h4 := Real.exp_lt_exp.1 (hP 4 (by simp))
  change a < d at h0
  change f < c at h2
  change d+e+f < a+b+c at h3
  change a+2*b+3*c < d+2*e+3*f at h4
  linarith

private def sign (P : Finset (Fin 5)) (i : Fin 5) : ℤ :=
  if i ∈ P then 1 else -1

/-- Increase the magnitude of each term that pushes the sum in the prescribed
direction for the fourth coordinate. -/
private def firstWitness (P : Finset (Fin 5)) : ℤ × ℤ × ℤ :=
  let a (i : Fin 5) := if sign P i = sign P 3 then 4 * sign P i else sign P i
  (a 0, a 1, a 2)

/-- Use the terms `-s`, `u`, and `2X` to prescribe the sign of `Y`. -/
private def secondWitness (P : Finset (Fin 5)) : ℤ × ℤ × ℤ :=
  let a := if -sign P 0 = sign P 4 then 4 * sign P 0 else sign P 0
  let c := if sign P 2 = sign P 4 then 4 * sign P 2 else sign P 2
  let x := if sign P 3 = sign P 4 then 4 * sign P 3 else sign P 3
  (a, x-a-c, c)

private theorem firstWitness_signs :
    ∀ P : Finset (Fin 5), P ⊆ {0,1,2,3} → P ≠ {0,1,2} → P ≠ {3} →
      let s := firstWitness P
      ∀ i : Fin 5, i ∈ ({0,1,2,3} : Finset (Fin 5)) →
        (i ∈ P → 0 < linearTuple s.1 s.2.1 s.2.2 i) ∧
          (i ∉ P → linearTuple s.1 s.2.1 s.2.2 i < 0) := by decide

private theorem secondWitness_signs :
    ∀ P : Finset (Fin 5), P ⊆ {0,2,3,4} → P ≠ {0,4} → P ≠ {2,3} →
      let s := secondWitness P
      ∀ i : Fin 5, i ∈ ({0,2,3,4} : Finset (Fin 5)) →
        (i ∈ P → 0 < linearTuple s.1 s.2.1 s.2.2 i) ∧
          (i ∉ P → linearTuple s.1 s.2.1 s.2.2 i < 0) := by decide

private theorem cast_linearTuple (s : ℤ × ℤ × ℤ) (i : Fin 5) :
    ((linearTuple s.1 s.2.1 s.2.2 i : ℤ) : ℝ) = linearTuple (s.1 : ℝ) (s.2.1 : ℝ) (s.2.2 : ℝ) i := by
  fin_cases i <;> simp [linearTuple]

private theorem pattern_from_witness {J : Finset (Fin 5)} {P N : Set (Fin 5)}
    (hPN : IsPatternOn (J : Set (Fin 5)) P N) (s : ℤ × ℤ × ℤ)
    (h : ∀ i ∈ J, (i ∈ P → 0 < linearTuple s.1 s.2.1 s.2.2 i) ∧
      (i ∉ P → linearTuple s.1 s.2.1 s.2.2 i < 0)) :
    ¬ TuplesExclude threeFreeMonomialSideLengths P N := by
  intro hex
  have h0 (i : Fin 5) : linearTuple (0 : ℝ) 0 0 i = 0 := by fin_cases i <;> norm_num [linearTuple]
  refine hex ⟨tuple 0 0 0, tuple_mem _ _ _, tuple s.1 s.2.1 s.2.2, tuple_mem _ _ _, ?_, ?_⟩
  · intro i hi
    have hiJ : i ∈ (J : Set (Fin 5)) := hPN.2 ▸ Or.inl hi
    unfold tuple
    rw [Real.exp_lt_exp, h0]
    have hlt : 0 < ((linearTuple s.1 s.2.1 s.2.2 i : ℤ) : ℝ) := Int.cast_pos.2 ((h i hiJ).1 hi)
    rwa [cast_linearTuple] at hlt
  · intro i hi
    have hiJ : i ∈ (J : Set (Fin 5)) := hPN.2 ▸ Or.inr hi
    have hiP : i ∉ P := fun hp => Set.disjoint_left.1 hPN.1 hp hi
    unfold tuple
    rw [Real.exp_lt_exp, h0]
    have hlt : ((linearTuple s.1 s.2.1 s.2.2 i : ℤ) : ℝ) < 0 := Int.cast_lt_zero.2 ((h i hiJ).2 hiP)
    rwa [cast_linearTuple] at hlt

private theorem negativePart {F P N : Set (Fin 5)} (h : IsPatternOn F P N) :
    N = F \ P := by
  ext i
  refine ⟨fun hi => ⟨h.2 ▸ Or.inr hi, fun hp => Set.disjoint_left.1 h.1 hp hi⟩, ?_⟩
  rintro ⟨hf, hp⟩
  rw [← h.2] at hf
  exact hf.resolve_left hp

private theorem firstOnly (P N : Set (Fin 5)) (hPN : IsPatternOn {0,1,2,3} P N) :
    TuplesExclude threeFreeMonomialSideLengths P N ↔ P = {0,1,2} ∨ P = {3} := by
  classical
  have hPn : IsPatternOn (↑({0,1,2,3} : Finset (Fin 5)) : Set _) P N := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hPN
  constructor
  · intro hex
    by_contra! h
    have hsub : P.toFinset ⊆ ({0,1,2,3} : Finset (Fin 5)) := by
      intro i hi
      change i ∈ (↑(_ : Finset (Fin 5)) : Set (Fin 5))
      exact hPn.2 ▸ (Or.inl (Set.mem_toFinset.1 hi) : i ∈ P ∪ N)
    have hn₁ : P.toFinset ≠ ({0,1,2} : Finset (Fin 5)) := fun he => h.1 (by
      simpa using congrArg (fun t : Finset (Fin 5) => (t : Set (Fin 5))) he)
    have hn₂ : P.toFinset ≠ ({3} : Finset (Fin 5)) := fun he => h.2 (by
      simpa using congrArg (fun t : Finset (Fin 5) => (t : Set (Fin 5))) he)
    apply pattern_from_witness hPn (firstWitness P.toFinset) ?_ hex
    simpa only [Set.mem_toFinset] using firstWitness_signs P.toFinset hsub hn₁ hn₂
  · rintro (rfl | rfl)
    · have hN : N = ({3} : Set (Fin 5)) := by
        rw [negativePart hPN]
        ext i
        fin_cases i <;> decide
      exact hN ▸ noFirst
    · have hN : N = ({0,1,2} : Set (Fin 5)) := by
        rw [negativePart hPN]
        ext i
        fin_cases i <;> decide
      exact hN ▸ excludes_swap noFirst

private theorem secondOnly (P N : Set (Fin 5)) (hPN : IsPatternOn {0,2,3,4} P N) :
    TuplesExclude threeFreeMonomialSideLengths P N ↔ P = {0,4} ∨ P = {2,3} := by
  classical
  have hPn : IsPatternOn (↑({0,2,3,4} : Finset (Fin 5)) : Set _) P N := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hPN
  constructor
  · intro hex
    by_contra! h
    have hsub : P.toFinset ⊆ ({0,2,3,4} : Finset (Fin 5)) := by
      intro i hi
      change i ∈ (↑(_ : Finset (Fin 5)) : Set (Fin 5))
      exact hPn.2 ▸ (Or.inl (Set.mem_toFinset.1 hi) : i ∈ P ∪ N)
    have hn₁ : P.toFinset ≠ ({0,4} : Finset (Fin 5)) := fun he => h.1 (by
      simpa using congrArg (fun t : Finset (Fin 5) => (t : Set (Fin 5))) he)
    have hn₂ : P.toFinset ≠ ({2,3} : Finset (Fin 5)) := fun he => h.2 (by
      simpa using congrArg (fun t : Finset (Fin 5) => (t : Set (Fin 5))) he)
    apply pattern_from_witness hPn (secondWitness P.toFinset) ?_ hex
    simpa only [Set.mem_toFinset] using secondWitness_signs P.toFinset hsub hn₁ hn₂
  · rintro (rfl | rfl)
    · have hN : N = ({2,3} : Set (Fin 5)) := by
        rw [negativePart hPN]
        ext i
        fin_cases i <;> decide
      exact hN ▸ noSecond
    · have hN : N = ({0,4} : Set (Fin 5)) := by
        rw [negativePart hPN]
        ext i
        fin_cases i <;> decide
      exact hN ▸ excludes_swap noSecond

private theorem noCommonPattern (e : Equiv.Perm (Fin 5)) (j : Fin 4) :
    ¬ HasCommonExclusion ((fun (s : Fin 5 → ℝ) i => s (e i)) '' threeFreeMonomialSideLengths) j := by
  let a : Fin 5 := e.symm 1
  let p : Fin 4 ↪o Fin 5 := OrderEmbedding.ofStrictMono a.succAbove (Fin.strictMono_succAbove a)
  let x := e (p j)
  have hx : x ≠ 1 := by
    intro he
    have hh := e.injective (he.trans (e.apply_symm_apply 1).symm)
    exact Fin.succAbove_ne a j hh
  let P : Set (Fin 5) := {1,x}ᶜ
  have hP : e '' (p '' ({j}ᶜ : Set (Fin 4))) = P := by
    ext i
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have ha : e (p u) ≠ 1 := fun h => Fin.succAbove_ne a u (e.injective (h.trans (e.apply_symm_apply 1).symm))
      have hj : e (p u) ≠ x := e.injective.ne (p.injective.ne hu)
      exact fun h => h.elim ha hj
    · intro hi
      have ha : e.symm i ≠ a := fun h => hi (Or.inl (e.symm.injective h))
      obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq ha
      have hju : u ≠ j := by
        intro hj
        subst u
        apply hi
        exact Or.inr ((e.apply_symm_apply i).symm.trans (congrArg e hu.symm))
      exact ⟨p u, ⟨u,hju,rfl⟩, (congrArg e hu).trans (e.apply_symm_apply i)⟩
  have hset : ({0,2,3,4} : Set (Fin 5)) = ({1} : Set (Fin 5))ᶜ := by
    ext i
    fin_cases i <;> decide
  have hPN : IsPatternOn {0,2,3,4} P {x} := by
    refine ⟨Set.disjoint_left.2 (fun i hi hj => hi (Or.inr hj)), ?_⟩
    ext i
    by_cases hi : i = x
    · subst i
      have : x ∈ ({0,2,3,4} : Set (Fin 5)) := hset.symm ▸ hx
      simp [this]
    · simp [P, hi, hset]
  intro h
  have hex : TuplesExclude threeFreeMonomialSideLengths P {x} := by
    rintro ⟨u, hu, v, hv, hp, hn⟩
    exact h p ⟨fun i => u (e i), ⟨u,hu,rfl⟩, fun i => v (e i), ⟨v,hv,rfl⟩,
      fun i hi => hp (e i) (hP ▸ ⟨i, hi, rfl⟩), fun i hi => hn (e i) (congrArg e hi)⟩
  have he := (secondOnly P {x} hPN).1 hex
  rcases he with h | h
  · have he' := hPN.2
    rw [h] at he'
    have h2 : (2 : Fin 5) = x := by
      have hmem : (2 : Fin 5) ∈ (({0,4} : Set (Fin 5)) ∪ {x}) :=
        he'.symm ▸ (by decide : (2 : Fin 5) ∈ ({0,2,3,4} : Set (Fin 5)))
      simpa using hmem
    have h3 : (3 : Fin 5) = x := by
      have hmem : (3 : Fin 5) ∈ (({0,4} : Set (Fin 5)) ∪ {x}) :=
        he'.symm ▸ (by decide : (3 : Fin 5) ∈ ({0,2,3,4} : Set (Fin 5)))
      simpa using hmem
    exact (by decide : (2 : Fin 5) ≠ 3) (h2.trans h3.symm)
  · have he' := hPN.2
    rw [h] at he'
    have h0 : (0 : Fin 5) = x := by
      have hmem : (0 : Fin 5) ∈ (({2,3} : Set (Fin 5)) ∪ {x}) :=
        he'.symm ▸ (by decide : (0 : Fin 5) ∈ ({0,2,3,4} : Set (Fin 5)))
      simpa using hmem
    have h4 : (4 : Fin 5) = x := by
      have hmem : (4 : Fin 5) ∈ (({2,3} : Set (Fin 5)) ∪ {x}) :=
        he'.symm ▸ (by decide : (4 : Fin 5) ∈ ({0,2,3,4} : Set (Fin 5)))
      simpa using hmem
    exact (by decide : (0 : Fin 5) ≠ 4) (h0.trans h4.symm)

private theorem freeProjectedInputs (s t u : PositiveSide) :
    (∃ z ∈ threeFreeMonomialSideLengths, z 0 = s ∧ z 1 = t ∧ z 2 = u) ∧
    (∃ z ∈ threeFreeMonomialSideLengths, z 0 = s ∧ z 2 = t ∧ z 3 = u) := by
  let a := Real.log (s : ℝ)
  let b := Real.log (t : ℝ)
  let c := Real.log (u : ℝ)
  refine ⟨⟨tuple a b c, tuple_mem _ _ _, Real.exp_log s.2, Real.exp_log t.2, Real.exp_log u.2⟩,
    tuple a (c - a - b) b, tuple_mem _ _ _, Real.exp_log s.2, Real.exp_log t.2, ?_⟩
  change Real.exp (a + (c - a - b) + b) = (u : ℝ)
  rw [show a + (c - a - b) + b = c by ring]
  exact Real.exp_log u.2

private theorem variableLast (i : Fin 3) :
    ∃ u ∈ threeFreeMonomialSideLengths, ∃ v ∈ threeFreeMonomialSideLengths,
      u (Fin.castAdd 2 i) = v (Fin.castAdd 2 i) ∧ u 3 = v 3 ∧ u 4 ≠ v 4 := by
  let I := tuple 0 0 0
  let witnesses : Fin 3 → ℝ × ℝ × ℝ := ![(0,1,-1), (1,0,-1), (1,-1,0)]
  let w := witnesses i
  let J := tuple w.1 w.2.1 w.2.2
  refine ⟨I, tuple_mem _ _ _, J, tuple_mem _ _ _, ?_, ?_, ?_⟩
  · apply congrArg Real.exp
    fin_cases i <;> norm_num [w, witnesses, linearTuple]
  · apply congrArg Real.exp
    fin_cases i <;> norm_num [w, witnesses, linearTuple]
  · apply Real.exp_injective.ne
    fin_cases i <;> norm_num [w, witnesses, linearTuple]

public theorem threeFreeMonomialPatterns : ThreeFreeMonomialPatterns :=
  ⟨⟨noFirst, noSecond⟩, freeProjectedInputs, fun P N => ⟨firstOnly P N, secondOnly P N⟩,
    variableLast, noCommonPattern⟩

end Zygmund.Proofs
