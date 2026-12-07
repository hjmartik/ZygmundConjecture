module

public import Zygmund.Specification.DyadicSideLengths
import Zygmund.Proofs.DependentSides.ProjectionExclusions
import Zygmund.DependentSides.SuccessiveMonotonicity.CommonPattern
import Zygmund.DependentSides.SuccessiveMonotonicity.SuccessiveChain
import Zygmund.Continuous.Monomial
import Mathlib.Tactic

/-! # A common excluded pattern and successive sides -/

namespace Zygmund.Proofs
open Zygmund.Specification
open Zygmund.SuccessiveMonotonicity
open scoped Classical

private def omitCoord {l : ℕ} (a : Fin (l+1)) : Fin l ↪o Fin (l+1) :=
  OrderEmbedding.ofStrictMono a.succAbove (Fin.strictMono_succAbove a)

private theorem omitCoord_image_compl {l : ℕ} (a : Fin (l+1)) (j : Fin l) :
    omitCoord a '' ({j}ᶜ : Set (Fin l)) =
      ↑((Finset.univ.erase a).erase (a.succAbove j)) := by
  ext i
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Finset.mem_coe,
    Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨Fin.succAbove_right_injective.ne hq, Fin.succAbove_ne a q⟩
  · rintro ⟨hi, ha⟩
    obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq ha
    exact ⟨q, fun e => hi (congrArg a.succAbove e), rfl⟩

private theorem commonImpliesTwo {l : ℕ} (j : Fin l)
    (X : Set (Fin (l + 1)) → Set (Fin (l + 1)) → Prop)
    (h : ∀ e : Fin l ↪o Fin (l + 1), X (e '' {j}ᶜ) {e j}) :
    let i := j.castSucc
    let j' := j.succ
    let F : Set (Fin (l + 1)) := {i,j'}ᶜ
    X F {i} ∧ X F {j'} ∧
      ∀ a ∈ F, ∃ P N : Set (Fin (l+1)), IsPatternOn {a}ᶜ P N ∧
      ((i ∈ P ∧ j' ∈ N) ∨ (i ∈ N ∧ j' ∈ P)) ∧ X P N := by
  intro i j' F
  let ε (q : Fin l) := decide (q ≠ j)
  have hε (q : Fin l) : ε q = false ↔ q = j := by simp [ε]
  have hrow (a : Fin (l+1)) : X (omittedPatternPos ε a : Set _) (omittedPatternNeg ε a : Set _) := by
    rw [omittedPatternPos_eq_erase hε, omittedPatternNeg_eq_singleton hε, Finset.coe_singleton,
      ← omitCoord_image_compl]
    exact h (omitCoord a)
  obtain ⟨hi, hj, hf⟩ := twoCoordinateExclusions_of_common_normalized
    (fun P N => X (P : Set _) (N : Set _)) hε hrow
  have hrest : (twoCoordinateRest i j' : Set (Fin (l+1))) = F := by
    ext a
    simp [twoCoordinateRest, F]
  change X (twoCoordinateRest i j' : Set _) (({i} : Finset _) : Set _) at hi
  change X (twoCoordinateRest i j' : Set _) (({j'} : Finset _) : Set _) at hj
  refine ⟨by simpa only [hrest, Finset.coe_singleton] using hi,
    by simpa only [hrest, Finset.coe_singleton] using hj, fun a ha => ?_⟩
  have hmem : a ∈ twoCoordinateRest i j' := by rw [← hrest] at ha; exact ha
  obtain ⟨P, Q, hPQ, hab, hex⟩ := hf a hmem
  refine ⟨P, Q, ⟨?_, ?_⟩, ?_, hex⟩
  · exact Finset.disjoint_coe.2 hPQ.1
  · rw [← Finset.coe_union, hPQ.2]
    ext b
    simp
  · simpa only [Finset.mem_coe, and_comm] using hab

private theorem commonTwoVectors {n : ℕ} {α : Type*} [LinearOrder α]
    (V : Set (Fin (n + 2) → α)) (j : Fin (n + 1)) (h : HasCommonExclusion V j) :
    HasTwoCoordinateExclusions V j.castSucc j.succ :=
  commonImpliesTwo j (TuplesExclude V) h

private theorem commonTwoFamily {n : ℕ} {d : Fin (n + 2) → ℕ}
    (E : Set (Rectangle d)) (j : Fin (n + 1)) (h : HasCommonContainmentExclusion E j) :
    HasTwoContainmentExclusions E j.castSucc j.succ :=
  commonImpliesTwo j (ExcludesContainmentPattern E) h

public theorem commonPatternLabelCount : CommonPatternLabelCount := by
  refine ⟨fun n _ V j h => commonTwoVectors V j h, ?_, ?_⟩
  · intro n hn
    obtain ⟨C, hC, h⟩ := twoCoordinateLabelCount (n + 2) (by omega)
    refine ⟨C, hC, fun T V j hV A hA hanti => ?_⟩
    have heq : (((n + 2 : ℕ) : ℝ) - 5 / 2) = (n : ℝ) - 1 / 2 := by push_cast; ring
    simpa only [heq] using
      (h T j.castSucc j.succ Fin.castSucc_lt_succ.ne).1 V (commonTwoVectors V j hV) A hA hanti
  · intro n hn
    obtain ⟨C, hC, h⟩ := twoCoordinateLabelCount (n + 2) (by omega)
    refine ⟨C, hC, fun T d hd D E hE j hE' => ?_⟩
    have heq : (((n + 2 : ℕ) : ℝ) - 5 / 2) = (n : ℝ) - 1 / 2 := by push_cast; ring
    simpa only [heq] using
      (h T j.castSucc j.succ Fin.castSucc_lt_succ.ne).2 d hd D E hE (commonTwoFamily E j hE')

private theorem successiveCommon {α : Type} [LinearOrder α] {k r : ℕ}
    (hk : 0 < k) (hk' : 2 ≤ k) (hr : 1 ≤ r)
    (φ : (Fin k → α) → α) (χ : Fin r → α → α → α)
    (hφ : Monotone φ) (hχ : ∀ j : Fin r, 0 < j.val → Monotone (Function.uncurry (χ j))) :
    HasCommonExclusion (l := k + 1) (successiveSideLengthsLastFree hk φ χ) ⟨k - 1, by omega⟩ := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
  let T := successiveSideLengthsLastFree hk φ χ
  let e := finCongr (by omega : a + (b + 2) = (a + 1) + (b + 1))
  let U := (fun t => t ∘ e) '' T
  let f := fun (s : Fin a → α) t => φ (Fin.snoc s t)
  let g := fun j : Fin b => χ j.succ
  have hf {s s' : Fin a → α} {t t' : α} (hs : s ≤ s') (ht : t ≤ t') : f s t ≤ f s' t' := by
    apply hφ
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using ht
    | cast i => simpa only [Fin.snoc_castSucc] using hs i
  have hmono : SeparatelyMonotoneChainMaps f g := by
    refine ⟨fun s t q x y h => hf ?_ le_rfl, fun s t t' h => hf le_rfl h, ?_, ?_⟩
    · intro i
      by_cases hi : i = q
      · subst i
        simpa only [Function.update_self] using h
      · simp only [Function.update_of_ne hi, le_refl]
    · intro j t c c' h
      exact hχ j.succ (Nat.succ_pos _) (show (c,t) ≤ (c',t) from ⟨h, le_rfl⟩)
    · intro j c t t' h
      exact hχ j.succ (Nat.succ_pos _) (show (c,t) ≤ (c,t') from ⟨le_rfl, h⟩)
  have hchain : IsSuccessiveChain f g U := by
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    let u (i : Fin (a + (b+2))) : α :=
      if hi : i.val < a + 1 - 1 then s ⟨i, lt_of_lt_of_le hi (Nat.sub_le _ _)⟩
      else if hj : i.val - (a + 1 - 1) < b+1 then
        successiveSide hk φ χ s (i.val - (a + 1 - 1)) hj
      else s ⟨a + 1 - 1, Nat.pred_lt hk.ne'⟩
    change u (chainDep 0) = f (fun q => u (chainFree q)) (u chainLast) ∧
      ∀ j : Fin b, u (chainDep j.succ) = g j (u (chainDep j.castSucc)) (u chainLast)
    have hfree (q : Fin a) : u (chainFree (b := b) q) = s q.castSucc := by
      simp [u, chainFree, q.isLt]
      exact congrArg s (Fin.ext rfl)
    have hlast : u chainLast = s (Fin.last a) := by
      have h₁ : ¬ a + (b + 1) < a := by omega
      have h₂ : ¬ a + (b + 1) ≤ b + a := by omega
      simp [u, chainLast, Fin.val_last, h₁, h₂]
      exact congrArg s (Fin.ext rfl)
    have hdep (j : Fin (b+1)) :
        u (chainDep (a := a) j) = successiveSide hk φ χ s j j.isLt := by
      have h₁ : ¬ a + j.val < a := by omega
      have h₂ : a + j.val ≤ b + a := by have := j.isLt; omega
      simp [u, chainDep, Fin.val_natAdd, h₁, h₂]
    simp only [hfree, hlast, hdep]
    constructor
    · change φ s = φ (Fin.snoc (fun q => s q.castSucc) (s (Fin.last a)))
      exact congrArg φ (Fin.snoc_init_self s).symm
    · intro j
      change successiveSide hk φ χ s (j.val+1) j.succ.isLt =
        χ j.succ (successiveSide hk φ χ s j.val j.castSucc.isLt) (s (Fin.last a))
      rfl
  intro p
  let q := fun i => e.symm (p i)
  have hq : StrictMono q := fun i j hij => p.strictMono hij
  have h := coupledGraph a b (by omega) α f g U hmono hchain q hq
  rintro ⟨u, hu, v, hv, hp, hn⟩
  apply h
  refine ⟨u ∘ e, ⟨u, hu, rfl⟩, v ∘ e, ⟨v, hv, rfl⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hi
    have hne : l ≠ (⟨a + 1 - 1, by omega⟩ : Fin (a + 1 + 1)) :=
      (Finset.mem_erase.1 hl).1
    simpa only [Function.comp_apply, q, Equiv.apply_symm_apply] using hp (p l) ⟨l,hne,rfl⟩
  · intro i hi
    rw [Finset.mem_singleton.1 hi]
    have hm : chainMinusPlace a = (⟨a + 1 - 1, by omega⟩ : Fin (a + 2)) :=
      Fin.ext (by simp [chainMinusPlace])
    simpa only [Function.comp_apply, q, Equiv.apply_symm_apply, hm] using
      hn (p ⟨a + 1 - 1, by omega⟩) rfl

public theorem successiveSideExclusions : SuccessiveSideExclusions := by
  refine ⟨fun k r hk hk' hr φ χ hφ hχ => successiveCommon hk hk' hr φ χ hφ hχ, ?_⟩
  intro k r hk hk' hr φ χ hφ hχ d hd D e
  have hex := successiveCommon hk hk' hr φ χ hφ hχ e
  rintro ⟨I, ⟨u, hu, hI⟩, J, ⟨v, hv, hJ⟩, -, hp, hn⟩
  have hs {I J : Rectangle d} {u v : Fin (k+r) → ℤ}
      (hI : ∀ i, I i ∈ (D i).cubes (u i)) (hJ : ∀ i, J i ∈ (D i).cubes (v i))
      {i : Fin (k+r)} (h : FactorSSubset I J i) : u i < v i :=
    (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1
      (Zygmund.DyadicFamilies.Continuous.side_lt_of_ssubset
        ((D i).side_length _ _ (hI i)) ((D i).side_length _ _ (hJ i))
        (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe.1 h))
  exact hex ⟨u, hu, v, hv, fun i hi => hs hI hJ (hp i hi), fun i hi => hs hJ hI (hn i hi)⟩

end Zygmund.Proofs
