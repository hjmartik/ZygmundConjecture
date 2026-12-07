module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Zygmund.Lacunary

/-- The integer parameter ranges for the cube test, with ratio index starting at one. -/
abbrev CornerIndex (N : ℕ) := Fin (N / 4 + 1) × Fin (Nat.log 2 (N / 4))

/-- The base-two logarithms of the three side lengths of the test rectangle. -/
def cornerExponents {N : ℕ} (i : CornerIndex N) : Fin 3 → ℤ :=
  let m : ℤ := i.1.val
  let δ : ℤ := (2 : ℤ) ^ (i.2.val + 1)
  ![m + δ, m - δ, -2 * m]

/-- The open cube used to test the endpoint. -/
noncomputable def testCube (N : ℕ) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Ioo 0 ((2 : ℝ) ^ (-(N : ℤ))))

/-- The open volume-one test rectangle for the given side exponents. -/
noncomputable def testRectangle {N : ℕ} (i : CornerIndex N) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ (fun k => Set.Ioo 0 ((2 : ℝ) ^ cornerExponents i k))

/-- The product of the upper open halves of the three sides. -/
noncomputable def testCorner {N : ℕ} (i : CornerIndex N) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ
    (fun k => Set.Ioo ((2 : ℝ) ^ (cornerExponents i k - 1)) ((2 : ℝ) ^ cornerExponents i k))

/-- The rectangle of the permitted shape anchored at the origin. -/
noncomputable def lacunaryRectangle (s : ℝ) (j : ℕ) : Set (Fin 3 → ℝ) :=
  let r : ℝ := 2 ^ ((2 : ℕ) ^ j)
  let lengths : Fin 3 → ℝ := ![r * s, s / r, (s ^ 2)⁻¹]
  Set.pi Set.univ (fun k => Set.Ioo 0 (lengths k))

/-- The parameter range, volumes and disjointness of the open corners of the test rectangles. -/
theorem corner_geometry (N : ℕ) (hN : 16 ≤ N) :
    (∀ m j : ℕ, (∃ i : CornerIndex N, i.1.val = m ∧ i.2.val + 1 = j) ↔
      m ≤ N / 4 ∧ 1 ≤ j ∧ (2 : ℕ) ^ j ≤ N / 4) ∧
    (∀ i : CornerIndex N,
      testRectangle i = lacunaryRectangle ((2 : ℝ) ^ i.1.val) (i.2.val + 1) ∧
      testCube N ⊆ testRectangle i ∧ testCorner i ⊆ testRectangle i ∧
      volume (testRectangle i) = 1 ∧ volume (testCorner i) = (1 : ℝ≥0∞) / 8) ∧
    Pairwise (fun i j : CornerIndex N => Disjoint (testCorner i) (testCorner j)) ∧
    volume (testCube N) = ((2 : ℝ≥0∞) ^ (3 * N))⁻¹ := by
  have hquarter : N / 4 ≠ 0 := by omega
  have indexBounds (i : CornerIndex N) :
      i.1.val ≤ N / 4 ∧ (2 : ℕ) ^ (i.2.val + 1) ≤ N / 4 := by
    have hm := i.1.isLt
    have hj := i.2.isLt
    exact ⟨by omega, Nat.pow_le_of_le_log hquarter (by omega)⟩
  let m (i : CornerIndex N) : ℤ := i.1.val
  let δ (i : CornerIndex N) : ℤ := (2 : ℤ) ^ (i.2.val + 1)
  have δcast (i : CornerIndex N) : δ i = (((2 : ℕ) ^ (i.2.val + 1) : ℕ) : ℤ) := by
    simp [δ, Nat.cast_pow]
  have exp₀ (i : CornerIndex N) : cornerExponents i 0 = m i + δ i := rfl
  have exp₁ (i : CornerIndex N) : cornerExponents i 1 = m i - δ i := rfl
  have exp₂ (i : CornerIndex N) : cornerExponents i 2 = -2 * m i := rfl
  have powMono {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := by
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h
  have powAdd (a b : ℤ) : (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ a * (2 : ℝ) ^ b :=
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b
  have powSub (a b : ℤ) : (2 : ℝ) ^ (a - b) = (2 : ℝ) ^ a / (2 : ℝ) ^ b := by
    rw [sub_eq_add_neg, powAdd, zpow_neg, div_eq_mul_inv]
  have powProd (a b c : ℤ) :
      (2 : ℝ) ^ a * (2 : ℝ) ^ b * (2 : ℝ) ^ c = (2 : ℝ) ^ (a + b + c) := by
    rw [← powAdd a b, ← powAdd (a + b) c]
  have halfWidth (a : ℤ) :
      (2 : ℝ) ^ a - (2 : ℝ) ^ (a - 1) = (2 : ℝ) ^ (a - 1) := by
    have h := powAdd (a - 1) 1
    rw [show a - 1 + 1 = a by omega, zpow_one] at h
    rw [h]
    ring
  have ofRealNegPow (n : ℕ) :
      ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ))) = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    have hn : 0 < (2 : ℝ) ^ n := by positivity
    rw [zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos hn,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have boxVolume (a b : Fin 3 → ℝ) (hab : ∀ k, a k ≤ b k) :
      volume (Set.pi Set.univ (fun k => Set.Ioo (a k) (b k))) =
        ENNReal.ofReal ((b 0 - a 0) * (b 1 - a 1) * (b 2 - a 2)) := by
    simp only [volume_pi_pi, Real.volume_Ioo, Fin.prod_univ_three, mul_assoc]
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr (hab 0)),
      ENNReal.ofReal_mul (sub_nonneg.mpr (hab 1))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p j
    constructor
    · rintro ⟨i, rfl, rfl⟩
      exact ⟨(indexBounds i).1, by omega, (indexBounds i).2⟩
    · rintro ⟨hp, hj, hd⟩
      have hjlog := Nat.le_log_of_pow_le Nat.one_lt_two hd
      refine ⟨(⟨p, by omega⟩, ⟨j - 1, by omega⟩), rfl, ?_⟩
      change j - 1 + 1 = j
      omega
  · intro i
    have expSum : cornerExponents i 0 + cornerExponents i 1 + cornerExponents i 2 = 0 := by
      rw [exp₀, exp₁, exp₂]
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · let s : ℝ := (2 : ℝ) ^ i.1.val
      let r : ℝ := (2 : ℝ) ^ ((2 : ℕ) ^ (i.2.val + 1))
      have hs : (2 : ℝ) ^ m i = s := by simp only [m, s, zpow_natCast]
      have hr : (2 : ℝ) ^ δ i = r := by rw [δcast, zpow_natCast]
      have hlength : (fun k : Fin 3 => (2 : ℝ) ^ cornerExponents i k) =
          ![r * s, s / r, (s ^ (2 : ℕ))⁻¹] := by
        funext k
        fin_cases k
        · change (2 : ℝ) ^ cornerExponents i 0 = r * s
          rw [exp₀, powAdd, hs, hr, mul_comm]
        · change (2 : ℝ) ^ cornerExponents i 1 = s / r
          rw [exp₁, powSub, hs, hr]
        · change (2 : ℝ) ^ cornerExponents i 2 = (s ^ (2 : ℕ))⁻¹
          rw [exp₂, show -2 * m i = -(m i + m i) by ring, zpow_neg, powAdd, hs, pow_two]
      exact congrArg (fun lengths : Fin 3 → ℝ =>
        Set.pi Set.univ (fun k => Set.Ioo 0 (lengths k))) hlength
    · -- The parameter bounds put all three exponents at least at `-⌊N/2⌋`.
      have hm : m i ≤ ((N / 4 : ℕ) : ℤ) := by
        change (i.1.val : ℤ) ≤ ((N / 4 : ℕ) : ℤ)
        exact_mod_cast (indexBounds i).1
      have hd : δ i ≤ ((N / 4 : ℕ) : ℤ) := by
        rw [δcast]
        exact_mod_cast (indexBounds i).2
      have hm₀ : 0 ≤ m i := by
        change 0 ≤ (i.1.val : ℤ)
        positivity
      have hd₀ : 0 ≤ δ i := by
        rw [δcast]
        positivity
      have halfBound : 2 * ((N / 4 : ℕ) : ℤ) ≤ ((N / 2 : ℕ) : ℤ) := by
        exact_mod_cast (show 2 * (N / 4) ≤ N / 2 by omega)
      have halfLe : ((N / 2 : ℕ) : ℤ) ≤ (N : ℤ) := by
        exact_mod_cast (show N / 2 ≤ N by omega)
      have expLower (k : Fin 3) : -((N / 2 : ℕ) : ℤ) ≤ cornerExponents i k := by
        fin_cases k
        · change -((N / 2 : ℕ) : ℤ) ≤ cornerExponents i 0
          rw [exp₀]
          omega
        · change -((N / 2 : ℕ) : ℤ) ≤ cornerExponents i 1
          rw [exp₁]
          omega
        · change -((N / 2 : ℕ) : ℤ) ≤ cornerExponents i 2
          rw [exp₂]
          omega
      intro x hx
      unfold testCube at hx
      unfold testRectangle
      apply Set.mem_pi.mpr
      intro k hk
      have hxk := Set.mem_pi.mp hx k hk
      exact ⟨hxk.1, hxk.2.trans_le (powMono (le_trans (neg_le_neg halfLe) (expLower k)))⟩
    · intro x hx
      unfold testCorner at hx
      unfold testRectangle
      apply Set.mem_pi.mpr
      intro k hk
      have hxk := Set.mem_pi.mp hx k hk
      exact ⟨lt_trans (by positivity) hxk.1, hxk.2⟩
    · rw [testRectangle, boxVolume (fun _ => 0) (fun k => (2 : ℝ) ^ cornerExponents i k)
        (fun _ => by positivity)]
      simp only [sub_zero]
      rw [powProd, expSum, zpow_zero, ENNReal.ofReal_one]
    · rw [testCorner, boxVolume (fun k => (2 : ℝ) ^ (cornerExponents i k - 1))
        (fun k => (2 : ℝ) ^ cornerExponents i k) (fun k => powMono
          (show cornerExponents i k - 1 ≤ cornerExponents i k by omega))]
      simp only [halfWidth]
      rw [powProd, show cornerExponents i 0 - 1 + (cornerExponents i 1 - 1) +
        (cornerExponents i 2 - 1) = -((3 : ℕ) : ℤ) by omega, ofRealNegPow]
      have h8 : (2 : ℝ≥0∞) ^ (3 : ℕ) = 8 := by norm_num
      rw [h8, div_eq_mul_inv, one_mul]
  · -- The third exponent determines the scale, and the first then determines the ratio.
    have exponentsInjective : Function.Injective (fun i : CornerIndex N => cornerExponents i) := by
      intro i j he
      have h₂ := congrFun he 2
      have h₀ := congrFun he 0
      simp only [exp₂] at h₂
      simp only [exp₀] at h₀
      have hm : m i = m j := by omega
      have hd : δ i = δ j := by omega
      have hmNat : i.1.val = j.1.val := by
        exact_mod_cast (show (i.1.val : ℤ) = (j.1.val : ℤ) from hm)
      simp only [δcast] at hd
      have hdNat : (2 : ℕ) ^ (i.2.val + 1) = (2 : ℕ) ^ (j.2.val + 1) := by
        exact_mod_cast hd
      have hjNat : i.2.val = j.2.val := by
        rcases lt_trichotomy i.2.val j.2.val with h | h | h
        · have hpow := Nat.pow_lt_pow_right Nat.one_lt_two
            (show i.2.val + 1 < j.2.val + 1 by omega)
          exact (hpow.ne hdNat).elim
        · exact h
        · have hpow := Nat.pow_lt_pow_right Nat.one_lt_two
            (show j.2.val + 1 < i.2.val + 1 by omega)
          exact (hpow.ne hdNat.symm).elim
      exact Prod.ext (Fin.ext hmNat) (Fin.ext hjNat)
    -- The upper halves for two different integer exponents cannot share a point.
    have separated {a b : ℤ} (hab : a < b) {x : ℝ}
        (ha : x ∈ Set.Ioo ((2 : ℝ) ^ (a - 1)) ((2 : ℝ) ^ a))
        (hb : x ∈ Set.Ioo ((2 : ℝ) ^ (b - 1)) ((2 : ℝ) ^ b)) : False :=
      (not_lt_of_ge (powMono (show a ≤ b - 1 by omega))) (hb.1.trans ha.2)
    intro i j hij
    apply Set.disjoint_left.2
    intro x hxi hxj
    unfold testCorner at hxi hxj
    have sameExp (k : Fin 3) : cornerExponents i k = cornerExponents j k := by
      have hi := Set.mem_pi.mp hxi k (Set.mem_univ k)
      have hj := Set.mem_pi.mp hxj k (Set.mem_univ k)
      rcases lt_trichotomy (cornerExponents i k) (cornerExponents j k) with h | h | h
      · exact (separated h hi hj).elim
      · exact h
      · exact (separated h hj hi).elim
    exact hij (exponentsInjective (funext sameExp))
  · rw [testCube, boxVolume (fun _ => 0) (fun _ => (2 : ℝ) ^ (-(N : ℤ)))
      (fun _ => by positivity)]
    simp only [sub_zero]
    rw [powProd, show -(N : ℤ) + -(N : ℤ) + -(N : ℤ) = -((3 * N : ℕ) : ℤ) by
      push_cast; ring]
    exact ofRealNegPow (3 * N)

end Zygmund.Lacunary
