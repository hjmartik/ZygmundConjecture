module

public import Zygmund.Proofs.ReverseCountLabels
public import Zygmund.Proofs.ReverseCountProduct
import Zygmund.Counting.SignedCounts.FullGrid
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Reverse bound in the counting principle for geometric maximal operators

Integrate over the disjoint layers of the product test. The count is initially
raised to the `1/p` power. The number of vectors in the label box supplies
the factor for the remaining conjugate exponent.
-/

open BoxIntegral MeasureTheory
open scoped BigOperators Classical ENNReal

namespace Zygmund.Statements
open _root_.Zygmund.Specification
open _root_.Zygmund.Specification.LabelCounts

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

private theorem layerContribution (m k : ℕ) (p : ℝ) (hp : 1 < p)
    (hk : (k : ℝ) ≤ m * (p / (p - 1))) (v : ℝ≥0∞) :
    (2 : ℝ≥0∞) ^ (-((m : ℝ) * (1 + p))) * v ≤
      (((2 : ℝ≥0∞) ^ k)⁻¹) ^ p * ((2 : ℝ≥0∞) ^ k * v / (2 : ℝ≥0∞) ^ m) := by
  have hb : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hden : 0 < p - 1 := by linarith
  have hprod : (k : ℝ) * (p - 1) ≤ m * p := by
    apply (le_div_iff₀ hden).mp
    rwa [mul_div_assoc]
  calc
    _ ≤ (2 : ℝ≥0∞) ^ (-(k * (p - 1) + m) : ℝ) * v :=
      mul_le_mul_left (ENNReal.rpow_le_rpow_of_exponent_le hb (by linarith)) _
    _ = _ := by
      rw [show (-(k * (p - 1) + m) : ℝ) = (-(k : ℝ)) * p + k + -m by ring,
        ENNReal.rpow_add _ _ h0 ht, ENNReal.rpow_add _ _ h0 ht,
        ENNReal.rpow_mul, ENNReal.rpow_neg (2 : ℝ≥0∞) k,
        ENNReal.rpow_neg (2 : ℝ≥0∞) m, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
        div_eq_mul_inv]
      ac_rfl

/-- The `1/p` power bound obtained by integrating on the disjoint product
layers and taking the supremum over the finite labelled families. -/
public theorem dyadicLabelRootBound (hd : ∀ i, 0 < d i)
    (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ)) {p : ℝ} (hp : 1 < p) :
    (2 : ℝ≥0∞) ^ (-(2 * m : ℝ)) *
        (distinctCount (dyadicScaleRectangles D Γ) (p / (p - 1)) : ℝ≥0∞) ^ (1 / p) ≤
      maximalOpNorm volume rectangleIco (dyadicScaleRectangles D Γ) p := by
  let G := dyadicScaleRectangles D Γ
  let T := ⌊p / (p - 1)⌋₊
  have hpos : 0 < p := by linarith
  have hp' : 0 ≤ p / (p - 1) := by positivity
  have ht : (T : ℝ) ≤ p / (p - 1) := Nat.floor_le hp'
  have hatt : ∃ H r, AdmissiblePairwiseLabels G T H r ∧
      (labelImage r H).card = distinctCount G (p / (p - 1)) :=
    Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection.exists_card_eq_pairwiseDistinctCount G T
  obtain ⟨H, r₀, hr₀, hcard₀⟩ := hatt
  by_cases hH : H.Nonempty
  · obtain ⟨r, hr, hc, _, hcard⟩ := compressDyadicLabels G T H r₀ hH hr₀
    obtain ⟨base, _, hE, hEpos, hEfin, F, hdis, hF⟩ :=
      dyadicProductTest hd D Γ T H r hH hr hc
    let E : Set (Point d) := {x | ∀ i,
      (fun j => x (finSigmaFinEquiv (n := d) ⟨i, j⟩)) ∈ base i}
    let f : Point d → ℝ := E.indicator (fun _ => 1)
    let M := setAverageMaximal volume rectangleIco G f
    let C := (2 : ℝ≥0∞) ^ (-((m : ℝ) * (1 + p)))
    have hs (u : Fin m → Fin (T + 1)) :
        ((∑ i, (u i).val : ℕ) : ℝ) ≤ m * (p / (p - 1)) := by
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ _i : Fin m, p / (p - 1) :=
          Finset.sum_le_sum fun i _ =>
            (show ((u i).val : ℝ) ≤ T by exact_mod_cast Nat.lt_succ_iff.mp (u i).isLt).trans ht
        _ = _ := by simp
    have hIntegral : C * ((labelImage r H).card : ℝ≥0∞) * volume E ≤
        ∫⁻ x, M x ^ p := by
      calc
        _ = ∑ _u ∈ labelImage r H, C * volume E := by
          simp
          ac_rfl
        _ ≤ ∑ u ∈ labelImage r H, ∫⁻ x in F u, M x ^ p := by
          apply Finset.sum_le_sum
          intro u hu
          let a := ∑ i, (u i).val
          have hF' := hF u hu
          calc
            C * volume E ≤ (((2 : ℝ≥0∞) ^ a)⁻¹) ^ p *
                ((2 : ℝ≥0∞) ^ a * volume E / (2 : ℝ≥0∞) ^ m) :=
              layerContribution m a p hp (hs u) _
            _ ≤ (((2 : ℝ≥0∞) ^ a)⁻¹) ^ p * volume (F u) :=
              mul_le_mul_right hF'.2.1 _
            _ = ∫⁻ _x in F u, (((2 : ℝ≥0∞) ^ a)⁻¹) ^ p := by simp
            _ ≤ _ := setLIntegral_mono' (hF'.1) fun x hx =>
              ENNReal.rpow_le_rpow (hF'.2.2 x hx) hpos.le
        _ = ∫⁻ x in ⋃ u ∈ labelImage r H, F u, M x ^ p :=
          (lintegral_biUnion_finset hdis (fun u hu => (hF u hu).1) _).symm
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have hExponent : -(2 * (m : ℝ)) ≤ (-((m : ℝ) * (1 + p))) * (1 / p) := by
      rw [mul_one_div, le_div_iff₀ hpos]
      have := mul_nonneg (show (0 : ℝ) ≤ m by positivity) (show 0 ≤ p - 1 by linarith)
      nlinarith
    have hC : (2 : ℝ≥0∞) ^ (-(2 * m : ℝ)) ≤ C ^ (1 / p) := by
      dsimp only [C]
      rw [← ENNReal.rpow_mul]
      exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hExponent
    have hP0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    let w := (volume E) ^ (1 / p)
    have hw0 : w ≠ 0 := (ENNReal.rpow_pos hEpos hEfin.ne).ne'
    have hwtop : w ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hEpos.ne' hEfin.ne
    have hf : MemLp f (ENNReal.ofReal p) volume :=
      memLp_indicator_const _ hE.nullMeasurableSet 1 (Or.inr hEfin.ne)
    have hfnorm : eLpNorm f (ENNReal.ofReal p) volume = w := by
      change eLpNorm (E.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal p) volume = _
      rw [eLpNorm_indicator_const hE.nullMeasurableSet hP0 ENNReal.ofReal_ne_top,
        eNorm_one, one_mul, ENNReal.toReal_ofReal hpos.le]
    have hMnorm : eLpNorm M (ENNReal.ofReal p) volume = (∫⁻ x, M x ^ p) ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top
          (measurable_dyadicScaleMaximal D Γ f).aestronglyMeasurable,
        ENNReal.toReal_ofReal hpos.le]
      simp only [eNorm_eq_self]
      rfl
    have hTest :
        (2 : ℝ≥0∞) ^ (-(2 * m : ℝ)) * ((labelImage r H).card : ℝ≥0∞) ^ (1 / p) * w ≤
          eLpNorm M (ENNReal.ofReal p) volume := by
      have hrpow : 0 ≤ (1 : ℝ) / p := by positivity
      calc
        _ ≤ C ^ (1 / p) * ((labelImage r H).card : ℝ≥0∞) ^ (1 / p) * w :=
          mul_le_mul_left (mul_le_mul_left hC _) _
        _ = (C * ((labelImage r H).card : ℝ≥0∞) * volume E) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hrpow, ENNReal.mul_rpow_of_nonneg _ _ hrpow]
        _ ≤ _ := hMnorm ▸ ENNReal.rpow_le_rpow hIntegral hrpow
    rw [← hcard₀, ← hcard]
    apply le_sInf
    intro B hB
    have hb : eLpNorm M (ENNReal.ofReal p) volume ≤ B * w := by
      simpa only [hfnorm] using hB f hf
    exact (ENNReal.mul_le_mul_iff_left hw0 hwtop).mp (hTest.trans hb)
  · have h0 : distinctCount G (p / (p - 1)) = 0 := by
      rw [← hcard₀, Finset.not_nonempty_iff_eq_empty.mp hH]
      simp [labelImage]
    change (2 : ℝ≥0∞) ^ (- (2 * m : ℝ)) * (distinctCount G (p / (p - 1)) : ℝ≥0∞) ^ (1 / p) ≤ _
    rw [h0, Nat.cast_zero, ENNReal.zero_rpow_of_pos (by positivity), mul_zero]
    exact bot_le

private theorem labelBoxPower (H : Set (Rectangle d)) {q : ℝ} (hq : 0 < q) :
    (distinctCount H q : ℝ≥0∞) ^ (1 / q) ≤ (2 : ℝ≥0∞) ^ m := by
  let T := ⌊q⌋₊
  have ht : (T : ℝ) ≤ q := Nat.floor_le hq.le
  have hpow (t : ℕ) : t + 1 ≤ 2 ^ t := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      rw [pow_succ]
      omega
  have hscalar : (T + 1 : ℕ) ≤ (2 : ℝ≥0∞) ^ q := by
    calc
      ((T + 1 : ℕ) : ℝ≥0∞) ≤ ((2 ^ T : ℕ) : ℝ≥0∞) := by exact_mod_cast hpow T
      _ = (2 : ℝ≥0∞) ^ (T : ℝ) := by rw [ENNReal.rpow_natCast]; norm_num
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ht
  have hcount : distinctCount H q ≤ (T + 1) ^ m :=
    Zygmund.DyadicFamilies.HalfOpen.Counts.FullGrid.pairwiseDistinctCount_le_pow H T
  have hcount' : (distinctCount H q : ℝ≥0∞) ≤ ((T + 1 : ℕ) : ℝ≥0∞) ^ m := by
    exact_mod_cast hcount
  have hr : 0 ≤ (1 : ℝ) / q := by positivity
  refine (ENNReal.rpow_le_rpow (hcount'.trans (pow_le_pow_left' hscalar _)) hr).trans_eq ?_
  rw [← ENNReal.rpow_natCast ((2 : ℝ≥0∞) ^ q), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show q * ((m : ℝ) * (1 / q)) = (m : ℝ) by field_simp, ENNReal.rpow_natCast]

/-- The Lebesgue reverse bound in the counting principle for geometric maximal operators, with a constant depending
only on the number of coordinate factors. -/
public theorem dyadicLabelReverseBound :
    ∀ m N : ℕ, 2 ≤ m → ∃ c > (0 : ℝ),
    ∀ d : Fin m → ℕ, (∀ i, 0 < d i) → ∑ i, d i = N →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (Γ : Set (Fin m → ℤ)) (p : ℝ), 1 < p →
      let E := dyadicScaleRectangles D Γ
      ENNReal.ofReal c * (distinctCount E (p / (p - 1)) : ℝ≥0∞) ≤
        maximalOpNorm volume rectangleIco E p := by
  intro m N _
  refine ⟨(2 : ℝ) ^ (-(3 * m : ℝ)), by positivity, ?_⟩
  intro d hd _ D Γ p hp E
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let q := p / (p - 1)
  have hq : 0 < q := div_pos hp0 hp1
  let count := (distinctCount E q : ℝ≥0∞)
  have hsum : 1 / q + 1 / p = 1 := by
    dsimp [q]
    field_simp
    ring
  have hc : count = count ^ (1 / q) * count ^ (1 / p) := by
    rw [← ENNReal.rpow_add_of_nonneg (x := count) (y := 1 / q) (z := 1 / p)
      (by positivity) (by positivity), hsum, ENNReal.rpow_one]
  have hcombine : (2 : ℝ≥0∞) ^ (-(3 * m : ℝ)) * (2 : ℝ≥0∞) ^ m =
      (2 : ℝ≥0∞) ^ (-(2 * m : ℝ)) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    congr 1
    ring
  change ENNReal.ofReal ((2 : ℝ) ^ (-(3 * m : ℝ))) * count ≤ _
  have hcast : ENNReal.ofReal ((2 : ℝ) ^ (-(3 * m : ℝ))) =
      (2 : ℝ≥0∞) ^ (-(3 * m : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hcast]
  calc
    _ = (2 : ℝ≥0∞) ^ (-(3 * m : ℝ)) * (count ^ (1 / q) * count ^ (1 / p)) := by rw [← hc]
    _ ≤ (2 : ℝ≥0∞) ^ (-(3 * m : ℝ)) * ((2 : ℝ≥0∞) ^ m * count ^ (1 / p)) :=
      mul_le_mul_right (mul_le_mul_left (labelBoxPower E hq) _) _
    _ ≤ _ := by
      rw [← mul_assoc, hcombine]
      exact dyadicLabelRootBound hd D Γ hp

end

end Zygmund.Statements
