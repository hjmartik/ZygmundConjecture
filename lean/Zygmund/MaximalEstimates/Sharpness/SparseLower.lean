module

public import Zygmund.MaximalEstimates.Sharpness.Selection
public import Zygmund.DyadicFamilies.EstimateImplications

/-!
# The sharp sparse exponential power in two parameters

Rey's simplex construction in two parameters: if
`∫_{sh(G)} exp(c h_G^α) ≤ C |sh(G)|` for all `1/2`-sparse antichains `G` of dyadic
rectangles, then `α ≤ 1`. The half-sparse family `F_N` selected from the simplex example has
all its members containing the common rectangle of volume `2^{-2 d₀ d₁ N}`, so
`∫_{sh(F_N)} exp(c h^α) ≥ 2^{-2 d₀ d₁ N} exp(c (#F_N)^α)`, while `|sh(F_N)| ≤ #F_N ≤ 2N + 1`
and `#F_N ≳ N`. The right side `C |sh(F_N)| ≤ C (2N + 1)` grows at most linearly in `N`. On the
left, `exp(c (#F_N)^α)` grows like `exp(c' N^α)`, while the loss `2^{-2 d₀ d₁ N}` from the measure
of the common rectangle is only exponential in `N`; for `α > 1` the left side wins.

In the language of the table of the estimates for the dyadic classes this is the exponential column of the
second row for `m = 2`: no exponential power `1/γ` with `γ < 1` holds uniformly for incomparable
families (`ReyTwoParameterExponentialLower`).
-/

open MeasureTheory BoxIntegral
open scoped ENNReal

@[expose] public section

namespace Zygmund.DyadicFamilies.HalfOpen.Witnesses

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily

noncomputable section

/-- **Rey's simplex sharpness, two parameters**. Fix
positive block dimensions and `α > 0`. If for some `c > 0` and `C` every finite incomparable
`1/2`-sparse family `G` of products of standard dyadic cubes satisfies
`∫_{sh(G)} exp(c h_G^α) ≤ C |sh(G)|`, then `α ≤ 1`. -/
def ReySimplexSharpness : Prop :=
  ∀ d : Fin 2 → ℕ, (∀ i, 0 < d i) → ∀ α c C : ℝ, 0 < α → 0 < c →
    (∀ G : Finset (Rectangle d),
      (∀ R ∈ G, ∀ i, ∃ k : ℤ, R i ∈ shiftedCubes (fun _ => 0) k) →
      Incomparable (G : Set (Rectangle d)) →
      SetSparse volume rectangleIco (1 / 2) (G : Set (Rectangle d)) →
      ∫⁻ x in setShadow rectangleIco (G : Set (Rectangle d)),
          exp (ENNReal.ofReal c * setOverlap rectangleIco (G : Set (Rectangle d)) x ^ α) ≤
        ENNReal.ofReal C * volume (setShadow rectangleIco (G : Set (Rectangle d)))) →
    α ≤ 1

end

end Zygmund.DyadicFamilies.HalfOpen.Witnesses

/-! ## Proofs -/

namespace Zygmund.DyadicFamilies.HalfOpen.Witnesses

open MeasureTheory Filter Topology
open Zygmund.RectangleGeometry Zygmund.DyadicFamilies Zygmund.DyadicFamilies.FixedFamily

noncomputable section

/-! ### Growth of `exp(a N^α)` -/

/-- For `a > 0` and `α > 1`, `exp(a N^α)` eventually exceeds `B (2N + 1) exp(L N)`: with
`x = N ≥ 1`, `a x^α = x · a x^{α-1}` and `a x^{α-1} → ∞`, while
`B (2x + 1) e^{L x} ≤ max(B, 1) e^{(L + 2) x}`. -/
theorem eventually_mul_exp_lt_exp_rpow {a α : ℝ} (ha : 0 < a) (hα : 1 < α) (B L : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      B * (2 * (N : ℝ) + 1) * Real.exp (L * N) < Real.exp (a * (N : ℝ) ^ α) := by
  set B' := max B 1 with hB'
  have hB'1 : 1 ≤ B' := le_max_right _ _
  have hB'0 : 0 < B' := by linarith
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (α - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop ((|L| + 3 + Real.log B') / a), eventually_ge_atTop 1]
    with N hN hN1
  set x : ℝ := (N : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hN1
  have hx0 : 0 < x := by linarith
  have hlogB : 0 ≤ Real.log B' := Real.log_nonneg hB'1
  -- `a x^α ≥ x (|L| + 3 + log B')`.
  have hpow : x ^ α = x * x ^ (α - 1) := by
    rw [← Real.rpow_one_add' hx0.le (by linarith)]
    ring_nf
  have hlow : x * (|L| + 3 + Real.log B') ≤ a * x ^ α := by
    rw [hpow]
    have := (div_le_iff₀ ha).1 hN
    nlinarith
  -- `B (2x + 1) e^{Lx} ≤ B' e^{(L + 2) x}`.
  have hlin : 2 * x + 1 ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x)
    linarith
  have hup : B * (2 * x + 1) * Real.exp (L * x) ≤ B' * Real.exp ((L + 2) * x) := by
    have hpos : 0 < (2 * x + 1) * Real.exp (L * x) := by positivity
    calc B * (2 * x + 1) * Real.exp (L * x) = B * ((2 * x + 1) * Real.exp (L * x)) := by ring
      _ ≤ B' * ((2 * x + 1) * Real.exp (L * x)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
      _ ≤ B' * (Real.exp (2 * x) * Real.exp (L * x)) := by gcongr
      _ = B' * Real.exp ((L + 2) * x) := by rw [← Real.exp_add]; ring_nf
  calc B * (2 * x + 1) * Real.exp (L * x) ≤ B' * Real.exp ((L + 2) * x) := hup
    _ = Real.exp (Real.log B' + (L + 2) * x) := by rw [Real.exp_add, Real.exp_log hB'0]
    _ < Real.exp (a * x ^ α) := by
        rw [Real.exp_lt_exp]
        have hL : L * x ≤ |L| * x := mul_le_mul_of_nonneg_right (le_abs_self L) hx0.le
        nlinarith

/-! ### The exponential integral on the common rectangle -/

/-- The exponential on `[0, ∞]` agrees with the real exponential at finite nonnegative values. -/
theorem exp_ofReal_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    Zygmund.RectangleGeometry.exp (ENNReal.ofReal t) = ENNReal.ofReal (Real.exp t) := by
  rw [Zygmund.RectangleGeometry.exp, EReal.coe_ennreal_ofReal, max_eq_left ht, EReal.exp_coe]

/-- If every member of a finite family `G` contains the half-open rectangle `S`, the overlap
equals `#G` on `S`, so `∫_{sh(G)} exp(c h_G^α) ≥ |S| exp(c (#G)^α)` when `G` is nonempty. -/
theorem volume_mul_exp_le_setLIntegral {m : ℕ} {d : Fin m → ℕ} {G : Finset (Rectangle d)}
    (hG : G.Nonempty) {S : Rectangle d} (hS : ∀ R ∈ G, rectangleIco S ⊆ rectangleIco R)
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    volume (rectangleIco S) * ENNReal.ofReal (Real.exp (c * (G.card : ℝ) ^ α)) ≤
      ∫⁻ x in setShadow rectangleIco (G : Set (Rectangle d)),
        exp (ENNReal.ofReal c * setOverlap rectangleIco (G : Set (Rectangle d)) x ^ α) := by
  have hval : ∀ x ∈ rectangleIco S,
      exp (ENNReal.ofReal c * setOverlap rectangleIco (G : Set (Rectangle d)) x ^ α) =
        ENNReal.ofReal (Real.exp (c * (G.card : ℝ) ^ α)) := by
    intro x hx
    have hov : setOverlap rectangleIco (G : Set (Rectangle d)) x = G.card := by
      rw [setOverlap_coe_finset]
      rw [Finset.sum_congr rfl fun R hR => Set.indicator_of_mem (hS R hR hx) _]
      simp
    rw [hov, ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hα.le,
      ← ENNReal.ofReal_mul hc.le, exp_ofReal_of_nonneg (by positivity)]
  obtain ⟨R₀, hR₀⟩ := hG
  have hsub : rectangleIco S ⊆ setShadow rectangleIco (G : Set (Rectangle d)) := by
    rw [setShadow_finset]
    exact (hS R₀ hR₀).trans (Set.subset_biUnion_of_mem (u := fun R => rectangleIco R) hR₀)
  calc volume (rectangleIco S) * ENNReal.ofReal (Real.exp (c * (G.card : ℝ) ^ α))
      = ∫⁻ _ in rectangleIco S, ENNReal.ofReal (Real.exp (c * (G.card : ℝ) ^ α)) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ x in rectangleIco S,
        exp (ENNReal.ofReal c * setOverlap rectangleIco (G : Set (Rectangle d)) x ^ α) :=
        setLIntegral_mono' (measurableSet_rectangleIco S) fun x hx => (hval x hx).ge
    _ ≤ _ := lintegral_mono_set hsub

/-! ### Rey's simplex sharpness -/

/-- **Rey's simplex sharpness, two parameters**. Suppose the
estimate holds with some `α > 1`. Test it on the half-sparse family `F_N ⊆ E_N`
(`reyHalfSparseWitness`). All members of `F_N` contain the common rectangle `S_N` of volume
`2^{-2 d₀ d₁ N}` (`reySimplexWitness`), and `#F_N ≥ c₀ (2N + 1)`, so
`2^{-2 d₀ d₁ N} exp(c (c₀ N)^α) ≤ ∫_{sh F_N} exp(c h^α) ≤ C |sh F_N| ≤ C (2N + 1)`. The left side
outgrows the right side (`eventually_mul_exp_lt_exp_rpow`). -/
theorem reySimplexSharpness : ReySimplexSharpness := by
  intro d hd α c C hα hc hG
  by_contra hα1
  push Not at hα1
  obtain ⟨c₀, K, hc₀, hW⟩ := reyHalfSparseWitness d hd
  set B : ℝ := max C 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  set L : ℝ := 2 * (d 0 : ℝ) * d 1 * Real.log 2 with hL
  obtain ⟨N, hN⟩ := (eventually_mul_exp_lt_exp_rpow (a := c * c₀ ^ α)
    (by positivity) hα1 B L).exists
  obtain ⟨F, hFE, hFsp, hFinc, hFcommon, -, hFcard, hFsh⟩ := hW N
  obtain ⟨hmem, -, -, -, -, -, hSvol⟩ := reySimplexWitness d hd N
  have hFcard0 : (0 : ℝ) < F.card :=
    lt_of_lt_of_le (by positivity) hFcard
  have hFne : F.Nonempty := Finset.card_pos.1 (by exact_mod_cast hFcard0)
  -- The estimate applied to `F_N`.
  have hest := hG F (fun R hR => hmem R (hFE hR)) hFinc hFsp
  have hlow := volume_mul_exp_le_setLIntegral hFne (hFcommon) hα hc
  have hchain : volume (rectangleIco (reyCommonRectangle d N)) *
      ENNReal.ofReal (Real.exp (c * (F.card : ℝ) ^ α)) ≤
        ENNReal.ofReal (B * (2 * N + 1)) := by
    refine hlow.trans (hest.trans ?_)
    calc ENNReal.ofReal C * volume (setShadow rectangleIco (F : Set (Rectangle d)))
        ≤ ENNReal.ofReal B * (F.card : ℝ≥0∞) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hFsh
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (2 * N + 1) := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          refine ENNReal.ofReal_le_ofReal ?_
          have := (reySimplexWitness d hd N).2.2.2.1
          have hle := Finset.card_le_card hFE
          rw [this] at hle
          exact_mod_cast hle
      _ = ENNReal.ofReal (B * (2 * N + 1)) := (ENNReal.ofReal_mul (by linarith)).symm
  rw [hSvol, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
  -- `exp(c (#F)^α) ≤ B (2N + 1) 2^{2 d₀ d₁ N} = B (2N + 1) e^{L N}`.
  have hpow2 : (2 : ℝ) ^ (-(2 * (d 0 : ℤ) * d 1 * N)) * Real.exp (L * N) = 1 := by
    have hk : Real.exp (L * N) = (2 : ℝ) ^ (2 * (d 0 : ℤ) * d 1 * N) := by
      rw [hL, show 2 * (d 0 : ℝ) * d 1 * Real.log 2 * N =
          ((2 * d 0 * d 1 * N : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [show (2 * (d 0 : ℤ) * d 1 * N) = ((2 * d 0 * d 1 * N : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast]
    rw [hk, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  have hexp_le : Real.exp (c * (F.card : ℝ) ^ α) ≤ B * (2 * N + 1) * Real.exp (L * N) := by
    have hEpos : 0 < Real.exp (L * N) := Real.exp_pos _
    calc Real.exp (c * (F.card : ℝ) ^ α)
        = (2 : ℝ) ^ (-(2 * (d 0 : ℤ) * d 1 * N)) * Real.exp (c * (F.card : ℝ) ^ α) *
            Real.exp (L * N) := by
          rw [mul_comm ((2 : ℝ) ^ _), mul_assoc, hpow2, mul_one]
      _ ≤ B * (2 * N + 1) * Real.exp (L * N) := by gcongr
  -- `exp(c (c₀ N)^α) ≤ exp(c (#F)^α)`.
  have hgrow : Real.exp (c * c₀ ^ α * (N : ℝ) ^ α) ≤ Real.exp (c * (F.card : ℝ) ^ α) := by
    rw [Real.exp_le_exp, mul_assoc, ← Real.mul_rpow hc₀.le (Nat.cast_nonneg _)]
    gcongr
    calc c₀ * (N : ℝ) ≤ c₀ * (2 * N + 1) := by gcongr; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      _ ≤ F.card := hFcard
  linarith [hN]

/-! ### The table entry -/

/-- The cubes of the standard half-open grid are the cubes `2^k ([0,1)ⁿ + z)` of the zero-shift
grid `shiftedCubes (fun _ => 0) k`. -/
theorem standardHalfOpenGrid_cubes (n : ℕ) (k : ℤ) :
    (_root_.Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid n).cubes k = shiftedCubes (fun _ => 0) k :=
  rfl

/-- **The exponential column of the second row for `m = 2`** (`ReyTwoParameterExponentialLower`).
A uniform exponential estimate with power `1/γ`, `0 < γ < 1`, for incomparable families applies
in the standard half-open grid to every finite incomparable `1/2`-sparse family of products of
standard dyadic cubes, which Rey's simplex sharpness (`reySimplexSharpness`) excludes since
`1/γ > 1`. -/
theorem reyTwoParameterExponentialLower : ReyTwoParameterExponentialLower := by
  rintro d hd γ hγ0 hγ1 ⟨c, K, hc, hK⟩
  have h1 : 1 < 1 / γ := by rw [lt_one_div (by norm_num) hγ0, div_one]; exact hγ1
  refine absurd (reySimplexSharpness d hd (1 / γ) c K (by positivity) hc ?_) (not_le.2 h1)
  intro G hGmem hGinc hGsp
  have hsub : (G : Set (Rectangle d)) ⊆
      halfOpenGridRectangles fun i => _root_.Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid (d i) := by
    intro R hR i
    obtain ⟨k, hk⟩ := hGmem R hR i
    exact ⟨k, by rw [standardHalfOpenGrid_cubes]; exact hk⟩
  exact hK (fun i => _root_.Zygmund.DyadicFamilies.EstimateImplications.standardHalfOpenGrid (d i)) _ hsub hGinc _ le_rfl G.finite_toSet hGsp

end

end Zygmund.DyadicFamilies.HalfOpen.Witnesses
