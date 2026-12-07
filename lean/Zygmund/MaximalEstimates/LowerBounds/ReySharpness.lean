module

public import Zygmund.DyadicFamilies.Estimates.GraphAndSoriaStatements
public import Zygmund.FixedFamily.Definitions
import Zygmund.MaximalEstimates.LowerBounds.ReySimplex
import Zygmund.MaximalEstimates.Sharpness.SparseLower

open MeasureTheory
open scoped ENNReal
open Zygmund.RectangleGeometry Zygmund.DyadicFamilies Zygmund.DyadicFamilies.FixedFamily
open Zygmund.DyadicFamilies.HalfOpen

namespace Zygmund.Sharpness

/-- Rey's simplex forces both powers on incomparable families. -/
public theorem reySharpnessViaSimplex {m : ℕ} (d : Fin m → ℕ) (hm : 2 ≤ m)
    (hd : ∀ i, 0 < d i) :
    (∀ β C : ℝ, β < (m : ℝ) - 1 →
      ¬ ∀ G ⊆ gridRectangles (standardGrid d), Incomparable G → ∀ p : ℝ, 1 < p →
        StrongBound volume rectangleIco G p (C * (p / (p - 1)) ^ β)) ∧
    (∀ γ c C : ℝ, 0 < γ → γ < (m : ℝ) - 1 → 0 < c →
      ¬ ∀ G ⊆ gridRectangles (standardGrid d), Incomparable G →
        SetSparse volume rectangleIco (1 / 2) G →
          (∫⁻ x in setShadow rectangleIco G,
            exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (1 / γ))) ≤
            ENNReal.ofReal C * volume (setShadow rectangleIco G)) := by
  classical
  -- Write `m = n + 1`, so that the simplex has `n = m - 1` free exponents.
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have hmn : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hmn]
  -- Rey's volume-one simplex: for each `J ≥ 1` a half-sparse selection `F` with
  -- `#F ≳ J^n`, `|sh(F)| ≲ J^n`, all of whose members contain the box `smallBlock d J`
  -- of measure `2^{-A J}`, `A = (n + 1) lcm(d)`.
  obtain ⟨c₀, C₀, hc₀, hC₀, hsel⟩ := Zygmund.Sharpness.reySimplexSelection hn d hd
  obtain ⟨A, hA⟩ : ∃ A : ℕ,
      A = (n + 1) * Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.lcmDims d := ⟨_, rfl⟩
  -- The simplex boxes are volume-one rectangles of the standard grid, hence an incomparable
  -- family of `standardGrid d` (incomparability for the `(lower, upper]` boxes).
  have hfam : ∀ (J : ℕ) (F : Finset (Rectangle d)),
      (∀ R ∈ F, ∃ a : Zygmund.Sharpness.reySimplexIndices n J,
        R = Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.volumeOneBlockBox d J a.1) →
      (F : Set (Rectangle d)) ⊆
          Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.volumeOneDyadic d ∧
        (F : Set (Rectangle d)) ⊆ gridRectangles (standardGrid d) ∧
        Incomparable (F : Set (Rectangle d)) := by
    intro J F hF
    have hV : (F : Set (Rectangle d)) ⊆
        Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.volumeOneDyadic d := by
      intro R hR
      obtain ⟨a, rfl⟩ := hF R hR
      exact Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.volumeOneBlockBox_mem_volumeOneDyadic
        d hd a.2
    refine ⟨hV, fun R hR => (hV hR).1, fun R hR S hS => ?_⟩
    exact Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.incomparable_volumeOneDyadic d hd
      R (hV hR) S (hV hS)
  -- `2^{-A J} e^{(A log 2) J} = 1`.
  have hpow2 : ∀ J : ℕ, (2 : ℝ) ^ (-((A * J : ℕ) : ℤ)) * Real.exp ((A : ℝ) * Real.log 2 * J) = 1 := by
    intro J
    have hk : Real.exp ((A : ℝ) * Real.log 2 * J) = (2 : ℝ) ^ ((A * J : ℕ) : ℤ) := by
      rw [show (A : ℝ) * Real.log 2 * J = ((A * J : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num), zpow_natCast]
    rw [hk, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  have hBmeas : ∀ J : ℕ,
      MeasurableSet (Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J) := by
    intro J
    unfold Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
  refine ⟨?_, ?_⟩
  · -- Strong power: test the maximal operator of the selection `F` on the indicator of the
    -- common box `B = smallBlock d J`. The members of `F` have volume one and contain `B`, so
    -- `M_F 1_B ≥ |B|` on `sh(F)`, and `|sh(F)| ≥ #F / 2 ≳ J^n` by sparseness. At
    -- `p = 1 + 1/J`, where `p' = J + 1`, the bound `C (p')^β` gives `J^n ≲ (J + 1)^β`.
    intro β C hβ H
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hβn : max β 0 < (n : ℝ) := max_lt hβ (by linarith)
    have hC1 : 0 < max C 1 := lt_max_of_lt_right one_pos
    have hlim : Filter.Tendsto (fun J : ℕ => (J : ℝ) ^ ((n : ℝ) - max β 0))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
    obtain ⟨J, hJbig, hJ1⟩ := ((hlim.eventually_gt_atTop
      (Real.exp (|Real.log (c₀ / 2)| + n) * max C 1 * 2 ^ max β 0 /
        (c₀ / 2 * (2 : ℝ) ^ (-(A : ℝ))))).and (Filter.eventually_ge_atTop 1)).exists
    obtain ⟨F, hFmem, hFsp, hFcard, -, -, hBvol⟩ := hsel J hJ1
    rw [← hA] at hBvol
    obtain ⟨hFV, hFgrid, hFinc⟩ := hfam J F hFmem
    have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have hJpos : (0 : ℝ) < J := by linarith
    obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = 1 + 1 / (J : ℝ) := ⟨_, rfl⟩
    obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 1 / ((J : ℝ) + 1) := ⟨_, rfl⟩
    obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = (2 : ℝ) ^ (-((A * J : ℕ) : ℤ)) := ⟨_, rfl⟩
    obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = c₀ * (J : ℝ) ^ n * (1 / 2) := ⟨_, rfl⟩
    rw [← hbdef] at hBvol
    have hp1 : 1 < p := by
      rw [hpdef]
      have : 0 < 1 / (J : ℝ) := by positivity
      linarith
    have hp0 : 0 < p := by linarith
    have hs0 : 0 < s := by rw [hsdef]; positivity
    have hb0 : 0 < b := by rw [hbdef]; exact zpow_pos two_pos _
    have hx0 : 0 < x := by rw [hxdef]; positivity
    have hp' : p / (p - 1) = (J : ℝ) + 1 := by
      rw [hpdef]
      field_simp
      ring
    have h1p : 1 / p = 1 - s := by
      rw [hpdef, hsdef]
      field_simp
      ring
    have h1p0 : 0 ≤ 1 / p := (one_div_pos.2 hp0).le
    -- Every simplex box contains the common box `B`.
    have hBR : ∀ R ∈ F, Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J ⊆
        rectangleIco R := by
      intro R hR
      obtain ⟨a, rfl⟩ := hFmem R hR
      rw [Zygmund.DyadicFamilies.Signed.rectangleIco_eq_univ_pi]
      refine Set.pi_mono fun k _ => Set.Ico_subset_Ico_right ?_
      refine (zpow_le_zpow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).2 ?_
      unfold Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.blockSideExp
      push_cast
      have h0 : (0 : ℤ) ≤
          (Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.blockStep d
            (finSigmaFinEquiv.symm k).1 : ℤ) * (a.1 (finSigmaFinEquiv.symm k).1 : ℤ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    have hRvol : ∀ R ∈ F, volume (rectangleIco R) = 1 := fun R hR => (hFV hR).2
    have hBm := hBmeas J
    -- The average of `1_B` over each member of `F` is `|B|`.
    have hint : ∀ R ∈ F, ∫⁻ y in rectangleIco R,
        ENNReal.ofReal |(Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J).indicator
          (fun _ => (1 : ℝ)) y| =
        volume (Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J) := by
      intro R hR
      have hfun : (fun y => ENNReal.ofReal
          |(Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J).indicator
            (fun _ => (1 : ℝ)) y|) =
          (Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J).indicator
            (fun _ => (1 : ℝ≥0∞)) := by
        funext y
        by_cases hy : y ∈ Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J
        · simp [hy]
        · simp [hy]
      rw [hfun, lintegral_indicator_const hBm, Measure.restrict_apply hBm,
        Set.inter_eq_left.2 (hBR R hR), one_mul]
    -- `|B| 1_{sh(F)} ≤ M_F 1_B` pointwise.
    have hpt : ∀ y, ‖(setShadow rectangleIco (F : Set (Rectangle d))).indicator (fun _ => b) y‖ₑ ≤
        ‖Zygmund.Endpoint.Specification.setAverageMaximal volume rectangleIco
          (F : Set (Rectangle d))
          ((Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J).indicator
            fun _ => (1 : ℝ)) y‖ₑ := by
      intro y
      rw [eNorm_eq_self]
      by_cases hy : y ∈ setShadow rectangleIco (F : Set (Rectangle d))
      · rw [Set.indicator_of_mem hy, Real.eNorm_eq_ofReal hb0.le]
        rw [Zygmund.DyadicFamilies.HalfOpen.Witnesses.setShadow_finset] at hy
        obtain ⟨R, hR, hyR⟩ := Set.mem_iUnion₂.1 hy
        calc ENNReal.ofReal b
            = volume (Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J) :=
              hBvol.symm
          _ = (∫⁻ z in rectangleIco R, ENNReal.ofReal
                |(Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J).indicator
                  (fun _ => (1 : ℝ)) z|) / volume (rectangleIco R) := by
              rw [hint R hR, hRvol R hR, div_one]
          _ ≤ _ := by
              unfold Zygmund.Endpoint.Specification.setAverageMaximal
              exact le_iSup₂_of_le R (Finset.mem_coe.2 hR) (le_iSup_of_le hyR le_rfl)
      · rw [Set.indicator_of_notMem hy, eNorm_zero]
        exact zero_le
    have hshm : MeasurableSet (setShadow rectangleIco (F : Set (Rectangle d))) := by
      rw [Zygmund.DyadicFamilies.HalfOpen.Witnesses.setShadow_finset]
      exact Finset.measurableSet_biUnion F fun R _ =>
        Zygmund.DyadicFamilies.FixedFamily.measurableSet_rectangleIco R
    have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
    have hnormf : eLpNorm ((Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J).indicator
        fun _ => (1 : ℝ)) (ENNReal.ofReal p) volume = ENNReal.ofReal b ^ (1 / p) := by
      rw [eLpNorm_indicator_const hBm.nullMeasurableSet hpne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp0.le, Real.eNorm_eq_ofReal_abs, abs_one, ENNReal.ofReal_one,
        one_mul, hBvol]
    have hnormg : eLpNorm ((setShadow rectangleIco (F : Set (Rectangle d))).indicator fun _ => b)
        (ENNReal.ofReal p) volume =
        ENNReal.ofReal b * volume (setShadow rectangleIco (F : Set (Rectangle d))) ^ (1 / p) := by
      rw [eLpNorm_indicator_const hshm.nullMeasurableSet hpne ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp0.le, Real.eNorm_eq_ofReal_abs, abs_of_pos hb0]
    -- The strong bound at `p`.
    have hstrong := H F hFgrid hFinc p hp1
      ((Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J).indicator fun _ => (1 : ℝ))
      (measurable_const.indicator hBm).aemeasurable
    have hmain : ENNReal.ofReal b * volume (setShadow rectangleIco (F : Set (Rectangle d))) ^ (1 / p) ≤
        ENNReal.ofReal (C * (p / (p - 1)) ^ β) * ENNReal.ofReal b ^ (1 / p) := by
      rw [← hnormg, ← hnormf]
      exact (eLpNorm_mono_eNorm (measurable_const.indicator hshm).aestronglyMeasurable hpt).trans
        hstrong
    -- Sparseness: `|sh(F)| ≥ #F / 2 ≥ x`.
    have hShadow : ENNReal.ofReal x ≤ volume (setShadow rectangleIco (F : Set (Rectangle d))) := by
      refine le_trans ?_ (Zygmund.DyadicFamilies.HalfOpen.Witnesses.card_mul_le_volume_setShadow
        (c := ENNReal.ofReal (1 / 2)) hFsp fun R hR => le_of_eq (by rw [hRvol R hR, mul_one]))
      rw [hxdef, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hFcard) le_rfl
    have hK : ENNReal.ofReal (C * (p / (p - 1)) ^ β) ≤
        ENNReal.ofReal (max C 1 * ((J : ℝ) + 1) ^ max β 0) := by
      apply ENNReal.ofReal_le_ofReal
      rw [hp']
      have h1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by linarith
      calc C * ((J : ℝ) + 1) ^ β ≤ max C 1 * ((J : ℝ) + 1) ^ β :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max C 1 * ((J : ℝ) + 1) ^ max β 0 :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left _ _)) hC1.le
    -- In real numbers: `b x^{1/p} ≤ K' b^{1/p}` with `K' = max C 1 (J + 1)^{max β 0}`.
    have hreal : b * x ^ (1 / p) ≤ max C 1 * ((J : ℝ) + 1) ^ max β 0 * b ^ (1 / p) := by
      have h := (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hShadow h1p0)).trans
        (hmain.trans (mul_le_mul' hK le_rfl))
      rw [ENNReal.ofReal_rpow_of_nonneg hx0.le h1p0, ENNReal.ofReal_rpow_of_nonneg hb0.le h1p0,
        ← ENNReal.ofReal_mul hb0.le, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
      exact h
    -- With `1/p = 1 - s`: `b^s x ≤ K' x^s`.
    rw [h1p, Real.rpow_sub hx0, Real.rpow_sub hb0, Real.rpow_one, Real.rpow_one] at hreal
    have hxs0 : 0 < x ^ s := Real.rpow_pos_of_pos hx0 s
    have hbs0 : 0 < b ^ s := Real.rpow_pos_of_pos hb0 s
    have hkey : b ^ s * x ≤ max C 1 * ((J : ℝ) + 1) ^ max β 0 * x ^ s := by
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hxs0 hbs0] at hreal
      have h2 : b * (b ^ s * x) ≤ b * (max C 1 * ((J : ℝ) + 1) ^ max β 0 * x ^ s) := by
        linarith
      exact le_of_mul_le_mul_left h2 hb0
    -- `b^s = 2^{-A J/(J+1)} ≥ 2^{-A}`.
    have hbs : (2 : ℝ) ^ (-(A : ℝ)) ≤ b ^ s := by
      have hb' : b = (2 : ℝ) ^ (-((A : ℝ) * J)) := by
        rw [hbdef, ← Real.rpow_intCast]
        congr 1
        push_cast
        ring
      rw [hb', ← Real.rpow_mul (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hAJ : (A : ℝ) * J * s ≤ A := by
        rw [hsdef, mul_one_div, div_le_iff₀ (by linarith)]
        nlinarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
      linarith
    -- `x^s ≤ exp(|log(c₀/2)| + n)`, since `log x ≤ |log(c₀/2)| + n J` and `J s ≤ 1`.
    have hxsE : x ^ s ≤ Real.exp (|Real.log (c₀ / 2)| + n) := by
      rw [Real.rpow_def_of_pos hx0]
      apply Real.exp_le_exp.2
      have hlogx : Real.log x = Real.log (c₀ / 2) + n * Real.log J := by
        rw [hxdef, show c₀ * (J : ℝ) ^ n * (1 / 2) = c₀ / 2 * (J : ℝ) ^ n by ring,
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hlogJ : Real.log J ≤ J := (Real.log_le_sub_one_of_pos hJpos).trans (by linarith)
      have hJs : (J : ℝ) * s ≤ 1 := by
        rw [hsdef, mul_one_div, div_le_one (by linarith)]
        linarith
      have hs1 : s ≤ 1 := by
        rw [hsdef, div_le_one (by linarith)]
        linarith
      have hab : Real.log (c₀ / 2) ≤ |Real.log (c₀ / 2)| := le_abs_self _
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have habs0 : 0 ≤ |Real.log (c₀ / 2)| := abs_nonneg _
      rw [hlogx]
      have e1 : (Real.log (c₀ / 2) + n * Real.log J) * s ≤ (|Real.log (c₀ / 2)| + n * J) * s := by
        apply mul_le_mul_of_nonneg_right _ hs0.le
        nlinarith
      have e2 : (|Real.log (c₀ / 2)| + n * J) * s ≤ |Real.log (c₀ / 2)| + n := by
        nlinarith
      linarith
    -- Collect the bounds: `(c₀/2) 2^{-A} J^n ≤ e^{|log(c₀/2)| + n} max(C,1) 2^β' J^β'`.
    have hJ1' : (J : ℝ) + 1 ≤ 2 * J := by linarith
    have hpowJ : ((J : ℝ) + 1) ^ max β 0 ≤ 2 ^ max β 0 * (J : ℝ) ^ max β 0 := by
      rw [← Real.mul_rpow (by norm_num) hJpos.le]
      exact Real.rpow_le_rpow (by linarith) hJ1' (le_max_right _ _)
    have hsplit : (J : ℝ) ^ n = (J : ℝ) ^ max β 0 * (J : ℝ) ^ ((n : ℝ) - max β 0) := by
      rw [← Real.rpow_add hJpos, ← Real.rpow_natCast]
      congr 1
      ring
    have hJb0 : 0 < (J : ℝ) ^ max β 0 := Real.rpow_pos_of_pos hJpos _
    have hE0 : 0 < Real.exp (|Real.log (c₀ / 2)| + n) := Real.exp_pos _
    have e1 : x * (2 : ℝ) ^ (-(A : ℝ)) ≤ x * b ^ s := mul_le_mul_of_nonneg_left hbs hx0.le
    have e2 : max C 1 * ((J : ℝ) + 1) ^ max β 0 * x ^ s ≤
        max C 1 * (2 ^ max β 0 * (J : ℝ) ^ max β 0) * Real.exp (|Real.log (c₀ / 2)| + n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpowJ hC1.le) hxsE hxs0.le (by positivity)
    have e0 : x * (2 : ℝ) ^ (-(A : ℝ)) = c₀ / 2 * (2 : ℝ) ^ (-(A : ℝ)) *
        ((J : ℝ) ^ max β 0 * (J : ℝ) ^ ((n : ℝ) - max β 0)) := by
      rw [hxdef, hsplit]
      ring
    have h2A : 0 < c₀ / 2 * (2 : ℝ) ^ (-(A : ℝ)) := by positivity
    rw [div_lt_iff₀ h2A] at hJbig
    have hbig := mul_lt_mul_of_pos_right hJbig hJb0
    linarith [e0, e1, e2, hkey, hbig]
  · -- Overlap power: on the common box the overlap is `#F ≳ J^n`, so the left side is at
    -- least `2^{-A J} exp(c (c₀ J^n)^{1/γ})`, while the right side is `≲ J^n`.
    intro γ c C hγ hγn hc H
    have hα : 0 < 1 / γ := by positivity
    have hnα : 1 < (n : ℝ) * (1 / γ) := by
      rw [mul_one_div, one_lt_div hγ]
      exact hγn
    have hB0 : 0 < max C 1 * C₀ := mul_pos (lt_max_of_lt_right one_pos) hC₀
    obtain ⟨J, hJ, hJ1⟩ := ((Zygmund.DyadicFamilies.HalfOpen.Witnesses.eventually_mul_exp_lt_exp_rpow
      (a := c * c₀ ^ (1 / γ)) (by positivity) hnα (max C 1 * C₀)
      ((A : ℝ) * Real.log 2 + n)).and (Filter.eventually_ge_atTop 1)).exists
    obtain ⟨F, hFmem, hFsp, hFcard, hFsh, hFov, hBvol⟩ := hsel J hJ1
    rw [← hA] at hBvol
    obtain ⟨-, hFgrid, hFinc⟩ := hfam J F hFmem
    have hest := H F hFgrid hFinc hFsp
    have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have hcard0 : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) hFcard
    -- The common box lies in the shadow, since the overlap is `#F > 0` there.
    have hBsub : Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J ⊆
        setShadow rectangleIco (F : Set (Rectangle d)) := by
      intro x hx
      by_contra hxs
      have h0 : setOverlap rectangleIco (F : Set (Rectangle d)) x = 0 := by
        unfold setOverlap
        refine tsum_eq_zero_iff.2 fun R => Set.indicator_of_notMem (fun hR => hxs ?_) _
        exact Set.mem_iUnion.2 ⟨R, hR⟩
      rw [hFov x hx] at h0
      exact hcard0.ne' (by exact_mod_cast h0)
    have hlow : volume (Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J) *
        ENNReal.ofReal (Real.exp (c * (F.card : ℝ) ^ (1 / γ))) ≤
        ∫⁻ x in setShadow rectangleIco (F : Set (Rectangle d)),
          exp (ENNReal.ofReal c * setOverlap rectangleIco (F : Set (Rectangle d)) x ^ (1 / γ)) := by
      calc volume (Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J) *
            ENNReal.ofReal (Real.exp (c * (F.card : ℝ) ^ (1 / γ)))
          = ∫⁻ _ in Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J,
              ENNReal.ofReal (Real.exp (c * (F.card : ℝ) ^ (1 / γ))) := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ x in Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J,
              exp (ENNReal.ofReal c *
                setOverlap rectangleIco (F : Set (Rectangle d)) x ^ (1 / γ)) := by
            refine setLIntegral_mono' (hBmeas J) fun x hx => ?_
            rw [hFov x hx, ← ENNReal.ofReal_natCast,
              ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hα.le,
              ← ENNReal.ofReal_mul hc.le,
              Zygmund.DyadicFamilies.HalfOpen.Witnesses.exp_ofReal_of_nonneg (by positivity)]
        _ ≤ _ := lintegral_mono_set hBsub
    have hup : ENNReal.ofReal C * volume (setShadow rectangleIco (F : Set (Rectangle d))) ≤
        ENNReal.ofReal (max C 1 * C₀ * (J : ℝ) ^ n) := by
      calc ENNReal.ofReal C * volume (setShadow rectangleIco (F : Set (Rectangle d)))
          ≤ ENNReal.ofReal (max C 1) * ENNReal.ofReal (C₀ * (J : ℝ) ^ n) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hFsh
        _ = ENNReal.ofReal (max C 1 * C₀ * (J : ℝ) ^ n) := by
            rw [← ENNReal.ofReal_mul (zero_le_one.trans (le_max_right _ _)), mul_assoc]
    have hchain := hlow.trans (hest.trans hup)
    rw [hBvol, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
    -- `exp(c (#F)^{1/γ}) ≤ B J^n e^{(A log 2) J}`.
    have hexp_le : Real.exp (c * (F.card : ℝ) ^ (1 / γ)) ≤
        max C 1 * C₀ * (J : ℝ) ^ n * Real.exp ((A : ℝ) * Real.log 2 * J) := by
      calc Real.exp (c * (F.card : ℝ) ^ (1 / γ))
          = (2 : ℝ) ^ (-((A * J : ℕ) : ℤ)) * Real.exp (c * (F.card : ℝ) ^ (1 / γ)) *
              Real.exp ((A : ℝ) * Real.log 2 * J) := by
            rw [mul_comm ((2 : ℝ) ^ _), mul_assoc, hpow2 J, mul_one]
        _ ≤ _ := by gcongr
    -- `J^n ≤ (2J + 1) e^{n J}`.
    have hJn : (J : ℝ) ^ n ≤ (2 * (J : ℝ) + 1) * Real.exp ((n : ℝ) * J) := by
      have h1 : (J : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp (J : ℝ)]
      calc (J : ℝ) ^ n ≤ Real.exp J ^ n := pow_le_pow_left₀ (by positivity) h1 n
        _ = Real.exp ((n : ℝ) * J) := by rw [← Real.exp_nat_mul]
        _ ≤ (2 * (J : ℝ) + 1) * Real.exp ((n : ℝ) * J) :=
            le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
    have h3 : max C 1 * C₀ * (J : ℝ) ^ n * Real.exp ((A : ℝ) * Real.log 2 * J) ≤
        max C 1 * C₀ * (2 * (J : ℝ) + 1) * Real.exp (((A : ℝ) * Real.log 2 + n) * J) := by
      calc max C 1 * C₀ * (J : ℝ) ^ n * Real.exp ((A : ℝ) * Real.log 2 * J)
          ≤ max C 1 * C₀ * ((2 * (J : ℝ) + 1) * Real.exp ((n : ℝ) * J)) *
              Real.exp ((A : ℝ) * Real.log 2 * J) := by gcongr
        _ = max C 1 * C₀ * (2 * (J : ℝ) + 1) * Real.exp (((A : ℝ) * Real.log 2 + n) * J) := by
            rw [show ((A : ℝ) * Real.log 2 + n) * J = (n : ℝ) * J + (A : ℝ) * Real.log 2 * J by
              ring, Real.exp_add]
            ring
    -- `c c₀^{1/γ} J^{n/γ} ≤ c (#F)^{1/γ}`.
    have hgrow : c * c₀ ^ (1 / γ) * (J : ℝ) ^ ((n : ℝ) * (1 / γ)) ≤ c * (F.card : ℝ) ^ (1 / γ) := by
      rw [mul_assoc, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast,
        ← Real.mul_rpow hc₀.le (by positivity)]
      gcongr
    have hcontra := (Real.exp_le_exp.2 hgrow).trans (hexp_le.trans h3)
    linarith

end Zygmund.Sharpness
