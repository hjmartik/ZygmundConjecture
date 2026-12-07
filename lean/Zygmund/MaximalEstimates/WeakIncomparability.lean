module

public import Zygmund.Specification.Main.ZygmundAndRey
import Zygmund.MaximalEstimates.LowerBounds.ReySharpness
import Zygmund.MaximalEstimates.Sharpness.SparseLower
import Zygmund.FixedFamily.HalfOpen.SparseMoments
import Zygmund.MaximalEstimates.LowerBounds.ReySimplex
import Zygmund.FixedFamily.Forward
import Mathlib.Tactic
import Zygmund.Counting.Principle
import Zygmund.DependentSides.Dyadic.SignedEstimates

namespace Zygmund.Proofs.FamilyEstimates

open Zygmund.Specification MeasureTheory Filter
open scoped BigOperators Classical ENNReal

/-- The two finite-family sharpness tests in Rey’s conjecture. -/
public theorem finiteReySharpness :
    (∀ m : ℕ, 2 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ β B : ℝ, 0 ≤ β → 0 < B →
      (∀ G ⊆ standardDyadicRectangles d, G.Finite → Incomparable G →
        StrongEstimate volume rectangleIco G β B) → (m : ℝ) - 1 ≤ β) ∧
    (∀ m : ℕ, 2 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
    ∀ ξ c C : ℝ, 0 < ξ → 0 < c → 0 < C →
      (∀ G ⊆ standardDyadicRectangles d, G.Finite → Incomparable G →
        SetSparse volume rectangleIco (1 / 2) G → OverlapExponentialBound G ξ c C) →
      ξ ≤ 1 / ((m : ℝ) - 1)) := by
  -- First prove the overlap-exponent sharpness clause directly from the finite
  -- half-sparse volume-one simplex families of `reySimplexSelection`.
  have hoverlap :
      ∀ m : ℕ, 2 ≤ m → ∀ d : Fin m → ℕ, (∀ i, 0 < d i) →
      ∀ ξ c C : ℝ, 0 < ξ → 0 < c → 0 < C →
        (∀ G ⊆ standardDyadicRectangles d, G.Finite → Incomparable G →
          SetSparse volume rectangleIco (1 / 2) G → OverlapExponentialBound G ξ c C) →
        ξ ≤ 1 / ((m : ℝ) - 1) := by
    intro m hm d hd ξ c C hξ hc hC H
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn : 1 ≤ n := by omega
    have hmn : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
    rw [hmn]
    by_contra hξle
    have hξgt : 1 / (n : ℝ) < ξ := lt_of_not_ge hξle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnξ : 1 < (n : ℝ) * ξ := by
      have h := mul_lt_mul_of_pos_left hξgt hn_pos
      rwa [mul_one_div_cancel hn_pos.ne'] at h
    -- The arbitrary-block-dimension simplex selection: for each J ≥ 1, a finite
    -- 1/2-sparse incomparable subfamily F of volume-one standard dyadic rectangles
    -- with #F ≳ J^n, |sh(F)| ≲ J^n, and all members containing smallBlock d J of
    -- volume 2^{-A J}, A = (n + 1) lcm(d).
    obtain ⟨c₀, C₀, hc₀, hC₀, hsel⟩ := Zygmund.Sharpness.reySimplexSelection hn d hd
    obtain ⟨A, hA⟩ : ∃ A : ℕ,
        A = (n + 1) * Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.lcmDims d := ⟨_, rfl⟩
    obtain ⟨J, hJ, hJ1⟩ := ((Zygmund.DyadicFamilies.HalfOpen.Witnesses.eventually_mul_exp_lt_exp_rpow
      (a := c * c₀ ^ ξ) (by positivity) hnξ (C * C₀)
      ((A : ℝ) * Real.log 2 + n)).and (Filter.eventually_ge_atTop 1)).exists
    obtain ⟨F, hFmem, hFsp, hFcard, hFsh, hFov, hBvol⟩ := hsel J hJ1
    rw [← hA] at hBvol
    -- Transport the witness F to the public standard-dyadic, half-open incomparable,
    -- and half-sparse predicates.
    have hFV : (F : Set (Rectangle d)) ⊆
        Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.volumeOneDyadic d := by
      intro R hR
      obtain ⟨a, rfl⟩ := hFmem R (Finset.mem_coe.1 hR)
      exact Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.volumeOneBlockBox_mem_volumeOneDyadic
        d hd a.2
    have hFgrid : (F : Set (Rectangle d)) ⊆ standardDyadicRectangles d := by
      intro R hR i
      obtain ⟨a, rfl⟩ := hFmem R (Finset.mem_coe.1 hR)
      refine ⟨Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.blockSideExp d J a.1 i,
        fun _ => 0, fun j => ?_⟩
      simp [Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.volumeOneBlockBox]
    have hFinc : Incomparable (F : Set (Rectangle d)) := fun R hR S hS hsub =>
      Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.incomparableIco_volumeOneDyadic d hd
        R (hFV hR) S (hFV hS) hsub
    have hFsp' : SetSparse volume rectangleIco (1 / 2) (F : Set (Rectangle d)) := hFsp
    have hFsh' : volume (setShadow rectangleIco (F : Set (Rectangle d))) ≤
        ENNReal.ofReal (C₀ * (J : ℝ) ^ n) := hFsh
    have hFov' : ∀ x ∈ Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J,
        setOverlap rectangleIco (F : Set (Rectangle d)) x = F.card := hFov
    have hest : OverlapExponentialBound (F : Set (Rectangle d)) ξ c C :=
      H (F : Set (Rectangle d)) hFgrid F.finite_toSet hFinc hFsp'
    have hBmeas : MeasurableSet (Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J) := by
      unfold Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock
      exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have hcard0 : (0 : ℝ) < F.card := lt_of_lt_of_le (by positivity) hFcard
    -- Since the overlap equals #F > 0 on smallBlock d J, smallBlock d J lies in sh(F).
    have hBsub : Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J ⊆
        setShadow rectangleIco (F : Set (Rectangle d)) := by
      intro x hx
      by_contra hxs
      have h0 : setOverlap rectangleIco (F : Set (Rectangle d)) x = 0 := by
        unfold setOverlap
        refine tsum_eq_zero_iff.2 fun R => Set.indicator_of_notMem (fun hR => hxs ?_) _
        exact Set.mem_iUnion.2 ⟨R, hR⟩
      rw [hFov' x hx] at h0
      exact hcard0.ne' (by exact_mod_cast h0)
    have hexp_ofReal : ∀ {t : ℝ}, 0 ≤ t →
        exp (ENNReal.ofReal t) = ENNReal.ofReal (Real.exp t) := by
      intro t ht
      rw [Zygmund.Specification.exp, EReal.coe_ennreal_ofReal, max_eq_left ht, EReal.exp_coe]
    -- Lower bound the exponential integral over sh(F) by restricting to smallBlock d J.
    have hlow : volume (Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J) *
        ENNReal.ofReal (Real.exp (c * (F.card : ℝ) ^ ξ)) ≤
        ∫⁻ x in setShadow rectangleIco (F : Set (Rectangle d)),
          exp (ENNReal.ofReal c * setOverlap rectangleIco (F : Set (Rectangle d)) x ^ ξ) := by
      calc volume (Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J) *
            ENNReal.ofReal (Real.exp (c * (F.card : ℝ) ^ ξ))
          = ∫⁻ _ in Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J,
              ENNReal.ofReal (Real.exp (c * (F.card : ℝ) ^ ξ)) := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ x in Zygmund.DyadicFamilies.HalfOpen.Signed.VolumeOne.smallBlock d J,
              exp (ENNReal.ofReal c *
                setOverlap rectangleIco (F : Set (Rectangle d)) x ^ ξ) := by
            refine setLIntegral_mono' hBmeas fun x hx => ?_
            rw [hFov' x hx, ← ENNReal.ofReal_natCast,
              ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hξ.le,
              ← ENNReal.ofReal_mul hc.le, hexp_ofReal (by positivity)]
        _ ≤ _ := lintegral_mono_set hBsub
    have hup : ENNReal.ofReal C * volume (setShadow rectangleIco (F : Set (Rectangle d))) ≤
        ENNReal.ofReal (C * C₀ * (J : ℝ) ^ n) := by
      calc ENNReal.ofReal C * volume (setShadow rectangleIco (F : Set (Rectangle d)))
          ≤ ENNReal.ofReal C * ENNReal.ofReal (C₀ * (J : ℝ) ^ n) :=
            mul_le_mul' le_rfl hFsh'
        _ = ENNReal.ofReal (C * C₀ * (J : ℝ) ^ n) := by
            rw [← ENNReal.ofReal_mul hC.le, mul_assoc]
    have hchain := hlow.trans (hest.trans hup)
    rw [hBvol, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
    have hpow2 : (2 : ℝ) ^ (-((A * J : ℕ) : ℤ)) * Real.exp ((A : ℝ) * Real.log 2 * J) = 1 := by
      have hk : Real.exp ((A : ℝ) * Real.log 2 * J) = (2 : ℝ) ^ ((A * J : ℕ) : ℤ) := by
        rw [show (A : ℝ) * Real.log 2 * J = ((A * J : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log (by norm_num), zpow_natCast]
      rw [hk, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
    have hexp_le : Real.exp (c * (F.card : ℝ) ^ ξ) ≤
        C * C₀ * (J : ℝ) ^ n * Real.exp ((A : ℝ) * Real.log 2 * J) := by
      calc Real.exp (c * (F.card : ℝ) ^ ξ)
          = (2 : ℝ) ^ (-((A * J : ℕ) : ℤ)) * Real.exp (c * (F.card : ℝ) ^ ξ) *
              Real.exp ((A : ℝ) * Real.log 2 * J) := by
            rw [mul_comm ((2 : ℝ) ^ _), mul_assoc, hpow2, mul_one]
        _ ≤ _ := by gcongr
    have hJn : (J : ℝ) ^ n ≤ (2 * (J : ℝ) + 1) * Real.exp ((n : ℝ) * J) := by
      have h1 : (J : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp (J : ℝ)]
      calc (J : ℝ) ^ n ≤ Real.exp J ^ n := pow_le_pow_left₀ (by positivity) h1 n
        _ = Real.exp ((n : ℝ) * J) := by rw [← Real.exp_nat_mul]
        _ ≤ (2 * (J : ℝ) + 1) * Real.exp ((n : ℝ) * J) :=
            le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
    have h3 : C * C₀ * (J : ℝ) ^ n * Real.exp ((A : ℝ) * Real.log 2 * J) ≤
        C * C₀ * (2 * (J : ℝ) + 1) * Real.exp (((A : ℝ) * Real.log 2 + n) * J) := by
      calc C * C₀ * (J : ℝ) ^ n * Real.exp ((A : ℝ) * Real.log 2 * J)
          ≤ C * C₀ * ((2 * (J : ℝ) + 1) * Real.exp ((n : ℝ) * J)) *
              Real.exp ((A : ℝ) * Real.log 2 * J) := by gcongr
        _ = C * C₀ * (2 * (J : ℝ) + 1) * Real.exp (((A : ℝ) * Real.log 2 + n) * J) := by
            rw [show ((A : ℝ) * Real.log 2 + n) * J = (n : ℝ) * J + (A : ℝ) * Real.log 2 * J by
              ring, Real.exp_add]
            ring
    have hgrow : c * c₀ ^ ξ * (J : ℝ) ^ ((n : ℝ) * ξ) ≤ c * (F.card : ℝ) ^ ξ := by
      rw [mul_assoc, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast,
        ← Real.mul_rpow hc₀.le (by positivity)]
      gcongr
    have hcontra := (Real.exp_le_exp.2 hgrow).trans (hexp_le.trans h3)
    linarith
  refine ⟨?_, hoverlap⟩
  -- A uniform strong bound with power β < m - 1 would give, by `fixedStrongOverlapSharp`,
  -- a uniform exponential overlap bound at power 1 / γ > 1 / (m - 1)
  -- on every finite incomparable 1/2-sparse family,
  -- contradicting `hoverlap` on the finite simplex families.
  intro m hm d hd β B hβ hB H
  by_contra hβle
  have hβlt : β < (m : ℝ) - 1 := lt_of_not_ge hβle
  -- Choose a positive γ strictly between β and m - 1 so the passage from strong L^p to sparse overlap applies even if β = 0.
  set γ : ℝ := (β + ((m : ℝ) - 1)) / 2 with hγdef
  have hγpos : 0 < γ := by linarith
  have hβγ : β ≤ γ := by linarith
  have hγlt : γ < (m : ℝ) - 1 := by linarith
  set c₁ : ℝ := 1 / 2 * (Real.exp 1 * B) ^ (-1 / γ) with hc₁def
  have hc₁pos : 0 < c₁ :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos 1) hB) _)
  set c : ℝ := c₁ * (1 / 2 : ℝ) ^ (1 / γ) with hcdef
  have hcpos : 0 < c := mul_pos hc₁pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hCpos : 0 < Real.exp 1 + 1 := add_pos (Real.exp_pos 1) one_pos
  have hExp : ∀ G ⊆ standardDyadicRectangles d, G.Finite → Incomparable G →
      SetSparse volume rectangleIco (1 / 2) G →
      OverlapExponentialBound G (1 / γ) c (Real.exp 1 + 1) := by
    intro G hGgrid hGfin hGinc hGsp
    have hstrongG : StrongEstimate volume rectangleIco G β B := H G hGgrid hGfin hGinc
    -- Restrict the public all-p StrongEstimate to 1 < p ≤ 2 and raise β to γ using p/(p-1) > 1.
    have hStrongGridConvention : Zygmund.DyadicFamilies.FixedFamily.StrongEstimate volume
        Zygmund.RectangleGeometry.rectangleIco G γ B := by
      intro p hp _hp2 f hf
      have hbound := hstrongG p hp f hf
      refine hbound.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      have hp'1 : (1 : ℝ) ≤ p / (p - 1) := by
        rw [one_le_div (by linarith)]
        linarith
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hp'1 hβγ) hB.le
    have hGmeas : ∀ R ∈ G,
        MeasurableSet (Zygmund.RectangleGeometry.rectangleIco R) ∧
          volume (Zygmund.RectangleGeometry.rectangleIco R) ≠ ⊤ := by
      intro R _
      refine ⟨?_, ?_⟩
      · rw [Zygmund.DyadicFamilies.Signed.rectangleIco_eq_univ_pi]
        exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
      · rw [Zygmund.DyadicFamilies.Signed.rectangleIco_eq_univ_pi, Real.volume_pi_Ico,
          ← ENNReal.ofReal_prod_of_nonneg fun k _ =>
            sub_nonneg.2
              ((R (finSigmaFinEquiv.symm k).1).lower_lt_upper (finSigmaFinEquiv.symm k).2).le]
        exact ENNReal.ofReal_ne_top
    have hexh : Zygmund.DyadicFamilies.FixedFamily.FiniteExhaustion volume
        Zygmund.RectangleGeometry.rectangleIco G :=
      Zygmund.DyadicFamilies.FixedFamily.finiteExhaustion_of_countable hGfin.countable
    have hSparsityGridConvention : Zygmund.DyadicFamilies.FixedFamily.SetSparse volume
        Zygmund.RectangleGeometry.rectangleIco (1 / 2) G := hGsp
    have hexpG :=
      (Zygmund.DyadicFamilies.FixedFamily.fixedStrongOverlapSharp γ B hγpos hB m d volume
        Zygmund.RectangleGeometry.rectangleIco G inferInstance hGmeas hexh hStrongGridConvention
        (1 / 2) (by norm_num) (by norm_num)).2 G Set.Subset.rfl hGfin hSparsityGridConvention
    -- Express the 1/2 sparsity factor inside the uniform exponential constant c.
    unfold OverlapExponentialBound
    refine le_of_eq_of_le (lintegral_congr fun x => ?_) hexpG
    change exp (ENNReal.ofReal c * setOverlap rectangleIco G x ^ (1 / γ)) =
      exp (ENNReal.ofReal c₁ *
        (ENNReal.ofReal (1 / 2) * setOverlap rectangleIco G x) ^ (1 / γ))
    congr 1
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hγpos).le,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (one_div_pos.2 hγpos).le,
      ← mul_assoc, ← ENNReal.ofReal_mul hc₁pos.le, ← hcdef]
  have hle := hoverlap m hm d hd (1 / γ) c (Real.exp 1 + 1)
    (one_div_pos.2 hγpos) hcpos hCpos hExp
  have hm1pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hle' : (m : ℝ) - 1 ≤ γ := by
    have h1 := mul_le_mul_of_nonneg_left hle hγpos.le
    rw [mul_one_div_cancel hγpos.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hm1pos.le
    rw [one_mul, mul_one_div, div_mul_cancel₀ _ hm1pos.ne'] at h2
    exact h2
  linarith

end Zygmund.Proofs.FamilyEstimates

namespace Zygmund.Proofs.FamilyEstimates

/-- Lebesgue strong maximal and sparse overlap estimates for weakly incomparable
families, with the matching lower powers. -/
public theorem reyConjecture : Zygmund.Specification.LebesgueReyMaximalAndSparseOverlap := by
  -- Both finite-family sharpness fields are the compiled conjuncts above.
  obtain ⟨hstrongSharp, hoverlapSharp⟩ := finiteReySharpness
  refine ⟨?_, ?_, hstrongSharp, hoverlapSharp⟩
  · -- Strong bound: `Zygmund.HalfOpen.rey_martingale_uniform` with `m = n + 1`, transported from the
    -- public half-open grids and weak incomparability field for field.
    intro m N hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    obtain ⟨⟨C, hC, hstrong⟩, -⟩ := Zygmund.HalfOpen.rey_martingale_uniform hm N
    refine ⟨C, hC, fun d hd hsum D G hG hweak p hp f hf => ?_⟩
    let D' : ∀ i, Zygmund.DyadicFamilies.HalfOpenGrid (d i) := fun i =>
      ⟨(D i).cubes, (D i).side_length, (D i).pairwise_disjoint, (D i).covers, (D i).nested⟩
    have hb := hstrong d hd hsum D' G hG
      (fun I hI J hJ h => hweak I hI J hJ fun i =>
        (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe (Q := I i) (R := J i)).2 (h i))
      p hp f hf
    have hpow : (p / (p - 1)) ^ (((n + 1 - 1 : ℕ) : ℝ)) = (p / (p - 1)) ^ n := by
      rw [Nat.add_sub_cancel, Real.rpow_natCast]
    rw [hpow]
    exact hb
  · -- Overlap bound: the sparse half of `Zygmund.HalfOpen.rey_martingale_uniform`, with the
    -- exponent `1 / (m - 1) = 1 / n`.
    intro m N hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    obtain ⟨-, c, C, hc, hC, hsparse⟩ := Zygmund.HalfOpen.rey_martingale_uniform hm N
    have hmn : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
    refine ⟨c, C, hc, hC, fun d hd hsum D G hG hweak hsp => ?_⟩
    let D' : ∀ i, Zygmund.DyadicFamilies.HalfOpenGrid (d i) := fun i =>
      ⟨(D i).cubes, (D i).side_length, (D i).pairwise_disjoint, (D i).covers, (D i).nested⟩
    rw [hmn]
    exact hsparse d hd hsum D' G hG
      (fun I hI J hJ h => hweak I hI J hJ fun i =>
        (Zygmund.DyadicFamilies.Continuous.cubeIco_ssubset_iff_coe (Q := I i) (R := J i)).2 (h i))
      hsp

end Zygmund.Proofs.FamilyEstimates
