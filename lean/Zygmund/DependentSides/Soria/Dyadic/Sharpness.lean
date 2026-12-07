module

public import Zygmund.DependentSides.Soria.Dyadic.Labels
public import Zygmund.DependentSides.Soria.Dyadic.Partition
public import Zygmund.DependentSides.Soria.Dyadic.Interaction

namespace Zygmund.HalfOpen.Soria

open Zygmund.DyadicFamilies.Soria Zygmund.DyadicFamilies.LabelCounting

/-- The labelling of rectangles with a common corner yields the half-open width bound. At the prescribed
spacing the terminal sets and all their meeting rectangles give the local mass and limit. -/
public theorem soriaUnshiftedWidthAndSharpness :
    (∀ N : ℕ, 2 ≤ N → N ^ 3 ≤ widthCountIco soriaStandardFamily (N ^ 2 - 1)) ∧
    TableSharpness := by
  classical
  open MeasureTheory Filter Topology Zygmund.RectangleGeometry Zygmund.DyadicFamilies.FixedFamily in
  refine ⟨?_, ?_⟩
  · -- The common-corner rectangles give an admissible antichain of size `N³` when `b = 1`.
    intro N hN
    obtain ⟨r, hadm, -, hanti, hcard⟩ := tableCornerLabels.2 1 N le_rfl hN
    have hwidth :
        N ^ 3 ≤ Zygmund.IncomparableLabelVectors.width
          (labelImage r (Finset.univ.image (tableCorner 1 N))) := by
      rw [← hcard]
      unfold Zygmund.IncomparableLabelVectors.width
      exact Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, hanti⟩)
    rw [widthCountIco_eq]
    exact hwidth.trans (width_labelImage_le_widthCount (admissibleLabelsIco_iff.1 hadm))
  · -- Take the exponential limit along the same sequence of retained families.
    intro ρ hρ hρ1
    dsimp only
    set b := soriaMarkCount ρ with hbdef
    obtain ⟨hb, hbρ⟩ := soriaMarkCountBounds ρ hρ hρ1
    rw [← hbdef] at hb hbρ
    have h4 : (4 : ENNReal) * (2⁻¹ : ENNReal) ^ b ≤ ENNReal.ofReal ρ := by
      have h : ENNReal.ofReal (4 * (2 : ℝ)⁻¹ ^ b) = 4 * (2⁻¹ : ENNReal) ^ b := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
      rw [← h]
      exact ENNReal.ofReal_le_ofReal hbρ
    have hmeas_ico : ∀ I : Rectangle scalarDims, MeasurableSet (rectangleIco I) := by
      intro I
      have h : rectangleIco I =
          ⋂ i : Fin 4, ⋂ j : Fin (scalarDims i),
            (fun x : Point scalarDims => x (finSigmaFinEquiv ⟨i, j⟩)) ⁻¹'
              Set.Ico ((I i).lower j) ((I i).upper j) := by
        ext x
        simp [rectangleIco]
      rw [h]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_Ico.preimage (measurable_pi_apply _)
    refine ⟨?_, ?_⟩
    · intro N hN
      obtain ⟨hEmeas, hUnionSub, hGsub, -, -, hOverlap, hEvol⟩ :=
        tableRetainedPartition b N hb hN
      obtain ⟨hDens, hMut⟩ := tableLayerInteractions b N hb hN
      have hK : soriaThreshold ρ N = ((4 * b * N ^ 2 : ℕ) : ℝ) := by
        rw [soriaThreshold, ← hbdef]
        push_cast
        ring
      -- Every meeting rectangle exceeds the density threshold `2^{-K_N}`.
      have hfilter :
          (tableFamily b N).filter (fun I =>
              ENNReal.ofReal ((2 : ℝ) ^ (-(soriaThreshold ρ N))) *
                volume (rectangleIco I) ≤ volume (tableProduct b N ∩ rectangleIco I)) =
            tableFamily b N := by
        refine Finset.filter_true_of_mem fun I hI => ?_
        obtain ⟨z, -, hIz⟩ := Finset.mem_biUnion.1 hI
        rw [hK, ofReal_two_rpow_neg, hDens z I hIz]
        refine mul_le_mul_of_nonneg_right
          (pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) ?_) zero_le
        calc
          b * ∑ i : Fin 4, (N ^ 2 - soriaGroup N z i)
              ≤ b * ∑ _i : Fin 4, N ^ 2 :=
                Nat.mul_le_mul_left b (Finset.sum_le_sum fun i _ => Nat.sub_le _ _)
          _ = 4 * b * N ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                ring
      -- Tonelli on the finite half-open family: `∑ |E_N ∩ I| = ∫_{E_N} h_{𝒢_N}`.
      have hsum_eq :
          ∑ I ∈ tableFamily b N, volume (tableProduct b N ∩ rectangleIco I) =
            ∫⁻ x in tableProduct b N,
              setOverlap rectangleIco (tableFamily b N : Set (Rectangle scalarDims)) x := by
        have hov : ∀ x,
            setOverlap rectangleIco (tableFamily b N : Set (Rectangle scalarDims)) x =
              ∑ I ∈ tableFamily b N, (rectangleIco I).indicator (fun _ => (1 : ENNReal)) x :=
          fun x =>
            Finset.tsum_subtype' (tableFamily b N)
              (fun I => (rectangleIco I).indicator (fun _ => (1 : ENNReal)) x)
        simp_rw [hov]
        rw [lintegral_finsetSum _ fun I _ => measurable_const.indicator (hmeas_ico I)]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [lintegral_indicator_const (hmeas_ico I), one_mul, Measure.restrict_apply' hEmeas,
          Set.inter_comm]
      refine ⟨hGsub, hEmeas, ?_, hUnionSub, ?_, ?_⟩
      · rw [hEvol]
        exact ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _
      · intro I hI
        exact (hMut I hI).trans (mul_le_mul_of_nonneg_right h4 zero_le)
      · rw [hfilter, hsum_eq, setLIntegral_congr_fun hEmeas fun x hx => hOverlap x hx,
          setLIntegral_const, hK, three_halves_identity hb,
          show ENNReal.ofReal ((N : ℝ) ^ 3) = (N : ENNReal) ^ 3 by
            rw [← Nat.cast_pow, ENNReal.ofReal_natCast, Nat.cast_pow]]
    · -- Normalized exponential overlap limit along the same sequence `tableFamily b N`.
      intro ξ hξ c hc
      refine tendsto_nhds_top_mono
        (tendsto_ofReal_exp_mul_inv_two_pow b hc (by linarith : 2 < 3 * ξ)) ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      obtain ⟨hEmeas, hUnionSub, -, -, hCover, hOverlap, hEvol⟩ :=
        tableRetainedPartition b N hb hN
      have hEsub :
          tableProduct b N ⊆
            setShadow rectangleIco (tableFamily b N : Set (Rectangle scalarDims)) := by
        intro x hx
        let z₀ : ScaleIndex N := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
        obtain ⟨I, ⟨hIz, hxI⟩, -⟩ := hCover z₀ x hx
        exact Set.mem_iUnion.2
          ⟨⟨I, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨z₀, Finset.mem_univ _, hIz⟩)⟩, hxI⟩
      have hsh_le_one :
          volume (setShadow rectangleIco (tableFamily b N : Set (Rectangle scalarDims))) ≤ 1 := by
        calc
          volume (setShadow rectangleIco (tableFamily b N : Set (Rectangle scalarDims)))
              ≤ volume unitCubeIco := measure_mono (Set.subset_union_right.trans hUnionSub)
          _ = 1 := by
              rw [unitCubeIco, volume_scalarProd fun _ => measurableSet_Ico]
              simp [Real.volume_Ico]
      have hξ0 : 0 < ξ := by linarith
      have hpow : ((N ^ 3 : ℕ) : ℝ) ^ ξ = (N : ℝ) ^ (3 * ξ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
        norm_num
      have hEq : ∀ x ∈ tableProduct b N,
          exp (ENNReal.ofReal c *
              setOverlap rectangleIco (tableFamily b N : Set (Rectangle scalarDims)) x ^ ξ) =
            ENNReal.ofReal (Real.exp (c * (N : ℝ) ^ (3 * ξ))) := fun x hx => by
        rw [hOverlap x hx, ← Nat.cast_pow, exp_ofReal_mul_natCast_rpow hc.le hξ0, hpow]
      have hint :
          ENNReal.ofReal (Real.exp (c * (N : ℝ) ^ (3 * ξ))) * volume (tableProduct b N) ≤
            ∫⁻ x in setShadow rectangleIco (tableFamily b N : Set (Rectangle scalarDims)),
              exp (ENNReal.ofReal c *
                setOverlap rectangleIco (tableFamily b N : Set (Rectangle scalarDims)) x ^ ξ) := by
        rw [← setLIntegral_const, ← setLIntegral_congr_fun hEmeas hEq]
        exact lintegral_mono_set hEsub
      rw [show (4 * (b * N ^ 2) : ℕ) = 4 * b * N ^ 2 by ring, ← hEvol]
      exact hint.trans (le_mul_of_one_le_left zero_le (ENNReal.one_le_inv.2 hsh_le_one))

open Filter Topology in
/-- Testing a uniform width bound on the unshifted corner rectangles forces its
power to be at least `3/2`. -/
public theorem soriaUnshiftedWidthPowerLower (α C : ℝ)
    (h : ∀ T : ℕ, (widthCountIco soriaStandardFamily T : ℝ) ≤ C * ((T : ℝ) + 1) ^ α) :
    3 / 2 ≤ α := by
  by_contra! hα
  have hgrowth : Tendsto (fun N : ℕ => (N : ℝ) ^ (3 - 2 * α)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 3 - 2 * α)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN, hNC⟩ :=
    ((eventually_ge_atTop 2).and (hgrowth.eventually_gt_atTop C)).exists
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hwidth : (N : ℝ) ^ 3 ≤ (widthCountIco soriaStandardFamily (N ^ 2 - 1) : ℝ) := by
    exact_mod_cast soriaUnshiftedWidthAndSharpness.1 N hN
  have hT : ((N ^ 2 - 1 : ℕ) : ℝ) + 1 = (N : ℝ) ^ 2 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    push_cast
    ring
  have hupper := h (N ^ 2 - 1)
  rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le] at hupper
  have hlt := mul_lt_mul_of_pos_right hNC (Real.rpow_pos_of_pos hNpos (2 * α))
  rw [← Real.rpow_add hNpos,
    show 3 - 2 * α + 2 * α = ((3 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at hlt
  norm_num at hupper
  exact (hwidth.trans hupper).not_gt hlt

end Zygmund.HalfOpen.Soria
