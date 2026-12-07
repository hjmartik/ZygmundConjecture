module

public import Zygmund.Relabelling.Lebesgue
public import Zygmund.Relabelling.Transfer
public import Zygmund.Relabelling.BestConstants
public import Zygmund.FixedFamily.HalfOpen.RectangleFamilies
public import Zygmund.Relabelling.HalfOpen.Finite

/-!
# Countable exhaustion, eventual constancy, and Fatou passage (the transfer under generation relabelling)

This module defines the all-subfamily sparse overlap bound
`CountableSparseOverlapBound` for arbitrary `ω : ℝ≥0∞ → ℝ≥0∞` (representing
`ω : {1, 2, ..., ∞} → [0, ∞]`, without monotonicity or continuity assumptions)
and proves the countable exhaustion and Fatou steps for transfer under
generation relabelling:
- every countable family `G` admits an increasing finite exhaustion `G_n ↑ G`;
- for countable `G` and arbitrary `ω : ℝ≥0∞ → ℝ≥0∞`, `overlap G` and
  `ω ∘ overlap G` are measurable;
- for countable `η`-sparse `G` (`0 < η`), `∫_{sh G} h_G dx ≤ η⁻¹ |sh G|`, so
  when `|sh G| < ∞` we have `h_G < ∞` a.e. on `sh(G)`;
- wherever `h_G(x) < ∞`, the truncated counts `h_{G_n}(x)` are eventually equal
  to `h_G(x)`, yielding the Fatou passage from finite subfamilies to countable
  subfamilies;
- countable exhaustion also passes finite-subfamily endpoint and `L^p` bounds to
  countable families `G`.
-/

open BoxIntegral MeasureTheory
open scoped ENNReal Classical

namespace Zygmund.DyadicFamilies.HalfOpen.Relabelling.Countable

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.Continuous Zygmund.DyadicFamilies.Relabelling

noncomputable section

/-- The full sparse overlap estimate of the transfer under generation relabelling for fixed
sparsity `eta` and arbitrary `ω : ℝ≥0∞ → ℝ≥0∞` (representing
`ω : {1, 2, ..., ∞} → [0, ∞]`):
`∫_{sh G} ω(h_G) dx ≤ C |sh G|` for every `η`-sparse subfamily `G ⊆ E`,
including infinite subfamilies. For a countable ambient family `E` such as
`𝒟_Γ`, every subfamily `G ⊆ E` is countable. -/
@[expose] public def CountableSparseOverlapBound {m : ℕ} {d : Fin m → ℕ}
    (E : Set (Rectangle d)) (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ G ⊆ E, Sparse eta G →
    ∫⁻ x in shadow G, ω (overlap G x) ≤ ENNReal.ofReal C * volume (shadow G)

/-- The full sparse overlap bound passes to subfamilies with the same constant. -/
public theorem CountableSparseOverlapBound.mono {m : ℕ} {d : Fin m → ℕ}
    {E E' : Set (Rectangle d)} (h : E ⊆ E') {eta : ℝ} {ω : ℝ≥0∞ → ℝ≥0∞} {C : ℝ}
    (hE' : CountableSparseOverlapBound E' eta ω C) :
    CountableSparseOverlapBound E eta ω C := by
  intro G hG hsp
  exact hE' G (hG.trans h) hsp

/-- The full sparse overlap bound implies the finite-subfamily bound. -/
public theorem CountableSparseOverlapBound.toFinite {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} {eta : ℝ} {ω : ℝ≥0∞ → ℝ≥0∞} {C : ℝ}
    (hE : CountableSparseOverlapBound E eta ω C) :
    SparseOverlapBound E eta ω C := by
  intro H hH _ hsp
  exact hE H hH hsp

/-- Every countable family `G` of rectangles is the increasing union of a
sequence of finite subfamilies `G_n ↑ G`. -/
public theorem exists_finite_exhaustion {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} (hG : G.Countable) :
    ∃ Gseq : ℕ → Set (Rectangle d),
      Monotone Gseq ∧ (∀ n, (Gseq n).Finite) ∧ (∀ n, Gseq n ⊆ G) ∧
        (⋃ n, Gseq n) = G := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, fun _ _ _ => subset_rfl, fun _ => Set.finite_empty,
      fun _ => subset_rfl, by simp⟩
  · obtain ⟨e, he⟩ := hG.exists_eq_range hne
    refine ⟨fun n => e '' Set.Iio n, fun _ _ h => Set.image_mono (Set.Iio_subset_Iio h),
      fun n => (Set.finite_Iio n).image e, ?_, ?_⟩
    · rintro n _ ⟨k, -, rfl⟩
      rw [he]
      exact Set.mem_range_self k
    · ext R
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iio]
      constructor
      · rintro ⟨n, k, -, rfl⟩
        rw [he]
        exact Set.mem_range_self k
      · intro hR
        rw [he] at hR
        obtain ⟨k, rfl⟩ := hR
        exact ⟨k + 1, k, Nat.lt_succ_self k, rfl⟩

/-- The overlap function takes values in `{0, 1, 2, ..., ∞}`. -/
public theorem overlap_mem_range_natCast_or_top {m : ℕ} {d : Fin m → ℕ}
    (G : Set (Rectangle d)) (x : Point d) :
    overlap G x ∈ Set.range (fun n : ℕ => (n : ℝ≥0∞)) ∪ {∞} := by
  set S : Set G := {R : G | x ∈ rectangle R.1} with hS
  by_cases hfin : S.Finite
  · left
    refine ⟨hfin.toFinset.card, ?_⟩
    have hsum : overlap G x = ∑ R ∈ hfin.toFinset,
        (rectangle R.1).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      unfold overlap
      refine tsum_eq_sum fun R hR => ?_
      have hxR : x ∉ rectangle R.1 := fun hx => hR (hfin.mem_toFinset.mpr hx)
      simp [hxR]
    rw [hsum]
    have h1 : ∑ R ∈ hfin.toFinset, (rectangle R.1).indicator (fun _ => (1 : ℝ≥0∞)) x =
        ∑ _R ∈ hfin.toFinset, (1 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun R hR => ?_
      have hxR : x ∈ rectangle R.1 := hfin.mem_toFinset.mp hR
      simp [hxR]
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  · right
    rw [Set.mem_singleton_iff]
    by_contra hnt
    obtain ⟨n, hn⟩ := exists_nat_gt (overlap G x).toReal
    obtain ⟨fs, hfsS, hcard⟩ := Set.Infinite.exists_subset_card_eq hfin n
    have hle : (n : ℝ≥0∞) ≤ overlap G x := by
      calc (n : ℝ≥0∞) = ∑ _R ∈ fs, (1 : ℝ≥0∞) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
        _ = ∑ R ∈ fs, (rectangle R.1).indicator (fun _ => (1 : ℝ≥0∞)) x := by
            refine Finset.sum_congr rfl fun R hR => ?_
            have hxR : x ∈ rectangle R.1 := hfsS (Finset.mem_coe.mpr hR)
            simp [hxR]
        _ ≤ overlap G x := sum_le_tsum fs
    have hle' : (n : ℝ) ≤ (overlap G x).toReal := by
      simpa using ENNReal.toReal_mono hnt hle
    linarith

/-- The overlap function of a countable family of rectangles is measurable. -/
public theorem measurable_overlap_countable {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} (hG : G.Countable) :
    Measurable (overlap G) := by
  have := hG.to_subtype
  have heq : overlap G = fun x =>
      ⨆ s : Finset G, ∑ R ∈ s, (rectangle R.1).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    funext x
    simp only [overlap, tsum_eq_iSup_sum]
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun R _ =>
    measurable_const.indicator (measurableSet_rectangle R.1)

/-- For a countable family `G` and an arbitrary function `ω : ℝ≥0∞ → ℝ≥0∞`
(requiring no monotonicity or continuity), `ω ∘ h_G` is measurable since `h_G`
takes values in the countable set `{0, 1, 2, ..., ∞}`. -/
public theorem measurable_comp_overlap_countable {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} (hG : G.Countable) (ω : ℝ≥0∞ → ℝ≥0∞) :
    Measurable fun x => ω (overlap G x) := by
  intro S _
  have hpre : (fun x => ω (overlap G x)) ⁻¹' S =
      overlap G ⁻¹' (ω ⁻¹' S ∩ (Set.range (fun n : ℕ => (n : ℝ≥0∞)) ∪ {∞})) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨fun h => ⟨h, overlap_mem_range_natCast_or_top G x⟩, fun h => h.1⟩
  rw [hpre]
  exact measurable_overlap_countable hG
    (((Set.countable_range _).union (Set.countable_singleton ∞)).mono
      Set.inter_subset_right).measurableSet

/-- For a countable `η`-sparse family `G` (`0 < η`),
`∫_{sh G} h_G dx ≤ η⁻¹ |sh G|`. -/
public theorem lintegral_overlap_le_of_sparse {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} (hG : G.Countable) {eta : ℝ} (heta : 0 < eta)
    (hsp : Sparse eta G) :
    ∫⁻ x in shadow G, overlap G x ≤ (ENNReal.ofReal eta)⁻¹ * volume (shadow G) := by
  have := hG.to_subtype
  obtain ⟨E, hE, hdisj⟩ := hsp
  choose! T hTsub hTmeas hTae using fun R (hR : R ∈ G) =>
    (hE R hR).1.exists_measurable_subset_ae_eq
  have hη0 : ENNReal.ofReal eta ≠ 0 := (ENNReal.ofReal_pos.mpr heta).ne'
  have hηt : ENNReal.ofReal eta ≠ ∞ := ENNReal.ofReal_ne_top
  have hterm : ∀ R : G,
      ∫⁻ x in shadow G, (rectangle R.1).indicator (fun _ => (1 : ℝ≥0∞)) x =
        volume (rectangle R.1) := by
    intro R
    have hsub : rectangle R.1 ⊆ shadow G := Set.subset_iUnion (fun R : G => rectangle R.1) R
    rw [setLIntegral_indicator (measurableSet_rectangle R.1),
      Set.inter_eq_left.mpr hsub,
      lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hRle : ∀ R : G, volume (rectangle R.1) ≤ (ENNReal.ofReal eta)⁻¹ * volume (T R.1) := by
    intro R
    have hvol : volume (T R.1) = volume (E R.1) := measure_congr (hTae R.1 R.2)
    rw [hvol]
    calc volume (rectangle R.1)
        = (ENNReal.ofReal eta)⁻¹ * (ENNReal.ofReal eta * volume (rectangle R.1)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hη0 hηt, one_mul]
      _ ≤ (ENNReal.ofReal eta)⁻¹ * volume (E R.1) :=
          mul_le_mul' le_rfl (hE R.1 R.2).2.2
  have hTdisj : Pairwise fun R₁ R₂ : G => Disjoint (T R₁.1) (T R₂.1) := by
    intro R₁ R₂ hne
    exact (hdisj R₁.2 R₂.2 (Subtype.coe_injective.ne hne)).mono (hTsub R₁.1 R₁.2) (hTsub R₂.1 R₂.2)
  have hTsub_sh : (⋃ R : G, T R.1) ⊆ shadow G :=
    Set.iUnion_mono fun R => (hTsub R.1 R.2).trans (hE R.1 R.2).2.1
  calc ∫⁻ x in shadow G, overlap G x
      = ∑' R : G, ∫⁻ x in shadow G, (rectangle R.1).indicator (fun _ => (1 : ℝ≥0∞)) x := by
        unfold overlap
        exact lintegral_tsum fun R =>
          (measurable_const.indicator (measurableSet_rectangle R.1)).aemeasurable
    _ = ∑' R : G, volume (rectangle R.1) := tsum_congr hterm
    _ ≤ ∑' R : G, (ENNReal.ofReal eta)⁻¹ * volume (T R.1) := tsum_le_tsum hRle
    _ = (ENNReal.ofReal eta)⁻¹ * ∑' R : G, volume (T R.1) := ENNReal.tsum_mul_left
    _ = (ENNReal.ofReal eta)⁻¹ * volume (⋃ R : G, T R.1) := by
        rw [measure_iUnion hTdisj fun R => hTmeas R.1 R.2]
    _ ≤ (ENNReal.ofReal eta)⁻¹ * volume (shadow G) :=
        mul_le_mul' le_rfl (measure_mono hTsub_sh)

/-- If `G` is countable and `η`-sparse (`0 < η`) with `|sh G| < ∞`, then
`h_G < ∞` almost everywhere on `sh(G)`. -/
public theorem ae_overlap_lt_top_of_sparse {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} (hG : G.Countable) {eta : ℝ} (heta : 0 < eta)
    (hsp : Sparse eta G) (hfin : volume (shadow G) ≠ ∞) :
    ∀ᵐ x ∂(volume.restrict (shadow G)), overlap G x ≠ ∞ := by
  have hη0 : ENNReal.ofReal eta ≠ 0 := (ENNReal.ofReal_pos.mpr heta).ne'
  have hlt : ∫⁻ x in shadow G, overlap G x < ∞ :=
    lt_of_le_of_lt (lintegral_overlap_le_of_sparse hG heta hsp)
      (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hη0)) hfin.lt_top)
  rw [ae_iff]
  simpa using measure_eq_top_of_lintegral_ne_top
    (measurable_overlap_countable hG).aemeasurable hlt.ne

/-- If `G` is countable and `η`-sparse with `1 ≤ η`, then `h_G ≤ 1` almost
everywhere on `ℝ^d` (even when `|sh G| = ∞`). -/
public theorem ae_overlap_le_one_of_one_sparse {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} (hG : G.Countable) {eta : ℝ} (heta : 1 ≤ eta)
    (hsp : Sparse eta G) :
    ∀ᵐ x ∂volume, overlap G x ≤ 1 := by
  have := hG.to_subtype
  obtain ⟨E, hE, hdisj⟩ := hsp
  choose! T hTsub hTmeas hTae using fun R (hR : R ∈ G) =>
    (hE R hR).1.exists_measurable_subset_ae_eq
  have hdiff0 : ∀ R : G, volume (rectangle R.1 \ T R.1) = 0 := by
    intro R
    have hvol : volume (rectangle R.1) ≤ volume (T R.1) := by
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal eta := by
        simpa using ENNReal.ofReal_le_ofReal heta
      calc volume (rectangle R.1) = 1 * volume (rectangle R.1) := (one_mul _).symm
        _ ≤ ENNReal.ofReal eta * volume (rectangle R.1) := mul_le_mul' h1 le_rfl
        _ ≤ volume (E R.1) := (hE R.1 R.2).2.2
        _ = volume (T R.1) := (measure_congr (hTae R.1 R.2)).symm
    have hsub : T R.1 ⊆ rectangle R.1 := (hTsub R.1 R.2).trans (hE R.1 R.2).2.1
    have hTfin : volume (T R.1) ≠ ∞ :=
      ne_top_of_le_ne_top (volume_rectangle_ne_top R.1) (measure_mono hsub)
    have hunion : volume (T R.1) + volume (rectangle R.1 \ T R.1) ≤ volume (T R.1) + 0 := by
      rw [← measure_union disjoint_sdiff_self_right
        ((measurableSet_rectangle R.1).diff (hTmeas R.1 R.2)),
        Set.union_sdiff_cancel hsub, add_zero]
      exact hvol
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hTfin).mp hunion)
  have hnull : volume (⋃ R : G, rectangle R.1 \ T R.1) = 0 :=
    measure_iUnion_null hdiff0
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
  have huniq : ∀ R₁ R₂ : G, x ∈ rectangle R₁.1 → x ∈ rectangle R₂.1 → R₁ = R₂ := by
    intro R₁ R₂ hx₁ hx₂
    by_contra hne
    have h1 : x ∈ T R₁.1 := by
      by_contra hn
      exact hx (Set.mem_iUnion.mpr ⟨R₁, hx₁, hn⟩)
    have h2 : x ∈ T R₂.1 := by
      by_contra hn
      exact hx (Set.mem_iUnion.mpr ⟨R₂, hx₂, hn⟩)
    exact Set.disjoint_left.mp (hdisj R₁.2 R₂.2 (Subtype.coe_injective.ne hne))
      (hTsub R₁.1 R₁.2 h1) (hTsub R₂.1 R₂.2 h2)
  by_cases hmem : ∃ R : G, x ∈ rectangle R.1
  · obtain ⟨R₀, hxR₀⟩ := hmem
    unfold overlap
    rw [tsum_eq_single R₀]
    · simp [hxR₀]
    · intro R hne
      have hxR : x ∉ rectangle R.1 := fun hxR => hne (huniq R R₀ hxR hxR₀)
      simp [hxR]
  · push Not at hmem
    have h0 : overlap G x = 0 := by
      unfold overlap
      exact tsum_eq_zero_iff.mpr fun R => by simp [hmem R]
    simp [h0]

/-- For an increasing exhaustion `G_n ↑ G` of `G`, at every point `x` where
`h_G(x) < ∞`, the counts `h_{G_n}(x)` are eventually equal to `h_G(x)` and
membership in `sh(G)` implies eventual membership in `sh(G_n)`. -/
public theorem eventually_overlap_eq_of_exhaustion {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} {Gseq : ℕ → Set (Rectangle d)}
    (hmono : Monotone Gseq) (hsub : ∀ n, Gseq n ⊆ G) (hU : (⋃ n, Gseq n) = G)
    {x : Point d} (hx : overlap G x ≠ ∞) :
    ∀ᶠ n in Filter.atTop,
      overlap (Gseq n) x = overlap G x ∧ (x ∈ shadow G → x ∈ shadow (Gseq n)) := by
  set S : Set G := {R : G | x ∈ rectangle R.1} with hS
  have hSfin : S.Finite := by
    by_contra hinf
    apply hx
    by_contra hnt
    obtain ⟨n, hn⟩ := exists_nat_gt (overlap G x).toReal
    obtain ⟨fs, hfsS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
    have hle : (n : ℝ≥0∞) ≤ overlap G x := by
      calc (n : ℝ≥0∞) = ∑ _R ∈ fs, (1 : ℝ≥0∞) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
        _ = ∑ R ∈ fs, (rectangle R.1).indicator (fun _ => (1 : ℝ≥0∞)) x := by
            refine Finset.sum_congr rfl fun R hR => ?_
            have hxR : x ∈ rectangle R.1 := hfsS (Finset.mem_coe.mpr hR)
            simp [hxR]
        _ ≤ overlap G x := sum_le_tsum fs
    have hle' : (n : ℝ) ≤ (overlap G x).toReal := by
      simpa using ENNReal.toReal_mono hnt hle
    linarith
  have hex : ∀ R ∈ S, ∃ N : ℕ, R.1 ∈ Gseq N := fun R _ => by
    have hRG : R.1 ∈ ⋃ n, Gseq n := hU.symm ▸ R.2
    exact Set.mem_iUnion.mp hRG
  choose! idx hidx using hex
  let N : ℕ := hSfin.toFinset.sup idx
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hSsub : ∀ R : G, x ∈ rectangle R.1 → R.1 ∈ Gseq n := fun R hxR =>
    hmono ((Finset.le_sup (f := idx) (hSfin.mem_toFinset.mpr hxR)).trans hn) (hidx R hxR)
  refine ⟨?_, ?_⟩
  · rw [overlap, overlap,
      tsum_subtype (Gseq n) (fun R => (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) x),
      tsum_subtype G (fun R => (rectangle R).indicator (fun _ => (1 : ℝ≥0∞)) x)]
    congr 1
    funext R
    by_cases hxR : x ∈ rectangle R
    · by_cases hRG : R ∈ G
      · have hRn : R ∈ Gseq n := hSsub ⟨R, hRG⟩ hxR
        rw [Set.indicator_of_mem hRn, Set.indicator_of_mem hRG]
      · have hRn : R ∉ Gseq n := fun h => hRG (hsub n h)
        rw [Set.indicator_of_notMem hRn, Set.indicator_of_notMem hRG]
    · simp [Set.indicator, hxR]
  · intro hxsh
    obtain ⟨R, hxR⟩ := Set.mem_iUnion.mp hxsh
    exact Set.mem_iUnion.mpr ⟨⟨R.1, hSsub R hxR⟩, hxR⟩

/-- **Fatou passage under a.e. finite overlap**. For countable `η`-sparse `G`,
arbitrary `ω : ℝ≥0∞ → ℝ≥0∞`, and arbitrary `C : ℝ`, if `h_G < ∞` a.e. on
`sh(G)` and every finite `η`-sparse subfamily of `G` satisfies the `ω`-overlap
bound with constant `C`, then so does `G`. -/
public theorem sparse_countable_of_ae_finite {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} (hG : G.Countable) {eta : ℝ}
    {ω : ℝ≥0∞ → ℝ≥0∞} {C : ℝ} (hsp : Sparse eta G)
    (hae : ∀ᵐ x ∂(volume.restrict (shadow G)), overlap G x ≠ ∞)
    (hbound : ∀ H ⊆ G, H.Finite → Sparse eta H →
      ∫⁻ x in shadow H, ω (overlap H x) ≤ ENNReal.ofReal C * volume (shadow H)) :
    ∫⁻ x in shadow G, ω (overlap G x) ≤ ENNReal.ofReal C * volume (shadow G) := by
  obtain ⟨Gseq, hmono, hfin, hsub, hU⟩ := exists_finite_exhaustion hG
  let f : ℕ → Point d → ℝ≥0∞ :=
    fun n x => (shadow (Gseq n)).indicator (fun y => ω (overlap (Gseq n) y)) x
  have hfmeas : ∀ n, Measurable (f n) := fun n =>
    (measurable_comp_overlap (hfin n) ω).indicator (measurableSet_shadow (hfin n).countable)
  have hlim : ∀ᵐ x ∂(volume.restrict (shadow G)),
      ω (overlap G x) = Filter.liminf (fun n => f n x) Filter.atTop := by
    filter_upwards [hae, ae_restrict_mem (measurableSet_shadow hG)] with x hx hxsh
    have hev := eventually_overlap_eq_of_exhaustion hmono hsub hU hx
    have hfev : ∀ᶠ n in Filter.atTop, f n x = ω (overlap G x) := by
      filter_upwards [hev] with n hn
      simp only [f, Set.indicator_of_mem (hn.2 hxsh), hn.1]
    rw [Filter.liminf_congr hfev, Filter.liminf_const]
  have hterm : ∀ n, ∫⁻ x in shadow G, f n x ≤ ENNReal.ofReal C * volume (shadow G) := by
    intro n
    have hshsub : shadow (Gseq n) ⊆ shadow G :=
      Set.iUnion_subset fun R => Set.subset_iUnion (fun R : G => rectangle R.1) ⟨R.1, hsub n R.2⟩
    have hint : ∫⁻ x in shadow G, f n x = ∫⁻ x in shadow (Gseq n), ω (overlap (Gseq n) x) := by
      rw [setLIntegral_indicator (measurableSet_shadow (hfin n).countable),
        Set.inter_eq_left.mpr hshsub]
    rw [hint]
    exact (hbound (Gseq n) (hsub n) (hfin n) (Sparse.mono' (hsub n) hsp)).trans
      (mul_le_mul' le_rfl (measure_mono hshsub))
  calc ∫⁻ x in shadow G, ω (overlap G x)
      = ∫⁻ x in shadow G, Filter.liminf (fun n => f n x) Filter.atTop :=
        lintegral_congr_ae hlim
    _ ≤ Filter.liminf (fun n => ∫⁻ x in shadow G, f n x) Filter.atTop :=
        lintegral_liminf_le hfmeas
    _ ≤ ENNReal.ofReal C * volume (shadow G) :=
        Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hterm).frequently

/-- **Fatou passage for finite-measure shadows** (the transfer under generation relabelling).
For countable `η`-sparse `G` (`0 < η`) with `|sh G| < ∞`, arbitrary
`ω : ℝ≥0∞ → ℝ≥0∞`, and arbitrary `C : ℝ`, the finite-subfamily `ω`-overlap bound
with constant `C` passes to `G`. -/
public theorem sparse_countable_of_finite_shadow {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} (hG : G.Countable) {eta : ℝ} (heta : 0 < eta)
    {ω : ℝ≥0∞ → ℝ≥0∞} {C : ℝ} (hsp : Sparse eta G) (hfin : volume (shadow G) ≠ ∞)
    (hbound : ∀ H ⊆ G, H.Finite → Sparse eta H →
      ∫⁻ x in shadow H, ω (overlap H x) ≤ ENNReal.ofReal C * volume (shadow H)) :
    ∫⁻ x in shadow G, ω (overlap G x) ≤ ENNReal.ofReal C * volume (shadow G) := by
  exact sparse_countable_of_ae_finite hG hsp
    (ae_overlap_lt_top_of_sparse hG heta hsp hfin) hbound

/-- **Finite-to-countable sparse extension (`0 < C`)**. For a countable ambient
family `E`, fixed `0 < η`, arbitrary `ω : ℝ≥0∞ → ℝ≥0∞`, and `0 < C`, the sparse
overlap bound on finite `η`-sparse subfamilies extends to all `η`-sparse
subfamilies of `E`: if `|sh G| = ∞` then `C |sh G| = ∞`, and if `|sh G| < ∞`
then `sparse_countable_of_finite_shadow` applies. -/
public theorem countableSparse_of_finite_pos {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} (hE : E.Countable) {eta : ℝ} (heta : 0 < eta)
    {ω : ℝ≥0∞ → ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (hfin : SparseOverlapBound E eta ω C) :
    CountableSparseOverlapBound E eta ω C := by
  intro G hGE hsp
  by_cases hvol : volume (shadow G) = ∞
  · rw [hvol, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  · exact sparse_countable_of_finite_shadow (hE.mono hGE) heta hsp hvol
      fun H hHG hHfin hHsp => hfin H (hHG.trans hGE) hHfin hHsp

/-- **Finite-to-countable sparse extension when `ω(∞) = 0`**. When `ω ∞ = 0`,
the sparse overlap bound on finite `η`-sparse subfamilies extends to all
`η`-sparse subfamilies of a countable family `E` for every `C : ℝ` (including
`C ≤ 0` and infinite-measure shadows), via eventual constancy on `{h_G < ∞}`
and Fatou's lemma. -/
public theorem countableSparse_of_finite_of_top_zero {m : ℕ} {d : Fin m → ℕ}
    {E : Set (Rectangle d)} (hE : E.Countable) {eta : ℝ}
    {ω : ℝ≥0∞ → ℝ≥0∞} (hω : ω ∞ = 0) {C : ℝ}
    (hfin : SparseOverlapBound E eta ω C) :
    CountableSparseOverlapBound E eta ω C := by
  intro G hGE hsp
  have hGc : G.Countable := hE.mono hGE
  obtain ⟨Gseq, hmono, hGfin, hsub, hU⟩ := exists_finite_exhaustion hGc
  let f : ℕ → Point d → ℝ≥0∞ :=
    fun n x => (shadow (Gseq n)).indicator (fun y => ω (overlap (Gseq n) y)) x
  have hfmeas : ∀ n, Measurable (f n) := fun n =>
    (measurable_comp_overlap (hGfin n) ω).indicator (measurableSet_shadow (hGfin n).countable)
  have hle : ∀ᵐ x ∂(volume.restrict (shadow G)),
      ω (overlap G x) ≤ Filter.liminf (fun n => f n x) Filter.atTop := by
    filter_upwards [ae_restrict_mem (measurableSet_shadow hGc)] with x hxsh
    by_cases hx : overlap G x = ∞
    · rw [hx, hω]
      exact zero_le
    · have hev := eventually_overlap_eq_of_exhaustion hmono hsub hU hx
      have hfev : ∀ᶠ n in Filter.atTop, f n x = ω (overlap G x) := by
        filter_upwards [hev] with n hn
        simp only [f, Set.indicator_of_mem (hn.2 hxsh), hn.1]
      rw [Filter.liminf_congr hfev, Filter.liminf_const]
  have hterm : ∀ n, ∫⁻ x in shadow G, f n x ≤ ENNReal.ofReal C * volume (shadow G) := by
    intro n
    have hshsub : shadow (Gseq n) ⊆ shadow G :=
      Set.iUnion_subset fun R => Set.subset_iUnion (fun R : G => rectangle R.1) ⟨R.1, hsub n R.2⟩
    have hint : ∫⁻ x in shadow G, f n x = ∫⁻ x in shadow (Gseq n), ω (overlap (Gseq n) x) := by
      rw [setLIntegral_indicator (measurableSet_shadow (hGfin n).countable),
        Set.inter_eq_left.mpr hshsub]
    rw [hint]
    exact (hfin (Gseq n) ((hsub n).trans hGE) (hGfin n) (Sparse.mono' (hsub n) hsp)).trans
      (mul_le_mul' le_rfl (measure_mono hshsub))
  calc ∫⁻ x in shadow G, ω (overlap G x)
      ≤ ∫⁻ x in shadow G, Filter.liminf (fun n => f n x) Filter.atTop :=
        lintegral_mono_ae hle
    _ ≤ Filter.liminf (fun n => ∫⁻ x in shadow G, f n x) Filter.atTop :=
        lintegral_liminf_le hfmeas
    _ ≤ ENNReal.ofReal C * volume (shadow G) :=
        Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hterm).frequently

/-- For an increasing exhaustion `F_n ↑ G`, the maximal function over `G` is the
pointwise supremum of the maximal functions over `F_n`. -/
public theorem maximal_eq_iSup_of_exhaustion {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} {Fseq : ℕ → Set (Rectangle d)}
    (hsub : ∀ n, Fseq n ⊆ G) (hU : (⋃ n, Fseq n) = G)
    (f : Point d → ℝ) (x : Point d) :
    setAverageMaximal volume rectangle G f x = ⨆ n, maximal (Fseq n) f x := by
  apply le_antisymm
  · unfold setAverageMaximal
    refine iSup₂_le fun R hR => iSup_le fun hxR => ?_
    have hRU : R ∈ ⋃ n, Fseq n := hU.symm ▸ hR
    obtain ⟨n, hRn⟩ := Set.mem_iUnion.mp hRU
    refine le_iSup_of_le n ?_
    unfold maximal
    exact le_iSup₂_of_le R hRn (le_iSup_of_le hxR le_rfl)
  · exact iSup_le fun n => setAverageMaximal_mono volume rectangle (hsub n) f x

/-- Countable exhaustion for the endpoint estimate: if `G` is countable and
every finite subfamily satisfies the endpoint inequality with power `α` and
constant `C` for measurable locally integrable functions, then `G` satisfies
`EndpointBound volume rectangle G α C`. -/
public theorem endpoint_countable_of_finite {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} (hG : G.Countable) {α C : ℝ}
    (hfin : ∀ F ⊆ G, F.Finite → ∀ f : Point d → ℝ, Measurable f →
      LocallyIntegrable f volume → ∀ lam : ℝ, 0 < lam →
      volume {x | ENNReal.ofReal lam < maximal F f x} ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam))) :
    EndpointBound volume rectangle G α C := by
  intro f hf lam hlam
  set f₀ := hf.aestronglyMeasurable.aemeasurable.mk f with hf₀
  have hf₀m : Measurable f₀ := hf.aestronglyMeasurable.aemeasurable.measurable_mk
  have hff₀ : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hf₀ : LocallyIntegrable f₀ volume := hf.congr hff₀
  have hlevel : {x | ENNReal.ofReal lam < setAverageMaximal volume rectangle G f x} =
      {x | ENNReal.ofReal lam < setAverageMaximal volume rectangle G f₀ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, setAverageMaximal_congr_ae hff₀ x]
  have hint : ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f x| / lam)) =
      ∫⁻ x, ENNReal.ofReal (logOrliczReal α (|f₀ x| / lam)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hff₀] with x hx
    rw [hx]
  rw [hlevel, hint]
  obtain ⟨Fseq, hmono, hFfin, hFsub, hFU⟩ := exists_finite_exhaustion hG
  have hU : {x | ENNReal.ofReal lam < setAverageMaximal volume rectangle G f₀ x} =
      ⋃ n, {x | ENNReal.ofReal lam < maximal (Fseq n) f₀ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion,
      maximal_eq_iSup_of_exhaustion hFsub hFU f₀ x, lt_iSup_iff]
  have hSmono : Monotone fun n => {x | ENNReal.ofReal lam < maximal (Fseq n) f₀ x} :=
    fun _ _ h x hx => lt_of_lt_of_le hx (setAverageMaximal_mono volume rectangle (hmono h) f₀ x)
  rw [hU, hSmono.measure_iUnion]
  exact iSup_le fun n => hfin (Fseq n) (hFsub n) (hFfin n) f₀ hf₀m hf₀ lam hlam

/-- Countable exhaustion for the `L^p` estimate (`1 < p`): if `G` is countable
and every finite subfamily satisfies the `L^p` integral inequality with constant
`C` for measurable functions, then `G` satisfies `LpMaximalBound G p C`. -/
public theorem lp_countable_of_finite {m : ℕ} {d : Fin m → ℕ}
    {G : Set (Rectangle d)} (hG : G.Countable) {p C : ℝ} (hp : 1 < p)
    (hfin : ∀ F ⊆ G, F.Finite → ∀ f : Point d → ℝ, Measurable f →
      ∫⁻ x, maximal F f x ^ p ≤ ENNReal.ofReal C ^ p * ∫⁻ x, ENNReal.ofReal |f x| ^ p) :
    LpMaximalBound G p C := by
  have hp0 : (0 : ℝ) < p := by linarith
  intro f hf
  set f₀ := hf.mk f with hf₀
  have hf₀m : Measurable f₀ := hf.measurable_mk
  have hff₀ : f =ᵐ[volume] f₀ := hf.ae_eq_mk
  have hM : setAverageMaximal volume rectangle G f = setAverageMaximal volume rectangle G f₀ :=
    funext fun x => setAverageMaximal_congr_ae hff₀ x
  rw [hM, eLpNorm_congr_ae hff₀]
  obtain ⟨Fseq, hmono, hFfin, hFsub, hFU⟩ := exists_finite_exhaustion hG
  have hsup : ∀ x, setAverageMaximal volume rectangle G f₀ x ^ p =
      ⨆ n, maximal (Fseq n) f₀ x ^ p := by
    intro x
    rw [maximal_eq_iSup_of_exhaustion hFsub hFU f₀ x]
    exact (ENNReal.monotone_rpow_of_nonneg hp0.le).map_iSup_of_continuousAt
      (ENNReal.continuous_rpow_const.continuousAt) (ENNReal.zero_rpow_of_pos hp0)
  have hint : ∫⁻ x, setAverageMaximal volume rectangle G f₀ x ^ p ≤
      ENNReal.ofReal C ^ p * ∫⁻ x, ENNReal.ofReal |f₀ x| ^ p := by
    simp_rw [hsup]
    rw [lintegral_iSup (f := fun n x => maximal (Fseq n) f₀ x ^ p)
      (fun n => (measurable_setAverageMaximal (hFfin n).countable f₀).pow_const p)
      (fun _ _ h x => ENNReal.rpow_le_rpow
        (setAverageMaximal_mono volume rectangle (hmono h) f₀ x) hp0.le)]
    exact iSup_le fun n => hfin (Fseq n) (hFsub n) (hFfin n) f₀ hf₀m
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top (measurable_setAverageMaximal hG f₀).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp0)
      ENNReal.ofReal_ne_top hf₀m.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  simp only [eNorm_eq_self, Real.eNorm_eq_ofReal_abs]
  calc (∫⁻ x, setAverageMaximal volume rectangle G f₀ x ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal C ^ p * ∫⁻ x, ENNReal.ofReal |f₀ x| ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal C * (∫⁻ x, ENNReal.ofReal |f₀ x| ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end

end Zygmund.DyadicFamilies.HalfOpen.Relabelling.Countable
