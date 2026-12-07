module

public import Zygmund.FixedFamily.HalfOpen.RectangleFamilies
public import Zygmund.Counting.FiniteFamilies.FixedFamily
public import Zygmund.Weights.Definitions

/-!
# Sparse overlap limits, null open-subfamily reduction, and infinite shadows

This module formalizes the limit passages and reduction arguments for sparse overlap
estimates for countable families of rectangles:

* **Injectivity of geometric rectangle maps:** The maps `rectangleIco` (lower-closed,
  upper-open) and `fun R => interior (rectangle R)` (open) are injective on `Rectangle d`
  (joining `Weighted.rectangle_injective` for lower-open, upper-closed boxes). Consequently,
  `setOverlap S G` agrees pointwise with the sum of indicators over the geometric family
  `S '' G`, matching `h_G = ∑_{I ∈ G} 1_I`.
* **Infinite and zero shadows:** Explicit helpers handle the degenerate regimes
  `μ(sh(G)) = ∞` (where both moment and exponential bounds hold trivially in `ℝ≥0∞` for
  positive constants) and `μ(sh(G)) = 0` (where `h_G = 0` `μ`-almost everywhere).
* **Finite-to-countable passage:** Exhausting a countable family `G` of measurable sets by
  increasing finite subfamilies `F_n ↑ G` gives `setShadow S (F_n) ↑ setShadow S G` and
  `setOverlap S (F_n) ↑ setOverlap S G` pointwise, passing both `L^q(μ)` moment bounds
  (`q > 0`) and exponential overlap integrals from finite subfamilies to `G` by monotone
  convergence, without requiring `μ(sh(G)) < ∞`.
* **Null open-subfamily reduction:** For a locally finite Borel measure `μ` on `Point d` and
  an arbitrary (possibly uncountable) `η`-sparse family `G` of open sets (`η > 0`),
  `σ`-finiteness of `μ` implies that `G₊ = {R ∈ G | μ(S R) ≠ 0}` is countable, while the
  remaining open `μ`-null members have a countable subcover by second countability and hence
  form a `μ`-null union. Thus `setShadow S G₊ =ᵐ[μ] setShadow S G`,
  `μ(setShadow S G₊) = μ(setShadow S G)`, and `setOverlap S G₊ =ᵐ[μ] setOverlap S G`,
  reducing arbitrary open `η`-sparse families to countable (and hence finite) subfamilies.
* **Coordinate-box (`rectangle R`, lower-open and upper-closed) passage:** Finite-to-countable
  moment and exponential overlap transfers for `Weighted.overlap` and `Weighted.shadow`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Zygmund.DyadicFamilies.HalfOpen.Exhaustion.SparseLimits

open Zygmund.RectangleGeometry
open Zygmund.Endpoint.Specification
open Zygmund.Weighted
open Zygmund.DyadicFamilies.FixedFamily

/-! ## Injectivity of geometric rectangle maps and identification of `setOverlap` -/

/-- Distinct corner data give distinct half-open (`[lower, upper)`) rectangles `rectangleIco`. -/
public theorem rectangleIco_injective {m : ℕ} {d : Fin m → ℕ} :
    Function.Injective (rectangleIco (d := d)) := by
  intro R R' h
  have hsub : ∀ {A B : Rectangle d}, rectangleIco A ⊆ rectangleIco B →
      ∀ i j, (B i).lower j ≤ (A i).lower j ∧ (A i).upper j ≤ (B i).upper j := by
    intro A B hAB i j
    classical
    let x : Point d :=
      fun k => (A ((finSigmaFinEquiv (n := d)).symm k).1).lower ((finSigmaFinEquiv (n := d)).symm k).2
    have hx_apply : ∀ i' j', x (finSigmaFinEquiv (n := d) ⟨i', j'⟩) = (A i').lower j' := by
      intro i' j'
      dsimp only [x]
      generalize hp : (finSigmaFinEquiv (n := d)).symm (finSigmaFinEquiv (n := d) ⟨i', j'⟩) = p
      have hpeq : p = ⟨i', j'⟩ := hp.symm.trans ((finSigmaFinEquiv (n := d)).symm_apply_apply ⟨i', j'⟩)
      subst hpeq
      rfl
    have hx : x ∈ rectangleIco A := by
      intro i' j'
      rw [hx_apply i' j']
      exact ⟨le_rfl, (A i').lower_lt_upper j'⟩
    refine ⟨?_, ?_⟩
    · have hB := (hAB hx i j).1
      rwa [hx_apply i j] at hB
    · by_contra hlt
      push Not at hlt
      let t : ℝ := max ((A i).lower j) ((B i).upper j)
      let y : Point d := Function.update x (finSigmaFinEquiv (n := d) ⟨i, j⟩) t
      have hy : y ∈ rectangleIco A := by
        intro i' j'
        by_cases hk : finSigmaFinEquiv (n := d) ⟨i', j'⟩ = finSigmaFinEquiv (n := d) ⟨i, j⟩
        · have heq := (finSigmaFinEquiv (n := d)).injective hk
          cases heq
          simp only [y, Function.update_self]
          exact ⟨le_max_left _ _, max_lt ((A i).lower_lt_upper j) hlt⟩
        · simp only [y, Function.update_of_ne hk]
          exact hx i' j'
      have hBy := (hAB hy i j).2
      simp only [y, Function.update_self] at hBy
      exact (not_le_of_gt hBy) (le_max_right _ _)
  have h1 := hsub h.subset
  have h2 := hsub h.symm.subset
  funext i
  exact le_antisymm
    (BoxIntegral.Box.le_iff_bounds.2 ⟨fun j => (h1 i j).1, fun j => (h1 i j).2⟩)
    (BoxIntegral.Box.le_iff_bounds.2 ⟨fun j => (h2 i j).1, fun j => (h2 i j).2⟩)

/-- Distinct corner data give distinct open rectangles `interior (rectangle R)`. -/
public theorem interior_rectangle_injective {m : ℕ} {d : Fin m → ℕ} :
    Function.Injective (fun R : Rectangle d => interior (rectangle R)) := by
  intro R R' h
  have hsub : ∀ {A B : Rectangle d},
      interior (rectangle A) ⊆ interior (rectangle B) →
      ∀ i j, (B i).lower j ≤ (A i).lower j ∧ (A i).upper j ≤ (B i).upper j := by
    intro A B hAB i j
    classical
    let openBox : Set (Point d) :=
      ⋂ p : Σ a : Fin m, Fin (d a),
        {x : Point d | (A p.1).lower p.2 < x (finSigmaFinEquiv (n := d) p) ∧
          x (finSigmaFinEquiv (n := d) p) < (A p.1).upper p.2}
    have hopenBox_open : IsOpen openBox := by
      refine isOpen_iInter_of_finite fun p => ?_
      exact isOpen_Ioo.preimage (continuous_apply (finSigmaFinEquiv (n := d) p))
    have hopenBox_sub_rectA : openBox ⊆ rectangle A := by
      intro x hx i' j'
      have hp := (mem_iInter.1 hx) ⟨i', j'⟩
      exact ⟨hp.1, hp.2.le⟩
    have hopenBox_sub_rectB : openBox ⊆ rectangle B :=
      (hopenBox_open.subset_interior_iff.2 hopenBox_sub_rectA).trans (hAB.trans interior_subset)
    let mid : Point d := fun k =>
      ((A ((finSigmaFinEquiv (n := d)).symm k).1).lower ((finSigmaFinEquiv (n := d)).symm k).2 +
        (A ((finSigmaFinEquiv (n := d)).symm k).1).upper ((finSigmaFinEquiv (n := d)).symm k).2) / 2
    have hmid_apply : ∀ p : Σ a : Fin m, Fin (d a),
        mid (finSigmaFinEquiv (n := d) p) = ((A p.1).lower p.2 + (A p.1).upper p.2) / 2 := by
      intro p
      dsimp only [mid]
      generalize hq : (finSigmaFinEquiv (n := d)).symm (finSigmaFinEquiv (n := d) p) = q
      have hqeq : q = p := hq.symm.trans ((finSigmaFinEquiv (n := d)).symm_apply_apply p)
      subst hqeq
      rfl
    have hmid : mid ∈ openBox := by
      refine mem_iInter.2 fun p => ?_
      have hlt := (A p.1).lower_lt_upper p.2
      change (A p.1).lower p.2 < mid (finSigmaFinEquiv (n := d) p) ∧
        mid (finSigmaFinEquiv (n := d) p) < (A p.1).upper p.2
      rw [hmid_apply p]
      constructor <;> linarith
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      let t : ℝ := ((A i).lower j + min ((A i).upper j) ((B i).lower j)) / 2
      have ht_lo : (A i).lower j < t := by
        have hmin : (A i).lower j < min ((A i).upper j) ((B i).lower j) :=
          lt_min ((A i).lower_lt_upper j) hlt
        dsimp [t]
        linarith
      have ht_hi : t < (A i).upper j := by
        have h1 : min ((A i).upper j) ((B i).lower j) ≤ (A i).upper j := min_le_left _ _
        have h2 := (A i).lower_lt_upper j
        dsimp [t]
        linarith
      have ht_B : t < (B i).lower j := by
        have h1 : min ((A i).upper j) ((B i).lower j) ≤ (B i).lower j := min_le_right _ _
        dsimp [t]
        linarith
      let y : Point d := Function.update mid (finSigmaFinEquiv (n := d) ⟨i, j⟩) t
      have hy : y ∈ openBox := by
        refine mem_iInter.2 fun p => ?_
        by_cases hk : finSigmaFinEquiv (n := d) p = finSigmaFinEquiv (n := d) ⟨i, j⟩
        · have heq := (finSigmaFinEquiv (n := d)).injective hk
          cases heq
          change (A i).lower j < y (finSigmaFinEquiv (n := d) ⟨i, j⟩) ∧
            y (finSigmaFinEquiv (n := d) ⟨i, j⟩) < (A i).upper j
          simp only [y, Function.update_self]
          exact ⟨ht_lo, ht_hi⟩
        · change (A p.1).lower p.2 < y (finSigmaFinEquiv (n := d) p) ∧
            y (finSigmaFinEquiv (n := d) p) < (A p.1).upper p.2
          simp only [y, Function.update_of_ne hk]
          exact (mem_iInter.1 hmid) p
      have hBy := (hopenBox_sub_rectB hy i j).1
      simp only [y, Function.update_self] at hBy
      linarith
    · by_contra hlt
      push Not at hlt
      let t : ℝ := (max ((A i).lower j) ((B i).upper j) + (A i).upper j) / 2
      have ht_lo : (A i).lower j < t := by
        have h1 : (A i).lower j ≤ max ((A i).lower j) ((B i).upper j) := le_max_left _ _
        have h2 := (A i).lower_lt_upper j
        dsimp [t]
        linarith
      have ht_hi : t < (A i).upper j := by
        have hmax : max ((A i).lower j) ((B i).upper j) < (A i).upper j :=
          max_lt ((A i).lower_lt_upper j) hlt
        dsimp [t]
        linarith
      have ht_B : (B i).upper j < t := by
        have h1 : (B i).upper j ≤ max ((A i).lower j) ((B i).upper j) := le_max_right _ _
        dsimp [t]
        linarith
      let y : Point d := Function.update mid (finSigmaFinEquiv (n := d) ⟨i, j⟩) t
      have hy : y ∈ openBox := by
        refine mem_iInter.2 fun p => ?_
        by_cases hk : finSigmaFinEquiv (n := d) p = finSigmaFinEquiv (n := d) ⟨i, j⟩
        · have heq := (finSigmaFinEquiv (n := d)).injective hk
          cases heq
          change (A i).lower j < y (finSigmaFinEquiv (n := d) ⟨i, j⟩) ∧
            y (finSigmaFinEquiv (n := d) ⟨i, j⟩) < (A i).upper j
          simp only [y, Function.update_self]
          exact ⟨ht_lo, ht_hi⟩
        · change (A p.1).lower p.2 < y (finSigmaFinEquiv (n := d) p) ∧
            y (finSigmaFinEquiv (n := d) p) < (A p.1).upper p.2
          simp only [y, Function.update_of_ne hk]
          exact (mem_iInter.1 hmid) p
      have hBy := (hopenBox_sub_rectB hy i j).2
      simp only [y, Function.update_self] at hBy
      linarith
  have h1 := hsub h.subset
  have h2 := hsub h.symm.subset
  funext i
  exact le_antisymm
    (BoxIntegral.Box.le_iff_bounds.2 ⟨fun j => (h1 i j).1, fun j => (h1 i j).2⟩)
    (BoxIntegral.Box.le_iff_bounds.2 ⟨fun j => (h2 i j).1, fun j => (h2 i j).2⟩)

/-- Whenever `S` is injective on `Rectangle d`, `setOverlap S G` equals the sum of indicators
over the geometric family `S '' G` (`h_G = ∑_{I ∈ G} 1_I`). -/
public theorem setOverlap_eq_tsum_image {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} (hS : Function.Injective S)
    (G : Set (Rectangle d)) (x : Point d) :
    setOverlap S G x = ∑' I : (S '' G : Set (Set (Point d))),
      I.1.indicator (fun _ => (1 : ℝ≥0∞)) x := by
  let e : G ≃ (S '' G : Set (Set (Point d))) :=
    Equiv.ofBijective (fun R : G => ⟨S R.1, ⟨R.1, R.2, rfl⟩⟩)
      ⟨fun a b hab => Subtype.ext (hS (congrArg (fun x : (S '' G : Set (Set (Point d))) => x.1) hab)),
       fun ⟨_, R, hR, hSR⟩ => ⟨⟨R, hR⟩, Subtype.ext hSR⟩⟩
  exact e.tsum_eq fun I => I.1.indicator (fun _ => (1 : ℝ≥0∞)) x

/-! ## Monotonicity, infinite/zero shadows, and monotone family limits -/

/-- The shadow increases with the family. -/
public theorem setShadow_mono {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {F G : Set (Rectangle d)} (hFG : F ⊆ G) :
    setShadow S F ⊆ setShadow S G := by
  intro x hx
  simp only [setShadow, mem_iUnion] at hx ⊢
  obtain ⟨⟨R, hR⟩, hxR⟩ := hx
  exact ⟨⟨R, hFG hR⟩, hxR⟩

/-- The overlap function increases pointwise with the family. -/
public theorem setOverlap_mono {m : ℕ} {d : Fin m → ℕ}
    {S : Rectangle d → Set (Point d)} {F G : Set (Rectangle d)} (hFG : F ⊆ G) (x : Point d) :
    setOverlap S F x ≤ setOverlap S G x := by
  classical
  simp only [setOverlap, tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let emb : F ↪ G :=
    ⟨fun R => ⟨R.1, hFG R.2⟩, fun a b h => Subtype.ext (congrArg (fun z : G => z.1) h)⟩
  refine le_trans ?_
    (le_iSup (fun t : Finset G => ∑ R ∈ t, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x) (s.map emb))
  rw [Finset.sum_map]
  exact le_rfl

/-- If the shadow of `G` is `μ`-null, then `setOverlap S G` vanishes `μ`-almost everywhere. -/
public theorem setOverlap_ae_zero_of_measure_shadow_eq_zero {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (h0 : μ (setShadow S G) = 0) :
    setOverlap S G =ᵐ[μ] 0 := by
  filter_upwards [compl_mem_ae_iff.2 h0] with x hx
  simp only [Pi.zero_apply, setOverlap]
  rw [tsum_eq_zero_iff]
  intro R
  have hxR : x ∉ S R.1 := fun h => hx (mem_iUnion.2 ⟨R, h⟩)
  simp [hxR]

/-- Infinite-shadow regime for `L^q(μ)` moment bounds: when `μ(U) = ∞`, `M > 0`, and `q > 0`,
the right-hand side `M * μ(U)^{1/q}` is `∞`. -/
public theorem eLpNorm_le_of_measure_eq_top {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {U : Set X} (hU : μ U = ⊤) (H : X → ℝ≥0∞)
    {M : ℝ≥0∞} (hM : M ≠ 0) {q : ℝ} (hq : 0 < q) :
    eLpNorm H (ENNReal.ofReal q) μ ≤ M * μ U ^ (1 / q) := by
  rw [hU, ENNReal.top_rpow_of_pos (one_div_pos.2 hq), ENNReal.mul_top hM]
  exact le_top

/-- Infinite-shadow regime for exponential overlap integrals: when `μ(U) = ∞` and `C ≠ 0`,
the right-hand side `C * μ(U)` is `∞`. -/
public theorem setLIntegral_le_of_measure_eq_top {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {U : Set X} (hU : μ U = ⊤) (F : X → ℝ≥0∞)
    {C : ℝ≥0∞} (hC : C ≠ 0) :
    ∫⁻ x in U, F x ∂μ ≤ C * μ U := by
  rw [hU, ENNReal.mul_top hC]
  exact le_top

/-- The shadow of a countable union of families is the union of their shadows. -/
public theorem setShadow_iUnion_eq {m : ℕ} {d : Fin m → ℕ}
    (S : Rectangle d → Set (Point d)) (F : ℕ → Set (Rectangle d)) :
    setShadow S (⋃ N, F N) = ⋃ N, setShadow S (F N) := by
  ext x
  simp only [setShadow, mem_iUnion, Subtype.exists]
  constructor
  · rintro ⟨R, ⟨N, hRN⟩, hxR⟩
    exact ⟨N, R, hRN, hxR⟩
  · rintro ⟨N, R, hRN, hxR⟩
    exact ⟨R, ⟨N, hRN⟩, hxR⟩

/-- Along an increasing sequence of families `F_n`, the overlap of `⋃_n F_n` is the pointwise
supremum of the overlaps of `F_n`. -/
public theorem setOverlap_iUnion_eq_iSup {m : ℕ} {d : Fin m → ℕ}
    (S : Rectangle d → Set (Point d)) {F : ℕ → Set (Rectangle d)} (hF : Monotone F)
    (x : Point d) :
    setOverlap S (⋃ N, F N) x = ⨆ N, setOverlap S (F N) x := by
  classical
  apply le_antisymm
  · rw [setOverlap, tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hex : ∀ R ∈ s, ∃ N : ℕ, R.1 ∈ F N := fun R _ => mem_iUnion.1 R.2
    choose idx hidx using hex
    let M : ℕ := s.attach.sup fun R => idx R.1 R.2
    have hmem : ∀ R ∈ s, R.1 ∈ F M := fun R hR =>
      hF (Finset.le_sup (f := fun R : {y // y ∈ s} => idx R.1 R.2) (Finset.mem_attach s ⟨R, hR⟩))
        (hidx R hR)
    let emb : {R // R ∈ s} ↪ F M :=
      ⟨fun R => ⟨R.1.1, hmem R.1 R.2⟩,
       fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : F M => z.1) h))⟩
    calc ∑ R ∈ s, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x
        = ∑ R ∈ s.attach, (S R.1.1).indicator (fun _ => (1 : ℝ≥0∞)) x :=
          (Finset.sum_attach s fun R => (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x).symm
      _ = ∑ R ∈ s.attach.map emb, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x := by
          rw [Finset.sum_map]
          rfl
      _ ≤ setOverlap S (F M) x := by
          rw [setOverlap, tsum_eq_iSup_sum]
          exact le_iSup
            (fun t : Finset (F M) => ∑ R ∈ t, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x)
            (s.attach.map emb)
      _ ≤ ⨆ N, setOverlap S (F N) x := le_iSup (fun N => setOverlap S (F N) x) M
  · exact iSup_le fun N => setOverlap_mono (subset_iUnion F N) x

/-- Every countable set `G` is the union of an increasing sequence of finite subsets. -/
public theorem exists_monotone_finite_union_eq {α : Type*} {G : Set α} (hG : G.Countable) :
    ∃ F : ℕ → Set α, Monotone F ∧ (∀ N, F N ⊆ G ∧ (F N).Finite) ∧ G = ⋃ N, F N := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, fun _ _ _ => Subset.rfl, fun _ => ⟨Subset.rfl, finite_empty⟩, by simp⟩
  · obtain ⟨e, rfl⟩ := hG.exists_eq_range hne
    refine ⟨fun N => e '' Iic N, fun a b hab => image_mono (Iic_subset_Iic.2 hab),
      fun N => ⟨image_subset_range _ _, (finite_Iic N).image e⟩, ?_⟩
    ext x
    simp only [mem_range, mem_iUnion, mem_image, mem_Iic]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, n, le_rfl, rfl⟩
    · rintro ⟨_, n, _, rfl⟩
      exact ⟨n, rfl⟩

/-! ## Finite-to-countable passage for sparse overlap -/

/-- Finite-to-countable passage for `L^q(μ)` overlap moment bounds (`q > 0`, finite or
infinite shadow): for countable `G` with measurable members, a uniform bound over finite
subfamilies passes to `G` by monotone convergence. -/
public theorem eLpNorm_setOverlap_le_of_finite_countable {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) (hS : ∀ R ∈ G, MeasurableSet (S R))
    {c M : ℝ≥0∞} {q : ℝ} (hq : 0 < q)
    (hfin : ∀ F ⊆ G, F.Finite →
      eLpNorm (fun x => c * setOverlap S F x) (ENNReal.ofReal q) μ ≤
        M * μ (setShadow S F) ^ (1 / q)) :
    eLpNorm (fun x => c * setOverlap S G x) (ENNReal.ofReal q) μ ≤
      M * μ (setShadow S G) ^ (1 / q) := by
  classical
  obtain ⟨F, hFm, hFsub, hGeq⟩ := exists_monotone_finite_union_eq hG
  have hmeas : ∀ N, Measurable fun x => c * setOverlap S (F N) x := by
    intro N
    have hfinN : (F N).Finite := (hFsub N).2
    have hts : setOverlap S (F N) =
        fun x => ∑ R ∈ hfinN.toFinset, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      funext x
      calc setOverlap S (F N) x
          = setOverlap S (hfinN.toFinset : Set (Rectangle d)) x := by
            rw [hfinN.coe_toFinset]
        _ = ∑ R ∈ hfinN.toFinset, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x :=
            Finset.tsum_subtype hfinN.toFinset fun R => (S R).indicator (fun _ => (1 : ℝ≥0∞)) x
    rw [hts]
    refine measurable_const.mul (Finset.measurable_sum _ fun R hR => ?_)
    exact measurable_const.indicator (hS R ((hFsub N).1 (hfinN.mem_toFinset.1 hR)))
  have hmono : ∀ x, Monotone fun N => c * setOverlap S (F N) x := fun x a b hab =>
    mul_le_mul' le_rfl (setOverlap_mono (hFm hab) x)
  have heq : (fun x => c * setOverlap S G x) = fun x => ⨆ N, c * setOverlap S (F N) x := by
    funext x
    rw [hGeq, setOverlap_iUnion_eq_iSup S hFm x, ENNReal.mul_iSup]
  rw [heq, eLpNorm_iSup_nat_of_monotone hq hmeas hmono]
  refine iSup_le fun N => ?_
  calc eLpNorm (fun x => c * setOverlap S (F N) x) (ENNReal.ofReal q) μ
      ≤ M * μ (setShadow S (F N)) ^ (1 / q) := hfin (F N) (hFsub N).1 (hFsub N).2
    _ ≤ M * μ (setShadow S G) ^ (1 / q) := by
        refine mul_le_mul' le_rfl
          (ENNReal.rpow_le_rpow (measure_mono (setShadow_mono (hFsub N).1)) ?_)
        positivity

/-- Finite-to-countable passage for exponential overlap integrals (`β > 0`, `c ≥ 0`, `s ≥ 0`,
finite or infinite shadow): for countable `G` with measurable members, a uniform bound over
finite subfamilies passes to `G` by monotone convergence. -/
public theorem lintegral_exp_setOverlap_le_of_finite_countable {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hG : G.Countable) (hS : ∀ R ∈ G, MeasurableSet (S R))
    {β c s : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (hs : 0 ≤ s) {C : ℝ≥0∞}
    (hfin : ∀ F ⊆ G, F.Finite →
      ∫⁻ x in setShadow S F,
          exp (ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S F x) ^ (1 / β)) ∂μ ≤
        C * μ (setShadow S F)) :
    ∫⁻ x in setShadow S G,
        exp (ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S G x) ^ (1 / β)) ∂μ ≤
      C * μ (setShadow S G) := by
  classical
  have _ := And.intro hc hs
  have hexp_mono : Monotone exp := by
    intro a b hab
    rcases eq_or_ne b ⊤ with rfl | hb
    · simp [exp_top']
    · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
      rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
        exp_ofReal' ENNReal.toReal_nonneg, exp_ofReal' ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (ENNReal.toReal_mono hb hab))
  have hexp_meas : Measurable exp := hexp_mono.measurable
  have hexp_iSup : ∀ a : ℕ → ℝ≥0∞, exp (⨆ N, a N) = ⨆ N, exp (a N) := by
    intro a
    apply le_antisymm _ (iSup_le fun N => hexp_mono (le_iSup a N))
    rcases eq_or_ne (⨆ N, a N) ⊤ with htop | hfin
    · rw [htop, exp_top']
      by_contra hlt
      push Not at hlt
      have hSfin : (⨆ N, exp (a N)) ≠ ⊤ := hlt.ne
      let M : ℝ := (⨆ N, exp (a N)).toReal
      have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
      have hMeq : ENNReal.ofReal M = ⨆ N, exp (a N) := ENNReal.ofReal_toReal hSfin
      have hlt_top : ENNReal.ofReal M < ⨆ N, a N := by
        rw [htop]
        exact ENNReal.ofReal_lt_top
      obtain ⟨N, hN⟩ := lt_iSup_iff.1 hlt_top
      have hle : ENNReal.ofReal (M + 1) ≤ ENNReal.ofReal M := by
        calc ENNReal.ofReal (M + 1)
            ≤ ENNReal.ofReal (Real.exp M) := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp M])
          _ = exp (ENNReal.ofReal M) := (exp_ofReal' hM0).symm
          _ ≤ exp (a N) := hexp_mono hN.le
          _ ≤ ⨆ k, exp (a k) := le_iSup (fun k => exp (a k)) N
          _ = ENNReal.ofReal M := hMeq.symm
      have hle' : M + 1 ≤ M := (ENNReal.ofReal_le_ofReal_iff hM0).1 hle
      linarith
    · let L : ℝ := (⨆ N, a N).toReal
      have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
      have hLeq : ENNReal.ofReal L = ⨆ N, a N := ENNReal.ofReal_toReal hfin
      rw [← hLeq, exp_ofReal' hL0]
      by_contra hlt
      push Not at hlt
      have hSfin : (⨆ N, exp (a N)) ≠ ⊤ := (hlt.trans ENNReal.ofReal_lt_top).ne
      let y : ℝ := (⨆ N, exp (a N)).toReal
      have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
      have hyeq : ENNReal.ofReal y = ⨆ N, exp (a N) := ENNReal.ofReal_toReal hSfin
      have h1le : ENNReal.ofReal 1 ≤ ENNReal.ofReal y := by
        rw [hyeq, ← Real.exp_zero, ← exp_ofReal' le_rfl, ENNReal.ofReal_zero]
        exact (hexp_mono bot_le).trans (le_iSup (fun N => exp (a N)) 0)
      have hy1 : 1 ≤ y := (ENNReal.ofReal_le_ofReal_iff hy0).1 h1le
      have hypos : 0 < y := by linarith
      have hylt : y < Real.exp L := by
        rw [← hyeq] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos L)).1 hlt
      have hloglt : Real.log y < L := (Real.log_lt_iff_lt_exp hypos).2 hylt
      have hlog0 : 0 ≤ Real.log y := Real.log_nonneg hy1
      let mid : ℝ := (Real.log y + L) / 2
      have hmid0 : 0 ≤ mid := by dsimp [mid]; linarith
      have hmidlt : mid < L := by dsimp [mid]; linarith
      have hlt_sup : ENNReal.ofReal mid < ⨆ N, a N := by
        rw [← hLeq]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hmidlt
      obtain ⟨N, hN⟩ := lt_iSup_iff.1 hlt_sup
      have hexp_le : ENNReal.ofReal (Real.exp mid) ≤ ENNReal.ofReal y := by
        rw [← exp_ofReal' hmid0, hyeq]
        exact (hexp_mono hN.le).trans (le_iSup (fun k => exp (a k)) N)
      have hle' : Real.exp mid ≤ y := (ENNReal.ofReal_le_ofReal_iff hy0).1 hexp_le
      have hmid_le : mid ≤ Real.log y := by
        rw [← Real.exp_log hypos] at hle'
        exact Real.exp_le_exp.1 hle'
      dsimp [mid] at hmid_le
      linarith
  obtain ⟨F, hFm, hFsub, hGeq⟩ := exists_monotone_finite_union_eq hG
  have hshN_meas : ∀ N, MeasurableSet (setShadow S (F N)) := fun N => by
    have : Countable (F N) := ((hFsub N).2.countable).to_subtype
    exact MeasurableSet.iUnion fun R => hS R.1 ((hFsub N).1 R.2)
  have hshG_meas : MeasurableSet (setShadow S G) := by
    have : Countable G := hG.to_subtype
    exact MeasurableSet.iUnion fun R => hS R.1 R.2
  have hovN_meas : ∀ N, Measurable (setOverlap S (F N)) := by
    intro N
    have hfinN : (F N).Finite := (hFsub N).2
    have hts : setOverlap S (F N) =
        fun x => ∑ R ∈ hfinN.toFinset, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      funext x
      calc setOverlap S (F N) x
          = setOverlap S (hfinN.toFinset : Set (Rectangle d)) x := by
            rw [hfinN.coe_toFinset]
        _ = ∑ R ∈ hfinN.toFinset, (S R).indicator (fun _ => (1 : ℝ≥0∞)) x :=
            Finset.tsum_subtype hfinN.toFinset fun R => (S R).indicator (fun _ => (1 : ℝ≥0∞)) x
    rw [hts]
    exact Finset.measurable_sum _ fun R hR =>
      measurable_const.indicator (hS R ((hFsub N).1 (hfinN.mem_toFinset.1 hR)))
  let g : ℕ → Point d → ℝ≥0∞ := fun N x =>
    (setShadow S (F N)).indicator
      (fun y => exp (ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S (F N) y) ^ (1 / β))) x
  have hg_meas : ∀ N, Measurable (g N) := fun N =>
    (hexp_meas.comp (measurable_const.mul
      ((measurable_const.mul (hovN_meas N)).pow_const (1 / β)))).indicator (hshN_meas N)
  have hg_mono : Monotone g := by
    intro a b hab x
    dsimp only [g]
    by_cases hx : x ∈ setShadow S (F a)
    · rw [indicator_of_mem hx, indicator_of_mem (setShadow_mono (hFm hab) hx)]
      refine hexp_mono (mul_le_mul' le_rfl
        (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (setOverlap_mono (hFm hab) x)) ?_))
      positivity
    · rw [indicator_of_notMem hx]
      exact bot_le
  have hsup : ∀ x,
      (setShadow S G).indicator
        (fun y => exp (ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S G y) ^ (1 / β))) x =
      ⨆ N, g N x := by
    intro x
    by_cases hx : x ∈ setShadow S G
    · rw [indicator_of_mem hx]
      have hx' : x ∈ ⋃ N, setShadow S (F N) := by
        rwa [← setShadow_iUnion_eq, ← hGeq]
      obtain ⟨N₀, hN₀⟩ := mem_iUnion.1 hx'
      have hrpow_iSup :
          (⨆ N, ENNReal.ofReal s * setOverlap S (F N) x) ^ (1 / β) =
            ⨆ N, (ENNReal.ofReal s * setOverlap S (F N) x) ^ (1 / β) :=
        (ENNReal.orderIsoRpow (1 / β) (one_div_pos.2 hβ)).map_iSup _
      have harg : ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S G x) ^ (1 / β) =
          ⨆ N, ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S (F N) x) ^ (1 / β) := by
        rw [hGeq, setOverlap_iUnion_eq_iSup S hFm x, ENNReal.mul_iSup, hrpow_iSup, ENNReal.mul_iSup]
      rw [harg, hexp_iSup]
      apply le_antisymm
      · refine iSup_le fun N => ?_
        let M : ℕ := max N N₀
        have hNM : N ≤ M := le_max_left N N₀
        have hN₀M : N₀ ≤ M := le_max_right N N₀
        calc exp (ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S (F N) x) ^ (1 / β))
            ≤ exp (ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S (F M) x) ^ (1 / β)) := by
              refine hexp_mono (mul_le_mul' le_rfl
                (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (setOverlap_mono (hFm hNM) x)) ?_))
              positivity
          _ = g M x := by
              dsimp only [g]
              rw [indicator_of_mem (setShadow_mono (hFm hN₀M) hN₀)]
          _ ≤ ⨆ k, g k x := le_iSup (fun k => g k x) M
      · refine iSup_le fun N => ?_
        refine le_trans ?_ (le_iSup (fun k => exp (ENNReal.ofReal c *
          (ENNReal.ofReal s * setOverlap S (F k) x) ^ (1 / β))) N)
        dsimp only [g]
        by_cases hxN : x ∈ setShadow S (F N)
        · rw [indicator_of_mem hxN]
        · rw [indicator_of_notMem hxN]
          exact bot_le
    · rw [indicator_of_notMem hx]
      refine le_antisymm bot_le (iSup_le fun N => ?_)
      dsimp only [g]
      rw [indicator_of_notMem (fun h => hx (setShadow_mono (hFsub N).1 h))]
  calc ∫⁻ x in setShadow S G,
          exp (ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S G x) ^ (1 / β)) ∂μ
      = ∫⁻ x, (setShadow S G).indicator
          (fun y => exp (ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S G y) ^ (1 / β))) x ∂μ :=
        (lintegral_indicator hshG_meas _).symm
    _ = ∫⁻ x, ⨆ N, g N x ∂μ := lintegral_congr hsup
    _ = ⨆ N, ∫⁻ x, g N x ∂μ := lintegral_iSup hg_meas hg_mono
    _ = ⨆ N, ∫⁻ x in setShadow S (F N),
          exp (ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S (F N) x) ^ (1 / β)) ∂μ :=
        iSup_congr fun N => lintegral_indicator (hshN_meas N) _
    _ ≤ ⨆ N, C * μ (setShadow S (F N)) := iSup_mono fun N => hfin (F N) (hFsub N).1 (hFsub N).2
    _ ≤ C * μ (setShadow S G) :=
        iSup_le fun N => mul_le_mul' le_rfl (measure_mono (setShadow_mono (hFsub N).1))

/-! ## Null open-subfamily reduction for locally finite Borel measures -/

/-- For a locally finite Borel measure `μ` on `Point d` and an `η`-sparse family `G` (`η > 0`),
the positive-measure subfamily `{R ∈ G | μ (S R) ≠ 0}` is countable, since the disjoint sparse
pieces with positive measure form a countable collection in a `σ`-finite measure space. -/
public theorem countable_pos_measure_of_setSparse {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    {eta : ℝ} (heta : 0 < eta) (hsp : SetSparse μ S eta G) :
    {R ∈ G | μ (S R) ≠ 0}.Countable := by
  classical
  obtain ⟨E, hE, hdisj⟩ := hsp
  let B : ℕ → Set (Point d) := fun k => Icc (fun _ => -(k : ℝ)) (fun _ => (k : ℝ))
  have hB_cover : ⋃ k : ℕ, B k = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    let M : ℕ := Finset.univ.sup fun i => ⌈|x i|⌉₊
    refine ⟨M, fun i => ?_, fun i => ?_⟩
    · have hxi : |x i| ≤ (M : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.2
          (Finset.le_sup (f := fun i => ⌈|x i|⌉₊) (Finset.mem_univ i)))
      exact (abs_le.1 hxi).1
    · have hxi : |x i| ≤ (M : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.2
          (Finset.le_sup (f := fun i => ⌈|x i|⌉₊) (Finset.mem_univ i)))
      exact (abs_le.1 hxi).2
  have hB_lt_top : ∀ k, μ (B k) < ⊤ := fun k => isCompact_Icc.measure_lt_top
  let A : ℕ → ℕ → Set (Rectangle d) :=
    fun k n => {R ∈ G | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ (E R ∩ B k)}
  have hsub : {R ∈ G | μ (S R) ≠ 0} ⊆ ⋃ k : ℕ, ⋃ n : ℕ, A k n := by
    rintro R ⟨hRG, hR0⟩
    have hER0 : μ (E R) ≠ 0 := by
      have hpos : 0 < ENNReal.ofReal eta * μ (S R) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.2 heta).ne' hR0
      exact (lt_of_lt_of_le hpos (hE R hRG).2.2).ne'
    have hex_k : ∃ k : ℕ, μ (E R ∩ B k) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hEq : E R = ⋃ k : ℕ, E R ∩ B k := by
        rw [← inter_iUnion, hB_cover, inter_univ]
      exact hER0 (by rw [hEq]; exact measure_iUnion_null hall)
    obtain ⟨k, hk⟩ := hex_k
    have hex_n : ∃ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ (E R ∩ B k) := by
      rcases eq_or_ne (μ (E R ∩ B k)) ⊤ with htop | hfin
      · exact ⟨0, by rw [htop]; exact le_top⟩
      · have hrpos : 0 < (μ (E R ∩ B k)).toReal := ENNReal.toReal_pos hk hfin
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (μ (E R ∩ B k)).toReal)
        refine ⟨n, ?_⟩
        have hn1 : 1 / (μ (E R ∩ B k)).toReal < ((n + 1 : ℕ) : ℝ) := by
          push_cast
          linarith
        have hinv : (((n + 1 : ℕ) : ℝ))⁻¹ ≤ (μ (E R ∩ B k)).toReal := by
          have h1 : 1 < ((n + 1 : ℕ) : ℝ) * (μ (E R ∩ B k)).toReal :=
            (div_lt_iff₀ hrpos).1 hn1
          rw [inv_le_iff_one_le_mul₀' (by positivity)]
          linarith
        calc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
            = (ENNReal.ofReal ((n + 1 : ℕ) : ℝ))⁻¹ := by rw [ENNReal.ofReal_natCast]
          _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹) :=
              (ENNReal.ofReal_inv_of_pos (by positivity)).symm
          _ ≤ ENNReal.ofReal (μ (E R ∩ B k)).toReal := ENNReal.ofReal_le_ofReal hinv
          _ = μ (E R ∩ B k) := ENNReal.ofReal_toReal hfin
    obtain ⟨n, hn⟩ := hex_n
    exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨n, hRG, hn⟩⟩
  have hA_fin : ∀ k n, (A k n).Finite := by
    intro k n
    by_contra hinf
    have hinf' : (A k n).Infinite := hinf
    let M : ℕ := ⌈(μ (B k)).toReal * ((n + 1 : ℕ) : ℝ)⌉₊ + 1
    obtain ⟨F, hFA, hFcard⟩ := hinf'.exists_subset_card_eq M
    have hFG : (F : Set (Rectangle d)) ⊆ G := fun R hR => (hFA hR).1
    have : Countable (F : Set (Rectangle d)) := F.finite_toSet.countable.to_subtype
    have hdisjF : Pairwise fun R R' : (F : Set (Rectangle d)) =>
        AEDisjoint μ (E R.1 ∩ B k) (E R'.1 ∩ B k) := fun R R' hRR' =>
      ((hdisj (hFG R.2) (hFG R'.2) fun h => hRR' (Subtype.ext h)).mono
        inter_subset_left inter_subset_left).aedisjoint
    have hsum_le : ∑ R ∈ F, μ (E R ∩ B k) ≤ μ (B k) := by
      calc ∑ R ∈ F, μ (E R ∩ B k)
          = ∑' R : (F : Set (Rectangle d)), μ (E R.1 ∩ B k) :=
            (Finset.tsum_subtype F fun R => μ (E R ∩ B k)).symm
        _ = ∑' R : (F : Set (Rectangle d)), ∫⁻ _ in E R.1 ∩ B k, (1 : ℝ≥0∞) ∂μ :=
            tsum_congr fun R => (setLIntegral_one _).symm
        _ = ∫⁻ _ in ⋃ R : (F : Set (Rectangle d)), (E R.1 ∩ B k), (1 : ℝ≥0∞) ∂μ :=
            (lintegral_iUnion₀ (s := fun R : (F : Set (Rectangle d)) => E R.1 ∩ B k)
              (fun R => (hE R.1 (hFG R.2)).1.inter measurableSet_Icc.nullMeasurableSet)
              hdisjF (fun _ => 1)).symm
        _ = μ (⋃ R : (F : Set (Rectangle d)), (E R.1 ∩ B k)) := setLIntegral_one _
        _ ≤ μ (B k) := measure_mono (iUnion_subset fun _ => inter_subset_right)
    have hlow : (M : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ (B k) := by
      calc (M : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
          = ∑ _R ∈ F, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul, hFcard]
        _ ≤ ∑ R ∈ F, μ (E R ∩ B k) := Finset.sum_le_sum fun R hR => (hFA hR).2
        _ ≤ μ (B k) := hsum_le
    have hn0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hnt : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hMle : (M : ℝ≥0∞) ≤ μ (B k) * ((n + 1 : ℕ) : ℝ≥0∞) := by
      calc (M : ℝ≥0∞)
          = (M : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞)) := by
            rw [ENNReal.inv_mul_cancel hn0 hnt, mul_one]
        _ = ((M : ℝ≥0∞) * ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * ((n + 1 : ℕ) : ℝ≥0∞) := by
            rw [mul_assoc]
        _ ≤ μ (B k) * ((n + 1 : ℕ) : ℝ≥0∞) := mul_le_mul' hlow le_rfl
    have hlt : μ (B k) * ((n + 1 : ℕ) : ℝ≥0∞) < (M : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal (hB_lt_top k).ne,
        show ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n + 1 : ℕ) : ℝ) by rw [ENNReal.ofReal_natCast],
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        show (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) by rw [ENNReal.ofReal_natCast]]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      calc (μ (B k)).toReal * ((n + 1 : ℕ) : ℝ)
          ≤ (⌈(μ (B k)).toReal * ((n + 1 : ℕ) : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        _ < (⌈(μ (B k)).toReal * ((n + 1 : ℕ) : ℝ)⌉₊ : ℝ) + 1 := lt_add_one _
        _ = (M : ℝ) := (Nat.cast_succ ⌈(μ (B k)).toReal * ((n + 1 : ℕ) : ℝ)⌉₊).symm
    exact not_le_of_gt hlt hMle
  exact (countable_iUnion fun k => countable_iUnion fun n => (hA_fin k n).countable).mono hsub

/-- For any Borel measure `μ` on `Point d`, an arbitrary union of open `μ`-null sets has a
countable subcover by second countability and hence `μ`-measure zero. -/
public theorem measure_setShadow_eq_zero_of_isOpen_null {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {S : Rectangle d → Set (Point d)} {N : Set (Rectangle d)}
    (hopen : ∀ R ∈ N, IsOpen (S R)) (hnull : ∀ R ∈ N, μ (S R) = 0) :
    μ (setShadow S N) = 0 := by
  obtain ⟨T, hTc, hTU⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun R : N => S R.1) (fun R => hopen R.1 R.2)
  rw [setShadow, ← hTU]
  exact (measure_biUnion_null_iff hTc).2 fun R _ => hnull R.1 R.2

/-- **Null open-subfamily reduction** (proof of the passage from strong L^p to sparse overlap): for a locally
finite Borel measure `μ` and an arbitrary (possibly uncountable) `η`-sparse family `G` of open
sets (`η > 0`), the positive-measure subfamily `G₊ = {R ∈ G | μ (S R) ≠ 0}` is countable and
`η`-sparse, the union of the omitted open null sets has `μ`-measure zero, and `G₊` agrees
with `G` in shadow measure and `μ`-almost everywhere in both shadow and overlap. -/
public theorem open_sparse_countable_reduction {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hopen : ∀ R ∈ G, IsOpen (S R)) {eta : ℝ} (heta : 0 < eta) (hsp : SetSparse μ S eta G) :
    let Gpos : Set (Rectangle d) := {R ∈ G | μ (S R) ≠ 0}
    Gpos ⊆ G ∧ Gpos.Countable ∧ SetSparse μ S eta Gpos ∧
      μ (setShadow S (G \ Gpos)) = 0 ∧
      μ (setShadow S Gpos) = μ (setShadow S G) ∧
      setShadow S Gpos =ᵐ[μ] setShadow S G ∧
      setOverlap S Gpos =ᵐ[μ] setOverlap S G := by
  classical
  dsimp only
  let Gpos : Set (Rectangle d) := {R ∈ G | μ (S R) ≠ 0}
  have hsub : Gpos ⊆ G := fun _ h => h.1
  have hcount : Gpos.Countable := countable_pos_measure_of_setSparse heta hsp
  have hsp_pos : SetSparse μ S eta Gpos := hsp.mono hsub
  have hnull : μ (setShadow S (G \ Gpos)) = 0 :=
    measure_setShadow_eq_zero_of_isOpen_null (fun R hR => hopen R hR.1)
      (fun R hR => by_contra fun hne => hR.2 ⟨hR.1, hne⟩)
  have hsh_sub : setShadow S G ⊆ setShadow S Gpos ∪ setShadow S (G \ Gpos) := by
    intro x hx
    obtain ⟨⟨R, hR⟩, hxR⟩ := mem_iUnion.1 hx
    by_cases h0 : μ (S R) = 0
    · exact Or.inr (mem_iUnion.2 ⟨⟨R, hR, fun h => h.2 h0⟩, hxR⟩)
    · exact Or.inl (mem_iUnion.2 ⟨⟨R, hR, h0⟩, hxR⟩)
  have hmeas_eq : μ (setShadow S Gpos) = μ (setShadow S G) :=
    le_antisymm (measure_mono (setShadow_mono hsub))
      ((measure_mono hsh_sub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero])))
  have hsh_ae : setShadow S Gpos =ᵐ[μ] setShadow S G := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.2 (setShadow_mono hsub), measure_empty]
    · exact measure_mono_null (fun x hx => (hsh_sub hx.1).resolve_left hx.2) hnull
  have hov_ae : setOverlap S Gpos =ᵐ[μ] setOverlap S G := by
    filter_upwards [compl_mem_ae_iff.2 hnull] with x hx
    refine le_antisymm (setOverlap_mono hsub x) ?_
    rw [setOverlap, tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let s' : Finset G := s.filter fun R => R.1 ∈ Gpos
    have hsum_eq :
        ∑ R ∈ s, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x =
        ∑ R ∈ s', (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      refine (Finset.sum_filter_of_ne fun R _ hne => ?_).symm
      by_contra hnot
      have hxR : x ∈ S R.1 := by
        by_contra hxnot
        exact hne (indicator_of_notMem hxnot _)
      exact hx (mem_iUnion.2 ⟨⟨R.1, R.2, hnot⟩, hxR⟩)
    let emb : {R // R ∈ s'} ↪ Gpos :=
      ⟨fun R => ⟨R.1.1, (Finset.mem_filter.1 R.2).2⟩,
       fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : Gpos => z.1) h))⟩
    calc ∑ R ∈ s, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x
        = ∑ R ∈ s', (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x := hsum_eq
      _ = ∑ R ∈ s'.attach, (S R.1.1).indicator (fun _ => (1 : ℝ≥0∞)) x :=
          (Finset.sum_attach s' fun R => (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x).symm
      _ = ∑ R ∈ s'.attach.map emb, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x := by
          rw [Finset.sum_map]
          rfl
      _ ≤ setOverlap S Gpos x := by
          rw [setOverlap, tsum_eq_iSup_sum]
          exact le_iSup
            (fun t : Finset Gpos => ∑ R ∈ t, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x)
            (s'.attach.map emb)
  exact ⟨hsub, hcount, hsp_pos, hnull, hmeas_eq, hsh_ae, hov_ae⟩

/-! ## Unified finite-to-general sparse overlap passage -/

/-- Uniform finite-subfamily `L^q(μ)` overlap moment bounds (`q > 0`) pass to any countable
measurable or arbitrary open `η`-sparse family `G` (`η > 0`) for a locally finite Borel
measure `μ`, including infinite shadows. -/
public theorem eLpNorm_setOverlap_le_of_finite {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hG : (G.Countable ∧ ∀ R ∈ G, MeasurableSet (S R)) ∨ (∀ R ∈ G, IsOpen (S R)))
    {eta q : ℝ} (heta : 0 < eta) (hsp : SetSparse μ S eta G) (hq : 0 < q)
    {c M : ℝ≥0∞}
    (hfin : ∀ F ⊆ G, F.Finite →
      eLpNorm (fun x => c * setOverlap S F x) (ENNReal.ofReal q) μ ≤
        M * μ (setShadow S F) ^ (1 / q)) :
    eLpNorm (fun x => c * setOverlap S G x) (ENNReal.ofReal q) μ ≤
      M * μ (setShadow S G) ^ (1 / q) := by
  rcases hG with ⟨hGc, hSm⟩ | hopen
  · exact eLpNorm_setOverlap_le_of_finite_countable hGc hSm hq hfin
  · obtain ⟨hsub, hcount, -, -, hmeas_eq, -, hov_ae⟩ :=
      open_sparse_countable_reduction hopen heta hsp
    have hcongr : (fun x => c * setOverlap S {R ∈ G | μ (S R) ≠ 0} x) =ᵐ[μ]
        fun x => c * setOverlap S G x := hov_ae.mono fun x hx => by simp [hx]
    rw [← eLpNorm_congr_ae hcongr, ← hmeas_eq]
    exact eLpNorm_setOverlap_le_of_finite_countable hcount
      (fun R hR => (hopen R (hsub hR)).measurableSet) hq
      fun F hFG hFfin => hfin F (hFG.trans hsub) hFfin

/-- Uniform finite-subfamily exponential overlap bounds (`β > 0`, `c ≥ 0`, `s ≥ 0`) pass to
any countable measurable or arbitrary open `η`-sparse family `G` (`η > 0`) for a locally
finite Borel measure `μ`, including infinite shadows. -/
public theorem lintegral_exp_setOverlap_le_of_finite {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {S : Rectangle d → Set (Point d)} {G : Set (Rectangle d)}
    (hG : (G.Countable ∧ ∀ R ∈ G, MeasurableSet (S R)) ∨ (∀ R ∈ G, IsOpen (S R)))
    {eta β c s : ℝ} (heta : 0 < eta) (hsp : SetSparse μ S eta G)
    (hβ : 0 < β) (hc : 0 ≤ c) (hs : 0 ≤ s) {C : ℝ≥0∞}
    (hfin : ∀ F ⊆ G, F.Finite →
      ∫⁻ x in setShadow S F,
          exp (ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S F x) ^ (1 / β)) ∂μ ≤
        C * μ (setShadow S F)) :
    ∫⁻ x in setShadow S G,
        exp (ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S G x) ^ (1 / β)) ∂μ ≤
      C * μ (setShadow S G) := by
  rcases hG with ⟨hGc, hSm⟩ | hopen
  · exact lintegral_exp_setOverlap_le_of_finite_countable hGc hSm hβ hc hs hfin
  · obtain ⟨hsub, hcount, -, -, hmeas_eq, hsh_ae, hov_ae⟩ :=
      open_sparse_countable_reduction hopen heta hsp
    rw [← Measure.restrict_congr_set hsh_ae, ← hmeas_eq]
    have hcongr :
        (fun x => exp (ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S G x) ^ (1 / β))) =ᵐ[μ.restrict (setShadow S {R ∈ G | μ (S R) ≠ 0})]
        fun x => exp (ENNReal.ofReal c * (ENNReal.ofReal s * setOverlap S {R ∈ G | μ (S R) ≠ 0} x) ^ (1 / β)) :=
      ae_restrict_of_ae (hov_ae.symm.mono fun x hx => by simp [hx])
    rw [lintegral_congr_ae hcongr]
    exact lintegral_exp_setOverlap_le_of_finite_countable hcount
      (fun R hR => (hopen R (hsub hR)).measurableSet) hβ hc hs
      fun F hFG hFfin => hfin F (hFG.trans hsub) hFfin

/-! ## Coordinate-box (`rectangle R`, lower-open and upper-closed) finite-to-countable passage -/

/-- Finite-to-countable passage for `L^q(μ)` overlap moment bounds on coordinate boxes
(`rectangle R`, lower-open and upper-closed), including infinite shadows. -/
public theorem eLpNorm_overlap_le_of_finset {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {G : Set (Rectangle d)} (hG : G.Countable)
    {c M : ℝ≥0∞} {q : ℝ} (hq : 0 < q)
    (hfin : ∀ F : Finset (Rectangle d), (F : Set (Rectangle d)) ⊆ G →
      eLpNorm (fun x => c * overlap (F : Set (Rectangle d)) x) (ENNReal.ofReal q) μ ≤
        M * μ (shadow (F : Set (Rectangle d))) ^ (1 / q)) :
    eLpNorm (fun x => c * overlap G x) (ENNReal.ofReal q) μ ≤
      M * μ (shadow G) ^ (1 / q) := by
  classical
  exact eLpNorm_setOverlap_le_of_finite_countable (S := rectangle) hG
    (fun R _ => measurableSet_rectangle R) hq fun F hFG hFfin => by
      have h := hfin hFfin.toFinset (by rwa [Set.Finite.coe_toFinset])
      rw [Set.Finite.coe_toFinset] at h
      exact h

/-- Finite-to-countable passage for exponential overlap integrals on coordinate boxes
(`rectangle R`, lower-open and upper-closed), including infinite shadows. -/
public theorem lintegral_exp_overlap_le_of_finset {m : ℕ} {d : Fin m → ℕ}
    {μ : Measure (Point d)} {G : Set (Rectangle d)} (hG : G.Countable)
    {β c s : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (hs : 0 ≤ s) {C : ℝ≥0∞}
    (hfin : ∀ F : Finset (Rectangle d), (F : Set (Rectangle d)) ⊆ G →
      ∫⁻ x in shadow (F : Set (Rectangle d)),
          exp (ENNReal.ofReal c * (ENNReal.ofReal s * overlap (F : Set (Rectangle d)) x) ^ (1 / β))
            ∂μ ≤
        C * μ (shadow (F : Set (Rectangle d)))) :
    ∫⁻ x in shadow G,
        exp (ENNReal.ofReal c * (ENNReal.ofReal s * overlap G x) ^ (1 / β)) ∂μ ≤
      C * μ (shadow G) := by
  classical
  exact lintegral_exp_setOverlap_le_of_finite_countable (S := rectangle) hG
    (fun R _ => measurableSet_rectangle R) hβ hc hs fun F hFG hFfin => by
      have h := hfin hFfin.toFinset (by rwa [Set.Finite.coe_toFinset])
      rw [Set.Finite.coe_toFinset] at h
      exact h

end Zygmund.DyadicFamilies.HalfOpen.Exhaustion.SparseLimits
