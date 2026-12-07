module

public import Zygmund.Relabelling.PairedChildren
public import Zygmund.Relabelling.LeafMap

/-!
# Normalized averages on paired cubes (one coordinate of the relabelling construction)

Fix a grid `D` in `ℝⁿ`, a strictly increasing `κ : ℤ → ℤ`, roots `P` of side `2^c`
and `P'` of side `2^{κ c}`, and a bottom depth `N`. Write `π = relabelMap D κ c P N`.

* On a cube `L` of side `2^{κ(c-N)}`, `π` is the affine map `T_{L, L₀}` of `L` onto
  its paired cube `L₀` (`relabelMap_eq_of_mem`). Since these cubes partition `ℝⁿ`
  and there are countably many of them, `π` is measurable (`measurable_relabelMap`).
* For every pair at depth `t ≤ N`, a cube `K'` of side `2^{κ(c-t)}` in `P'` and its
  paired cube `K₀` of side `2^{c-t}`,
  `∫_{K'} u ∘ π = |K'| / |K₀| · ∫_{K₀} u` for every `u ≥ 0`
  (`lintegral_relabelMap_pair`). At the bottom depth this is the change of
  variables for `T_{K',K₀}`. Going up the tree, the integral over `K'` splits over
  the cubes `K''` of side `2^{κ(c-t-1)}` in `K'`; each is paired with a child `K` of
  `K₀`, and by the paired-children identity (the correspondence of children under relabelling) the cubes paired
  with `K` have total volume `|K| / |K₀| · |K'|`. Hence
  `∫_{K'} u ∘ π = ∑_{K ∈ ch(K₀)} |K'| / |K₀| · ∫_K u = |K'| / |K₀| · ∫_{K₀} u`.
* Dividing by `|K'|` gives `⟨u ∘ π⟩_{K'} = ⟨u⟩_{K₀}`
  (`pairAverages_of_pairedChildren`).
-/

open BoxIntegral MeasureTheory
open scoped ENNReal Classical

@[expose] public section

noncomputable section

namespace Zygmund.DyadicFamilies.Relabelling

open Zygmund.RectangleGeometry

variable {n : ℕ} (D : CubeGrid n)

/-- **Leaf form of the relabelling map.** On a cube `L` of side `2^{κ(c-N)}`, the map
`relabelMap D κ c P N` is the affine map of `L` onto its paired cube of side `2^{c-N}`. -/
theorem relabelMap_eq_of_mem {κ : ℤ → ℤ} (hκ : Monotone κ) (c : ℤ) (P : Box (Fin n))
    (N : ℕ) {L : Box (Fin n)} (hL : L ∈ D.cubes (κ (c - N))) {y : Fin n → ℝ} (hy : y ∈ L) :
    relabelMap D κ c P N y = boxAffine L (pairedCube D κ c P N L.upper) y := by
  have hcube : cubeAt D (κ (c - N)) y = L := cubeAt_eq D hL hy
  have hup : cubeAt D (κ (c - N)) L.upper = L := cubeAt_eq D hL L.upper_mem
  have hpc : pairedCube D κ c P N y = pairedCube D κ c P N L.upper :=
    pairedCube_congr D hκ c P N (by rw [hup]; exact hy)
  unfold relabelMap
  rw [hcube, hpc]
  rfl

/-- The relabelling map is measurable: it is affine on each of the countably many cubes
of side `2^{κ(c-N)}`, which partition `ℝⁿ`. -/
theorem measurable_relabelMap {κ : ℤ → ℤ} (hκ : Monotone κ) (c : ℤ) (P : Box (Fin n))
    (N : ℕ) : Measurable (relabelMap D κ c P N) := by
  have hcount : (D.cubes (κ (c - N))).Countable := by
    simpa only [CubeGrid.cubesAtGeneration_neg] using D.countable_cubes (-(κ (c - N)))
  have := hcount.to_subtype
  intro S hS
  have hpre : relabelMap D κ c P N ⁻¹' S =
      ⋃ L : D.cubes (κ (c - N)), (L.1 : Set (Fin n → ℝ)) ∩
        boxAffine L.1 (pairedCube D κ c P N L.1.upper) ⁻¹' S := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Subtype.exists,
      exists_prop, Box.mem_coe]
    constructor
    · intro hy
      refine ⟨cubeAt D (κ (c - N)) y, cubeAt_mem D _ y, mem_cubeAt D _ y, ?_⟩
      rwa [← relabelMap_eq_of_mem D hκ c P N (cubeAt_mem D _ y) (mem_cubeAt D _ y)]
    · rintro ⟨L, hL, hyL, hy⟩
      rwa [relabelMap_eq_of_mem D hκ c P N hL hyL]
  rw [hpre]
  exact MeasurableSet.iUnion fun L =>
    (Box.measurableSet_coe L.1).inter (measurable_boxAffine _ _ hS)

/-- **Integrals on pairs.** With bottom depth `N`, for every pair at depth `t ≤ N` — a
cube `K'` of side `2^{κ(c-t)}` in `P'` and its paired cube `K₀` of side `2^{c-t}` — and
every `u ≥ 0`, `∫_{K'} u ∘ π = |K'| / |K₀| · ∫_{K₀} u`. The depth is written
`t = N - s`, and the proof is by induction on `s`, going up the tree from the leaves. -/
theorem lintegral_relabelMap_pair (hpc : PairedChildrenStatement) {κ : ℤ → ℤ} {c : ℤ}
    {P P' : Box (Fin n)} (hroot : RootPair D κ c P P') (N : ℕ) :
    ∀ s t : ℕ, t + s = N → ∀ K' : Box (Fin n), K' ∈ D.cubes (κ (c - t)) → K' ≤ P' →
      ∀ u : (Fin n → ℝ) → ℝ≥0∞,
        ∫⁻ y in (K' : Set (Fin n → ℝ)), u (relabelMap D κ c P N y) =
          volume (K' : Set (Fin n → ℝ)) /
              volume (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ)) *
            ∫⁻ x in (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ)), u x := by
  have hκ : Monotone κ := hroot.strictMono.monotone
  intro s
  induction s with
  | zero =>
    -- Leaves: `π` is the affine map of `K'` onto its paired cube.
    intro t ht K' hK' _ u
    rw [add_zero] at ht
    rw [← ht]
    have hEq : ∫⁻ y in (K' : Set (Fin n → ℝ)), u (relabelMap D κ c P t y) =
        ∫⁻ y in (K' : Set (Fin n → ℝ)), u (boxAffine K' (pairedCube D κ c P t K'.upper) y) :=
      setLIntegral_congr_fun (Box.measurableSet_coe K') (fun y hy => by
        simp only [relabelMap_eq_of_mem D hκ c P t hK' hy])
    rw [hEq, lintegral_comp_boxAffine]
  | succ s ih =>
    intro t ht K' hK' hK'P' u
    have ih' := ih (t + 1) (by omega)
    have hle : κ (c - ((t : ℤ) + 1)) ≤ κ (c - t) := hκ (by omega)
    -- The finitely many cubes `K''` of side `2^{κ(c-t-1)}` in `K'`.
    obtain ⟨fs, hfs⟩ := (D.finite_descendants hle hK').exists_finset_coe
    have hmem : ∀ K'' : Box (Fin n), K'' ∈ fs ↔
        K'' ∈ D.cubes (κ (c - ((t : ℤ) + 1))) ∧ K'' ≤ K' := by
      intro K''
      rw [← Finset.mem_coe, hfs]
      rfl
    -- Every descendant of `K'` is paired at depth `t` with the cube `K₀` paired with `K'`.
    have hcube : cubeAt D (κ (c - t)) K'.upper = K' := cubeAt_eq D hK' K'.upper_mem
    have hpar : ∀ K'' : Box (Fin n), K'' ≤ K' →
        pairedCube D κ c P t K''.upper = pairedCube D κ c P t K'.upper := by
      intro K'' hK''
      exact pairedCube_congr D hκ c P t (by rw [hcube]; exact hK'' K''.upper_mem)
    -- Hence it is paired at depth `t + 1` with a child of `K₀`.
    have hmaps : ∀ K'' ∈ fs, pairedCube D κ c P (t + 1) K''.upper ∈
        (Prepartition.splitCenter (pairedCube D κ c P t K'.upper)).boxes := by
      intro K'' hK''
      rw [hmem] at hK''
      have h := pairedCube_succ_mem_splitCenter D κ c P t K''.upper
      rw [hpar K'' hK''.2] at h
      exact h
    -- The correspondence of children under relabelling, as a finite sum.
    have hchild : ∀ K ∈ (Prepartition.splitCenter (pairedCube D κ c P t K'.upper)).boxes,
        ∑ K'' ∈ fs with pairedCube D κ c P (t + 1) K''.upper = K,
            volume (K'' : Set (Fin n → ℝ)) =
          volume (K : Set (Fin n → ℝ)) /
              volume (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ)) *
            volume (K' : Set (Fin n → ℝ)) := by
      intro K hK
      have h := hpc n D κ c P P' hroot t K' hK' hK'P' K hK
      have hset : {K'' : Box (Fin n) | K'' ∈ D.cubes (κ (c - (t + 1))) ∧ K'' ≤ K' ∧
          pairedCube D κ c P (t + 1) K''.upper = K} =
          ↑(fs.filter fun K'' => pairedCube D κ c P (t + 1) K''.upper = K) := by
        ext K''
        rw [Finset.mem_coe, Finset.mem_filter, hmem]
        exact and_assoc.symm
      rw [hset, Finset.tsum_subtype' _ (fun K'' : Box (Fin n) =>
        volume (K'' : Set (Fin n → ℝ)))] at h
      exact h
    -- The integral over the paired cube splits over its children.
    have hK₀ : pairedCube D κ c P t K'.upper ∈ D.cubes (c - t) :=
      pairedCube_mem D hroot.root t K'.upper
    have hsplit : {K | K ∈ D.cubes (c - t - 1) ∧ K ≤ pairedCube D κ c P t K'.upper} =
        ↑(Prepartition.splitCenter (pairedCube D κ c P t K'.upper)).boxes := by
      ext K
      simp only [Set.mem_ofPred_eq, Finset.mem_coe]
      exact (D.mem_splitCenter_iff hK₀).symm
    have hsum : ∫⁻ x in (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ)), u x =
        ∑ K ∈ (Prepartition.splitCenter (pairedCube D κ c P t K'.upper)).boxes,
          ∫⁻ x in (K : Set (Fin n → ℝ)), u x := by
      rw [D.lintegral_eq_tsum_descendants (show c - t - 1 ≤ c - t by omega) hK₀ u, hsplit,
        Finset.tsum_subtype' _ (fun K : Box (Fin n) => ∫⁻ x in (K : Set (Fin n → ℝ)), u x)]
    calc ∫⁻ y in (K' : Set (Fin n → ℝ)), u (relabelMap D κ c P N y)
        = ∑ K'' ∈ fs,
            ∫⁻ y in (K'' : Set (Fin n → ℝ)), u (relabelMap D κ c P N y) := by
          rw [D.lintegral_eq_tsum_descendants hle hK' (fun y => u (relabelMap D κ c P N y)),
            ← hfs, Finset.tsum_subtype' _ (fun K'' : Box (Fin n) =>
              ∫⁻ y in (K'' : Set (Fin n → ℝ)), u (relabelMap D κ c P N y))]
      _ = ∑ K'' ∈ fs,
            volume (K'' : Set (Fin n → ℝ)) /
                volume (pairedCube D κ c P (t + 1) K''.upper : Set (Fin n → ℝ)) *
              ∫⁻ x in (pairedCube D κ c P (t + 1) K''.upper : Set (Fin n → ℝ)), u x := by
          refine Finset.sum_congr rfl fun K'' hK'' => ?_
          rw [hmem] at hK''
          exact ih' K'' (by push_cast; exact hK''.1) (le_trans hK''.2 hK'P') u
      _ = ∑ K ∈ (Prepartition.splitCenter (pairedCube D κ c P t K'.upper)).boxes,
            ∑ K'' ∈ fs with pairedCube D κ c P (t + 1) K''.upper = K,
              volume (K'' : Set (Fin n → ℝ)) /
                  volume (pairedCube D κ c P (t + 1) K''.upper : Set (Fin n → ℝ)) *
                ∫⁻ x in (pairedCube D κ c P (t + 1) K''.upper : Set (Fin n → ℝ)), u x :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = ∑ K ∈ (Prepartition.splitCenter (pairedCube D κ c P t K'.upper)).boxes,
            (∑ K'' ∈ fs with pairedCube D κ c P (t + 1) K''.upper = K,
                volume (K'' : Set (Fin n → ℝ))) / volume (K : Set (Fin n → ℝ)) *
              ∫⁻ x in (K : Set (Fin n → ℝ)), u x := by
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun K'' hK'' => ?_
          rw [Finset.mem_filter] at hK''
          rw [hK''.2, div_eq_mul_inv]
      _ = ∑ K ∈ (Prepartition.splitCenter (pairedCube D κ c P t K'.upper)).boxes,
            volume (K' : Set (Fin n → ℝ)) /
                volume (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ)) *
              ∫⁻ x in (K : Set (Fin n → ℝ)), u x := by
          refine Finset.sum_congr rfl fun K hK => ?_
          rw [hchild K hK]
          -- `(|K| / |K₀| · |K'|) / |K| = |K'| / |K₀|`
          simp only [div_eq_mul_inv]
          rw [show ∀ a b k v : ℝ≥0∞, a * b * k * a⁻¹ * v = (a * a⁻¹) * (k * b * v) from
              fun _ _ _ _ => by ring,
            ENNReal.mul_inv_cancel (volume_box_ne_zero K) (volume_box_ne_top K), one_mul]
      _ = volume (K' : Set (Fin n → ℝ)) /
              volume (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ)) *
            ∫⁻ x in (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ)), u x := by
          rw [hsum, Finset.mul_sum]

/-- **Normalized averages on pairs** (the one-coordinate identity in the proof of
the relabelling construction), derived from the correspondence of children under relabelling:
`⟨u ∘ π⟩_{K'} = ⟨u⟩_{K₀}` on every pair at depth `t ≤ N`, and `π` is measurable. -/
theorem pairAverages_of_pairedChildren (hpc : PairedChildrenStatement) :
    PairAveragesStatement := by
  intro n D κ c P P' hroot N
  refine ⟨measurable_relabelMap D hroot.strictMono.monotone c P N, ?_⟩
  intro t ht K' hK' hK'P' u _
  rw [lintegral_relabelMap_pair D hpc hroot N (N - t) t (by omega) K' hK' hK'P' u]
  -- `(|K'| / |K₀| · ∫_{K₀} u) / |K'| = (∫_{K₀} u) / |K₀|`
  simp only [div_eq_mul_inv]
  rw [show ∀ a b v : ℝ≥0∞, a * b * v * a⁻¹ = (a * a⁻¹) * (v * b) from
      fun _ _ _ => by ring,
    ENNReal.mul_inv_cancel (volume_box_ne_zero K') (volume_box_ne_top K'), one_mul]

/-- **Normalized averages on pairs** in one coordinate (proof of the relabelling construction): the
relabelling map preserves the normalized average of every measurable `u ≥ 0` on every
pair, by the leaf identity and induction up the tree with the correspondence of children under relabelling. -/
theorem pairAverages : PairAveragesStatement :=
  pairAverages_of_pairedChildren pairedChildren

end Zygmund.DyadicFamilies.Relabelling
