module

public import Zygmund.DyadicGeometry.GridDescendants
public import Zygmund.DyadicGeometry.CubeGridChildren
public import Mathlib.Analysis.BoxIntegral.Partition.Measure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Zygmund.Relabelling.Trees

/-! # Exponents, volumes and descendants of grid cubes

A grid cube determines its side-length exponent in positive dimension, and a cube of
side `2 ^ k` has volume `(2 ^ k) ^ n`. The grid cubes of side `2 ^ e` contained in a
cube of side `2 ^ k`, with `e ≤ k`, form a finite partition of it; volumes and
nonnegative integrals over the cube are the sums over these descendants. A child of
a grid cube is determined by the coordinates in which its lower corner moves to the
midpoint, and has `2 ^ (-n)` times the volume of its parent.
-/

@[expose] public section

noncomputable section

open BoxIntegral MeasureTheory
open scoped ENNReal Classical

namespace Zygmund.RectangleGeometry.CubeGrid

variable {n : ℕ} (D : CubeGrid n)

/-- In positive dimension a grid cube has a single side-length exponent. -/
theorem exponent_eq_of_mem (hn : 0 < n) {k l : ℤ} {Q : Box (Fin n)}
    (hk : Q ∈ D.cubes k) (hl : Q ∈ D.cubes l) : k = l := by
  have hw : (2 : ℝ) ^ k = (2 : ℝ) ^ l := by
    rw [← D.side_length k Q hk ⟨0, hn⟩, D.side_length l Q hl ⟨0, hn⟩]
  exact (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective hw

/-- A grid cube of side `2 ^ k` has volume `(2 ^ k) ^ n`. -/
theorem volume_of_mem {k : ℤ} {Q : Box (Fin n)} (hQ : Q ∈ D.cubes k) :
    volume (Q : Set (Fin n → ℝ)) = ENNReal.ofReal ((2 : ℝ) ^ k) ^ n := by
  rw [Box.coe_eq_pi, Real.volume_pi_Ioc]
  simp_rw [D.side_length k Q hQ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A grid cube meeting a grid cube of at least the same size is contained in it. -/
theorem le_of_mem_of_mem {e e' : ℤ} {K L : Box (Fin n)}
    (hK : K ∈ D.cubes e) (hL : L ∈ D.cubes e') (hee' : e ≤ e')
    {y : Fin n → ℝ} (hyK : y ∈ K) (hyL : y ∈ L) : K ≤ L := by
  have hpow : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ e' :=
    zpow_le_zpow_right₀ (by norm_num) hee'
  rcases D.nested e e' K L hK hL with hdis | hKL | hLK
  · exact False.elim (Set.disjoint_left.mp hdis hyK hyL)
  · exact Box.coe_subset_coe.mp hKL
  · -- The larger cube lies inside the smaller one, so the two coincide.
    have hb := Box.le_iff_bounds.mp (Box.coe_subset_coe.mp hLK)
    refine Box.le_iff_bounds.mpr ⟨fun i => ?_, fun i => ?_⟩
    · have hwK := D.side_length e K hK i
      have hwL := D.side_length e' L hL i
      linarith [hb.1 i, hb.2 i]
    · have hwK := D.side_length e K hK i
      have hwL := D.side_length e' L hL i
      linarith [hb.1 i, hb.2 i]

/-- The descendants of side `2 ^ e` of a grid cube of side `2 ^ k`, `e ≤ k`, are
its dyadic descendants at depth `k - e`. -/
theorem mem_level_iff_exponent {k e : ℤ} (hek : e ≤ k) {Q K : Box (Fin n)}
    (hQ : Q ∈ D.cubes k) :
    K ∈ Zygmund.Dyadic.Geometry.level Q (k - e).toNat ↔ K ∈ D.cubes e ∧ K ≤ Q := by
  have hQ' : Q ∈ D.cubesAtGeneration (-k) := by
    simpa only [cubesAtGeneration_neg] using hQ
  have hidx : -k + ((k - e).toNat : ℤ) = -e := by omega
  rw [D.mem_level_iff hQ', hidx, cubesAtGeneration_neg]

/-- In positive dimension, a grid cube contained in another has an exponent at most
that of the larger cube. -/
theorem exponent_le_of_le (hn : 0 < n) {e k : ℤ} {K Q : Box (Fin n)}
    (hK : K ∈ D.cubes e) (hQ : Q ∈ D.cubes k) (hKQ : K ≤ Q) : e ≤ k := by
  have hb := Box.le_iff_bounds.mp hKQ
  have hwK := D.side_length e K hK ⟨0, hn⟩
  have hwQ := D.side_length k Q hQ ⟨0, hn⟩
  have hle : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ k := by
    linarith [hb.1 ⟨0, hn⟩, hb.2 ⟨0, hn⟩]
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hle

/-- The descendants of side `2 ^ e` are the boxes of the depth-`(k - e)` partition. -/
theorem descendants_eq_level {k e : ℤ} (hek : e ≤ k) {Q : Box (Fin n)}
    (hQ : Q ∈ D.cubes k) :
    {K | K ∈ D.cubes e ∧ K ≤ Q} =
      ↑(Zygmund.Dyadic.Geometry.level Q (k - e).toNat).boxes := by
  ext K
  exact (D.mem_level_iff_exponent hek hQ).symm

/-- The descendants of side `2 ^ e` of a cube form a finite family. -/
theorem finite_descendants {k e : ℤ} (hek : e ≤ k) {Q : Box (Fin n)}
    (hQ : Q ∈ D.cubes k) : {K | K ∈ D.cubes e ∧ K ≤ Q}.Finite := by
  refine (Zygmund.Dyadic.Geometry.level Q (k - e).toNat).boxes.finite_toSet.subset ?_
  intro K hK
  exact (D.mem_level_iff_exponent hek hQ).mpr hK

/-- The descendants of side `2 ^ e` of a cube are pairwise disjoint. -/
theorem pairwiseDisjoint_descendants (e : ℤ) (Q : Box (Fin n)) :
    {K | K ∈ D.cubes e ∧ K ≤ Q}.PairwiseDisjoint
      (fun K : Box (Fin n) => (K : Set (Fin n → ℝ))) := by
  intro K hK L hL hne
  exact D.pairwise_disjoint e hK.1 hL.1 hne

/-- The descendants of side `2 ^ e ≤ 2 ^ k` of a cube of side `2 ^ k` cover it. -/
theorem biUnion_descendants {k e : ℤ} (hek : e ≤ k) {Q : Box (Fin n)}
    (hQ : Q ∈ D.cubes k) :
    ⋃ K ∈ {K | K ∈ D.cubes e ∧ K ≤ Q}, (K : Set (Fin n → ℝ)) = Q := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨K, ⟨_, hKQ⟩, hxK⟩
    exact hKQ hxK
  · intro hxQ
    obtain ⟨K, hK, hxK⟩ := D.covers e x
    exact ⟨K, ⟨hK, D.le_of_mem_of_mem hK hQ hek hxK hxQ⟩, hxK⟩

/-- The same covering, indexed by the descendants themselves. -/
theorem iUnion_descendants {k e : ℤ} (hek : e ≤ k) {Q : Box (Fin n)}
    (hQ : Q ∈ D.cubes k) :
    ⋃ K : {K | K ∈ D.cubes e ∧ K ≤ Q}, (K.1 : Set (Fin n → ℝ)) = Q := by
  ext x
  simp only [Set.mem_iUnion, Subtype.exists, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨K, ⟨_, hKQ⟩, hxK⟩
    exact hKQ hxK
  · intro hxQ
    obtain ⟨K, hK, hxK⟩ := D.covers e x
    exact ⟨K, ⟨hK, D.le_of_mem_of_mem hK hQ hek hxK hxQ⟩, hxK⟩

/-- The volume of a cube is the sum of the volumes of its descendants of side
`2 ^ e`. -/
theorem volume_eq_tsum_descendants {k e : ℤ} (hek : e ≤ k) {Q : Box (Fin n)}
    (hQ : Q ∈ D.cubes k) :
    ∑' K : {K | K ∈ D.cubes e ∧ K ≤ Q}, volume (K.1 : Set (Fin n → ℝ)) =
      volume (Q : Set (Fin n → ℝ)) := by
  rw [← measure_biUnion (D.finite_descendants hek hQ).countable
    (D.pairwiseDisjoint_descendants e Q) (fun K _ => Box.measurableSet_coe K),
    D.biUnion_descendants hek hQ]

/-- A nonnegative integral over a cube is the sum of the integrals over its
descendants of side `2 ^ e`. -/
theorem lintegral_eq_tsum_descendants {k e : ℤ} (hek : e ≤ k) {Q : Box (Fin n)}
    (hQ : Q ∈ D.cubes k) (u : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ x in (Q : Set (Fin n → ℝ)), u x =
      ∑' K : {K | K ∈ D.cubes e ∧ K ≤ Q}, ∫⁻ x in (K.1 : Set (Fin n → ℝ)), u x := by
  have : Countable {K | K ∈ D.cubes e ∧ K ≤ Q} :=
    (D.finite_descendants hek hQ).countable.to_subtype
  rw [← lintegral_iUnion (fun K => Box.measurableSet_coe K.1)
    (fun K L hne => D.pairwise_disjoint e K.2.1 L.2.1 (Subtype.coe_injective.ne hne)) u,
    D.iUnion_descendants hek hQ]

/-- The nonnegative integral over a cube as a finite sum over the depth-`(k - e)`
partition. -/
theorem lintegral_eq_sum_level {k e : ℤ} (hek : e ≤ k) {Q : Box (Fin n)}
    (hQ : Q ∈ D.cubes k) (u : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ x in (Q : Set (Fin n → ℝ)), u x =
      ∑ K ∈ (Zygmund.Dyadic.Geometry.level Q (k - e).toNat).boxes,
        ∫⁻ x in (K : Set (Fin n → ℝ)), u x := by
  rw [D.lintegral_eq_tsum_descendants hek hQ u, D.descendants_eq_level hek hQ,
    Finset.tsum_subtype' _ (fun K : Box (Fin n) => ∫⁻ x in (K : Set (Fin n → ℝ)), u x)]

/-- The volume of a cube as a finite sum over the depth-`(k - e)` partition. -/
theorem volume_eq_sum_level {k e : ℤ} (hek : e ≤ k) {Q : Box (Fin n)}
    (hQ : Q ∈ D.cubes k) :
    volume (Q : Set (Fin n → ℝ)) =
      ∑ K ∈ (Zygmund.Dyadic.Geometry.level Q (k - e).toNat).boxes,
        volume (K : Set (Fin n → ℝ)) := by
  rw [← D.volume_eq_tsum_descendants hek hQ, D.descendants_eq_level hek hQ,
    Finset.tsum_subtype' _ (fun K : Box (Fin n) => volume (K : Set (Fin n → ℝ)))]

private theorem half_scale (k : ℤ) :
    (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k / 2 := by
  rw [zpow_sub₀ (by norm_num), zpow_one]

/-- A grid cube of half the side contained in `L` is the child of `L` whose lower
corner is at the midpoint exactly in the coordinates where the two lower corners
differ. -/
theorem splitCenterBox_eq_of_halfScale {k : ℤ} {L K : Box (Fin n)}
    (hL : L ∈ D.cubes k) (hK : K ∈ D.cubes (k - 1)) (hKL : K ≤ L) :
    L.splitCenterBox {j | K.lower j ≠ L.lower j} = K := by
  have hcorners (i : Fin n) :
      (L.splitCenterBox {j | K.lower j ≠ L.lower j}).lower i = K.lower i ∧
      (L.splitCenterBox {j | K.lower j ≠ L.lower j}).upper i = K.upper i := by
    have hwidthL := D.side_length k L hL i
    have hwidthK := D.side_length (k - 1) K hK i
    rw [half_scale] at hwidthK
    have hchoice := D.lower_eq_lower_or_midpoint hL hK hKL i
    simp only [Box.splitCenterBox, Set.piecewise, Set.mem_ofPred_eq]
    split_ifs with h
    · have hmid := hchoice.resolve_left h
      constructor <;> linarith
    · have hlower : K.lower i = L.lower i := not_not.mp h
      constructor <;> linarith
  apply le_antisymm
  · exact Box.le_iff_bounds.mpr
      ⟨fun i => ((hcorners i).1).ge, fun i => ((hcorners i).2).le⟩
  · exact Box.le_iff_bounds.mpr
      ⟨fun i => ((hcorners i).1).le, fun i => ((hcorners i).2).ge⟩

/-- Every child of a grid cube of side `2 ^ k` is a grid cube of side `2 ^ (k - 1)`. -/
theorem splitCenterBox_mem {k : ℤ} {L : Box (Fin n)} (hL : L ∈ D.cubes k)
    (s : Set (Fin n)) : L.splitCenterBox s ∈ D.cubes (k - 1) :=
  D.child_mem hL (Prepartition.mem_splitCenter.mpr ⟨s, rfl⟩)

end Zygmund.RectangleGeometry.CubeGrid

namespace Zygmund.RectangleGeometry.CubeGrid

variable {n : ℕ} (D : CubeGrid n)

/-- The grid children of a cube of side `2 ^ k` are exactly the boxes of its
`splitCenter` partition: the grid cubes of side `2 ^ (k - 1)` that it contains. -/
theorem mem_splitCenter_iff {k : ℤ} {L K : Box (Fin n)} (hL : L ∈ D.cubes k) :
    K ∈ Prepartition.splitCenter L ↔ K ∈ D.cubes (k - 1) ∧ K ≤ L :=
  ⟨fun hK => ⟨D.child_mem hL hK, (Prepartition.splitCenter L).le_of_mem hK⟩,
    fun hK => D.mem_splitCenter_of_halfScale hL hK.1 hK.2⟩

end Zygmund.RectangleGeometry.CubeGrid

/-! ## The cube at a scale containing a point, and the paired cubes -/

namespace Zygmund.DyadicFamilies.Relabelling

open Zygmund.RectangleGeometry

variable {n : ℕ} (D : CubeGrid n)

theorem cubeAt_mem (e : ℤ) (y : Fin n → ℝ) : cubeAt D e y ∈ D.cubes e :=
  (Classical.choose_spec (D.covers e y)).1

theorem mem_cubeAt (e : ℤ) (y : Fin n → ℝ) : y ∈ cubeAt D e y :=
  (Classical.choose_spec (D.covers e y)).2

/-- The cube of side `2 ^ e` containing `y` is the grid cube of that side containing `y`. -/
theorem cubeAt_eq {e : ℤ} {K : Box (Fin n)} (hK : K ∈ D.cubes e) {y : Fin n → ℝ}
    (hy : y ∈ K) : cubeAt D e y = K := by
  by_contra hne
  exact Set.disjoint_left.mp (D.pairwise_disjoint e (cubeAt_mem D e y) hK hne)
    (mem_cubeAt D e y) hy

/-- The cube containing `y` at a scale is contained in the cube containing `y` at every
larger scale. -/
theorem cubeAt_le {e e' : ℤ} (hee' : e ≤ e') (y : Fin n → ℝ) :
    cubeAt D e y ≤ cubeAt D e' y :=
  D.le_of_mem_of_mem (cubeAt_mem D e y) (cubeAt_mem D e' y) hee'
    (mem_cubeAt D e y) (mem_cubeAt D e' y)

/-- Points of a common cube of side `2 ^ e` lie in a common cube at every larger scale. -/
theorem cubeAt_eq_of_mem {e e' : ℤ} (hee' : e ≤ e') {y y' : Fin n → ℝ}
    (hy' : y' ∈ cubeAt D e y) : cubeAt D e' y' = cubeAt D e' y :=
  cubeAt_eq D (cubeAt_mem D e' y) (cubeAt_le D hee' y hy')

/-- The paired cube at depth `t` depends only on the cube of side `2 ^ {κ(c-t)}`
containing the point. -/
theorem pairedCube_congr {κ : ℤ → ℤ} (hκ : Monotone κ) (c : ℤ) (P : Box (Fin n)) :
    ∀ (t : ℕ) {y y' : Fin n → ℝ}, y' ∈ cubeAt D (κ (c - t)) y →
      pairedCube D κ c P t y' = pairedCube D κ c P t y
  | 0, _, _, _ => rfl
  | t + 1, y, y', hy' => by
    have hle : κ (c - ((t + 1 : ℕ) : ℤ)) ≤ κ (c - (t : ℤ)) := hκ (by omega)
    have hy't : y' ∈ cubeAt D (κ (c - t)) y := by
      rw [← cubeAt_eq_of_mem D hle hy']
      exact mem_cubeAt D _ y'
    have h1 : cubeAt D (κ (c - ((t : ℤ) + 1))) y' = cubeAt D (κ (c - ((t : ℤ) + 1))) y := by
      have := cubeAt_eq_of_mem D (le_refl _) hy'
      simpa using this
    have h2 : cubeAt D (κ (c - ((t : ℤ) + 1)) + 1) y' =
        cubeAt D (κ (c - ((t : ℤ) + 1)) + 1) y := by
      have := cubeAt_eq_of_mem D (e' := κ (c - ((t + 1 : ℕ) : ℤ)) + 1) (by omega) hy'
      simpa using this
    simp only [pairedCube, pairedCube_congr hκ c P t hy't, h1, h2]

/-- The paired cube at depth `t` is a grid cube of side `2 ^ (c - t)` in the root. -/
theorem pairedCube_mem {κ : ℤ → ℤ} {c : ℤ} {P : Box (Fin n)} (hP : P ∈ D.cubes c) :
    ∀ (t : ℕ) (y : Fin n → ℝ), pairedCube D κ c P t y ∈ D.cubes (c - t)
  | 0, y => by simpa [pairedCube] using hP
  | t + 1, y => by
    have h := D.splitCenterBox_mem (pairedCube_mem (κ := κ) hP t y)
      (childPosition (cubeAt D (κ (c - (t + 1))) y) (cubeAt D (κ (c - (t + 1)) + 1) y))
    simp only [pairedCube]
    convert h using 2
    push_cast
    ring

/-- The paired cube at depth `t + 1` is a child of the paired cube at depth `t`. -/
theorem pairedCube_succ_mem_splitCenter (κ : ℤ → ℤ) (c : ℤ) (P : Box (Fin n)) (t : ℕ)
    (y : Fin n → ℝ) :
    pairedCube D κ c P (t + 1) y ∈ Prepartition.splitCenter (pairedCube D κ c P t y) :=
  Prepartition.mem_splitCenter.mpr ⟨_, rfl⟩

/-- Paired cubes decrease with the depth. -/
theorem pairedCube_succ_le (κ : ℤ → ℤ) (c : ℤ) (P : Box (Fin n)) (t : ℕ)
    (y : Fin n → ℝ) : pairedCube D κ c P (t + 1) y ≤ pairedCube D κ c P t y :=
  (Prepartition.splitCenter _).le_of_mem (pairedCube_succ_mem_splitCenter D κ c P t y)

/-- Every paired cube lies in the root. -/
theorem pairedCube_le_root (κ : ℤ → ℤ) (c : ℤ) (P : Box (Fin n)) :
    ∀ (t : ℕ) (y : Fin n → ℝ), pairedCube D κ c P t y ≤ P
  | 0, _ => le_rfl
  | t + 1, y => (pairedCube_succ_le D κ c P t y).trans (pairedCube_le_root κ c P t y)

end Zygmund.DyadicFamilies.Relabelling

/-! ## Paired children (the correspondence of children under relabelling)

Let `K'` be a cube of side `2^{κ(c-t)}` paired with `K₀`, and `K` a child of `K₀`. A cube
`K''` of side `2^{κ(c-t-1)}` in `K'` is paired with the child of `K₀` in the position that
`K''` occupies in its dyadic parent `U`. Hence the cubes paired with `K` are the children of
the parents `U ⊆ K'` in the position of `K`, and
`∑ |K''| = ∑_U 2^{-n} |U| = 2^{-n} |K'| = |K| / |K₀| · |K'|`. -/

namespace Zygmund.DyadicFamilies.Relabelling

open Zygmund.RectangleGeometry

/-- Each of the `2 ^ n` children of a box has `2 ^ (-n)` times its volume. -/
private theorem volume_splitCenterBox {n : ℕ} (L : Box (Fin n)) (s : Set (Fin n)) :
    volume (L.splitCenterBox s : Set (Fin n → ℝ)) =
      volume (L : Set (Fin n → ℝ)) / 2 ^ n := by
  have hw (i : Fin n) :
      (L.splitCenterBox s).upper i - (L.splitCenterBox s).lower i =
        (L.upper i - L.lower i) / 2 :=
    Prepartition.upper_sub_lower_of_mem_splitCenter
      (Prepartition.mem_splitCenter.mpr ⟨s, rfl⟩) i
  rw [Box.coe_eq_pi, Box.coe_eq_pi, Real.volume_pi_Ioc, Real.volume_pi_Ioc]
  simp_rw [hw, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_ofNat, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]


variable {n : ℕ} (D : CubeGrid n)

/-- The paired cube at depth `t + 1` is the child of the paired cube at depth `t` in the
position of the cube of side `2^{κ(c-t-1)}` containing the point inside its parent. -/
theorem pairedCube_succ (κ : ℤ → ℤ) (c : ℤ) (P : Box (Fin n)) (t : ℕ) (y : Fin n → ℝ) :
    pairedCube D κ c P (t + 1) y =
      (pairedCube D κ c P t y).splitCenterBox
        (childPosition (cubeAt D (κ (c - (t + 1))) y) (cubeAt D (κ (c - (t + 1)) + 1) y)) :=
  rfl

/-- A grid cube `K` of side `2 ^ e` inside a grid cube `U` of side `2 ^ (e + 1)` is the
child of `U` in its own relative position. -/
theorem splitCenterBox_childPosition {e : ℤ} {K U : Box (Fin n)} (hK : K ∈ D.cubes e)
    (hU : U ∈ D.cubes (e + 1)) (hKU : K ≤ U) : U.splitCenterBox (childPosition K U) = K :=
  D.splitCenterBox_eq_of_halfScale hU (by simpa using hK) hKU

/-- **The paired children as an image.** Let `K'` be a grid cube of side `2^{κ(c-t)}`,
paired with `K₀ = pairedCube D κ c P t K'.upper`. The cubes `K''` of side `2^{κ(c-t-1)}`
in `K'` paired with the child `K₀.splitCenterBox s` are the children in position `s` of the
grid cubes `U ⊆ K'` of side `2^{κ(c-t-1)+1}`: each such parent contributes one child to
each child of `K₀`. -/
theorem pairedChildren_eq_image {κ : ℤ → ℤ} (hκ : StrictMono κ) (c : ℤ) (P : Box (Fin n))
    {t : ℕ} {K' : Box (Fin n)} (hK' : K' ∈ D.cubes (κ (c - t))) (s : Set (Fin n)) :
    {K'' : Box (Fin n) | K'' ∈ D.cubes (κ (c - (t + 1))) ∧ K'' ≤ K' ∧
        pairedCube D κ c P (t + 1) K''.upper =
          (pairedCube D κ c P t K'.upper).splitCenterBox s} =
      (fun U : Box (Fin n) => U.splitCenterBox s) ''
        {U | U ∈ D.cubes (κ (c - (t + 1)) + 1) ∧ U ≤ K'} := by
  have hle : κ (c - (t + 1)) + 1 ≤ κ (c - t) := by
    have := hκ (show c - ((t : ℤ) + 1) < c - t by omega)
    omega
  -- Points of `K'` have the same paired cube at depth `t` as `K'` itself.
  have hroot : ∀ y ∈ K', pairedCube D κ c P t y = pairedCube D κ c P t K'.upper := by
    intro y hy
    refine pairedCube_congr D hκ.monotone c P t ?_
    rw [cubeAt_eq D hK' (Box.upper_mem K')]
    exact hy
  ext K''
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hK'', hK''K', hpair⟩
    -- `U` is the dyadic parent of `K''`; it lies in `K'`.
    have hy : K''.upper ∈ K'' := Box.upper_mem K''
    have hU := cubeAt_mem D (κ (c - (t + 1)) + 1) K''.upper
    have hyU := mem_cubeAt D (κ (c - (t + 1)) + 1) K''.upper
    have hUK' : cubeAt D (κ (c - (t + 1)) + 1) K''.upper ≤ K' :=
      D.le_of_mem_of_mem hU hK' hle hyU (hK''K' hy)
    have hK''U : K'' ≤ cubeAt D (κ (c - (t + 1)) + 1) K''.upper :=
      D.le_of_mem_of_mem hK'' hU (by omega) hy hyU
    -- `K''` is paired with the child of `K₀` in its own position, so that position is `s`.
    rw [pairedCube_succ, cubeAt_eq D hK'' hy, hroot _ (hK''K' hy)] at hpair
    have hs := Box.injective_splitCenterBox _ hpair
    refine ⟨_, ⟨hU, hUK'⟩, ?_⟩
    rw [← hs, splitCenterBox_childPosition D hK'' hU hK''U]
  · rintro ⟨U, ⟨hU, hUK'⟩, rfl⟩
    have hK''U : U.splitCenterBox s ≤ U := Box.splitCenterBox_le U s
    have hK'' : U.splitCenterBox s ∈ D.cubes (κ (c - (t + 1))) := by
      simpa using D.splitCenterBox_mem hU s
    have hy : (U.splitCenterBox s).upper ∈ U.splitCenterBox s := Box.upper_mem _
    have hs : childPosition (U.splitCenterBox s) U = s :=
      Box.injective_splitCenterBox _ (splitCenterBox_childPosition D hK'' hU hK''U)
    refine ⟨hK'', hK''U.trans hUK', ?_⟩
    rw [pairedCube_succ, cubeAt_eq D hK'' hy, cubeAt_eq D hU (hK''U hy), hs,
      hroot _ (hUK' (hK''U hy))]

/-- **Paired children** (the correspondence of children under relabelling). For a cube `K'` of side `2^{κ(c-t)}` in `P'`,
paired with `K₀`, and a child `K` of `K₀`,
`∑_{K'' paired with K} |K''| = ∑_U 2^{-n} |U| = |K| / |K₀| · |K'|`, the middle sum over the
grid cubes `U ⊆ K'` of side `2^{κ(c-t-1)+1}`. -/
theorem pairedChildren : PairedChildrenStatement := by
  intro n D κ c P P' hRP t K' hK' _ K hK
  obtain ⟨s, rfl⟩ := Prepartition.mem_splitCenter.mp hK
  have hle : κ (c - (t + 1)) + 1 ≤ κ (c - t) := by
    have := hRP.strictMono (show c - ((t : ℤ) + 1) < c - t by omega)
    omega
  -- Distinct parents have distinct children in position `s`.
  have hinj : Set.InjOn (fun U : Box (Fin n) => U.splitCenterBox s)
      {U | U ∈ D.cubes (κ (c - (t + 1)) + 1) ∧ U ≤ K'} := by
    intro U₁ hU₁ U₂ hU₂ h
    have h' : U₁.splitCenterBox s = U₂.splitCenterBox s := h
    have hparent (U : Box (Fin n)) (hU : U ∈ D.cubes (κ (c - (t + 1)) + 1)) :
        cubeAt D (κ (c - (t + 1)) + 1) (U.splitCenterBox s).upper = U :=
      cubeAt_eq D hU (Box.splitCenterBox_le U s (Box.upper_mem _))
    rw [← hparent U₁ hU₁.1, ← hparent U₂ hU₂.1, h']
  rw [pairedChildren_eq_image D hRP.strictMono c P hK' s,
    tsum_image (fun K'' : Box (Fin n) => volume (K'' : Set (Fin n → ℝ))) hinj]
  -- Each parent contributes `2 ^ (-n)` of its volume, and the parents partition `K'`.
  simp only [volume_splitCenterBox, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, D.volume_eq_tsum_descendants hle hK']
  -- On the right, `|K| / |K₀| = 2 ^ (-n)`.
  have hK₀ := D.volume_of_mem (pairedCube_mem D (κ := κ) hRP.root t K'.upper)
  have h0 : volume (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ)) ≠ 0 := by
    rw [hK₀]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (zpow_pos (by norm_num) _)).ne'
  have htop : volume (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ)) ≠ ∞ := by
    rw [hK₀]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [mul_right_comm (volume _) ((2 : ℝ≥0∞) ^ n)⁻¹, ENNReal.mul_inv_cancel h0 htop, one_mul,
    mul_comm]

end Zygmund.DyadicFamilies.Relabelling
