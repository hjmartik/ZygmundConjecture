module

public import Zygmund.Relabelling.Averages
public import Zygmund.DyadicGeometry.Flatten

/-!
# The product of the coordinate relabelling maps (the relabelling construction)

A point of `ℝᵈ = ℝ^{d₁} × ⋯ × ℝ^{d_m}` is split into its blocks by the measurable
equivalence `flattenCoordinates d`. A rectangle is the product of its factors in these
blocks (`mem_rectangle_iff`). For coordinate maps `φᵢ`, `productMap φ` applies `φᵢ` to the
`i`th block.

* In one coordinate, the image of Lebesgue measure on a cube `K'` of side `2^{κ(c-t)}` in
  `P'` under the relabelling map is `|K'| / |K₀|` times Lebesgue measure on the paired cube
  `K₀` (`map_relabelMap_restrict`). This is the one-coordinate identity
  `⟨u ∘ πᵢ⟩_{K'} = ⟨u⟩_{K₀}` for all `u ≥ 0`, written for measures.
* If each `φᵢ` sends Lebesgue measure on `Uᵢ` to `cᵢ` times Lebesgue measure on `Vᵢ`, then
  `productMap φ` sends Lebesgue measure on the rectangle `U` to `∏ cᵢ` times Lebesgue measure
  on `V` (`map_productMap_restrict`). With `U = Ĩ` and `V = I` paired, this gives
  the average identity under relabelling, `⟨g ∘ π⟩_{Ĩ} = ⟨g⟩_I`.
-/

open BoxIntegral MeasureTheory
open scoped ENNReal Classical

@[expose] public section

noncomputable section

namespace Zygmund.DyadicFamilies.Relabelling

open Zygmund.RectangleGeometry Zygmund.Dyadic.Geometry

/-! ## One coordinate: the relabelling map as a map of measures -/

section OneCoordinate

variable {n : ℕ} (D : CubeGrid n)

/-- On a pair at depth `t ≤ N`, the relabelling map sends Lebesgue measure on `K'` to
`|K'| / |K₀|` times Lebesgue measure on the paired cube `K₀`. -/
theorem map_relabelMap_restrict {κ : ℤ → ℤ} {c : ℤ} {P P' : Box (Fin n)}
    (hroot : RootPair D κ c P P') {N t : ℕ} (htN : t ≤ N) {K' : Box (Fin n)}
    (hK' : K' ∈ D.cubes (κ (c - t))) (hK'P : K' ≤ P') :
    Measure.map (relabelMap D κ c P N) (volume.restrict (K' : Set (Fin n → ℝ))) =
      (volume (K' : Set (Fin n → ℝ)) /
          volume (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ))) •
        volume.restrict (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ)) := by
  have hmeas := measurable_relabelMap D hroot.strictMono.monotone c P N
  ext S hS
  have h := lintegral_relabelMap_pair D pairedChildren hroot N (N - t) t (by omega) K' hK'
    hK'P (S.indicator 1)
  rw [lintegral_indicator_one hS] at h
  rw [Measure.map_apply hmeas hS, smul_apply, smul_eq_mul, ← h,
    ← lintegral_indicator_one (hmeas hS)]
  rfl

end OneCoordinate

/-! ## Blocks of a point and products of maps -/

section Blocks

variable {m : ℕ} {d : Fin m → ℕ}

/-- The scalar coordinate `(i, j)` of a point is coordinate `j` of its `i`th block. -/
theorem flattenCoordinates_symm_apply (y : Point d) (i : Fin m) (j : Fin (d i)) :
    (flattenCoordinates d).symm y i j = y (finSigmaFinEquiv ⟨i, j⟩) := by
  conv_rhs => rw [← (flattenCoordinates d).apply_symm_apply y]
  rw [flattenCoordinates_apply]

/-- A point lies in a rectangle exactly when each block lies in the corresponding factor. -/
theorem mem_rectangle_iff (R : Rectangle d) (y : Point d) :
    y ∈ rectangle R ↔ ∀ i, (flattenCoordinates d).symm y i ∈ R i := by
  simp only [rectangle, Set.mem_ofPred_eq, Box.mem_def, Set.mem_Ioc,
    flattenCoordinates_symm_apply]

/-- A rectangle is the preimage of the product of its factors under the block splitting. -/
theorem rectangle_eq_preimage (R : Rectangle d) :
    rectangle R = (flattenCoordinates d).symm ⁻¹'
      Set.univ.pi fun i => (R i : Set (Fin (d i) → ℝ)) := by
  ext y
  simp only [mem_rectangle_iff, Set.mem_preimage, Set.mem_univ_pi, Box.mem_coe]

/-- Lebesgue measure on a rectangle is the image of the product of Lebesgue measures on its
factors. -/
theorem restrict_rectangle (R : Rectangle d) :
    volume.restrict (rectangle R) =
      Measure.map (flattenCoordinates d)
        (Measure.pi fun i => volume.restrict (R i : Set (Fin (d i) → ℝ))) := by
  have hpres := volume_preserving_flattenCoordinates d
  rw [← hpres.map_eq, MeasurableEquiv.restrict_map, rectangle_eq_preimage,
    ← Set.preimage_comp, (flattenCoordinates d).symm_comp_self, Set.preimage_id,
    volume_pi, Measure.restrict_pi_pi]

/-- The map applying `φ i` to the `i`th block. -/
def productMap (φ : ∀ i, (Fin (d i) → ℝ) → (Fin (d i) → ℝ)) (y : Point d) : Point d :=
  flattenCoordinates d fun i => φ i ((flattenCoordinates d).symm y i)

theorem flattenCoordinates_symm_productMap (φ : ∀ i, (Fin (d i) → ℝ) → (Fin (d i) → ℝ))
    (y : Point d) (i : Fin m) :
    (flattenCoordinates d).symm (productMap φ y) i = φ i ((flattenCoordinates d).symm y i) := by
  simp only [productMap, MeasurableEquiv.symm_apply_apply]

theorem measurable_productMap {φ : ∀ i, (Fin (d i) → ℝ) → (Fin (d i) → ℝ)}
    (hφ : ∀ i, Measurable (φ i)) : Measurable (productMap φ) :=
  (flattenCoordinates d).measurable.comp
    (Measurable.of_eval fun i =>
      (hφ i).comp ((measurable_pi_apply i).comp (flattenCoordinates d).symm.measurable))

/-- If each `φ i` sends Lebesgue measure on `U i` to `c i` times Lebesgue measure on `V i`,
the product map sends Lebesgue measure on `U` to `∏ c i` times Lebesgue measure on `V`. -/
theorem map_productMap_restrict {φ : ∀ i, (Fin (d i) → ℝ) → (Fin (d i) → ℝ)}
    (hφ : ∀ i, Measurable (φ i)) {U V : Rectangle d} {c : Fin m → ℝ≥0∞}
    (hc : ∀ i, c i ≠ ∞)
    (hmap : ∀ i, Measure.map (φ i) (volume.restrict (U i : Set (Fin (d i) → ℝ))) =
      c i • volume.restrict (V i : Set (Fin (d i) → ℝ))) :
    Measure.map (productMap φ) (volume.restrict (rectangle U)) =
      (∏ i, c i) • volume.restrict (rectangle V) := by
  have hΦ : Measurable fun x : ∀ i, Fin (d i) → ℝ => fun i => φ i (x i) :=
    Measurable.of_eval fun i => (hφ i).comp (measurable_pi_apply i)
  have hcomp : productMap φ ∘ flattenCoordinates d =
      flattenCoordinates d ∘ fun x : ∀ i, Fin (d i) → ℝ => fun i => φ i (x i) := by
    funext x
    simp only [Function.comp_apply, productMap, MeasurableEquiv.symm_apply_apply]
  -- the product of the coordinate images
  have hpi : Measure.map (fun x : ∀ i, Fin (d i) → ℝ => fun i => φ i (x i))
      (Measure.pi fun i => volume.restrict (U i : Set (Fin (d i) → ℝ))) =
      (∏ i, c i) • Measure.pi fun i => volume.restrict (V i : Set (Fin (d i) → ℝ)) := by
    have hfin : ∀ i, IsFiniteMeasure (volume.restrict (V i : Set (Fin (d i) → ℝ))) :=
      fun i => isFiniteMeasure_restrict.mpr (volume_box_ne_top (V i))
    have hfin' : ∀ i, IsFiniteMeasure (c i • volume.restrict (V i : Set (Fin (d i) → ℝ))) :=
      fun i => Measure.smul_finite _ (hc i)
    have h1 : Measure.pi (fun i => c i • volume.restrict (V i : Set (Fin (d i) → ℝ))) =
        Measure.map (fun x : ∀ i, Fin (d i) → ℝ => fun i => φ i (x i))
          (Measure.pi fun i => volume.restrict (U i : Set (Fin (d i) → ℝ))) := by
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs)]
      have hpre : (fun x : ∀ i, Fin (d i) → ℝ => fun i => φ i (x i)) ⁻¹' Set.univ.pi s =
          Set.univ.pi fun i => φ i ⁻¹' s i := by
        ext x
        simp only [Set.mem_preimage, Set.mem_univ_pi]
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Measure.map_apply (hφ i) (hs i), hmap i]
    have h2 : Measure.pi (fun i => c i • volume.restrict (V i : Set (Fin (d i) → ℝ))) =
        (∏ i, c i) • Measure.pi fun i => volume.restrict (V i : Set (Fin (d i) → ℝ)) := by
      refine Measure.pi_eq fun s hs => ?_
      rw [smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
      rfl
    exact h1.symm.trans h2
  rw [restrict_rectangle, restrict_rectangle, Measure.map_map (measurable_productMap hφ)
    (flattenCoordinates d).measurable, hcomp, ← Measure.map_map
    (flattenCoordinates d).measurable hΦ, hpi, Measure.map_smul]
  exact (flattenCoordinates d).measurable.aemeasurable

/-- The volume of a rectangle is the product of the volumes of its factors. -/
theorem volume_rectangle (R : Rectangle d) :
    volume (rectangle R) = ∏ i, volume (R i : Set (Fin (d i) → ℝ)) := by
  have h := congrArg (fun μ : Measure (Point d) => μ Set.univ) (restrict_rectangle R)
  simp only [Measure.restrict_apply_univ] at h
  rw [h, Measure.map_apply (flattenCoordinates d).measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.pi_univ]
  simp only [Measure.restrict_apply_univ]

theorem volume_rectangle_ne_zero (R : Rectangle d) : volume (rectangle R) ≠ 0 := by
  rw [volume_rectangle]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => volume_box_ne_zero (R i)

theorem volume_rectangle_ne_top (R : Rectangle d) : volume (rectangle R) ≠ ∞ := by
  rw [volume_rectangle]
  exact ENNReal.prod_ne_top fun i _ => volume_box_ne_top (R i)

theorem measurableSet_rectangle (R : Rectangle d) : MeasurableSet (rectangle R) := by
  rw [rectangle_eq_preimage]
  exact (flattenCoordinates d).symm.measurable
    (MeasurableSet.univ_pi fun i => Box.measurableSet_coe (R i))

end Blocks

/-! ## The relabelling map on cubes of a fixed scale -/

section Membership

variable {n : ℕ} (D : CubeGrid n)

/-- The relabelling map sends `y` into the cube paired with `y` at the bottom depth. -/
theorem relabelMap_mem_pairedCube (κ : ℤ → ℤ) (c : ℤ) (P : Box (Fin n)) (N : ℕ)
    (y : Fin n → ℝ) : relabelMap D κ c P N y ∈ pairedCube D κ c P N y :=
  mapsTo_boxAffine (cubeAt D (κ (c - N)) y) (pairedCube D κ c P N y) (mem_cubeAt D _ y)

/-- Paired cubes decrease with the depth. -/
theorem pairedCube_le_of_le (κ : ℤ → ℤ) (c : ℤ) (P : Box (Fin n)) (y : Fin n → ℝ)
    {t : ℕ} : ∀ {N : ℕ}, t ≤ N → pairedCube D κ c P N y ≤ pairedCube D κ c P t y
  | N, h => by
    induction N with
    | zero =>
      have : t = 0 := by omega
      subst this
      exact le_rfl
    | succ N ih =>
      rcases Nat.lt_or_ge t (N + 1) with hlt | hge
      · exact (pairedCube_succ_le D κ c P N y).trans (ih (by omega))
      · have : t = N + 1 := by omega
        subst this
        exact le_rfl

/-- For a grid cube `K` of side `2^e`, `e ≤ c`, and depth `t = c - e ≤ N`, the relabelling
map sends `y` into `K` exactly when `K` is the cube paired with `y` at depth `t`. -/
theorem relabelMap_mem_iff {κ : ℤ → ℤ} {c : ℤ} {P : Box (Fin n)} (hP : P ∈ D.cubes c)
    {N : ℕ} {e : ℤ} (hec : e ≤ c) (htN : (c - e).toNat ≤ N) {K : Box (Fin n)}
    (hK : K ∈ D.cubes e) (y : Fin n → ℝ) :
    relabelMap D κ c P N y ∈ K ↔ pairedCube D κ c P (c - e).toNat y = K := by
  have hmem : relabelMap D κ c P N y ∈ pairedCube D κ c P (c - e).toNat y :=
    pairedCube_le_of_le D κ c P y htN (relabelMap_mem_pairedCube D κ c P N y)
  have hexp : pairedCube D κ c P (c - e).toNat y ∈ D.cubes e := by
    have h := pairedCube_mem D (κ := κ) hP (c - e).toNat y
    rwa [show c - ((c - e).toNat : ℤ) = e by omega] at h
  constructor
  · intro hy
    by_contra hne
    exact Set.disjoint_left.mp (D.pairwise_disjoint e hexp hK hne) hmem hy
  · intro h
    exact h ▸ hmem

end Membership

/-! ## The product relabelling map -/

section Product

variable {m : ℕ} {d : Fin m → ℕ}

/-- The product relabelling map `π = (π₁, …, π_m)`, with `πᵢ` the relabelling map of the
`i`th grid with root `Qⁱ` of side `2^{cᵢ}` and bottom depth `Nᵢ`. -/
def relabelProduct (D : ∀ i, CubeGrid (d i)) (κ : Fin m → ℤ → ℤ) (c : Fin m → ℤ)
    (Q : Rectangle d) (N : Fin m → ℕ) : Point d → Point d :=
  productMap fun i => relabelMap (D i) (κ i) (c i) (Q i) (N i)

theorem measurable_relabelProduct (D : ∀ i, CubeGrid (d i)) {κ : Fin m → ℤ → ℤ}
    (hκ : ∀ i, StrictMono (κ i)) (c : Fin m → ℤ) (Q : Rectangle d) (N : Fin m → ℕ) :
    Measurable (relabelProduct D κ c Q N) :=
  measurable_productMap fun i => measurable_relabelMap (D i) (hκ i).monotone (c i) (Q i) (N i)

/-- **The average identity under relabelling** as a map of measures. Let `J` have factors `Jⁱ` of side
`2^{κᵢ(kᵢ)}` in `Q'ⁱ`, paired with the factors `Iⁱ` of side `2^{kᵢ}`, `kᵢ ≤ cᵢ`, at depths
`cᵢ - kᵢ ≤ Nᵢ`. Then `π` sends Lebesgue measure on `J` to `|J| / |I|` times Lebesgue measure
on `I`; equivalently `⟨g ∘ π⟩_J = ⟨g⟩_I` for every `g ≥ 0`. -/
theorem map_relabelProduct_restrict (hd : ∀ i, 0 < d i) (D : ∀ i, CubeGrid (d i))
    {κ : Fin m → ℤ → ℤ} (hκ : ∀ i, StrictMono (κ i)) {c : Fin m → ℤ} {Q Q' : Rectangle d}
    (hQ : ∀ i, Q i ∈ (D i).cubes (c i)) (hQ' : ∀ i, Q' i ∈ (D i).cubes (κ i (c i)))
    {N : Fin m → ℕ} {J I : Rectangle d} {k : Fin m → ℤ} (hkc : ∀ i, k i ≤ c i)
    (hkN : ∀ i, (c i - k i).toNat ≤ N i) (hJ : ∀ i, J i ∈ (D i).cubes (κ i (k i)))
    (hJQ : ∀ i, J i ≤ Q' i)
    (hpair : ∀ i, pairedCube (D i) (κ i) (c i) (Q i) (c i - k i).toNat (J i).upper = I i) :
    Measure.map (relabelProduct D κ c Q N) (volume.restrict (rectangle J)) =
      (volume (rectangle J) / volume (rectangle I)) • volume.restrict (rectangle I) := by
  have hroot : ∀ i, RootPair (D i) (κ i) (c i) (Q i) (Q' i) := fun i =>
    ⟨hd i, hκ i, hQ i, hQ' i⟩
  have hmap : ∀ i, Measure.map (relabelMap (D i) (κ i) (c i) (Q i) (N i))
      (volume.restrict (J i : Set (Fin (d i) → ℝ))) =
      (volume (J i : Set (Fin (d i) → ℝ)) / volume (I i : Set (Fin (d i) → ℝ))) •
        volume.restrict (I i : Set (Fin (d i) → ℝ)) := by
    intro i
    have hJi : J i ∈ (D i).cubes (κ i (c i - ((c i - k i).toNat : ℕ))) := by
      have hki := hkc i
      rw [show c i - (((c i - k i).toNat : ℕ) : ℤ) = k i by omega]
      exact hJ i
    have h := map_relabelMap_restrict (D i) (hroot i) (hkN i) hJi (hJQ i)
    rwa [hpair i] at h
  have hc : ∀ i, volume (J i : Set (Fin (d i) → ℝ)) / volume (I i : Set (Fin (d i) → ℝ)) ≠ ∞ :=
    fun i => ENNReal.div_ne_top (volume_box_ne_top (J i)) (volume_box_ne_zero (I i))
  have h := map_productMap_restrict
    (fun i => measurable_relabelMap (D i) (hκ i).monotone (c i) (Q i) (N i)) hc hmap
  -- identify the constant by evaluating both measures on the whole space
  have hconst : (∏ i, volume (J i : Set (Fin (d i) → ℝ)) / volume (I i : Set (Fin (d i) → ℝ))) =
      volume (rectangle J) / volume (rectangle I) := by
    have hu := congrArg (fun μ : Measure (Point d) => μ Set.univ) h
    simp only [Measure.map_apply (measurable_productMap fun i => measurable_relabelMap (D i)
      (hκ i).monotone (c i) (Q i) (N i)) MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, smul_apply, smul_eq_mul] at hu
    rw [ENNReal.eq_div_iff (volume_rectangle_ne_zero I) (volume_rectangle_ne_top I),
      mul_comm]
    exact hu.symm
  rw [← hconst]
  exact h

end Product

end Zygmund.DyadicFamilies.Relabelling
