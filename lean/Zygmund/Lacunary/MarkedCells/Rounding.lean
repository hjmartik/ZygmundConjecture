module

public import Zygmund.Lacunary.MarkedCells.Labels
public import Zygmund.Continuous.PrescribedCover
public import Zygmund.DyadicFamilies.EstimateImplications
public import Zygmund.Counting.SignedCounts.Intersection
import Zygmund.Endpoint.SliceInjectivity

namespace Zygmund.Lacunary.MarkedCells

open Zygmund.Lacunary (lacunaryScaleTuple)

open Zygmund.DyadicFamilies (HalfOpenGrid)
open Zygmund.DyadicFamilies.Continuous (dyadicScaleRectangles)
open Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection (pairwiseWidthCount)

/-- The width estimate in the sharp endpoint for a lacunary ratio for the product of dyadic grids
restricted to the scales obtained by the integer-valued maps `b i`. -/
public theorem lacunaryDyadicWidthCountByCells :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : Fin 3 → ℕ), (∀ i, 0 < d i) →
      ∀ (D : ∀ i, HalfOpenGrid (d i)) (T : ℕ) (Γ : Set (Fin 3 → ℝ))
        (b : Fin 3 → ℝ → ℤ),
        (∀ v ∈ Γ, ∃ (center : ℝ) (k : ℤ), v = lacunaryScaleTuple center k) →
        (∀ i, MonotoneOn (b i) ((fun v : Fin 3 → ℝ => v i) '' Γ)) →
        let E := dyadicScaleRectangles (fun i => (D i).toCubeGrid)
          ((fun v i => (2 : ℝ) ^ b i (v i)) '' Γ)
        (pairwiseWidthCount E T : ℝ) ≤ C * (1 + (T : ℝ)) * Real.log (Real.exp 1 + (T : ℝ)) := by
  classical
  obtain ⟨C, hC, hCount⟩ := lacunaryIncomparableLabelCountByCells
  refine ⟨C, hC, ?_⟩
  intro d hd D T Γ b hΓ hb
  let G := fun i => (D i).toCubeGrid
  let scales (v : Fin 3 → ℝ) (i : Fin 3) : ℝ := (2 : ℝ) ^ b i (v i)
  let E := dyadicScaleRectangles G (scales '' Γ)
  change (pairwiseWidthCount E T : ℝ) ≤ _
  have hData (I : Zygmund.RectangleGeometry.Rectangle d) (hI : I ∈ E) :
      I ∈ Zygmund.RectangleGeometry.gridRectangles G ∧
        ∃ s ∈ scales '' Γ, Zygmund.DyadicFamilies.Continuous.HasSides I s := hI
  have hE : E ⊆ Zygmund.RectangleGeometry.gridRectangles G := by
    intro I hI
    exact (hData I hI).1
  -- The width is realized by a pairwise intersecting family `H` with a common point `x`,
  -- an admissible labelling `r`, and an incomparable set `A` of attained labels.
  obtain ⟨H, r, ⟨hHE, ⟨x, hx⟩, hr⟩, hw⟩ :=
    Zygmund.DyadicFamilies.LabelCounting.exists_width_eq_widthCount (E := E) (T := T)
  obtain ⟨A, hAV, hA, hcard⟩ :=
    Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection.exists_incomparable_card_eq_ambientWidth
      (Zygmund.DyadicFamilies.LabelCounting.labelImage r H)
  -- For each `I ∈ H` choose `v(I) ∈ Γ` whose rounded scales give the sides of `I`;
  -- a side in each positive-dimensional factor determines the grid exponent.
  have hRep (I : H) : ∃ v ∈ Γ, ∀ i, I.val i ∈ (G i).cubes (b i (v i)) := by
    obtain ⟨hGrid, s, hs, hSides⟩ := hData I.val (hHE I.property)
    obtain ⟨v, hv, rfl⟩ := hs
    refine ⟨v, hv, fun i => ?_⟩
    obtain ⟨k, hk⟩ := hGrid i
    let j : Fin (d i) := ⟨0, hd i⟩
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ b i (v i) :=
      ((G i).side_length k (I.val i) hk j).symm.trans (hSides i j)
    have hExp : k = b i (v i) :=
      le_antisymm ((zpow_le_zpow_iff_right₀ one_lt_two).1 hpow.le)
        ((zpow_le_zpow_iff_right₀ one_lt_two).1 hpow.ge)
    simpa only [hExp] using hk
  let rep (I : H) : Fin 3 → ℝ := Classical.choose (hRep I)
  have hRep_spec (I : H) : rep I ∈ Γ ∧ ∀ i, I.val i ∈ (G i).cubes (b i (rep I i)) :=
    Classical.choose_spec (hRep I)
  -- `Λ = {v(I) : I ∈ H} ⊆ Γ`.
  let Λ : Set (Fin 3 → ℝ) := Set.range rep
  have hΛ : ∀ v ∈ Λ, ∃ (center : ℝ) (k : ℤ), v = lacunaryScaleTuple center k := by
    intro v hv
    obtain ⟨I, rfl⟩ := hv
    exact hΓ (rep I) (hRep_spec I).1
  -- In coordinate `i`, the cube of `I ∈ H` is the unique cube of its scale containing the
  -- common point.
  let y (i : Fin 3) (j : Fin (d i)) : ℝ := x (finSigmaFinEquiv (n := d) ⟨i, j⟩)
  have hxBlock (I : H) (i : Fin 3) : y i ∈ I.val i :=
    (BoxIntegral.Box.mem_coe (I.val i)).1
      (Zygmund.DyadicFamilies.LabelCounting.block_mem_of_mem_rectangle (hx I.val I.property) i)
  have hCover (i : Fin 3) (k : ℤ) : ∃ Q ∈ (G i).cubes k, y i ∈ Q :=
    (G i).covers k (y i)
  let cube (i : Fin 3) (k : ℤ) := Classical.choose (hCover i k)
  have hCube (i : Fin 3) (k : ℤ) : cube i k ∈ (G i).cubes k ∧ y i ∈ cube i k :=
    Classical.choose_spec (hCover i k)
  have hCube_eq (I : H) (i : Fin 3) : cube i (b i (rep I i)) = I.val i := by
    by_contra hne
    have hQ := hCube i (b i (rep I i))
    have hdis := (G i).pairwise_disjoint (b i (rep I i)) hQ.1 ((hRep_spec I).2 i) hne
    exact (Set.disjoint_left.1 hdis ((BoxIntegral.Box.mem_coe _).2 hQ.2))
      ((BoxIntegral.Box.mem_coe _).2 (hxBlock I i))
  -- Rounding is nondecreasing and intersecting cubes of one grid are nested:
  -- `v_i(I) ≤ v_i(J) ⇒ ℓ(I^i) ≤ ℓ(J^i) ⇒ I^i ⊆ J^i ⇒ r_i(I^i) ≤ r_i(J^i)`.
  -- Hence the label `x ↦ r_i(I^i)` for `v_i(I) = x` is well defined and monotone.
  let label (i : Fin 3) (s : ℝ) : Fin (T + 1) := r i (cube i (b i s))
  have hMono (i : Fin 3) : MonotoneOn (label i) ((fun v : Fin 3 → ℝ => v i) '' Λ) := by
    intro a ha a' ha' haa'
    obtain ⟨v, hv, rfl⟩ := ha
    obtain ⟨w, hw', rfl⟩ := ha'
    obtain ⟨I, rfl⟩ := hv
    obtain ⟨J, rfl⟩ := hw'
    have hround : b i (rep I i) ≤ b i (rep J i) :=
      hb i ⟨rep I, (hRep_spec I).1, rfl⟩ ⟨rep J, (hRep_spec J).1, rfl⟩ haa'
    change r i (cube i (b i (rep I i))) ≤ r i (cube i (b i (rep J i)))
    rw [hCube_eq I i, hCube_eq J i]
    exact hr i I.val I.property J.val J.property
      (Zygmund.Endpoint.cube_subset_of_mem_cubes_of_scale_le (G i)
        ((hRep_spec I).2 i) ((hRep_spec J).2 i) hround (hxBlock I i) (hxBlock J i))
  -- Every attained label vector is the label vector of some `v(I) ∈ Λ`.
  have hImage : (A : Set (Fin 3 → Fin (T + 1))) ⊆ (fun v i => label i (v i)) '' Λ := by
    intro u hu
    have hu' : u ∈ H.image (Zygmund.DyadicFamilies.LabelCounting.labelVector r) :=
      hAV (Finset.mem_coe.1 hu)
    obtain ⟨I, hI, hIu⟩ := Finset.mem_image.1 hu'
    let J : H := ⟨I, hI⟩
    refine ⟨rep J, ⟨J, rfl⟩, ?_⟩
    rw [← hIu]
    funext i
    change r i (cube i (b i (rep J i))) = r i (J.val i)
    rw [hCube_eq J i]
  rw [Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection.pairwiseWidthCount_eq_widthCount hE T,
    ← hw, ← Zygmund.DyadicFamilies.HalfOpen.Counts.Intersection.ambientWidth_eq_width, ← hcard]
  exact hCount T Λ label A hΛ hMono hImage hA

end Zygmund.Lacunary.MarkedCells
