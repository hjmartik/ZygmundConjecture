module

public import Zygmund.Counting.Density.Parents
public import Zygmund.Counting.Density.Levels
public import Zygmund.Counting.Density.Order
public import Zygmund.Counting.Density.Tail
public import Zygmund.Counting.Density.Measurability
public import Zygmund.Counting.Fibre.RectangleStatement

namespace Zygmund.HalfOpen.Density

open MeasureTheory BoxIntegral Zygmund.RectangleGeometry
open Zygmund.DyadicFamilies (HalfOpenGrid halfOpenGridRectangles cubeIco_nonempty)
open Zygmund.DyadicFamilies.LabelCounting (block fibreMeasure fibreSet)
open scoped Classical

@[expose] public section

/-- The disjoint generations, least stopping parents, overlap differences and
relative stopping levels in a finite nested family. -/
theorem stoppingForest {α : Type*} (A : Finset (Set α)) (ρ : Set α → ℝ)
    (hA : NestedFamily A) (hne : ∀ P ∈ A, P.Nonempty)
    (hρ : ∀ P ∈ A, 0 ≤ ρ P) : StoppingForest A ρ := by
  have p := stoppingParentFacts A ρ hA hne hρ
  have l := stoppingLevelFacts A ρ hA hne p
  exact ⟨p.generation_subset, p.generation_pairwise_disjoint, p.parent_mem, p.subset_parent,
    p.parent_minimal, p.density_comparison, p.density_le_four_of_parent_eq,
    fun _ _ _ hR hRP _ hy => stoppingOverlap_add_between hA hR hRP hy,
    fun _ hP _ hR _ hy => stoppingOverlap_le_iff p hA hne hP hR hy,
    l.overlap_level, l.generationInside_succ⟩

/-- A half-open grid supplies the required nesting for the sets of its cubes. -/
theorem nested_cubeFamily {d : ℕ} (D : HalfOpenGrid d) (A : Finset (Box (Fin d)))
    (hA : ∀ P ∈ A, ∃ k, P ∈ D.cubes k) : NestedFamily (A.image cubeIco) := by
  rintro _ hP _ hQ
  obtain ⟨P, hp, rfl⟩ := Finset.mem_image.1 hP
  obtain ⟨Q, hq, rfl⟩ := Finset.mem_image.1 hQ
  obtain ⟨k, hk⟩ := hA P hp
  obtain ⟨l, hl⟩ := hA Q hq
  exact D.nested k l P Q hk hl

/-- The stopping construction on the actual half-open grid, with densities
given by the masses of intersections with the test set. -/
theorem halfOpenStoppingForest {d : ℕ} (D : HalfOpenGrid d) (A : Finset (Box (Fin d)))
    (hA : ∀ P ∈ A, ∃ k, P ∈ D.cubes k)
    (ν : Measure (Fin d → ℝ)) (F : Set (Fin d → ℝ)) :
    StoppingForest (A.image cubeIco) (setDensity ν F) := by
  apply stoppingForest _ _ (nested_cubeFamily D A hA)
  · intro P hP
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.1 hP
    exact cubeIco_nonempty Q
  · exact fun _ _ => div_nonneg measureReal_nonneg measureReal_nonneg

/-- The product of the coordinate stopping parents on the fibres through x. -/
noncomputable def stoppingProjection {m : ℕ} {d : Fin (m + 1) → ℕ} (w : Point d → ℝ)
    (E : Set (Point d)) (G : Finset (Rectangle d)) (x : Point d) (I : Rectangle d) :
    Set (∀ i, Fin (d i) → ℝ) :=
  Set.univ.pi fun i => stoppingParent ((G.image fun J => J i).image cubeIco)
    (setDensity (fibreMeasure w i x) (fibreSet E i x)) (cubeIco (I i))

/-- For two half-open rectangles through x, coordinatewise comparison of the
fibre labels is equivalent to inclusion of their product stopping parents. -/
theorem rectangleLabel_le_iff_stoppingProjection_subset {m : ℕ} {d : Fin (m + 1) → ℕ}
    (w : Point d → ℝ) (E : Set (Point d)) (D : ∀ i, HalfOpenGrid (d i))
    (G : Finset (Rectangle d)) (hG : (G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D)
    {I J : Rectangle d} (hI : I ∈ G) (hJ : J ∈ G) {x : Point d}
    (hx : x ∈ rectangleIco I ∩ rectangleIco J) :
    (∀ i, Fibre.rectangleLabel w E G i (I i) x ≤ Fibre.rectangleLabel w E G i (J i) x) ↔
      stoppingProjection w E G x I ⊆ stoppingProjection w E G x J := by
  let A (i : Fin (m + 1)) := G.image fun R => R i
  let ρ (i : Fin (m + 1)) := setDensity (fibreMeasure w i x) (fibreSet E i x)
  have hf (i) : StoppingForest ((A i).image cubeIco) (ρ i) := by
    apply halfOpenStoppingForest (D i)
    intro Q hQ
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hQ
    exact hG hR i
  have hmem {R : Rectangle d} (hR : R ∈ G) (i) : cubeIco (R i) ∈ (A i).image cubeIco :=
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hR)
  have hxi : ∀ i, block x i ∈ cubeIco (I i) := hx.1
  have hxj : ∀ i, block x i ∈ cubeIco (J i) := hx.2
  have hne : (stoppingProjection w E G x I).Nonempty :=
    ⟨block x, fun i _ => (hf i).subset_parent _ (hmem hI i) (hxi i)⟩
  unfold stoppingProjection at hne ⊢
  rw [Set.pi_subset_pi_iff, or_iff_left hne.ne_empty]
  simp only [Set.mem_univ, forall_const]
  exact forall_congr' fun i => (hf i).label_le_iff_parent_subset _ (hmem hI i) _
    (hmem hJ i) (block x i) ⟨hxi i, hxj i⟩

/-- The two strict density thresholds give a positive contraction factor below one. -/
theorem stoppingContractionFactor : 0 < κ ∧ κ < 1 := by
  unfold κ
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  exact ⟨by positivity, by nlinarith [Real.sqrt_nonneg (2 : ℝ)]⟩

/-- The overlap of stopping cubes for any locally finite Borel measure positive on the selected
half-open cubes. The test set may be measurable in its completion. -/
theorem densityStopTail {d : ℕ} (D : HalfOpenGrid d)
    (ν : Measure (Fin d → ℝ)) [IsLocallyFiniteMeasure ν] (F : Set (Fin d → ℝ))
    (hF : NullMeasurableSet F ν) (A : Finset (Box (Fin d)))
    (hA : ∀ P ∈ A, ∃ k, P ∈ D.cubes k)
    (hPos : ∀ P ∈ A, ν (cubeIco P) ≠ 0)
    {P : Box (Fin d)} (hP : P ∈ A) (n : ℕ) (hn : 1 ≤ n) :
    ν.real {y ∈ F ∩ cubeIco P |
      n ≤ stoppingOverlap (A.image cubeIco) (setDensity ν F) (cubeIco P) y} ≤
        κ ^ (n - 1) * geometricMass ν F (cubeIco P) := by
  have hMeas : ∀ V ∈ A.image cubeIco, MeasurableSet V := by
    intro V hV
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.1 hV
    rw [Zygmund.DyadicFamilies.cubeIco_eq_pi Q]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hMass : ∀ V ∈ A.image cubeIco, ν V ≠ 0 ∧ ν V ≠ ⊤ := by
    intro V hV
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hV
    refine ⟨hPos Q hQ, ?_⟩
    have hsub : cubeIco Q ⊆ Set.univ.pi fun j => Set.Icc (Q.lower j) (Q.upper j) :=
      fun x hx j _ => ⟨(hx j).1, (hx j).2.le⟩
    have hcomp : IsCompact (Set.univ.pi fun j => Set.Icc (Q.lower j) (Q.upper j)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    exact measure_ne_top_of_subset hsub hcomp.measure_lt_top.ne
  exact stoppingTail_of_forest ν F (A.image cubeIco) (nested_cubeFamily D A hA) hF
    hMeas hMass (halfOpenStoppingForest D A hA ν F) (Finset.mem_image_of_mem cubeIco hP) n hn

/-- The one-coordinate theorem in the form used in the bound on fibre labels. -/
theorem halfOpenStoppingTail : Fibre.HalfOpenStoppingTail := by
  intro d D ν _ F hF A hA hPos P hP n hn
  exact densityStopTail D ν F hF A hA hPos hP n hn

/-- The measurable count used for the weighted Fubini step. -/
theorem stoppingOverlapMeasurability : Fibre.StoppingOverlapMeasurability := by
  intro Z Y _ _ A ρ hA hρ
  exact (measurable_stops_and_overlap A ρ hA hρ).2

end
end Zygmund.HalfOpen.Density
