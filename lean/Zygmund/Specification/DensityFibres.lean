module

public import Zygmund.Specification.CountingOverlap
public import Zygmund.Specification.DensityStops

/-! # Fibre densities and stopping labels -/

open BoxIntegral MeasureTheory
open scoped BigOperators Classical ENNReal

@[expose] public section

namespace Zygmund.Specification.Density

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The `i`-th coordinate block of a point. -/
def block (x : Point d) (i : Fin m) : Fin (d i) → ℝ :=
  fun j => x (finSigmaFinEquiv ⟨i, j⟩)

/-- Replace one coordinate block of a point. -/
def updateBlock (x : Point d) (i : Fin m) (y : Fin (d i) → ℝ) : Point d :=
  fun k => Function.update (block x) i y (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2

/-- The section of a set in a coordinate fibre through a point. -/
def fibreSet (F : Set (Point d)) (i : Fin m) (x : Point d) : Set (Fin (d i) → ℝ) :=
  {y | updateBlock x i y ∈ F}

/-- The measure on a coordinate fibre of the density. -/
def fibreMeasure (w : Point d → ℝ) (i : Fin m) (x : Point d) : Measure (Fin (d i) → ℝ) :=
  volume.withDensity fun y => ENNReal.ofReal (w (updateBlock x i y))

/-- Uniform upper absolute-continuity comparison on almost every coordinate fibre. -/
def FibreUpperComparison (D : ∀ i, HalfOpenGrid (d i)) (w : Point d → ℝ) (B δ : ℝ) : Prop :=
  ∀ i, ∀ᵐ x ∂(volume : Measure (Point d)), ∀ k P, P ∈ (D i).cubes k →
    let ν := fibreMeasure w i x
    0 < ν (cubeIco P) ∧ ν (cubeIco P) < ⊤ ∧
    ∀ F : Set (Fin (d i) → ℝ), MeasurableSet F → F ⊆ cubeIco P →
      ν F ≤ ENNReal.ofReal B * (volume F / volume (cubeIco P)) ^ δ * ν (cubeIco P)

/-- The upper rectangular weight bound holds on almost every one-block fibre. -/
def RectangularWeightOnEachFibre : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ}, 1 ≤ m → (∀ i, 0 < d i) →
  ∀ s A : ℝ, 1 < s → ∀ w : Point d → ℝ, HasRectangularWeightBound s A w →
    ∀ i, ∀ᵐ x ∂(volume : Measure (Point d)),
      let v : Point (fun _ : Fin 1 => d i) → ℝ :=
        fun y => w (updateBlock x i fun k => y (finSigmaFinEquiv ⟨0, k⟩))
      HasRectangularWeightBound s A v

/-- All coordinate densities for a given subrectangle are at most four times
the corresponding densities in the containing rectangle. -/
def fibreDensityGoodSet (w : Point d → ℝ) (Q J : Rectangle d) (F : Set (Point d)) :
    Set (Point d) :=
  {x ∈ F ∩ rectangleIco J | ∀ i,
    setDensity (fibreMeasure w i x) (fibreSet F i x) (cubeIco (J i)) ≤
      4 * setDensity (fibreMeasure w i x) (fibreSet F i x) (cubeIco (Q i))}

/-- The measure of the union of all the fibre-density comparison sets. -/
def RectangularShadowFibreBound : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ}, 1 ≤ m → (∀ i, 0 < d i) →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (w : Point d → ℝ), IsWeight w →
    ∀ B δ : ℝ, 1 ≤ B → 0 < δ → δ ≤ 1 → FibreUpperComparison D w B δ →
    ∀ Q ∈ halfOpenGridRectangles D, ∀ F : Set (Point d), NullMeasurableSet F volume →
    F ⊆ rectangleIco Q → ∀ J : Set (Rectangle d),
    (∀ R ∈ J, R ∈ halfOpenGridRectangles D ∧ rectangleIco R ⊆ rectangleIco Q) →
      weightedMeasure w (⋃ R ∈ J, fibreDensityGoodSet w Q R F) ≤
        ENNReal.ofReal (4 * m * B) *
          (volume (setShadow rectangleIco J) / volume (rectangleIco Q)) ^ (δ / m) *
          weightedMeasure w F

/-- The stopping label on the coordinate fibre through `x`.
The finite family `G` consists of the rectangles at the given density threshold. -/
def rectangleLabel (w : Point d → ℝ) (F : Set (Point d)) (G : Finset (Rectangle d))
    (i : Fin m) (P : Box (Fin (d i))) (x : Point d) : ℕ :=
  stoppingOverlap ((G.image fun J => J i).image cubeIco)
    (setDensity (fibreMeasure w i x) (fibreSet F i x)) (cubeIco P) (block x i)

/-- The vector of all stopping labels of a rectangle at a point. -/
def rectangleLabelVector (w : Point d → ℝ) (F : Set (Point d)) (G : Finset (Rectangle d))
    (R : Rectangle d) (x : Point d) : Fin m → ℕ :=
  fun i => rectangleLabel w F G i (R i) x

/-- The smallest stopping cube enclosing the indicated factor on its fibre. -/
def rectangleStoppingParent (w : Point d → ℝ) (F : Set (Point d)) (G : Finset (Rectangle d))
    (R : Rectangle d) (i : Fin m) (x : Point d) : Set (Fin (d i) → ℝ) :=
  stoppingParent ((G.image fun J => J i).image cubeIco)
    (setDensity (fibreMeasure w i x) (fibreSet F i x)) (cubeIco (R i))

/-- On a common fibre the ordering of labels agrees with inclusion of stopping parents. -/
def FibreLabelsAndParents : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i)) (G : Finset (Rectangle d)),
    (G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D →
    ∀ (w : Point d → ℝ) (F : Set (Point d)), IsWeight w → MeasurableSet F →
    ∀ᵐ x ∂(volume : Measure (Point d)),
      ∀ I ∈ G, ∀ J ∈ G, x ∈ rectangleIco I ∩ rectangleIco J →
        (rectangleLabelVector w F G I x ≤ rectangleLabelVector w F G J x ↔
          ∀ i, rectangleStoppingParent w F G I i x ⊆ rectangleStoppingParent w F G J i x)

/-- The stopping labels are measurable for measurable density and measurable test set. -/
def FibreLabelsMeasurable : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (G : Finset (Rectangle d)) (w : Point d → ℝ) (F : Set (Point d)),
    Measurable w → MeasurableSet F →
      ∀ (i : Fin m) (P : Box (Fin (d i))), Measurable (rectangleLabel w F G i P)

/-- The integrated coordinate tail, before and after using the density lower bound. -/
def IntegratedFibreLabelTail : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, HalfOpenGrid (d i)) (G : Finset (Rectangle d)),
    (G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D →
    ∀ (w : Point d → ℝ) (F : Set (Point d)), IsWeight w → MeasurableSet F →
    ∀ K : ℝ, 0 ≤ K → (G : Set (Rectangle d)) ⊆ densitySubfamily (weightedMeasure w) G F K →
    ∀ I ∈ G, ∀ i, ∀ n : ℕ, 1 ≤ n →
      let μ := weightedMeasure w
      let mass := μ (F ∩ rectangleIco I)
      let tail := {x ∈ F ∩ rectangleIco I | n ≤ rectangleLabel w F G i (I i) x}
      μ tail ≤ ENNReal.ofReal (κ ^ (n - 1)) * (μ (rectangleIco I) * mass) ^ (1 / 2 : ℝ) ∧
      μ tail ≤ ENNReal.ofReal (κ ^ (n - 1) * (2 : ℝ) ^ (K / 2)) * mass

/-- The nonempty intersections of a rectangle with `n` distinct competitors. -/
def competitorIntersections (I : Rectangle d) (H : Finset (Rectangle d)) (n : ℕ) :
    Set (Rectangle d) :=
  {R | (rectangleIco R).Nonempty ∧
    ∃ W ⊆ H, W.card = n ∧ rectangleIco R = rectangleIco I ∩ ⋂ J ∈ W, rectangleIco J}

/-- Points of a rectangle on which at least `n` competitors have larger labels. -/
def manyComparableLabels (w : Point d → ℝ) (F : Set (Point d)) (G H : Finset (Rectangle d))
    (I : Rectangle d) (n : ℕ) : Set (Point d) :=
  {x ∈ F ∩ rectangleIco I |
    n ≤ (H.filter fun J => x ∈ rectangleIco J ∧
      rectangleLabelVector w F G I x ≤ rectangleLabelVector w F G J x).card}

/-- At most the corresponding shadow loss is incurred by removing points with
too many competitors whose labels are comparable in the indicated direction. -/
def ComparableLabelLoss : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℕ}, 1 ≤ m → (∀ i, 0 < d i) →
    ∀ (D : ∀ i, HalfOpenGrid (d i)) (G : Finset (Rectangle d)),
    (G : Set (Rectangle d)) ⊆ halfOpenGridRectangles D →
    ∀ (w : Point d → ℝ), IsWeight w → ∀ B δ : ℝ, 1 ≤ B → 0 < δ → δ ≤ 1 →
    FibreUpperComparison D w B δ → ∀ F : Set (Point d), MeasurableSet F →
    ∀ I ∈ G, ∀ H ⊆ G.erase I, ∀ n : ℕ, 1 ≤ n →
      let U := rectangleIco I ∩ {x | (n : ℝ≥0∞) ≤ setOverlap rectangleIco (H : Set (Rectangle d)) x}
      let X := manyComparableLabels w F G H I n
      setShadow rectangleIco (competitorIntersections I H n) = U ∧
      (∀ᵐ x ∂(volume : Measure (Point d)),
        x ∈ X → x ∈ ⋃ R ∈ competitorIntersections I H n, fibreDensityGoodSet w I R (F ∩ rectangleIco I)) ∧
      weightedMeasure w X ≤ ENNReal.ofReal (4 * m * B) *
        (volume U / volume (rectangleIco I)) ^ (δ / m) *
          weightedMeasure w (F ∩ rectangleIco I)

end

end Zygmund.Specification.Density
