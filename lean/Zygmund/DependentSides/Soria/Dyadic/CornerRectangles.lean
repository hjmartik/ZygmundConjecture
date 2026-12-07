module

public import Zygmund.DependentSides.Soria.Dyadic.Statement
public import Zygmund.DependentSides.Soria.Rectangles.HalfOpenWidth

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Zygmund.HalfOpen.Soria

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies.Soria
open Zygmund.DyadicFamilies.FixedFamily Zygmund.DyadicFamilies.LabelCounting

/-- The corner rectangle at the four generations indexed by the triple. -/
@[expose] public noncomputable def tableCorner (b N : ℕ) (z : ScaleIndex N) : Rectangle scalarDims :=
  fun i => cornerInterval (tableGeneration b N z i)

/-- The terminal retained set in four dimensions. -/
@[expose] public noncomputable def tableProduct (b N : ℕ) : Set (Point scalarDims) :=
  scalarProd fun i => tableRetained b N i (N ^ 2)

open scoped Classical in
/-- All cells at one prescribed scale tuple, inside the unit cube, that meet the terminal set. -/
@[expose] public noncomputable def tableLayer (b N : ℕ) (z : ScaleIndex N) :
    Finset (Rectangle scalarDims) :=
  let n := fun i => (tableGeneration b N z i).toNat
  ((Fintype.piFinset fun i => Finset.Ico (0 : ℤ) (2 ^ n i)).image (cellRect n)).filter
    fun I => (rectangleIco I ∩ tableProduct b N).Nonempty

open scoped Classical in
/-- The union of the layers over the index triples. -/
@[expose] public noncomputable def tableFamily (b N : ℕ) : Finset (Rectangle scalarDims) :=
  Finset.univ.biUnion (tableLayer b N)

/-- Unshifted scales, their corner rectangles, and the inequality between successive
group minima needed for the partitions into parents. -/
@[expose] public def TableGeometry : Prop :=
  ∀ b N : ℕ, 1 ≤ b → 2 ≤ N →
    3 * ((N : ℤ) - 1) < soriaL N ∧
    (soriaL N + 3) * ((N : ℤ) - 1) < (soriaL N) ^ 2 ∧
    (∀ z : ScaleIndex N,
      (∀ i, (b : ℤ) ∣ tableGeneration b N z i) ∧
      tableGeneration b N z 2 = tableGeneration b N z 0 + tableGeneration b N z 1 ∧
      tableGeneration b N z 3 = tableGeneration b N z 1 + tableGeneration b N z 2 ∧
      tableCorner b N z ∈ soriaStandardFamily ∧
      (0 : Point scalarDims) ∈ rectangleIco (tableCorner b N z) ∧
      rectangleIco (tableCorner b N z) ⊆ unitCubeIco ∧
      soriaGroup N z 0 + soriaGroup N z 1 = N ^ 2 + 1 ∧
      soriaGroup N z 2 + soriaGroup N z 3 = (z.1.val + z.2.1.val + 1) * N + 1) ∧
    (∀ i g, 1 ≤ g → g ≤ N ^ 2 → ∃ z : ScaleIndex N, soriaGroup N z i = g) ∧
    (∀ i g, 1 ≤ g → g < N ^ 2 →
      tableGroupFirst b N i g + b ≤ tableGroupFirst b N i (g + 1)) ∧
    ∀ (i : Fin 4) (z : ScaleIndex N) (l : ℕ), soriaGroup N z i < l → l ≤ N ^ 2 →
      (tableGeneration b N z i).toNat + b ≤ tableGroupFirst b N i l

open scoped Classical in
/-- The admissible labels on the rectangles with a common corner realize an antichain of size N³. -/
@[expose] public def TableLabels : Prop :=
  ∀ b N : ℕ, 1 ≤ b → 2 ≤ N →
    let H := Finset.univ.image (tableCorner b N)
    ∃ r : ∀ i, BoxIntegral.Box (Fin (scalarDims i)) → Fin (N ^ 2 - 1 + 1),
      AdmissibleLabelsIco soriaStandardFamily (N ^ 2 - 1) H r ∧
      (∀ z i, (r i (tableCorner b N z i) : ℕ) = N ^ 2 - soriaGroup N z i) ∧
      IsAntichain (· ≤ ·) (labelImage r H : Set (Fin 4 → Fin (N ^ 2 - 1 + 1))) ∧
      (labelImage r H).card = N ^ 3

/-- At each scale the half-open cells partition the retained set. The resulting
overlap and volume identities concern the literal sets used in the local estimate. -/
@[expose] public def TablePartition : Prop :=
  ∀ b N : ℕ, 1 ≤ b → 2 ≤ N →
    let E := tableProduct b N
    let G := tableFamily b N
    MeasurableSet E ∧ E ∪ setShadow rectangleIco G ⊆ unitCubeIco ∧
    (↑G : Set (Rectangle scalarDims)) ⊆ soriaStandardFamily ∧
    (∀ z I, I ∈ tableLayer b N z ↔
      (∀ i, I i ∈ shiftedCubes (fun _ => 0) (-tableGeneration b N z i)) ∧
      rectangleIco I ⊆ unitCubeIco ∧ (rectangleIco I ∩ E).Nonempty) ∧
    (∀ z x, x ∈ E → ∃! I : Rectangle scalarDims, I ∈ tableLayer b N z ∧ x ∈ rectangleIco I) ∧
    (∀ x ∈ E, setOverlap rectangleIco G x = (N : ℝ≥0∞) ^ 3) ∧
    volume E = (2⁻¹ : ℝ≥0∞) ^ (4 * b * N ^ 2)

/-- Densities within a single layer and mutual overlap of all layers. -/
@[expose] public def TableInteractions : Prop :=
  ∀ b N : ℕ, 1 ≤ b → 2 ≤ N →
    (∀ z I, I ∈ tableLayer b N z →
      volume (tableProduct b N ∩ rectangleIco I) =
        (2⁻¹ : ℝ≥0∞) ^ (b * ∑ i, (N ^ 2 - soriaGroup N z i)) * volume (rectangleIco I)) ∧
    ∀ I ∈ tableFamily b N,
      volume (rectangleIco I ∩ setShadow rectangleIco ((tableFamily b N : Set _) \ {I})) ≤
        4 * (2⁻¹ : ℝ≥0∞) ^ b * volume (rectangleIco I)

open scoped Classical in
/-- The density-filtered mass and the normalized exponential limit for the same
sequence of retained layers. The coefficient in the mass identity is independent of N. -/
@[expose] public def TableSharpness : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
    let b := soriaMarkCount ρ
    let G := tableFamily b
    let E := tableProduct b
    (∀ N : ℕ, 2 ≤ N →
      (↑(G N) : Set (Rectangle scalarDims)) ⊆ soriaStandardFamily ∧
      MeasurableSet (E N) ∧ 0 < volume (E N) ∧
      E N ∪ setShadow rectangleIco (G N : Set (Rectangle scalarDims)) ⊆ unitCubeIco ∧
      (∀ I ∈ G N, volume (rectangleIco I ∩ setShadow rectangleIco ((G N : Set _) \ {I})) ≤
        ENNReal.ofReal ρ * volume (rectangleIco I)) ∧
      (∑ I ∈ (G N).filter (fun I => ENNReal.ofReal ((2 : ℝ) ^ (-(soriaThreshold ρ N))) *
          volume (rectangleIco I) ≤ volume (E N ∩ rectangleIco I)),
          volume (E N ∩ rectangleIco I)) =
        ENNReal.ofReal (((4 * (b : ℝ)) ^ (3 / 2 : ℝ))⁻¹ * soriaThreshold ρ N ^ (3 / 2 : ℝ)) *
          volume (E N)) ∧
    ∀ ξ : ℝ, 2 / 3 < ξ → ∀ c : ℝ, 0 < c →
      Tendsto (fun N : ℕ =>
        (volume (setShadow rectangleIco (G N : Set (Rectangle scalarDims))))⁻¹ *
          ∫⁻ x in setShadow rectangleIco (G N : Set (Rectangle scalarDims)),
            exp (ENNReal.ofReal c * setOverlap rectangleIco (G N : Set (Rectangle scalarDims)) x ^ ξ)) atTop (𝓝 ∞)

end Zygmund.HalfOpen.Soria
