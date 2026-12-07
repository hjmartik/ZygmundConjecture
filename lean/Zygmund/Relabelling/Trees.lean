module

public import Zygmund.DyadicFamilies.Containment
public import Zygmund.Continuous.PrescribedCover
public import Zygmund.Endpoint.Specification.Statements
public import Mathlib.Analysis.BoxIntegral.Partition.SubboxInduction

/-!
# Relabelling the dyadic scales

Relabelling pairs cubes in two dyadic trees. The resulting maps transfer
averages, overlap counts and sparsity between the two scale families.

Conventions are those of `Zygmund.Rectangles.Definitions`: a cube of a grid
`D : CubeGrid n` with index `k` has side `2 ^ k`, a cube is the `(lower, upper]` set
of a `Box`, rectangles are `rectangle R`, and `maximal`, `overlap`, `shadow` and
`Sparse` are the Lebesgue maximal function, overlap count, union and sparseness.
The family `𝒟_Γ` of rectangles whose side-length exponent tuple lies in `Γ` is
`scaleRectangles D Γ`. A relabelling is a tuple `κ` of strictly increasing maps
`ℤ → ℤ`, acting on exponent tuples coordinatewise.

## The one-coordinate construction

Fix a grid `D` in `ℝⁿ`, a relabelling `κ : ℤ → ℤ`, a root `P` of side `2^c` and a
root `P'` of side `2^{κ c}`. For a point `y` the cube of side `2^{κ(c-t)}`
containing `y` is paired with the cube `pairedCube D κ c P t y` of side `2^{c-t}`
in `P`. Going from depth `t` to `t + 1`, the cube `K'` of side `2^{κ(c-t-1)}`
containing `y` lies in its dyadic parent `K̂'`, of side `2^{κ(c-t-1)+1}`; the
dilation of `K̂'` onto the cube paired at depth `t` maps `K'` onto the child of
that cube in the same relative position. This is the pairing of the proof of
the relabelling construction. At a bottom depth `N` the map `relabelMap` is the increasing affine
map of the cube containing `y` onto its paired cube.
-/

open BoxIntegral MeasureTheory
open scoped ENNReal Classical

@[expose] public section

namespace Zygmund.DyadicFamilies.Relabelling

open Zygmund.RectangleGeometry Zygmund.Endpoint.Specification
open Zygmund.DyadicFamilies.Continuous

noncomputable section

/-! ## One coordinate -/

section OneCoordinate

variable {n : ℕ} (D : CubeGrid n)

/-- The cube of side `2 ^ e` of the grid `D` containing `y`. -/
def cubeAt (e : ℤ) (y : Fin n → ℝ) : Box (Fin n) :=
  Classical.choose (D.covers e y)

/-- The relative position of a cube `K` inside a cube `L` of twice its side: the set of
coordinates in which `K` occupies the upper half of `L`. The child of a cube `P` in the
same relative position is `P.splitCenterBox (childPosition K L)`. -/
def childPosition (K L : Box (Fin n)) : Set (Fin n) :=
  {j | K.lower j ≠ L.lower j}

/-- The cube of side `2^{c-t}` in `P` paired with the cube of side `2^{κ(c-t)}`
containing `y`. At depth `0` it is the root `P`. At depth `t + 1` it is the child of
the depth-`t` cube in the position that the cube of side `2^{κ(c-t-1)}` containing `y`
occupies in its dyadic parent. -/
def pairedCube (κ : ℤ → ℤ) (c : ℤ) (P : Box (Fin n)) : ℕ → (Fin n → ℝ) → Box (Fin n)
  | 0, _ => P
  | t + 1, y =>
      (pairedCube κ c P t y).splitCenterBox
        (childPosition (cubeAt D (κ (c - (t + 1))) y) (cubeAt D (κ (c - (t + 1)) + 1) y))

/-- The increasing affine map `T_{U,V}` of the cube `U` onto the cube `V`:
translation and dilation in every scalar coordinate. -/
def affineCube (U V : Box (Fin n)) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun j => V.lower j + (V.upper j - V.lower j) / (U.upper j - U.lower j) * (y j - U.lower j)

/-- The one-coordinate relabelling map with bottom depth `N`: on the cube of side
`2^{κ(c-N)}` containing `y` it is the affine map onto the paired cube of side `2^{c-N}`. -/
def relabelMap (κ : ℤ → ℤ) (c : ℤ) (P : Box (Fin n)) (N : ℕ) (y : Fin n → ℝ) :
    Fin n → ℝ :=
  affineCube (cubeAt D (κ (c - N)) y) (pairedCube D κ c P N y) y

/-- The standing hypotheses of the one-coordinate construction: positive dimension, a
strictly increasing relabelling, a root `P` of side `2^c` and a root `P'` of side
`2^{κ c}`. -/
structure RootPair (κ : ℤ → ℤ) (c : ℤ) (P P' : Box (Fin n)) : Prop where
  dim_pos : 0 < n
  strictMono : StrictMono κ
  root : P ∈ D.cubes c
  root' : P' ∈ D.cubes (κ c)

/-- **Paired children** (the correspondence of children under relabelling). Let `K'` be a cube of side `2^{κ(c-t)}` in
`P'`, paired with `K₀ = pairedCube D κ c P t K'.upper`. For every child `K` of `K₀`, the
cubes `K''` of side `2^{κ(c-t-1)}` in `K'` paired with `K` have total volume
`|K| / |K₀| · |K'|`. -/
def PairedChildrenStatement : Prop :=
  ∀ (n : ℕ) (D : CubeGrid n) (κ : ℤ → ℤ) (c : ℤ) (P P' : Box (Fin n)),
    RootPair D κ c P P' → ∀ (t : ℕ) (K' : Box (Fin n)),
      K' ∈ D.cubes (κ (c - t)) → K' ≤ P' →
      ∀ K ∈ Prepartition.splitCenter (pairedCube D κ c P t K'.upper),
        ∑' K'' : {K'' : Box (Fin n) | K'' ∈ D.cubes (κ (c - (t + 1))) ∧ K'' ≤ K' ∧
            pairedCube D κ c P (t + 1) K''.upper = K},
          volume (K''.1 : Set (Fin n → ℝ)) =
        volume (K : Set (Fin n → ℝ)) /
            volume (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ)) *
          volume (K' : Set (Fin n → ℝ))

/-- **Normalized averages on pairs.** With bottom depth `N`, the relabelling map is
measurable and, for every pair at depth `t ≤ N` (a cube `K'` of side `2^{κ(c-t)}` in `P'`
and its paired cube), it preserves the normalized average of every measurable
`u ≥ 0`: `⟨u ∘ π⟩_{K'} = ⟨u⟩_{K₀}`. At `t = 0` this is `⟨u ∘ π⟩_{P'} = ⟨u⟩_P`. -/
def PairAveragesStatement : Prop :=
  ∀ (n : ℕ) (D : CubeGrid n) (κ : ℤ → ℤ) (c : ℤ) (P P' : Box (Fin n)),
    RootPair D κ c P P' → ∀ N : ℕ,
      Measurable (relabelMap D κ c P N) ∧
      ∀ t ≤ N, ∀ K' : Box (Fin n), K' ∈ D.cubes (κ (c - t)) → K' ≤ P' →
        ∀ u : (Fin n → ℝ) → ℝ≥0∞, Measurable u →
          (∫⁻ y in (K' : Set (Fin n → ℝ)), u (relabelMap D κ c P N y)) /
              volume (K' : Set (Fin n → ℝ)) =
            (∫⁻ x in (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ)), u x) /
              volume (pairedCube D κ c P t K'.upper : Set (Fin n → ℝ))

end OneCoordinate

/-! ## The generation relabelling identities -/

/-- The coordinatewise action `a ↦ (κᵢ(aᵢ))ᵢ` of a relabelling on exponent tuples. -/
def relabelTuple {m : ℕ} (κ : Fin m → ℤ → ℤ) (a : Fin m → ℤ) : Fin m → ℤ :=
  fun i => κ i (a i)

/-- **The relabelling construction**. Let `Γ ⊆ ℤᵐ`, let
`κᵢ : ℤ → ℤ` be strictly increasing, and fix `Q, Q' ∈ 𝒟` with `ℓ(Qⁱ) = 2^{cᵢ}` and
`ℓ(Q'ⁱ) = 2^{κᵢ(cᵢ)}`. For every finite family `𝓕 ⊆ 𝒟_Γ` of subrectangles of `Q` there
are a finite family `𝓕̃ ⊆ 𝒟_{κ(Γ)}` of subrectangles of `Q'` and a measurable map
`π` sending `Q'` into `Q` such that, for measurable `g ≥ 0`,
`⟨g ∘ π⟩_{Q'} = ⟨g⟩_Q`, and on `Q'`
`M_{𝓕̃}(g ∘ π) = (M_𝓕 g) ∘ π` and `h_{𝓕̃} = h_𝓕 ∘ π`;
moreover `𝓕̃` is `η`-sparse whenever `𝓕` is.

The average identity is stated for measurable `g : ℝᵈ → [0, ∞]`. The maximal identity
is stated for every measurable real `g`; the maximal function uses `|g|`. -/
def RelabellingStatement : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ (D : ∀ i, CubeGrid (d i))
    (Γ : Set (Fin m → ℤ)) (κ : Fin m → ℤ → ℤ), (∀ i, StrictMono (κ i)) →
    ∀ (Q Q' : Rectangle d) (c : Fin m → ℤ),
      (∀ i, Q i ∈ (D i).cubes (c i)) → (∀ i, Q' i ∈ (D i).cubes (κ i (c i))) →
    ∀ F : Set (Rectangle d), F.Finite → F ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D Γ →
      (∀ I ∈ F, rectangle I ⊆ rectangle Q) →
    ∃ (F' : Set (Rectangle d)) (π : Point d → Point d),
      F'.Finite ∧ F' ⊆ _root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ) ∧
      (∀ I ∈ F', rectangle I ⊆ rectangle Q') ∧
      Measurable π ∧ Set.MapsTo π (rectangle Q') (rectangle Q) ∧
      (∀ g : Point d → ℝ≥0∞, Measurable g →
        (∫⁻ y in rectangle Q', g (π y)) / volume (rectangle Q') =
          (∫⁻ x in rectangle Q, g x) / volume (rectangle Q)) ∧
      (∀ g : Point d → ℝ, Measurable g →
        ∀ y ∈ rectangle Q', maximal F' (g ∘ π) y = maximal F g (π y)) ∧
      (∀ y ∈ rectangle Q', overlap F' y = overlap F (π y)) ∧
      (∀ eta : ℝ, Sparse eta F → Sparse eta F')

/-! ## The three estimates for a fixed family -/

section Estimates

variable {m : ℕ} {d : Fin m → ℕ}

/-- The `L^p` operator norm bound `‖M_G f‖_p ≤ C ‖f‖_p` for Lebesgue measure and the
`(lower, upper]` rectangles, for every a.e.-measurable `f`. -/
def LpMaximalBound (G : Set (Rectangle d)) (p C : ℝ) : Prop :=
  ∀ f : Point d → ℝ, AEMeasurable f volume →
    eLpNorm (setAverageMaximal volume rectangle G f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume

/-- The sparse overlap estimate of the one-way relabelling estimate for fixed `η` and `ω`:
`∫_{sh 𝓖} ω(h_𝓖) dx ≤ C |sh 𝓖|` for every finite `η`-sparse `𝓖 ⊆ G`.
On the shadow of a finite family the overlap takes values in `{1, 2, …}`; a function
`ω : {1, 2, …} → [0, ∞)` is represented by any extension to `[0, ∞]`. -/
def SparseOverlapBound (G : Set (Rectangle d)) (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞) (C : ℝ) :
    Prop :=
  ∀ H ⊆ G, H.Finite → Sparse eta H →
    ∫⁻ x in shadow H, ω (overlap H x) ≤ ENNReal.ofReal C * volume (shadow H)

end Estimates

/-! ## One-way and two-sided relabelling estimates -/

/-- **The one-way relabelling estimate.** For Lebesgue measure,
each of the following bounds transfers with the same constant: the logarithmic endpoint inequality,
an `L^p` operator norm bound (`1 < p < ∞`), and the sparse overlap estimate for fixed `0 < η ≤ 1` and `ω`.
The transfer is from `𝒟_{κ(Γ)}` to `𝒟_Γ`. -/
def RelabellingTransferStatement : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ (D : ∀ i, CubeGrid (d i))
    (Γ : Set (Fin m → ℤ)) (κ : Fin m → ℤ → ℤ), (∀ i, StrictMono (κ i)) →
    (∀ α C : ℝ,
      EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) α C →
        EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α C) ∧
    (∀ p C : ℝ, 1 < p →
      LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) p C →
        LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p C) ∧
    (∀ (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞) (C : ℝ), 0 < eta → eta ≤ 1 →
      SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D (relabelTuple κ '' Γ)) eta ω C →
        SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C)

/-- The families `𝒟_Γ` and `𝒟_{Γ'}` admit the same constants in the three estimates of
the one-way relabelling estimate. -/
def SameConstants {m : ℕ} {d : Fin m → ℕ} (D : ∀ i, CubeGrid (d i))
    (Γ Γ' : Set (Fin m → ℤ)) : Prop :=
  (∀ α C : ℝ,
    EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) α C ↔
      EndpointBound volume rectangle (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') α C) ∧
  (∀ p C : ℝ, 1 < p →
    (LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) p C ↔
      LpMaximalBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') p C)) ∧
  (∀ (eta : ℝ) (ω : ℝ≥0∞ → ℝ≥0∞) (C : ℝ), 0 < eta → eta ≤ 1 →
    (SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ) eta ω C ↔
      SparseOverlapBound (_root_.Zygmund.DyadicFamilies.scaleRectangles D Γ') eta ω C))

/-- **The two-sided relabelling estimate** (the two-sided generation relabelling estimate), first assertion: if relabellings
satisfy `κ(Γ) ⊆ Γ'` and `κ'(Γ') ⊆ Γ`, then `𝒟_Γ` and `𝒟_{Γ'}` have the same best
constants in all three estimates. -/
def TwoSidedRelabellingStatement : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ (D : ∀ i, CubeGrid (d i))
    (Γ Γ' : Set (Fin m → ℤ)) (κ κ' : Fin m → ℤ → ℤ),
    (∀ i, StrictMono (κ i)) → (∀ i, StrictMono (κ' i)) →
    relabelTuple κ '' Γ ⊆ Γ' → relabelTuple κ' '' Γ' ⊆ Γ →
    SameConstants D Γ Γ'

/-- **The two-sided relabelling estimate**, second assertion: the case `Γ = V ∩ ℤᵐ` and `Γ' = AV ∩ ℤᵐ` for a
linear subspace `V ⊆ ℝᵐ` and a diagonal `A` with positive rational entries `A i`. -/
def DiagonalRelabellingStatement : Prop :=
  ∀ (m : ℕ) (d : Fin m → ℕ), (∀ i, 0 < d i) → ∀ (D : ∀ i, CubeGrid (d i))
    (V : Submodule ℝ (Fin m → ℝ)) (A : Fin m → ℚ), (∀ i, 0 < A i) →
    SameConstants D
      {k : Fin m → ℤ | (fun i => (k i : ℝ)) ∈ V}
      {k : Fin m → ℤ | ∃ v ∈ V, ∀ i, (k i : ℝ) = (A i : ℝ) * v i}

end

end Zygmund.DyadicFamilies.Relabelling
