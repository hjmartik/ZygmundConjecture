module

public import Zygmund.Definitions.Geometry
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.NullMeasurable

/-! # Maximal operators, overlap and sparseness

`S R` is the carrier of rectangle `R`. It is used consistently in integrals and
in point membership. All averages use the same measure as the estimates.
-/

open MeasureTheory
open scoped Classical ENNReal

@[expose] public section

namespace Zygmund.Specification

noncomputable section

variable {m : ℕ} {d : Fin m → ℕ}

/-- The average of a nonnegative function over a set. An average over a null set is zero. -/
def setAverage (μ : Measure (Point d)) (U : Set (Point d)) (F : Point d → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ y in U, F y ∂μ) / μ U

/-- The supremum of the averages of `|f|` over members whose carrier contains `x`. -/
def setAverageMaximal (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (G : Set (Rectangle d)) (f : Point d → ℝ) (x : Point d) : ℝ≥0∞ :=
  ⨆ R ∈ G, ⨆ (_ : x ∈ S R), setAverage μ (S R) (fun y => ENNReal.ofReal |f y|)

/-- The shadow `sh(G) = ⋃_{I ∈ G} I`. -/
def setShadow (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) : Set (Point d) :=
  ⋃ R : G, S R.1

/-- The overlap `h_G = ∑_{I ∈ G} 1_I`, with values in `[0, ∞]`. -/
def setOverlap (S : Rectangle d → Set (Point d)) (G : Set (Rectangle d)) (x : Point d) :
    ℝ≥0∞ :=
  ∑' R : G, (S R.1).indicator (fun _ => (1 : ℝ≥0∞)) x

/-- A family `G` is `η`-sparse if its members contain pairwise disjoint sets `E_I`,
measurable in the completion of `μ`, with `μ(E_I) ≥ η μ(I)`. -/
def SetSparse (μ : Measure (Point d)) (S : Rectangle d → Set (Point d)) (eta : ℝ)
    (G : Set (Rectangle d)) : Prop :=
  ∃ E : Rectangle d → Set (Point d),
    (∀ R ∈ G, NullMeasurableSet (E R) μ ∧ E R ⊆ S R ∧
      ENNReal.ofReal eta * μ (S R) ≤ μ (E R)) ∧
    G.Pairwise (fun R R' => Disjoint (E R) (E R'))

/-- The Orlicz function `u [log(e + u)]^α` with a real power `α`. -/
def logPowerOrlicz (α u : ℝ) : ℝ :=
  u * Real.log (Real.exp 1 + u) ^ α

/-- The weak endpoint distribution inequality, also allowing an infinite value
of the growth function. -/
def WeakEndpointENNReal (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (Θ : ℝ → ℝ≥0∞) (C : ℝ) : Prop :=
  ∀ f : Point d → ℝ, LocallyIntegrable f μ → ∀ lam : ℝ, 0 < lam →
    μ {x | ENNReal.ofReal lam < setAverageMaximal μ S E f x} ≤
      ENNReal.ofReal C * ∫⁻ x, Θ (|f x| / lam) ∂μ

/-- The same inequality for a real-valued growth function on the nonnegative axis. -/
def WeakEndpoint (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (Θ : ℝ → ℝ) (C : ℝ) : Prop :=
  WeakEndpointENNReal μ S E (fun t => ENNReal.ofReal (Θ t)) C

/-- The weak endpoint with integrand `u [log(e + u)]^α`. -/
def EndpointEstimate (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (α C : ℝ) : Prop :=
  WeakEndpoint μ S E (logPowerOrlicz α) C

/-- A lower bound for the strong `Lᵖ(μ)` operator norm, tested on functions in `Lᵖ(μ)`. -/
def NormLowerBound (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (G : Set (Rectangle d)) (p b : ℝ) : Prop :=
  ∀ B : ℝ, (∀ f : Point d → ℝ, MemLp f (ENNReal.ofReal p) μ →
      eLpNorm (setAverageMaximal μ S G f) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ) → b ≤ B

/-- The norm inequality `‖M_{E,μ} f‖_{Lᵖ(μ)} ≤ B ‖f‖_{Lᵖ(μ)}` for every
a.e. measurable `f`. Mathlib assigns infinite `eLpNorm` to a function that fails to be
a.e. strongly measurable. A finite right-hand side therefore also gives a.e. strong
measurability of the maximal function. -/
def StrongBound (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (p B : ℝ) : Prop :=
  ∀ f : Point d → ℝ, AEMeasurable f μ →
    eLpNorm (setAverageMaximal μ S E f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) μ

/-- For `1 < p < ∞`, the strong maximal bound has constant `C (p')^β`. -/
def StrongEstimate (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (β C : ℝ) : Prop :=
  ∀ p : ℝ, 1 < p → StrongBound μ S E p (C * (p / (p - 1)) ^ β)

/-- The exponential on `[0, ∞]`: the usual `e^t` for finite `t`, and `∞` at `∞`. -/
def exp (t : ℝ≥0∞) : ℝ≥0∞ := EReal.exp (t : EReal)

/-- Every `η`-sparse subfamily has normalized `q`-th moments bounded by `B q^β`. -/
def SparseMomentEstimate (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (eta β B : ℝ) : Prop :=
  ∀ G ⊆ E, SetSparse μ S eta G → ∀ q : ℝ, 1 ≤ q →
    eLpNorm (fun x => ENNReal.ofReal eta * setOverlap S G x) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (B * q ^ β) * μ (setShadow S G) ^ (1 / q)

/-- Every `η`-sparse subfamily has the exponential overlap bound at power `1/β`. -/
def SparseExponentialEstimate (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (eta β c C : ℝ) : Prop :=
  ∀ G ⊆ E, SetSparse μ S eta G →
    ∫⁻ x in setShadow S G,
        exp (ENNReal.ofReal c * (ENNReal.ofReal eta * setOverlap S G x) ^ (1 / β)) ∂μ ≤
      ENNReal.ofReal C * μ (setShadow S G)

/-- The unnormalized exponential overlap bound for finite half-sparse subfamilies. -/
def HalfSparseExponential (μ : Measure (Point d)) (S : Rectangle d → Set (Point d))
    (E : Set (Rectangle d)) (γ c C : ℝ) : Prop :=
  ∀ G ⊆ E, G.Finite → SetSparse μ S (1 / 2) G →
    ∫⁻ x in setShadow S G, exp (ENNReal.ofReal c * setOverlap S G x ^ (1 / γ)) ∂μ ≤
      ENNReal.ofReal C * μ (setShadow S G)

end

end Zygmund.Specification
