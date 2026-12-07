module

public import Zygmund.DyadicFamilies.Containment

/-!
# Two coupled outputs on their domains (the common exclusion for successive monotone dependence)

The common exclusion for successive monotone dependence concerns tuples `(a, b, c, e)` with `c = Φ(a, b)` and `e = Ψ(c, b)`, where `Φ` and
`Ψ` are nondecreasing in the coordinatewise order on their domains. The tuples
are those at which both maps are defined: `(a, b)` lies in the domain `A` of `Φ` and
`(Φ(a, b), b)` in the domain `B` of `Ψ`. Monotonicity is required only on these domains; on
`α × α` the order is the coordinatewise order of `Prod`.

For tuples, a `+` in coordinate `i` means `uᵢ < vᵢ` and a `-` means `uᵢ > vᵢ`. The lemma says
that these tuples exclude `(+, -, +)` on every ordered triple in the order `(1, 3, 4, 2)`, and
that the dyadic rectangles whose integer scale tuples lie among them form a coupled weakly
incomparable family.
-/

@[expose] public section

namespace Zygmund.DyadicFamilies.Soria

open Zygmund.RectangleGeometry Zygmund.DyadicFamilies

noncomputable section

/-- The tuples `U = {(a, b, Φ(a, b), Ψ(Φ(a, b), b))}` with `(a, b) ∈ A` and
`(Φ(a, b), b) ∈ B`, where `A` and `B` are the domains of `Φ` and `Ψ`. -/
def coupledTuples {α : Type*} (A B : Set (α × α)) (Phi Psi : α × α → α) : Set (Fin 4 → α) :=
  {u | ∃ a b : α, (a, b) ∈ A ∧ (Phi (a, b), b) ∈ B ∧
    u = ![a, b, Phi (a, b), Psi (Phi (a, b), b)]}

/-- A set `U` of tuples excludes `(+, -, +)` on every ordered triple of the coordinate order
`o`: no `u, v ∈ U` and positions `p < q < r` of `o` satisfy `u_{o[p]} < v_{o[p]}`,
`v_{o[q]} < u_{o[q]}` and `u_{o[r]} < v_{o[r]}`. Interchanging `u, v` shows that
`(-, +, -)` is excluded as well. -/
def TuplesExcludeAlternatingTriples {α : Type*} [LinearOrder α] (U : Set (Fin 4 → α))
    (o : List (Fin 4)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, ∀ (p q r : ℕ) (hpq : p < q) (hqr : q < r) (hr : r < o.length),
    ¬ (u o[p] < v o[p] ∧ v o[q] < u o[q] ∧ u o[r] < v o[r])

/-- **Two coupled outputs** (the common exclusion for successive monotone dependence). Let `Φ` and `Ψ` be nondecreasing on their
domains `A, B ⊆ α × α`.

* The tuples `(a, b, Φ(a, b), Ψ(Φ(a, b), b))` exclude `(+, -, +)` on every triple in the
  order `(1, 3, 4, 2)`.
* For real scales and every set `Γ ⊆ ℤ⁴` of integer tuples among them, the dyadic rectangles
  of a product grid with scale tuples in `Γ` form a coupled weakly incomparable family. -/
def CoupledGraphRestricted : Prop :=
  (∀ (α : Type) [LinearOrder α] (A B : Set (α × α)) (Phi Psi : α × α → α),
    MonotoneOn Phi A → MonotoneOn Psi B →
      TuplesExcludeAlternatingTriples (coupledTuples A B Phi Psi) coupledOrder) ∧
  ∀ (d : Fin 4 → ℕ) (D : ∀ i, CubeGrid (d i)), (∀ i, 0 < d i) →
    ∀ (A B : Set (ℝ × ℝ)) (Phi Psi : ℝ × ℝ → ℝ), MonotoneOn Phi A → MonotoneOn Psi B →
    ∀ Γ : Set (Fin 4 → ℤ), (∀ γ ∈ Γ, (fun i => (γ i : ℝ)) ∈ coupledTuples A B Phi Psi) →
      CoupledWeaklyIncomparable (scaleRectangles D Γ)

/-! ## The comparison of two tuples

Order two tuples `(a, b, c, e)` and `(a', b', c', e')` of `U`. Both pairs `(a, b)`, `(a', b')`
lie in the domain of `Φ`, and both pairs `(c, b)`, `(c', b')` in the domain of `Ψ`, so
monotonicity on the domains gives `a ≤ a', b ≤ b' ⇒ c ≤ c'` and `c ≤ c', b ≤ b' ⇒ e ≤ e'`,
together with the reversed implications. Hence inserting `c` between `a` and `b`, and then
`e` between `c` and `b`, does not change the number of sign changes, and the pair `(a, b)`
has at most one. -/

/-- **The insertion argument of the common exclusion for successive monotone dependence on the domains.** For two tuples of
`U`, the comparison signs in the order `(a, c, e, b)` change at most once after zero signs
are omitted. -/
theorem coupledTuples_signVariations {α : Type*} [LinearOrder α] {A B : Set (α × α)}
    {Phi Psi : α × α → α} (hPhi : MonotoneOn Phi A) (hPsi : MonotoneOn Psi B)
    {u v : Fin 4 → α} (hu : u ∈ coupledTuples A B Phi Psi) (hv : v ∈ coupledTuples A B Phi Psi) :
    (coupledOrder.map fun i => cmpSign (u i) (v i)).signVariations ≤ 1 := by
  obtain ⟨a, b, hA, hB, rfl⟩ := hu
  obtain ⟨a', b', hA', hB', rfl⟩ := hv
  show [cmpSign a a', cmpSign (Phi (a, b)) (Phi (a', b')),
    cmpSign (Psi (Phi (a, b), b)) (Psi (Phi (a', b'), b')), cmpSign b b'].signVariations ≤ 1
  -- `a ≤ a'` and `b ≤ b'` give `c ≤ c'`, and conversely for `≥`.
  have hc₁ : 0 ≤ cmpSign a a' → 0 ≤ cmpSign b b' → 0 ≤ cmpSign (Phi (a, b)) (Phi (a', b')) :=
    fun h1 h2 => cmpSign_nonneg_iff.2
      (hPhi hA hA' (Prod.mk_le_mk.2 ⟨cmpSign_nonneg_iff.1 h1, cmpSign_nonneg_iff.1 h2⟩))
  have hc₂ : cmpSign a a' ≤ 0 → cmpSign b b' ≤ 0 → cmpSign (Phi (a, b)) (Phi (a', b')) ≤ 0 :=
    fun h1 h2 => cmpSign_nonpos_iff.2
      (hPhi hA' hA (Prod.mk_le_mk.2 ⟨cmpSign_nonpos_iff.1 h1, cmpSign_nonpos_iff.1 h2⟩))
  -- `c ≤ c'` and `b ≤ b'` give `e ≤ e'`, and conversely for `≥`.
  have he₁ : 0 ≤ cmpSign (Phi (a, b)) (Phi (a', b')) → 0 ≤ cmpSign b b' →
      0 ≤ cmpSign (Psi (Phi (a, b), b)) (Psi (Phi (a', b'), b')) :=
    fun h1 h2 => cmpSign_nonneg_iff.2
      (hPsi hB hB' (Prod.mk_le_mk.2 ⟨cmpSign_nonneg_iff.1 h1, cmpSign_nonneg_iff.1 h2⟩))
  have he₂ : cmpSign (Phi (a, b)) (Phi (a', b')) ≤ 0 → cmpSign b b' ≤ 0 →
      cmpSign (Psi (Phi (a, b), b)) (Psi (Phi (a', b'), b')) ≤ 0 :=
    fun h1 h2 => cmpSign_nonpos_iff.2
      (hPsi hB' hB (Prod.mk_le_mk.2 ⟨cmpSign_nonpos_iff.1 h1, cmpSign_nonpos_iff.1 h2⟩))
  rw [signVariations_insert_four _ _ _ _ he₁ he₂, signVariations_insert_three _ _ _ hc₁ hc₂]
  exact signVariations_pair_le_one _ _

/-- **The common exclusion for successive monotone dependence, first assertion.** The tuples of `U` exclude `(+, -, +)` on every
triple in the order `(1, 3, 4, 2)`: such a triple would give two sign changes. -/
theorem coupledTuples_excludes {α : Type*} [LinearOrder α] {A B : Set (α × α)}
    {Phi Psi : α × α → α} (hPhi : MonotoneOn Phi A) (hPsi : MonotoneOn Psi B) :
    TuplesExcludeAlternatingTriples (coupledTuples A B Phi Psi) coupledOrder := by
  intro u hu v hv p q r hpq hqr hr ⟨h1, h2, h3⟩
  have h := signVariations_ge_of_triple coupledOrder (fun i => cmpSign (u i) (v i)) hpq hqr hr
    (cmpSign_eq_one_iff.2 h1) (cmpSign_eq_neg_one_iff.2 h2) (cmpSign_eq_one_iff.2 h3)
  have := coupledTuples_signVariations hPhi hPsi hu hv
  omega

/-- Comparison signs of integers are those of their real casts. -/
theorem cmpSign_intCast (x y : ℤ) : cmpSign (x : ℝ) (y : ℝ) = cmpSign x y := by
  simp only [cmpSign, Int.cast_lt]

/-- **The common exclusion for successive monotone dependence, second assertion.** If the integer scale tuples `Γ` lie in `U`, the
dyadic rectangles with scale tuples in `Γ` are coupled weakly incomparable. For intersecting
rectangles of one product grid the comparison signs are the comparisons of the scale tuples
(`factorSignScale`), which change at most once in the order `(1, 3, 4, 2)`. -/
theorem scaleRectangles_coupled {d : Fin 4 → ℕ} (D : ∀ i, CubeGrid (d i)) (hd : ∀ i, 0 < d i)
    {A B : Set (ℝ × ℝ)} {Phi Psi : ℝ × ℝ → ℝ} (hPhi : MonotoneOn Phi A)
    (hPsi : MonotoneOn Psi B) {Γ : Set (Fin 4 → ℤ)}
    (hΓ : ∀ γ ∈ Γ, (fun i => (γ i : ℝ)) ∈ coupledTuples A B Phi Psi) :
    CoupledWeaklyIncomparable (scaleRectangles D Γ) := by
  apply excludesAlternatingTriples_of_signVariations coupledOrder_nodup
  rintro I ⟨κ, hκ, hI⟩ J ⟨κ', hκ', hJ⟩ hIJ
  have hs : ∀ i, factorSign I J i = cmpSign ((κ i : ℝ)) ((κ' i : ℝ)) := fun i => by
    rw [(factorSignScale 4 d D I J i _ _ (hd i) (hI i) (hJ i)
      (rectanglesIntersect_iff.1 hIJ i)).1, cmpSign_intCast]
  rw [List.map_congr_left fun i _ => hs i]
  exact coupledTuples_signVariations hPhi hPsi (hΓ κ hκ) (hΓ κ' hκ')

/-- **Two coupled outputs** (the common exclusion for successive monotone dependence), with monotonicity on the domains. -/
theorem coupledGraphRestricted : CoupledGraphRestricted :=
  ⟨fun _ _ _ _ _ _ hPhi hPsi => coupledTuples_excludes hPhi hPsi,
    fun _ D hd _ _ _ _ hPhi hPsi _ hΓ => scaleRectangles_coupled D hd hPhi hPsi hΓ⟩

end

end Zygmund.DyadicFamilies.Soria
