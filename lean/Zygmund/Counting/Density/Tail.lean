module

public import Zygmund.Counting.Density.Contraction

namespace Zygmund.HalfOpen.Density

open MeasureTheory
open scoped Classical

/-- Sum the intersections with the nth generation inside a cube, iterate the
child contraction, and apply Cauchy–Schwarz to the first generation. -/
public theorem stoppingTail_of_forest {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (F : Set α) (A : Finset (Set α))
    (hA : NestedFamily A) (hF : NullMeasurableSet F ν)
    (hMeas : ∀ V ∈ A, MeasurableSet V)
    (hMass : ∀ V ∈ A, ν V ≠ 0 ∧ ν V ≠ ⊤)
    (forest : StoppingForest A (setDensity ν F)) {P : Set α} (hP : P ∈ A)
    (n : ℕ) (hn : 1 ≤ n) :
    ν.real {y ∈ F ∩ P | n ≤ stoppingOverlap A (setDensity ν F) P y} ≤
      κ ^ (n - 1) * geometricMass ν F P := by
  obtain ⟨j, hPj⟩ := (Finset.mem_filter.1 (forest.parent_mem P hP)).2
  have hGsub : ∀ m, ∀ V ∈ generationInside A (setDensity ν F) m P, V ∈ A := fun m V hV =>
    forest.generation_subset m (Finset.mem_filter.1 hV).1
  have hGssub : ∀ m, ∀ V ∈ generationInside A (setDensity ν F) m P, V ⊂ P := fun m V hV =>
    (Finset.mem_filter.1 hV).2
  have hGdisj : ∀ m,
      (generationInside A (setDensity ν F) m P : Set (Set α)).PairwiseDisjoint id := by
    intro m V hV W hW hVW
    exact forest.generation_pairwise_disjoint m
      (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hV)).1)
      (Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hW)).1) hVW
  have hνFP_ne_top : ∀ V ∈ A, ν (F ∩ V) ≠ ⊤ := fun V hV =>
    measure_ne_top_of_subset Set.inter_subset_right (hMass V hV).2
  have hκ_nonneg : 0 ≤ κ := by
    unfold κ
    positivity
  -- Express `{y ∈ F ∩ P | h_P(y) ≥ n}` as the disjoint union over generation `j + n` inside `P`.
  have hset : {y ∈ F ∩ P | n ≤ stoppingOverlap A (setDensity ν F) P y} =
      ⋃ V ∈ generationInside A (setDensity ν F) (j + n) P, F ∩ V := by
    have hlevel := forest.overlap_level P hP j hPj n hn
    calc {y ∈ F ∩ P | n ≤ stoppingOverlap A (setDensity ν F) P y}
        = F ∩ {y ∈ P | n ≤ stoppingOverlap A (setDensity ν F) P y} := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          exact and_assoc
      _ = F ∩ ⋃ V ∈ generationInside A (setDensity ν F) (j + n) P, V := by
          rw [hlevel]
      _ = ⋃ V ∈ generationInside A (setDensity ν F) (j + n) P, F ∩ V := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
          exact ⟨fun ⟨hyF, V, hV, hyV⟩ => ⟨V, hV, hyF, hyV⟩,
            fun ⟨V, hV, hyF, hyV⟩ => ⟨hyF, V, hV, hyV⟩⟩
  have htail_eq :
      ν.real {y ∈ F ∩ P | n ≤ stoppingOverlap A (setDensity ν F) P y} =
        ∑ V ∈ generationInside A (setDensity ν F) (j + n) P, ν.real (F ∩ V) := by
    rw [hset]
    have hdisjF : (generationInside A (setDensity ν F) (j + n) P : Set (Set α)).Pairwise
        fun V W => AEDisjoint ν (F ∩ V) (F ∩ W) := by
      intro V hV W hW hVW
      exact ((hGdisj (j + n) hV hW hVW).mono Set.inter_subset_right
        Set.inter_subset_right).aedisjoint
    have hunion : ν (⋃ V ∈ generationInside A (setDensity ν F) (j + n) P, F ∩ V) =
        ∑ V ∈ generationInside A (setDensity ν F) (j + n) P, ν (F ∩ V) :=
      measure_biUnion_finset₀ hdisjF fun V hV =>
        hF.inter (hMeas V (hGsub (j + n) V hV)).nullMeasurableSet
    simp only [Measure.real_def, hunion]
    exact ENNReal.toReal_sum fun V hV => hνFP_ne_top V (hGsub (j + n) V hV)
  have hle_geom : ∀ V ∈ A, ν.real (F ∩ V) ≤ geometricMass ν F V := by
    intro V hV
    rw [geometricMass]
    have hFV_le : ν.real (F ∩ V) ≤ ν.real V := by
      simp only [Measure.real_def]
      exact ENNReal.toReal_mono (hMass V hV).2 (measure_mono Set.inter_subset_right)
    have hFV_nonneg : 0 ≤ ν.real (F ∩ V) := by
      rw [Measure.real_def]
      exact ENNReal.toReal_nonneg
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have htail_le_geom :
      ∑ V ∈ generationInside A (setDensity ν F) (j + n) P, ν.real (F ∩ V) ≤
        ∑ V ∈ generationInside A (setDensity ν F) (j + n) P, geometricMass ν F V :=
    Finset.sum_le_sum fun V hV => hle_geom V (hGsub (j + n) V hV)
  -- Iterate the child contraction `n - 1` times from generation `j + 1` to `j + n`.
  have hiter : ∀ k : ℕ,
      ∑ V ∈ generationInside A (setDensity ν F) (j + (k + 1)) P, geometricMass ν F V ≤
        κ ^ k * ∑ V ∈ generationInside A (setDensity ν F) (j + 1) P, geometricMass ν F V := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hsucc : generationInside A (setDensity ν F) (j + (k + 1 + 1)) P =
          (generationInside A (setDensity ν F) (j + (k + 1)) P).biUnion
            (stoppingChildren A (setDensity ν F)) := by
        simpa [Nat.add_assoc] using
          forest.generationInside_succ P hP j hPj (k + 1) (Nat.succ_pos k)
      have hdisj_ch :
          (generationInside A (setDensity ν F) (j + (k + 1)) P : Set (Set α)).PairwiseDisjoint
            (stoppingChildren A (setDensity ν F)) := by
        intro S₁ hS₁ S₂ hS₂ hne
        refine Finset.disjoint_left.2 fun V hV₁ hV₂ => ?_
        have hV₁' := Finset.mem_filter.1 (Finset.mem_filter.1 hV₁).1
        have hV₂' := Finset.mem_filter.1 (Finset.mem_filter.1 hV₂).1
        have hdisjS : Disjoint S₁ S₂ := hGdisj (j + (k + 1)) hS₁ hS₂ hne
        have hVempty : V = ∅ := Set.eq_empty_of_subset_empty fun x hx =>
          Set.disjoint_left.1 hdisjS (hV₁'.2.1.subset hx) (hV₂'.2.1.subset hx)
        exact (hMass V hV₁'.1).1 (by rw [hVempty]; exact measure_empty)
      rw [hsucc, Finset.sum_biUnion hdisj_ch]
      calc ∑ S ∈ generationInside A (setDensity ν F) (j + (k + 1)) P,
              ∑ V ∈ stoppingChildren A (setDensity ν F) S, geometricMass ν F V
          ≤ ∑ S ∈ generationInside A (setDensity ν F) (j + (k + 1)) P,
              κ * geometricMass ν F S :=
            Finset.sum_le_sum fun S hS =>
              stoppingChildren_contraction ν F A hA hF hMeas hMass (hGsub (j + (k + 1)) S hS)
        _ = κ * ∑ S ∈ generationInside A (setDensity ν F) (j + (k + 1)) P,
              geometricMass ν F S := by
            rw [← Finset.mul_sum]
        _ ≤ κ * (κ ^ k * ∑ V ∈ generationInside A (setDensity ν F) (j + 1) P,
              geometricMass ν F V) :=
            mul_le_mul_of_nonneg_left ih hκ_nonneg
        _ = κ ^ (k + 1) * ∑ V ∈ generationInside A (setDensity ν F) (j + 1) P,
              geometricMass ν F V := by
            ring
  have hiter_n :
      ∑ V ∈ generationInside A (setDensity ν F) (j + n) P, geometricMass ν F V ≤
        κ ^ (n - 1) * ∑ V ∈ generationInside A (setDensity ν F) (j + 1) P,
          geometricMass ν F V := by
    simpa [Nat.sub_add_cancel hn] using hiter (n - 1)
  -- Apply Cauchy–Schwarz to the disjoint cubes of generation `j + 1` inside `P`.
  set L := generationInside A (setDensity ν F) (j + 1) P with hL_def
  have hsum_V : ∑ V ∈ L, ν.real V ≤ ν.real P := by
    have hunion : ν (⋃ V ∈ L, V) = ∑ V ∈ L, ν V :=
      measure_biUnion_finset (hGdisj (j + 1)) fun V hV => hMeas V (hGsub (j + 1) V hV)
    have hle : ∑ V ∈ L, ν V ≤ ν P := by
      rw [← hunion]
      exact measure_mono (Set.iUnion₂_subset fun V hV => (hGssub (j + 1) V hV).subset)
    simp only [Measure.real_def]
    rw [← ENNReal.toReal_sum fun V hV => (hMass V (hGsub (j + 1) V hV)).2]
    exact ENNReal.toReal_mono (hMass P hP).2 hle
  have hsum_FV : ∑ V ∈ L, ν.real (F ∩ V) ≤ ν.real (F ∩ P) := by
    have hdisjF : (L : Set (Set α)).Pairwise fun V W => AEDisjoint ν (F ∩ V) (F ∩ W) := by
      intro V hV W hW hVW
      exact ((hGdisj (j + 1) hV hW hVW).mono Set.inter_subset_right
        Set.inter_subset_right).aedisjoint
    have hunion : ν (⋃ V ∈ L, F ∩ V) = ∑ V ∈ L, ν (F ∩ V) :=
      measure_biUnion_finset₀ hdisjF fun V hV =>
        hF.inter (hMeas V (hGsub (j + 1) V hV)).nullMeasurableSet
    have hle : ∑ V ∈ L, ν (F ∩ V) ≤ ν (F ∩ P) := by
      rw [← hunion]
      exact measure_mono (Set.iUnion₂_subset fun V hV =>
        Set.inter_subset_inter_right F (hGssub (j + 1) V hV).subset)
    simp only [Measure.real_def]
    rw [← ENNReal.toReal_sum fun V hV => hνFP_ne_top V (hGsub (j + 1) V hV)]
    exact ENNReal.toReal_mono (hνFP_ne_top P hP) hle
  have hfirst : ∑ V ∈ L, geometricMass ν F V ≤ geometricMass ν F P := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq L
      (fun V => Real.sqrt (ν.real V)) (fun V => Real.sqrt (ν.real (F ∩ V)))
    have hsq_le : (∑ V ∈ L, geometricMass ν F V) ^ 2 ≤
        (∑ V ∈ L, ν.real V) * (∑ V ∈ L, ν.real (F ∩ V)) := by
      have hlhs : ∑ V ∈ L, Real.sqrt (ν.real V) * Real.sqrt (ν.real (F ∩ V)) =
          ∑ V ∈ L, geometricMass ν F V :=
        Finset.sum_congr rfl fun V _ => by
          rw [geometricMass,
            ← Real.sqrt_mul (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)]
      have hrhs1 : ∑ V ∈ L, Real.sqrt (ν.real V) ^ 2 = ∑ V ∈ L, ν.real V :=
        Finset.sum_congr rfl fun V _ =>
          Real.sq_sqrt (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)
      have hrhs2 : ∑ V ∈ L, Real.sqrt (ν.real (F ∩ V)) ^ 2 = ∑ V ∈ L, ν.real (F ∩ V) :=
        Finset.sum_congr rfl fun V _ =>
          Real.sq_sqrt (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)
      rwa [hlhs, hrhs1, hrhs2] at hcs
    have hprod_le : (∑ V ∈ L, ν.real V) * (∑ V ∈ L, ν.real (F ∩ V)) ≤
        ν.real P * ν.real (F ∩ P) :=
      mul_le_mul hsum_V hsum_FV
        (Finset.sum_nonneg fun V _ => by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)
        (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)
    rw [geometricMass]
    exact Real.le_sqrt_of_sq_le (hsq_le.trans hprod_le)
  calc ν.real {y ∈ F ∩ P | n ≤ stoppingOverlap A (setDensity ν F) P y}
      = ∑ V ∈ generationInside A (setDensity ν F) (j + n) P, ν.real (F ∩ V) := htail_eq
    _ ≤ ∑ V ∈ generationInside A (setDensity ν F) (j + n) P, geometricMass ν F V := htail_le_geom
    _ ≤ κ ^ (n - 1) * ∑ V ∈ L, geometricMass ν F V := hiter_n
    _ ≤ κ ^ (n - 1) * geometricMass ν F P :=
        mul_le_mul_of_nonneg_left hfirst (pow_nonneg hκ_nonneg _)

end Zygmund.HalfOpen.Density
