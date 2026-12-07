module

public import Zygmund.Lacunary.Median
public import Zygmund.Lacunary.Crossing

namespace Zygmund.Lacunary

/-- Incomparable labels for a lacunary log-ratio (the incomparable cells for a lacunary log-ratio). -/
public theorem lacunaryIncomparableLabelCount :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℕ) (Γ : Set (Fin 3 → ℝ)) (label : Fin 3 → ℝ → Fin (T + 1))
        (A : Finset (Fin 3 → Fin (T + 1))),
        (∀ v ∈ Γ, ∃ (center : ℝ) (k : ℤ), v = lacunaryScaleTuple center k) →
        (∀ i, MonotoneOn (label i) ((fun v : Fin 3 → ℝ => v i) '' Γ)) →
        (↑A : Set (Fin 3 → Fin (T + 1))) ⊆ (fun v i => label i (v i)) '' Γ →
        IsAntichain (· ≤ ·) (↑A : Set (Fin 3 → Fin (T + 1))) →
        (A.card : ℝ) ≤ C * (1 + (T : ℝ)) * Real.log (Real.exp 1 + (T : ℝ)) := by
  classical
  refine ⟨648, by norm_num, ?_⟩
  intro T Γ label A hΓ hmon hA hanti
  let lab (q : ℝ × ℤ) (i : Fin 3) := label i (lacunaryScaleTuple q.1 q.2 i)
  have hrep (a : A) :
      ∃ q : ℝ × ℤ, lacunaryScaleTuple q.1 q.2 ∈ Γ ∧ lab q = a.val := by
    obtain ⟨v, hv, hvlabel⟩ := hA a.property
    obtain ⟨c, k, he⟩ := hΓ v hv
    refine ⟨(c, k), ?_, ?_⟩
    · change lacunaryScaleTuple c k ∈ Γ
      rwa [← he]
    · change (fun i => label i (lacunaryScaleTuple c k i)) = a.val
      rw [← he]
      exact hvlabel
  let rep (a : A) := Classical.choose (hrep a)
  have hspec (a : A) :
      lacunaryScaleTuple (rep a).1 (rep a).2 ∈ Γ ∧ lab (rep a) = a.val :=
    Classical.choose_spec (hrep a)
  let U := A.attach.image rep
  have hUcard : U.card = A.card := by
    have hinj : Function.Injective rep := by
      intro a b h
      apply Subtype.ext
      exact (hspec a).2.symm.trans ((congrArg lab h).trans (hspec b).2)
    rw [show U = A.attach.image rep from rfl,
      Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hU (q : ℝ × ℤ) (hq : q ∈ U) :
      lacunaryScaleTuple q.1 q.2 ∈ Γ ∧ lab q ∈ A := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨(hspec a).1, ?_⟩
    rw [(hspec a).2]
    exact a.property
  have hlabelInj : Set.InjOn lab (↑U : Set (ℝ × ℤ)) := by
    intro q hq r hr h
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hr
    have hab : a = b := Subtype.ext
      ((hspec a).2.symm.trans (h.trans (hspec b).2))
    exact congrArg rep hab
  have hprojection (i : Fin 3) {q : ℝ × ℤ} (hq : q ∈ U) :
      lacunaryScaleTuple q.1 q.2 i ∈ ((fun v : Fin 3 → ℝ => v i) '' Γ) :=
    ⟨lacunaryScaleTuple q.1 q.2, (hU q hq).1, rfl⟩
  -- Reverse the order of the third label so the arguments can all be marked on one line.
  let arg (i : Fin 3) (q : ℝ × ℤ) :=
    if i = 2 then q.1 else lacunaryScaleTuple q.1 q.2 i
  let rankVal (i : Fin 3) (b : Fin (T + 1)) : ℕ :=
    if i = 2 then T - b.val else b.val
  let rank (i : Fin 3) (q : ℝ × ℤ) := rankVal i (lab q i)
  have harg0 (q : ℝ × ℤ) : arg 0 q = q.1 + (2 : ℝ) ^ q.2 := by
    rfl
  have harg1 (q : ℝ × ℤ) : arg 1 q = q.1 - (2 : ℝ) ^ q.2 := by
    rfl
  have harg2 (q : ℝ × ℤ) : arg 2 q = q.1 := by simp [arg]
  have hrankVal (i : Fin 3) (b : Fin (T + 1)) : rankVal i b ≤ T := by
    have hb := b.isLt
    by_cases hi : i = 2 <;> simp [rankVal, hi]; omega
  have hrankInj (i : Fin 3) : Function.Injective (rankVal i) := by
    intro b c h
    have hb := b.isLt
    have hc := c.isLt
    apply Fin.ext
    by_cases hi : i = 2 <;> simp [rankVal, hi] at h <;> omega
  have hrankMono (i : Fin 3) {q r : ℝ × ℤ} (hq : q ∈ U) (hr : r ∈ U)
      (h : arg i q ≤ arg i r) : rank i q ≤ rank i r := by
    by_cases hi : i = 2
    · subst i
      rw [harg2 q, harg2 r] at h
      have hs : lacunaryScaleTuple r.1 r.2 2 ≤ lacunaryScaleTuple q.1 q.2 2 := by
        change -2 * r.1 ≤ -2 * q.1
        linarith
      have hl : (lab r 2).val ≤ (lab q 2).val :=
        hmon 2 (hprojection 2 hr) (hprojection 2 hq) hs
      simpa only [rank, rankVal, ite_eq_left rfl] using (Nat.sub_le_sub_left hl T)
    · have hs : lacunaryScaleTuple q.1 q.2 i ≤ lacunaryScaleTuple r.1 r.2 i := by
        simpa only [arg, ite_eq_right hi] using h
      have hl : (lab q i).val ≤ (lab r i).val :=
        hmon i (hprojection i hq) (hprojection i hr) hs
      simpa only [rank, rankVal, ite_eq_right hi] using hl
  let X := (U.image (arg 0) ∪ U.image (arg 1)) ∪ U.image (arg 2)
  have hX (i : Fin 3) {q : ℝ × ℤ} (hq : q ∈ U) : arg i q ∈ X := by
    fin_cases i
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  -- An active threshold has arguments on both sides. Several thresholds in a
  -- single gap can be represented by distinct points of that same gap.
  let D := ((Finset.univ : Finset (Fin 3)).product (Finset.range T)).filter
    (fun d => ∃ q ∈ U, ∃ r ∈ U, rank d.1 q ≤ d.2 ∧ d.2 < rank d.1 r)
  let separates (d : Fin 3 × ℕ) (y : ℝ) :=
    (∀ q ∈ U, rank d.1 q ≤ d.2 → arg d.1 q < y) ∧
    (∀ r ∈ U, d.2 < rank d.1 r → y < arg d.1 r)
  have hchoice : ∀ d ∈ D, ∀ F : Finset ℝ, ∃ y, y ∉ F ∧ separates d y := by
    intro d hd F
    obtain ⟨q, hq, r, hr, hqd, hdr⟩ := (Finset.mem_filter.mp hd).2
    let B := (U.filter fun p => rank d.1 p ≤ d.2).image (arg d.1)
    let E := (U.filter fun p => d.2 < rank d.1 p).image (arg d.1)
    have hB : B.Nonempty := ⟨arg d.1 q,
      Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqd⟩, rfl⟩⟩
    have hE : E.Nonempty := ⟨arg d.1 r,
      Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hdr⟩, rfl⟩⟩
    let a := B.max' hB
    let b := E.min' hE
    have hab : a < b := by
      obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp (Finset.max'_mem B hB)
      obtain ⟨s, hs, hsb⟩ := Finset.mem_image.mp (Finset.min'_mem E hE)
      obtain ⟨hpU, hpd⟩ := Finset.mem_filter.mp hp
      obtain ⟨hsU, hds⟩ := Finset.mem_filter.mp hs
      by_contra! h
      change arg d.1 p = a at hpa
      change arg d.1 s = b at hsb
      have hle : arg d.1 s ≤ arg d.1 p := by rw [hsb, hpa]; exact h
      have hh := hrankMono d.1 hsU hpU hle
      omega
    let G := insert a (F.filter fun x => x < b)
    have hG : G.Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
    let m := G.max' hG
    have ham : a ≤ m := Finset.le_max' G _ (Finset.mem_insert_self _ _)
    have hmb : m < b := by
      rcases Finset.mem_insert.mp (Finset.max'_mem G hG) with h | h
      · change m = a at h
        rw [h]
        exact hab
      · exact (Finset.mem_filter.mp h).2
    let y := (m + b) / 2
    have hmy : m < y := by dsimp [y]; linarith
    have hyb : y < b := by dsimp [y]; linarith
    refine ⟨y, ?_, ?_, ?_⟩
    · intro hy
      exact (not_le_of_gt hmy) (Finset.le_max' G y
        (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy, hyb⟩))))
    · intro p hp hpd
      exact (Finset.le_max' B _ (Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hp, hpd⟩, rfl⟩)).trans_lt (ham.trans_lt hmy)
    · intro p hp hdp
      exact hyb.trans_le (Finset.min'_le E _ (Finset.mem_image.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hp, hdp⟩, rfl⟩))
  have hselect : ∀ S : Finset (Fin 3 × ℕ), S ⊆ D →
      ∃ f : Fin 3 × ℕ → ℝ, Set.InjOn f (↑S : Set (Fin 3 × ℕ)) ∧
        ∀ d ∈ S, f d ∉ X ∧ separates d (f d) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro d hd
        simp at hd
      · simp
    | @insert d S hd ih =>
      intro hSD
      have hsub : S ⊆ insert d S := fun _ he => Finset.mem_insert.mpr (Or.inr he)
      obtain ⟨f, hfinj, hf⟩ := ih (fun _ he => hSD (hsub he))
      obtain ⟨y, hy, hysep⟩ := hchoice d (hSD (Finset.mem_insert_self _ _)) (X ∪ S.image f)
      have hyX : y ∉ X := fun h => hy (Finset.mem_union_left _ h)
      have hyf (e) (he : e ∈ S) : y ≠ f e :=
        fun h => hy (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, h.symm⟩))
      let g (e : Fin 3 × ℕ) := if e = d then y else f e
      refine ⟨g, ?_, ?_⟩
      · intro e he e' he' heq
        change e ∈ insert d S at he
        change e' ∈ insert d S at he'
        by_cases hed : e = d
        · by_cases he'd : e' = d
          · exact hed.trans he'd.symm
          · have he'S : e' ∈ S := (Finset.mem_insert.mp he').resolve_left he'd
            exact (hyf e' he'S (by simpa [g, hed, he'd] using heq)).elim
        · have heS : e ∈ S := (Finset.mem_insert.mp he).resolve_left hed
          by_cases he'd : e' = d
          · have h : f e = y := by simpa [g, hed, he'd] using heq
            exact (hyf e heS h.symm).elim
          · have he'S : e' ∈ S := (Finset.mem_insert.mp he').resolve_left he'd
            exact hfinj heS he'S (by simpa [g, hed, he'd] using heq)
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · simpa [g] using And.intro hyX hysep
        · have hne : e ≠ d := fun h => hd (h ▸ he)
          simpa [g, hne] using hf e he
  obtain ⟨mark, hmarkInj, hmark⟩ := hselect D (fun _ h => h)
  let Y := D.image mark
  have hYcard : Y.card ≤ 3 * T := calc
    Y.card ≤ D.card := Finset.card_image_le
    _ ≤ ((Finset.univ : Finset (Fin 3)).product (Finset.range T)).card :=
      Finset.card_filter_le _ _
    _ = 3 * T := by simp
  have hYaway (i : Fin 3) {q : ℝ × ℤ} (hq : q ∈ U) {y : ℝ} (hy : y ∈ Y) :
      arg i q ≠ y := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    intro h
    apply (hmark d hd).1
    rw [← h]
    exact hX i hq
  have hbetween (i : Fin 3) {q r : ℝ × ℤ} (hq : q ∈ U) (hr : r ∈ U) {n : ℕ}
      (hqn : rank i q ≤ n) (hnr : n < rank i r) :
      (i, n) ∈ D ∧ arg i q < mark (i, n) ∧ mark (i, n) < arg i r := by
    have hn : n < T := hnr.trans_le (hrankVal i (lab r i))
    have hd : (i, n) ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_range.mpr hn⟩,
        q, hq, r, hr, hqn, hnr⟩
    exact ⟨hd, (hmark (i, n) hd).2.1 q hq hqn, (hmark (i, n) hd).2.2 r hr hnr⟩
  -- Split order-convex sets by removing the median point. All three arguments
  -- of a pair whose endpoints belong to a set lie in that set.
  let Interval := {J : Set ℝ // ∀ ⦃a b x : ℝ⦄,
    a ∈ J → b ∈ J → a ≤ x → x ≤ b → x ∈ J}
  let localMarks (J : Interval) := Y.filter fun y => y ∈ J.val
  let pairs (J : Interval) := U.filter fun q => arg 1 q ∈ J.val ∧ arg 0 q ∈ J.val
  have hmarkMem (J : Interval) (x : ℝ) :
      x ∈ localMarks J ↔ x ∈ Y ∧ x ∈ J.val := by
    change x ∈ Y.filter (fun z => z ∈ J.val) ↔ _
    exact Finset.mem_filter
  have hpairMem (J : Interval) (q : ℝ × ℤ) :
      q ∈ pairs J ↔ q ∈ U ∧ (arg 1 q ∈ J.val ∧ arg 0 q ∈ J.val) := by
    change q ∈ U.filter (fun r => arg 1 r ∈ J.val ∧ arg 0 r ∈ J.val) ↔ _
    exact Finset.mem_filter
  have hpairs (J : Interval) {q : ℝ × ℤ} (hq : q ∈ pairs J) : q ∈ U :=
    (Finset.mem_filter.mp hq).1
  have hargs (J : Interval) {q : ℝ × ℤ} (hq : q ∈ pairs J) (i : Fin 3) :
      arg i q ∈ J.val := by
    have ⟨hl, hu⟩ := (Finset.mem_filter.mp hq).2
    fin_cases i
    · exact hu
    · exact hl
    · change arg 2 q ∈ J.val
      apply J.property hl hu
      · rw [harg1, harg2]
        have hp : 0 < (2 : ℝ) ^ q.2 := by positivity
        linarith
      · rw [harg0, harg2]
        have hp : 0 < (2 : ℝ) ^ q.2 := by positivity
        linarith
  have hlocalBetween (J : Interval) (i : Fin 3) {q r : ℝ × ℤ}
      (hq : q ∈ pairs J) (hr : r ∈ pairs J) {n : ℕ}
      (hqn : rank i q ≤ n) (hnr : n < rank i r) :
      (i, n) ∈ D ∧ mark (i, n) ∈ J.val := by
    obtain ⟨hd, hl, hu⟩ := hbetween i (hpairs J hq) (hpairs J hr) hqn hnr
    exact ⟨hd, J.property (hargs J hq i) (hargs J hr i) hl.le hu.le⟩
  have hterminal (J : Interval) (hzero : (localMarks J).card = 0) :
      (pairs J).card ≤ 1 := by
    have hno (i : Fin 3) {q r : ℝ × ℤ} (hq : q ∈ pairs J) (hr : r ∈ pairs J) :
        ¬rank i q < rank i r := by
      intro h
      obtain ⟨hd, hj⟩ := hlocalBetween J i hq hr le_rfl h
      have hm : mark (i, rank i q) ∈ localMarks J :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, hd, rfl⟩, hj⟩
      exact Finset.card_ne_zero_of_mem hm hzero
    apply Finset.card_le_one.mpr
    intro q hq r hr
    apply hlabelInj (hpairs J hq) (hpairs J hr)
    funext i
    apply hrankInj i
    exact le_antisymm (le_of_not_gt (hno i hr hq)) (le_of_not_gt (hno i hq hr))
  -- Charge each label other than the one of least rank to a distinct local
  -- threshold. The three coordinate counts use disjoint sets of marks.
  let coordMarks (J : Interval) (i : Fin 3) :=
    (D.filter fun d => d.1 = i ∧ mark d ∈ J.val).image mark
  have hcoord (J : Interval) (i : Fin 3) (V : Finset (ℝ × ℤ)) (hV : V ⊆ pairs J) :
      (V.image fun q => lab q i).card - 1 ≤ (coordMarks J i).card := by
    by_cases hV0 : V = ∅
    · simp [hV0]
    let R := V.image (rank i)
    have hR : R.Nonempty := by
      obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hV0
      exact ⟨rank i q, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
    obtain ⟨p, hp, hpmin⟩ := Finset.mem_image.mp (Finset.min'_mem R hR)
    let S := V.image fun q => lab q i
    have hpS : lab p i ∈ S := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    let charge (b : Fin (T + 1)) := mark (i, rankVal i b - 1)
    have hcharge (b : Fin (T + 1)) (hb : b ∈ S.erase (lab p i)) :
        (i, rankVal i b - 1) ∈ D ∧ mark (i, rankVal i b - 1) ∈ J.val ∧
          0 < rankVal i b := by
      have hb' := Finset.mem_erase.mp hb
      obtain ⟨q, hq, hqb⟩ := Finset.mem_image.mp hb'.2
      have hle : rank i p ≤ rank i q := hpmin.trans_le
        (Finset.min'_le R _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩))
      have hne : rank i p ≠ rank i q := by
        intro h
        exact hb'.1 (hqb.symm.trans ((hrankInj i) h).symm)
      have hpq : rank i p < rank i q := lt_of_le_of_ne hle hne
      have hval : rank i q = rankVal i b := congrArg (rankVal i) hqb
      have hpqb : rank i p < rankVal i b := hpq.trans_eq hval
      have hqb' : rankVal i b - 1 < rank i q := by omega
      obtain ⟨hd, hj⟩ := hlocalBetween J i (hV hp) (hV hq)
        (show rank i p ≤ rankVal i b - 1 by omega) hqb'
      exact ⟨hd, hj, by omega⟩
    have hle : (S.erase (lab p i)).card ≤ (coordMarks J i).card := by
      apply Finset.card_le_card_of_injOn charge
      · intro b hb
        obtain ⟨hd, hj, _⟩ := hcharge b hb
        exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hd, rfl, hj⟩, rfl⟩
      · intro b hb c hc he
        obtain ⟨hd, _, hbp⟩ := hcharge b hb
        obtain ⟨hd', _, hcp⟩ := hcharge c hc
        have htags : (i, rankVal i b - 1) = (i, rankVal i c - 1) :=
          hmarkInj hd hd' he
        have hvals : rankVal i b - 1 = rankVal i c - 1 := congrArg Prod.snd htags
        exact hrankInj i (by omega)
    rw [Finset.card_erase_of_mem hpS] at hle
    exact hle
  have hcoordsDisjoint (J : Interval) {i j : Fin 3} (hij : i ≠ j) :
      Disjoint (coordMarks J i) (coordMarks J j) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨d, hd, hdy⟩ := Finset.mem_image.mp hy
    obtain ⟨e, he, hey⟩ := Finset.mem_image.mp hy'
    obtain ⟨hdD, hdi, _⟩ := Finset.mem_filter.mp hd
    obtain ⟨heD, hej, _⟩ := Finset.mem_filter.mp he
    have hde := hmarkInj hdD heD (hdy.trans hey.symm)
    exact hij (hdi.symm.trans ((congrArg Prod.fst hde).trans hej))
  have hlocalCount (J : Interval) (V : Finset (ℝ × ℤ)) (hV : V ⊆ pairs J) :
      (Finset.univ.sum fun i : Fin 3 => (V.image fun q => lab q i).card - 1) ≤ (localMarks J).card := by
    let M := (coordMarks J 0 ∪ coordMarks J 1) ∪ coordMarks J 2
    have hsub (i : Fin 3) : coordMarks J i ⊆ localMarks J := by
      intro y hy
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hdD, _, hj⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨d, hdD, rfl⟩, hj⟩
    have hM : M ⊆ localMarks J := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · rcases Finset.mem_union.mp hy with hy | hy
        · exact hsub 0 hy
        · exact hsub 1 hy
      · exact hsub 2 hy
    have hdis₀₁ := hcoordsDisjoint J (show (0 : Fin 3) ≠ 1 by decide)
    have hdis₀₂ := hcoordsDisjoint J (show (0 : Fin 3) ≠ 2 by decide)
    have hdis₁₂ := hcoordsDisjoint J (show (1 : Fin 3) ≠ 2 by decide)
    have hdis : Disjoint (coordMarks J 0 ∪ coordMarks J 1) (coordMarks J 2) := by
      apply Finset.disjoint_left.mpr
      intro y hy hy₂
      rcases Finset.mem_union.mp hy with hy₀ | hy₁
      · exact Finset.disjoint_left.mp hdis₀₂ hy₀ hy₂
      · exact Finset.disjoint_left.mp hdis₁₂ hy₁ hy₂
    have hcardM : M.card =
        (coordMarks J 0).card + (coordMarks J 1).card + (coordMarks J 2).card := by
      change ((coordMarks J 0 ∪ coordMarks J 1) ∪ coordMarks J 2).card = _
      rw [Finset.card_union_of_disjoint hdis, Finset.card_union_of_disjoint hdis₀₁]
    rw [Fin.sum_univ_three]
    calc
      _ ≤ (coordMarks J 0).card + (coordMarks J 1).card + (coordMarks J 2).card := by
        have h₀ := hcoord J 0 V hV
        have h₁ := hcoord J 1 V hV
        have h₂ := hcoord J 2 V hV
        omega
      _ = M.card := hcardM.symm
      _ ≤ (localMarks J).card := Finset.card_le_card hM
  have hsplit (J : Interval) (hpos : 0 < (localMarks J).card) :
      ∃ Jlo Jhi : Interval,
        (localMarks Jlo).card + (localMarks Jhi).card + 1 ≤ (localMarks J).card ∧
        2 * (localMarks Jlo).card ≤ (localMarks J).card ∧
        2 * (localMarks Jhi).card ≤ (localMarks J).card ∧
        (pairs J).card ≤ (pairs Jlo).card + (pairs Jhi).card +
          18 * ((localMarks J).card + 1) := by
    let W := localMarks J
    have hW : 0 < W.card := hpos
    let e : Fin W.card ≃o W := W.orderIsoOfFin rfl
    let j : Fin W.card := ⟨W.card / 2, by omega⟩
    let y : ℝ := (e j).val
    have hyW : y ∈ W := (e j).property
    have hyY : y ∈ Y := (Finset.mem_filter.mp hyW).1
    let Jlo : Interval := ⟨{x | x ∈ J.val ∧ x < y}, by
      intro a b x ha hb hax hxb
      exact ⟨J.property ha.1 hb.1 hax hxb, hxb.trans_lt hb.2⟩⟩
    let Jhi : Interval := ⟨{x | x ∈ J.val ∧ y < x}, by
      intro a b x ha hb hax hxb
      exact ⟨J.property ha.1 hb.1 hax hxb, ha.2.trans_le hax⟩⟩
    let index (x : ℝ) : ℕ := if hx : x ∈ W then (e.symm ⟨x, hx⟩).val else 0
    have hindex : Set.InjOn index (↑W : Set ℝ) := by
      intro x hx z hz hh
      change x ∈ W at hx
      change z ∈ W at hz
      simp only [index, dite_eq_left hx, dite_eq_left hz] at hh
      exact congrArg Subtype.val (e.symm.injective (Fin.ext hh))
    have hlo (x : ℝ) (hx : x ∈ localMarks Jlo) : x ∈ W ∧ x < y := by
      obtain ⟨hxY, hxlo⟩ := (hmarkMem Jlo x).mp hx
      change x ∈ J.val ∧ x < y at hxlo
      exact ⟨(hmarkMem J x).mpr ⟨hxY, hxlo.1⟩, hxlo.2⟩
    have hhi (x : ℝ) (hx : x ∈ localMarks Jhi) : x ∈ W ∧ y < x := by
      obtain ⟨hxY, hxhi⟩ := (hmarkMem Jhi x).mp hx
      change x ∈ J.val ∧ y < x at hxhi
      exact ⟨(hmarkMem J x).mpr ⟨hxY, hxhi.1⟩, hxhi.2⟩
    have hbelow : (localMarks Jlo).card ≤ j.val := by
      calc
        _ ≤ (Finset.range j.val).card := by
          apply Finset.card_le_card_of_injOn index
          · intro x hx
            obtain ⟨hxW, hxy⟩ := hlo x hx
            have hxy' : (⟨x, hxW⟩ : W) < e j := hxy
            have hlt := e.symm.strictMono hxy'
            rw [e.symm_apply_apply] at hlt
            change (e.symm ⟨x, hxW⟩).val < j.val at hlt
            exact Finset.mem_range.mpr (by simpa only [index, dite_eq_left hxW] using hlt)
          · intro x hx z hz h
            exact hindex (hlo x hx).1 (hlo z hz).1 h
        _ = j.val := Finset.card_range _
    have habove : (localMarks Jhi).card ≤ W.card - (j.val + 1) := by
      have hindexHi (x : ℝ) (hx : x ∈ localMarks Jhi) :
          j.val < index x ∧ index x < W.card := by
        obtain ⟨hxW, hyx⟩ := hhi x hx
        have hyx' : e j < (⟨x, hxW⟩ : W) := hyx
        have hlt := e.symm.strictMono hyx'
        rw [e.symm_apply_apply] at hlt
        refine ⟨?_, ?_⟩
        · change j.val < (e.symm ⟨x, hxW⟩).val at hlt
          simpa only [index, dite_eq_left hxW] using hlt
        · simp [index, hxW]
      calc
        _ ≤ (Finset.range (W.card - (j.val + 1))).card := by
          apply Finset.card_le_card_of_injOn (fun x => index x - (j.val + 1))
          · intro x hx
            have ⟨h₁, h₂⟩ := hindexHi x hx
            apply Finset.mem_range.mpr
            change index x - (j.val + 1) < W.card - (j.val + 1)
            omega
          · intro x hx z hz h
            have hxj := (hindexHi x hx).1
            have hzj := (hindexHi z hz).1
            change index x - (j.val + 1) = index z - (j.val + 1) at h
            exact hindex (hhi x hx).1 (hhi z hz).1 (by omega)
        _ = W.card - (j.val + 1) := Finset.card_range _
    have hj : j.val = W.card / 2 := rfl
    have hjlt : j.val < W.card := j.isLt
    refine ⟨Jlo, Jhi, ?_, ?_, ?_, ?_⟩
    · change (localMarks Jlo).card + (localMarks Jhi).card + 1 ≤ W.card
      omega
    · change 2 * (localMarks Jlo).card ≤ W.card
      omega
    · change 2 * (localMarks Jhi).card ≤ W.card
      omega
    · let V := (pairs J).filter fun q => |q.1 - y| < (2 : ℝ) ^ q.2
      have hV : V ⊆ pairs J := fun _ hq => (Finset.mem_filter.mp hq).1
      have hVU : V ⊆ U := fun _ hq => hpairs J (hV hq)
      have hpartition : pairs J ⊆ (pairs Jlo ∪ pairs Jhi) ∪ V := by
        intro q hq
        obtain ⟨hqU, hqlo, hqhi⟩ := Finset.mem_filter.mp hq
        have hends : arg 1 q < arg 0 q := by
          rw [harg0, harg1]
          have hp : 0 < (2 : ℝ) ^ q.2 := by positivity
          linarith
        by_cases hleft : arg 0 q < y
        · apply Finset.mem_union_left
          apply Finset.mem_union_left
          apply (hpairMem Jlo q).mpr
          exact ⟨hqU, ⟨hqlo, hends.trans hleft⟩, ⟨hqhi, hleft⟩⟩
        by_cases hright : y < arg 1 q
        · apply Finset.mem_union_left
          apply Finset.mem_union_right
          apply (hpairMem Jhi q).mpr
          exact ⟨hqU, ⟨hqlo, hright⟩, ⟨hqhi, hright.trans hends⟩⟩
        have hly : arg 1 q < y :=
          lt_of_le_of_ne (le_of_not_gt hright) (hYaway 1 hqU hyY)
        have hyu : y < arg 0 q :=
          lt_of_le_of_ne (le_of_not_gt hleft) (hYaway 0 hqU hyY).symm
        rw [harg1] at hly
        rw [harg0] at hyu
        apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨hq, ?_⟩
        rw [abs_lt]
        constructor <;> linarith
      have hcross : V.card ≤ 9 * (1 + 2 * (Finset.univ.sum fun i : Fin 3 => (V.image fun q => lab q i).card - 1)) := by
        apply lacunaryCrossingLabelCount T V y label
        · intro q hq
          exact (Finset.mem_filter.mp hq).2
        · intro i a ha b hb hab
          obtain ⟨q, hq, rfl⟩ := ha
          obtain ⟨r, hr, rfl⟩ := hb
          exact hmon i (hprojection i (hVU hq)) (hprojection i (hVU hr)) hab
        · intro q hq r hr h
          exact hlabelInj (hVU hq) (hVU hr) h
        · apply hanti.subset
          rintro _ ⟨q, hq, rfl⟩
          exact (hU q (hVU hq)).2
      have hchargeV := hlocalCount J V hV
      have hVcard : V.card ≤ 18 * ((localMarks J).card + 1) := by omega
      calc
        (pairs J).card ≤ ((pairs Jlo ∪ pairs Jhi) ∪ V).card :=
          Finset.card_le_card hpartition
        _ ≤ (pairs Jlo ∪ pairs Jhi).card + V.card := Finset.card_union_le _ _
        _ ≤ (pairs Jlo).card + (pairs Jhi).card + 18 * ((localMarks J).card + 1) :=
          Nat.add_le_add (Finset.card_union_le _ _) hVcard
  let whole : Interval := ⟨Set.univ, by
    intro a b x ha hb hax hxb
    exact Set.mem_univ x⟩
  have hwholeMarks : localMarks whole = Y := by
    ext y
    simp [localMarks, whole]
  have hwholePairs : pairs whole = U := by
    ext q
    simp [pairs, whole]
  have hrec := medianSplit_count_le (fun J => (localMarks J).card) (fun J => (pairs J).card)
    18 (by norm_num) hterminal hsplit whole
  change ((pairs whole).card : ℝ) ≤
    4 * (↑(18 : ℕ) : ℝ) * (((localMarks whole).card : ℝ) + 1) *
      Real.log (Real.exp 1 + ((localMarks whole).card : ℝ)) at hrec
  rw [hwholeMarks, hwholePairs, hUcard] at hrec
  have hYreal : (Y.card : ℝ) ≤ 3 * (T : ℝ) := by exact_mod_cast hYcard
  have hmass : (Y.card : ℝ) + 1 ≤ 3 * (1 + (T : ℝ)) := by linarith
  let x := Real.exp 1 + (T : ℝ)
  have hE : 1 ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num))
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) T]
  have hYlog : 0 ≤ Real.log (Real.exp 1 + (Y.card : ℝ)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Y.card])
  have hpower : Real.exp 1 + (Y.card : ℝ) ≤ x ^ 3 := by
    have hpoly := mul_nonneg (sq_nonneg (x - 1)) (show 0 ≤ x + 2 by linarith)
    have heq : x = Real.exp 1 + (T : ℝ) := rfl
    nlinarith only [hpoly, heq, hE, hYreal]
  have hlog : Real.log (Real.exp 1 + (Y.card : ℝ)) ≤ 3 * Real.log x := calc
    _ ≤ Real.log (x ^ 3) :=
      Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos 1)
        (Nat.cast_nonneg (α := ℝ) Y.card)) hpower
    _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
  change (A.card : ℝ) ≤ 648 * (1 + (T : ℝ)) * Real.log x
  calc
    _ ≤ 4 * (18 : ℝ) * ((Y.card : ℝ) + 1) * Real.log (Real.exp 1 + (Y.card : ℝ)) := by
      simpa using hrec
    _ ≤ 4 * (18 : ℝ) * (3 * (1 + (T : ℝ))) * (3 * Real.log x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmass (by norm_num)) hlog hYlog (by positivity)
    _ = _ := by ring

end Zygmund.Lacunary
