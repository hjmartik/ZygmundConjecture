module

public import Zygmund.Lacunary.MarkedCells.Crossing
public import Zygmund.Lacunary.Crossing
import Mathlib.Tactic

namespace Zygmund.Lacunary.MarkedCells

/-- The three arguments marked on the common real line. The third argument is
the centre, and the third log-side length is minus twice the centre. -/
@[expose] public noncomputable def markArgument (i : Fin 3) (a : ℝ × ℤ) : ℝ :=
  if i = 2 then a.1 else Zygmund.Lacunary.lacunaryScaleTuple a.1 a.2 i

/-- The marks strictly between the two endpoints of the interval at `a`. -/
@[expose] public noncomputable def interiorMarks (Y : Finset ℝ) (a : ℝ × ℤ) : Finset ℝ :=
  Y.filter (fun y => markArgument 1 a < y ∧ y < markArgument 0 a)

/-- The cells whose intervals contain at least `2^q` and fewer than `2^(q+1)`
marks, and contain the specified mark, number at most a constant times `2^q`. -/
public theorem markedLocalWidth {T : ℕ} (U : Finset (ℝ × ℤ))
    (Y : Finset ℝ) (label : (ℝ × ℤ) → Fin 3 → Fin (T + 1))
    (hlabel : Set.InjOn label (↑U : Set (ℝ × ℤ)))
    (hanti : IsAntichain (· ≤ ·) (label '' (↑U : Set (ℝ × ℤ))))
    (havoid : ∀ a ∈ U, ∀ i, markArgument i a ∉ Y)
    (hsep : ∀ a ∈ U, ∀ b ∈ U, ∀ i, label a i ≠ label b i →
      ∃ y ∈ Y, min (markArgument i a) (markArgument i b) < y ∧
        y < max (markArgument i a) (markArgument i b))
    (q : ℕ) (y : ℝ) (hy : y ∈ Y) :
    (U.filter (fun a => 2 ^ q ≤ (interiorMarks Y a).card ∧
      (interiorMarks Y a).card < 2 ^ (q + 1) ∧ y ∈ interiorMarks Y a)).card ≤
      228 * 2 ^ q := by
  classical
  /- The cells in question: `2^q ≤ #(Y ∩ J_a) < 2^(q+1)` and `y ∈ J_a`, where
  `J_a = (z - δ, z + δ)` for `a = (z, k)` and `δ = 2^k`. -/
  let S := U.filter (fun a => 2 ^ q ≤ (interiorMarks Y a).card ∧
    (interiorMarks Y a).card < 2 ^ (q + 1) ∧ y ∈ interiorMarks Y a)
  show S.card ≤ 228 * 2 ^ q
  have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have arg0 (a : ℝ × ℤ) : markArgument 0 a = a.1 + (2 : ℝ) ^ a.2 := rfl
  have arg1 (a : ℝ × ℤ) : markArgument 1 a = a.1 - (2 : ℝ) ^ a.2 := rfl
  have arg2 (a : ℝ × ℤ) : markArgument 2 a = a.1 := rfl
  -- Every argument lies in the closed interval `[z - δ, z + δ]`.
  have shadow (a : ℝ × ℤ) (i : Fin 3) :
      markArgument 1 a ≤ markArgument i a ∧ markArgument i a ≤ markArgument 0 a := by
    have hδ : 0 < (2 : ℝ) ^ a.2 := by positivity
    rcases three i with h | h | h <;> rw [h]
    · rw [arg0, arg1]; constructor <;> linarith
    · rw [arg0, arg1]; constructor <;> linarith
    · rw [arg0, arg1, arg2]; constructor <;> linarith
  -- At a fixed scale each argument is the centre plus a fixed shift.
  have shift (i : Fin 3) {a b : ℝ × ℤ} (hk : a.2 = b.2) :
      markArgument i a - a.1 = markArgument i b - b.1 := by
    rcases three i with h | h | h <;> rw [h]
    · rw [arg0, arg0, hk]; ring
    · rw [arg1, arg1, hk]; ring
    · rw [arg2, arg2]; ring
  -- A mark between `y` and an argument of a cell containing `y` is interior to it.
  have farther {c : ℝ × ℤ} (s : Fin 3) {x : ℝ} (hx : x ∈ Y)
      (hyc : y ∈ interiorMarks Y c)
      (h : (y < x ∧ x < markArgument s c) ∨ (markArgument s c < x ∧ x < y)) :
      x ∈ interiorMarks Y c := by
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hyc
    have hs := shadow c s
    refine Finset.mem_filter.mpr ⟨hx, ?_, ?_⟩ <;> rcases h with h | h <;>
      linarith [h.1, h.2, hs.1, hs.2]
  /- Insertion ranks among the marks: two marks lying in an interval with fewer
  than `K` marks have ranks differing by less than `K`. -/
  let markRank (Y : Finset ℝ) (x : ℝ) : ℕ :=
    (Y.filter fun u => u < x).card
  have markRank_mono (Y : Finset ℝ) : Monotone (markRank Y) := by
    intro x z hxz
    apply Finset.card_le_card
    intro u h
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.trans_le hxz⟩
  have markRank_strictMonoOn (Y : Finset ℝ) :
      StrictMonoOn (markRank Y) (↑Y : Set ℝ) := by
    intro x hx z _ hxz
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro u hu
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans hxz⟩
    · intro h
      have hm : x ∈ Y.filter (fun u => u < z) := Finset.mem_filter.mpr ⟨hx, hxz⟩
      rw [← h] at hm
      exact (lt_irrefl _) (Finset.mem_filter.mp hm).2
  have markRank_gap_add_one_le {Y : Finset ℝ} {a : ℝ × ℤ} {x z : ℝ}
      (hx : x ∈ interiorMarks Y a) (hz : z ∈ interiorMarks Y a) (hxz : x ≤ z) :
      markRank Y z - markRank Y x + 1 ≤ (interiorMarks Y a).card := by
    let L := Y.filter (fun u => u < x)
    let R := Y.filter (fun u => u < z)
    have hsub : L ⊆ R := by
      intro u hu
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans_le hxz⟩
    have hcard : (R \ L).card = markRank Y z - markRank Y x :=
      Finset.card_sdiff_of_subset hsub
    have hzNotInDifference : z ∉ R \ L := by
      intro hz'
      exact (lt_irrefl z) (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz').1).2
    rw [← hcard, ← Finset.card_insert_of_notMem hzNotInDifference]
    apply Finset.card_le_card
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hz
    · obtain ⟨huR, huL⟩ := Finset.mem_sdiff.mp hu'
      obtain ⟨huY, huz⟩ := Finset.mem_filter.mp huR
      have hxu : x ≤ u := le_of_not_gt
        (fun h => huL (Finset.mem_filter.mpr ⟨huY, h⟩))
      have hx' := (Finset.mem_filter.mp hx).2
      have hz' := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr
        ⟨huY, hx'.1.trans_le hxu, huz.trans hz'.2⟩
  have markRank_near_of_interior {Y : Finset ℝ} {a : ℝ × ℤ}
      {K : ℕ} {y z : ℝ} (hcard : (interiorMarks Y a).card < K)
      (hy : y ∈ interiorMarks Y a) (hz : z ∈ interiorMarks Y a) :
      markRank Y y + 1 - K ≤ markRank Y z ∧ markRank Y z ≤ markRank Y y + K - 1 := by
    rcases le_total y z with hyz | hzy
    · have h₁ := markRank_gap_add_one_le hy hz hyz
      have h₂ := markRank_mono Y hyz
      omega
    · have h₁ := markRank_gap_add_one_le hz hy hzy
      have h₂ := markRank_mono Y hzy
      omega
  have card_nearbyInteriorMarks_le (Y : Finset ℝ) (y : ℝ) (K : ℕ) :
      (Y.filter fun z => ∃ a : ℝ × ℤ, (interiorMarks Y a).card < K ∧
        y ∈ interiorMarks Y a ∧ z ∈ interiorMarks Y a).card ≤ 2 * K := by
    let near := Y.filter fun z => ∃ a : ℝ × ℤ, (interiorMarks Y a).card < K ∧
      y ∈ interiorMarks Y a ∧ z ∈ interiorMarks Y a
    let indices := Finset.Icc (markRank Y y + 1 - K) (markRank Y y + K - 1)
    change near.card ≤ 2 * K
    calc
      near.card ≤ indices.card := by
        apply Finset.card_le_card_of_injOn (markRank Y)
        · intro z hz
          obtain ⟨_, a, hcard, hy, hz'⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_Icc.mpr (markRank_near_of_interior hcard hy hz')
        · intro x hx z hz h
          exact (markRank_strictMonoOn Y).injOn
            ((Finset.mem_filter.mp hx).1) ((Finset.mem_filter.mp hz).1) h
      _ ≤ 2 * K := by
        dsimp only [indices]
        rw [Nat.card_Icc]
        omega
  /- The marks `y_j` sharing an interval with `y = y_h` among the cells under
  consideration satisfy `|j - h| < 2^(q+1)`; there are at most `4 * 2^q`. -/
  let Near := Y.filter fun z => ∃ a : ℝ × ℤ, (interiorMarks Y a).card < 2 ^ (q + 1) ∧
    y ∈ interiorMarks Y a ∧ z ∈ interiorMarks Y a
  have hNear : Near.card ≤ 2 * 2 ^ (q + 1) := card_nearbyInteriorMarks_le Y y (2 ^ (q + 1))
  /- Signed distance from `y`, positive on the chosen side (`true`: above `y`).
  A chosen argument `p` of the cell `a` satisfies `δ/2 ≤ D σ p ≤ 2δ`. -/
  let D (σ : Bool) (x : ℝ) : ℝ := cond σ (x - y) (y - x)
  let band (σ : Bool) (p : ℝ) (a : ℝ × ℤ) : Prop :=
    (2 : ℝ) ^ a.2 / 2 ≤ D σ p ∧ D σ p ≤ 2 * (2 : ℝ) ^ a.2
  /- Two cells whose chosen arguments lie on the same side of `y` and are separated
  by a mark `x`: the mark lies in the interval of the cell with the farther
  argument (so `x` is near `y`), and the distance `D σ x` is crossed. -/
  have sepFact (σ : Bool) (s : Fin 3) {c1 c2 : ℝ × ℤ} (h1S : c1 ∈ S) (h2S : c2 ∈ S)
      (hb1 : band σ (markArgument s c1) c1) (hb2 : band σ (markArgument s c2) c2)
      {x : ℝ} (hxY : x ∈ Y)
      (hlo : min (markArgument s c1) (markArgument s c2) < x)
      (hhi : x < max (markArgument s c1) (markArgument s c2)) :
      x ∈ Near ∧
        (D σ (markArgument s c1) - D σ x) * (D σ (markArgument s c2) - D σ x) < 0 := by
    obtain ⟨-, -, hc1, hy1⟩ := Finset.mem_filter.mp h1S
    obtain ⟨-, -, hc2, hy2⟩ := Finset.mem_filter.mp h2S
    have hp1 : (0 : ℝ) < (2 : ℝ) ^ c1.2 := by positivity
    have hp2 : (0 : ℝ) < (2 : ℝ) ^ c2.2 := by positivity
    have hprod : (D σ (markArgument s c1) - D σ x) * (D σ (markArgument s c2) - D σ x) =
        (markArgument s c1 - x) * (markArgument s c2 - x) := by
      cases σ <;> simp only [D, Bool.cond_true, Bool.cond_false] <;> ring
    rw [hprod]
    have hnear (c : ℝ × ℤ) (hc : (interiorMarks Y c).card < 2 ^ (q + 1))
        (hy : y ∈ interiorMarks Y c) (hx : x ∈ interiorMarks Y c) : x ∈ Near :=
      Finset.mem_filter.mpr ⟨hxY, c, hc, hy, hx⟩
    rcases le_total (markArgument s c1) (markArgument s c2) with hle | hle
    · rw [min_eq_left hle] at hlo
      rw [max_eq_right hle] at hhi
      refine ⟨?_, mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩
      cases σ
      · simp only [band, D, Bool.cond_false] at hb2
        exact hnear c1 hc1 hy1 (farther s hxY hy1 (Or.inr ⟨hlo, by linarith [hb2.1]⟩))
      · simp only [band, D, Bool.cond_true] at hb1
        exact hnear c2 hc2 hy2 (farther s hxY hy2 (Or.inl ⟨by linarith [hb1.1], hhi⟩))
    · rw [min_eq_right hle] at hlo
      rw [max_eq_left hle] at hhi
      refine ⟨?_, mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
      cases σ
      · simp only [band, D, Bool.cond_false] at hb1
        exact hnear c2 hc2 hy2 (farther s hxY hy2 (Or.inr ⟨hlo, by linarith [hb1.1]⟩))
      · simp only [band, D, Bool.cond_true] at hb2
        exact hnear c1 hc1 hy1 (farther s hxY hy1 (Or.inl ⟨by linarith [hb2.1], hhi⟩))
  /- One list: cells whose two chosen arguments (coordinates `i`, `j`, the third
  being `l`) have fixed sides `σi`, `σj` and distances in `[δ/2, 2δ]` from `y`. -/
  have listBound (C : Finset (ℝ × ℤ)) (i j l : Fin 3) (σi σj : Bool)
      (cover : ∀ c : Fin 3, c = i ∨ c = j ∨ c = l) (hCS : C ⊆ S)
      (hband : ∀ a ∈ C, band σi (markArgument i a) a ∧ band σj (markArgument j a) a) :
      C.card ≤ 57 * 2 ^ q := by
    rcases Nat.eq_zero_or_pos C.card with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    obtain ⟨M, hM⟩ : ∃ M, C.card = M + 1 := ⟨C.card - 1, by omega⟩
    -- List the cells by increasing scale `k` and, at each scale, increasing centre.
    let key : ℝ × ℤ → Lex (ℤ × ℝ) := fun a => toLex (a.2, a.1)
    have key_inj : Function.Injective key := by
      intro a b h
      have h' : (a.2, a.1) = (b.2, b.1) := toLex_inj.mp h
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext h'.2 h'.1
    have hcard : (C.image key).card = M + 1 := by
      rw [Finset.card_image_of_injective _ key_inj, hM]
    let e := (C.image key).orderEmbOfFin hcard
    let pt (b : Fin (M + 1)) : ℝ × ℤ := ((ofLex (e b)).2, (ofLex (e b)).1)
    have key_pt (b : Fin (M + 1)) : key (pt b) = e b := rfl
    have pt_mem (b : Fin (M + 1)) : pt b ∈ C := by
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp ((C.image key).orderEmbOfFin_mem hcard b)
      have h : a = pt b := key_inj (hab.trans (key_pt b).symm)
      exact h ▸ ha
    have pt_inj : Function.Injective pt := by
      intro b b' h
      have h' := congrArg key h
      rw [key_pt, key_pt] at h'
      exact e.injective h'
    have pt_order {b b' : Fin (M + 1)} (h : b ≤ b') :
        (pt b).2 < (pt b').2 ∨ (pt b).2 = (pt b').2 ∧ (pt b).1 ≤ (pt b').1 :=
      Prod.Lex.le_iff.mp (e.monotone h)
    have hk : Monotone (fun b : Fin (M + 1) => (pt b).2) := by
      intro b b' h
      rcases pt_order h with h' | h'
      · exact h'.le
      · exact h'.1.le
    -- The two retained arguments: `true` selects coordinate `i`, `false` selects `j`.
    let sel (β : Bool) : Fin 3 := cond β i j
    let sg (β : Bool) : Bool := cond β σi σj
    have hbandβ (β : Bool) {a : ℝ × ℤ} (ha : a ∈ C) :
        band (sg β) (markArgument (sel β) a) a := by
      cases β
      · exact (hband a ha).2
      · exact (hband a ha).1
    let R (β : Bool) (b : Fin (M + 1)) : ℝ := D (sg β) (markArgument (sel β) (pt b))
    let cross (β : Bool) (x : ℝ) : Finset (Fin M) := (Finset.univ : Finset (Fin M)).filter
      (fun b => (R β b.castSucc - D (sg β) x) * (R β b.succ - D (sg β) x) < 0)
    -- Each distance is crossed at most seven times along the list.
    have hcross (β : Bool) (x : ℝ) : (cross β x).card ≤ 7 := by
      by_cases hd : 0 < D (sg β) x
      · have hmove : ∀ b b' : Fin (M + 1), b ≤ b' → (pt b).2 = (pt b').2 →
            markArgument (sel β) (pt b) ≤ markArgument (sel β) (pt b') := by
          intro b b' hbb hkk
          have hz : (pt b).1 ≤ (pt b').1 := by
            rcases pt_order hbb with h' | h'
            · exact absurd hkk h'.ne
            · exact h'.2
          have := shift (sel β) hkk
          linarith
        have hwithin :
            (∀ b b' : Fin (M + 1), b ≤ b' → (pt b).2 = (pt b').2 → R β b ≤ R β b') ∨
            (∀ b b' : Fin (M + 1), b ≤ b' → (pt b).2 = (pt b').2 → R β b' ≤ R β b) := by
          cases hs : sg β
          · right
            intro b b' hbb hkk
            have h := hmove b b' hbb hkk
            simp only [R, D, hs, Bool.cond_false]
            linarith
          · left
            intro b b' hbb hkk
            have h := hmove b b' hbb hkk
            simp only [R, D, hs, Bool.cond_true]
            linarith
        exact orderedDyadicCrossings_le (fun b => (pt b).2) (R β) (D (sg β) x) hd hk
          (fun b => hbandβ β (pt_mem b)) hwithin
      · have hempty : cross β x = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro b _
          have h1 : (2 : ℝ) ^ (pt b.castSucc).2 / 2 ≤ R β b.castSucc :=
            (hbandβ β (pt_mem b.castSucc)).1
          have h2 : (2 : ℝ) ^ (pt b.succ).2 / 2 ≤ R β b.succ :=
            (hbandβ β (pt_mem b.succ)).1
          have p1 : (0 : ℝ) < (2 : ℝ) ^ (pt b.castSucc).2 := by positivity
          have p2 : (0 : ℝ) < (2 : ℝ) ^ (pt b.succ).2 := by positivity
          have hd' := not_lt.mp hd
          exact not_lt.mpr (mul_nonneg (by linarith) (by linarith))
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
    /- Between successive cells one of the two chosen labels changes; a separating
    mark near `y` then has its distance crossed. -/
    have hstep (b : Fin M) : ∃ β : Bool, ∃ x ∈ Near, b ∈ cross β x := by
      have ha := pt_mem b.castSucc
      have ha' := pt_mem b.succ
      have hne : pt b.castSucc ≠ pt b.succ := fun h =>
        (show b.castSucc < b.succ from Fin.castSucc_lt_succ).ne (pt_inj h)
      have haS := hCS ha
      have haS' := hCS ha'
      have haU := (Finset.mem_filter.mp haS).1
      have haU' := (Finset.mem_filter.mp haS').1
      -- Label vectors agreeing in two coordinates are comparable, hence equal.
      have hdiff : ∃ β : Bool, label (pt b.castSucc) (sel β) ≠ label (pt b.succ) (sel β) := by
        by_contra! hall
        apply hne
        apply hlabel haU haU'
        have hi := hall true
        have hj := hall false
        rcases le_total (label (pt b.castSucc) l) (label (pt b.succ) l) with h | h
        · have hle : label (pt b.castSucc) ≤ label (pt b.succ) := by
            intro c
            rcases cover c with hc | hc | hc <;> rw [hc]
            · exact hi.le
            · exact hj.le
            · exact h
          exact hanti.eq ⟨_, haU, rfl⟩ ⟨_, haU', rfl⟩ hle
        · have hle : label (pt b.succ) ≤ label (pt b.castSucc) := by
            intro c
            rcases cover c with hc | hc | hc <;> rw [hc]
            · exact hi.ge
            · exact hj.ge
            · exact h
          exact (hanti.eq ⟨_, haU', rfl⟩ ⟨_, haU, rfl⟩ hle).symm
      obtain ⟨β, hβ⟩ := hdiff
      obtain ⟨x, hxY, hlo, hhi⟩ := hsep _ haU _ haU' (sel β) hβ
      obtain ⟨hxN, hneg⟩ := sepFact (sg β) (sel β) haS haS' (hbandβ β ha) (hbandβ β ha')
        hxY hlo hhi
      exact ⟨β, x, hxN, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩⟩
    have hcover : (Finset.univ : Finset (Fin M)) ⊆
        ((Finset.univ : Finset Bool) ×ˢ Near).biUnion (fun w => cross w.1 w.2) := by
      intro b _
      obtain ⟨β, x, hx, hb⟩ := hstep b
      exact Finset.mem_biUnion.mpr
        ⟨(β, x), Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩, hb⟩
    -- `M - 1 ≤ 2 · 7 · #Near`, hence `#C ≤ 56 · 2^q + 1`.
    have h1 := Finset.card_le_card hcover
    have h2 := Finset.card_biUnion_le_card_mul ((Finset.univ : Finset Bool) ×ˢ Near)
      (fun w => cross w.1 w.2) 7 (fun w _ => hcross w.1 w.2)
    have h3 : ((Finset.univ : Finset Bool) ×ˢ Near).card = 2 * Near.card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    have h4 : (Finset.univ : Finset (Fin M)).card = M := Finset.card_fin M
    have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
    have hq1 : 0 < 2 ^ q := by positivity
    omega
  /- For `a ∈ S`, write `t = z - y`; then `0 < |t| < δ`. -/
  have window {a : ℝ × ℤ} (ha : a ∈ S) :
      a.1 - (2 : ℝ) ^ a.2 < y ∧ y < a.1 + (2 : ℝ) ^ a.2 := by
    obtain ⟨-, -, -, hy'⟩ := Finset.mem_filter.mp ha
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hy'
    rw [arg1] at h1
    rw [arg0] at h2
    exact ⟨h1, h2⟩
  -- The four lists, by the sign of `t` and whether `|t| < δ/2`.
  let C1 := S.filter (fun a => 0 < a.1 - y ∧ a.1 - y < (2 : ℝ) ^ a.2 / 2)
  let C2 := S.filter (fun a => (2 : ℝ) ^ a.2 / 2 ≤ a.1 - y)
  let C3 := S.filter (fun a => a.1 - y < 0 ∧ -((2 : ℝ) ^ a.2 / 2) < a.1 - y)
  let C4 := S.filter (fun a => a.1 - y ≤ -((2 : ℝ) ^ a.2 / 2))
  -- `0 < t < δ/2`: arguments `z - δ` (below `y`) and `z + δ` (above `y`).
  have l1 : C1.card ≤ 57 * 2 ^ q := by
    refine listBound C1 1 0 2 false true (by decide) (Finset.filter_subset _ _) ?_
    intro a ha
    obtain ⟨haS, h1, h2⟩ := Finset.mem_filter.mp ha
    obtain ⟨w1, w2⟩ := window haS
    have hδ : (0 : ℝ) < (2 : ℝ) ^ a.2 := by positivity
    simp only [band, D, Bool.cond_true, Bool.cond_false, arg0, arg1]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  -- `δ/2 ≤ t < δ`: arguments `z` and `z + δ`, both above `y`.
  have l2 : C2.card ≤ 57 * 2 ^ q := by
    refine listBound C2 2 0 1 true true (by decide) (Finset.filter_subset _ _) ?_
    intro a ha
    obtain ⟨haS, h1⟩ := Finset.mem_filter.mp ha
    obtain ⟨w1, w2⟩ := window haS
    have hδ : (0 : ℝ) < (2 : ℝ) ^ a.2 := by positivity
    simp only [band, D, Bool.cond_true, arg0, arg2]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  -- `-δ/2 < t < 0`: arguments `z - δ` (below `y`) and `z + δ` (above `y`).
  have l3 : C3.card ≤ 57 * 2 ^ q := by
    refine listBound C3 1 0 2 false true (by decide) (Finset.filter_subset _ _) ?_
    intro a ha
    obtain ⟨haS, h1, h2⟩ := Finset.mem_filter.mp ha
    obtain ⟨w1, w2⟩ := window haS
    have hδ : (0 : ℝ) < (2 : ℝ) ^ a.2 := by positivity
    simp only [band, D, Bool.cond_true, Bool.cond_false, arg0, arg1]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  -- `-δ < t ≤ -δ/2`: arguments `z` and `z - δ`, both below `y`.
  have l4 : C4.card ≤ 57 * 2 ^ q := by
    refine listBound C4 2 1 0 false false (by decide) (Finset.filter_subset _ _) ?_
    intro a ha
    obtain ⟨haS, h1⟩ := Finset.mem_filter.mp ha
    obtain ⟨w1, w2⟩ := window haS
    have hδ : (0 : ℝ) < (2 : ℝ) ^ a.2 := by positivity
    simp only [band, D, Bool.cond_false, arg1, arg2]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  -- The centre is not a mark, so `t ≠ 0` and the four lists cover every cell.
  have hsplit : S ⊆ C1 ∪ C2 ∪ C3 ∪ C4 := by
    intro a ha
    have hne : a.1 - y ≠ 0 := by
      intro h0
      apply havoid a (Finset.mem_filter.mp ha).1 2
      rw [arg2, show a.1 = y by linarith]
      exact hy
    rcases lt_or_gt_of_ne hne with h | h
    · by_cases h' : a.1 - y ≤ -((2 : ℝ) ^ a.2 / 2)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ha, h, by linarith⟩))
    · by_cases h' : (2 : ℝ) ^ a.2 / 2 ≤ a.1 - y
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h'⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h, by linarith⟩)))
  have hS := Finset.card_le_card hsplit
  have u1 := Finset.card_union_le (C1 ∪ C2 ∪ C3) C4
  have u2 := Finset.card_union_le (C1 ∪ C2) C3
  have u3 := Finset.card_union_le C1 C2
  omega

end Zygmund.Lacunary.MarkedCells
