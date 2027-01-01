/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.CoreSize
import all TripleSums.CostGraph

/-!
We change the first pivot and bound the core in the resulting single rectangle. (Section 9 of
the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {α : Type*} [DecidableEq α] {V W K I J B : Finset α}
  {N : α → α → Prop} [DecidableRel N] {d Δ l u v₀ e : ℕ}

variable {T D L B Y Z : Finset α}

omit [DecidableEq α] in
/-- If each row meets at most `l` columns, at most `4 * l` columns meet at least a quarter. -/
lemma sparse_rows (ht : T ⊆ V) (hd : D ⊆ V)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x)
    (hdeg : ∀ x ∈ T, (nbhdIn D N x).card ≤ l)
    (ht' : 0 < T.card) : (D.filter (fun y => T.card ≤ 4 * (nbhdIn T N y).card)).card ≤
      4 * l := by
  let S := D.filter (fun y => T.card ≤ 4 * (nbhdIn T N y).card)
  have hs : S ⊆ D := filter_subset _ _
  have hle : S.card * T.card ≤ 4 * incidences N S T := by
    rw [← smul_eq_mul, ← sum_const, incidences, mul_sum]
    exact sum_le_sum fun y hy => (mem_filter.mp hy).2
  rw [incidences_comm hsym (hs.trans hd) ht] at hle
  have hu : incidences N T S ≤ l * T.card :=
    incidences_le_of_max_degree fun x hx =>
      (card_le_card (filter_subset_filter _ hs)).trans (hdeg _ hx)
  exact Nat.le_of_mul_le_mul_right (hle.trans ((Nat.mul_le_mul_left 4 hu).trans_eq
    (mul_assoc _ _ _).symm)) ht'

lemma PivotParts.common_omissions (p : PivotParts V N d W I K J u v₀ e)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x)
    (h : ThreeWay V N d) {a v y : α} (ha : a ∈ I) (hv : v ∈ J)
    (hy : y ∈ J) (hav : ¬N a v) (hay : ¬N a y) (hvy : ¬N v y)
    (diff : d < (symmDiff (nbhdIn V N v) (nbhdIn V N y)).card) :
    ((W \ nbhdIn V N v) \ nbhdIn V N y).card ≤ d + e + d := by
  have hi : I ⊆ V := by rw [← p.cover]; exact subset_union_right.trans subset_union_left
  have hj : J ⊆ V := by rw [← p.cover]; exact subset_union_right.trans subset_union_right
  have hm := h v (hj hv) y (hj hy) a (hi ha) hvy (mt (hsym _ (hj hv) _ (hi ha)) hav)
    (mt (hsym _ (hj hy) _ (hi ha)) hay) diff
  refine (card_le_card ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add (p.wing₁ a ha).1 hm))
  intro x hx
  simp only [mem_union, mem_sdiff] at hx ⊢
  tauto

lemma PivotParts.change_partition (p : PivotParts V N d W I K J u v₀ e)
    (hb : B ⊆ W) (ht : T ⊆ J) (hy : Y ⊆ J \ T) :
    let L := ((W \ B) ∪ K) ∪ T
    let Z := I ∪ ((J \ T) \ Y)
    L ∪ Y ∪ (B ∪ Z) = V ∧ Disjoint L Y ∧ Disjoint B Z ∧
    Disjoint (L ∪ Y) (B ∪ Z) ∧ W ∪ K ⊆ L ∪ B ∧ L ∪ B ⊆ (W ∪ K) ∪ T := by
  have hw := disjoint_left.mp p.first
  have hk := disjoint_left.mp p.second
  have hc := disjoint_left.mp p.cross
  rw [← p.cover]
  simp only [disjoint_left, subset_iff, mem_sdiff, mem_union] at hb ht hy hc ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp only [mem_union, mem_sdiff]; grind
  all_goals grind

lemma PivotParts.second_pivot (p : PivotParts V N d W I K J u v₀ e)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x)
    (h : ThreeWay V N d) {a v : α} (ha : a ∈ I) (hv : v ∈ J) (hav : ¬N a v) :
    ∃ L B Y Z : Finset α,
      Frame V N (4 * (d + e)) L Y B Z ∧ B = W \ nbhdIn V N v ∧ K ⊆ L ∧
      W ∪ K ⊆ L ∪ B ∧ (L ∪ B).card ≤ (W ∪ K).card + 2 * d ∧
      Y ⊆ J ∧ Z ⊆ I ∪ J ∧ (∀ x ∈ Y, (nbhdIn B N x).card ≤ d) := by
  let B := W \ nbhdIn V N v
  let T := nbhdIn J N v ∪ nbhdIn J N a
  let L := ((W \ B) ∪ K) ∪ T
  let Y := (J \ T).filter fun y => (symmDiff (nbhdIn V N v) (nbhdIn V N y)).card ≤ d
  let Z := I ∪ ((J \ T) \ Y)
  have hj : J ⊆ V := by rw [← p.cover]; exact subset_union_right.trans subset_union_right
  have ht : T ⊆ J := union_subset (filter_subset _ _) (filter_subset _ _)
  have hY : Y ⊆ J \ T := filter_subset _ _
  have hy : Y ⊆ J := hY.trans sdiff_subset
  have hb : B ⊆ W := sdiff_subset
  have hT : T.card ≤ 2 * d := by
    rw [two_mul]
    refine (card_union_le _ _).trans (Nat.add_le_add (p.wing₂ _ hv).2
      ((card_le_card ?_).trans (p.wing₁ _ ha).2))
    intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj hz, he⟩, fun h =>
      disjoint_left.mp p.cross (mem_union_left _ h) (mem_union_right _ hz)⟩
  obtain ⟨cov, dis, dis', cross, sub, sup⟩ := p.change_partition hb ht hY
  have diff (x) (hx : x ∈ Y) :
      ((nbhdIn V N v \ nbhdIn V N x) ∪ (nbhdIn V N x \ nbhdIn V N v)).card ≤ d := by
    rw [← Finset.symmDiff_def]
    exact (mem_filter.mp hx).2
  refine ⟨L, B, Y, Z, ⟨cov, dis, dis', cross, ?_, ?_⟩, rfl,
    subset_union_right.trans subset_union_left, sub, (card_le_card sup).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left hT _)), hy,
    union_subset_union Subset.rfl (sdiff_subset.trans sdiff_subset), ?_⟩
  · intro x hx
    have hd : (nbhdIn V N v \ nbhdIn V N x).card ≤ d :=
      (card_le_card subset_union_left).trans (diff x hx)
    have hsub : L \ nbhdIn V N x ⊆
        (nbhdIn V N v \ nbhdIn V N x) ∪ (K \ nbhdIn V N x) ∪ T := by
      simp only [L, B, subset_iff, mem_sdiff, mem_union]
      tauto
    apply (card_le_card hsub).trans
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add hd (p.wing₂ x (hy hx)).1)) hT).trans
    omega
  · intro x hx
    rcases mem_union.mp hx with hi | hx
    · exact (card_le_card (sdiff_subset_sdiff hb Subset.rfl)).trans
        ((p.wing₁ x hi).1.trans (by omega))
    obtain ⟨hx, hnot⟩ := mem_sdiff.mp hx
    obtain ⟨hxJ, hn⟩ := mem_sdiff.mp hx
    have hay : ¬N a x := fun e => hn (mem_union_right _ (mem_filter.mpr ⟨hxJ, e⟩))
    have hvy : ¬N v x := fun e => hn (mem_union_left _ (mem_filter.mpr ⟨hxJ, e⟩))
    exact (p.common_omissions hsym h ha hv hxJ hav hay hvy
      (lt_of_not_ge fun e => hnot (mem_filter.mpr ⟨hx, e⟩))).trans (by omega)
  intro x hx
  refine (card_le_card ?_).trans (diff x hx)
  intro y hy
  obtain ⟨hy, he⟩ := mem_filter.mp hy
  have hw : W ⊆ V := by rw [← p.cover]; exact subset_union_left.trans subset_union_left
  exact mem_union_right _ (mem_sdiff.mpr
    ⟨mem_filter.mpr ⟨hw (hb hy), he⟩, (mem_sdiff.mp hy).2⟩)

variable {G : Type} [AddCommGroup G] [DecidableEq G] {A U E H F R P : Finset G}
    {s r ζ ε : ℝ} {q c t b m : ℕ}

lemma Frame.rare_outside (p : PivotParts V N d W I K J u v₀ e)
    (g : Frame V N (4 * (d + e)) L Y B Z)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x)
    (hd : D ⊆ J) (ht : T ⊆ W) (ht' : 8 * (d + e) < T.card)
    (hc : ∀ x ∈ T, (nbhdIn D N x).card ≤ l)
    (hv : (T \ B).card * 4 ≤ T.card) :
    (D ∩ Z).card ≤ 4 * l := by
  have hw : W ⊆ V := by rw [← p.cover]; exact subset_union_left.trans subset_union_left
  have hj : J ⊆ V := by rw [← p.cover]; exact subset_union_right.trans subset_union_right
  refine (card_le_card ?_).trans
    (sparse_rows (ht.trans hw) (hd.trans hj) hsym hc (by omega))
  intro x hx
  obtain ⟨hx, hz⟩ := mem_inter.mp hx
  refine mem_filter.mpr ⟨hx, ?_⟩
  have hsub : T ⊆ (T \ B) ∪ (B \ nbhdIn V N x) ∪ nbhdIn T N x := by
    intro y hy
    by_cases hb : y ∈ B
    · by_cases he : N x y
      · exact mem_union_right _ (mem_filter.mpr ⟨hy, he⟩)
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
        ⟨hb, fun e => he (mem_filter.mp e).2⟩))
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hy, hb⟩))
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left (g.wing₂ _ hz) _)) _))
  omega

lemma Frame.exceptions (h : PivotParts V N d W I K J u v₀ e)
    (g : Frame V N (4 * (d + e)) L Y B Z) (hy : Y ⊆ J) (hz : Z ⊆ I ∪ J)
    (hn : ∀ x ∈ Y, (nbhdIn B N x).card ≤ d)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x) (f : α → G) :
    let X := insert 0 (V.image f)
    let L' := insert 0 (L.image f)
    let B' := (B.image f).erase 0
    let Z' := (Z.image f).erase 0
    ∃ S : Finset G, S.card ≤ 3 * V.card * d ∧
      ∀ x ∈ V, ∀ y ∈ V, N x y →
        f x + f y ∈ coreSumset X (rectanglePairs L' B' Z') ∪ S := by
  intro X L' B' Z'
  let S (D T : Finset α) := D.biUnion fun x => (nbhdIn T N x).image fun y => f x + f y
  have hi : I ⊆ V := by rw [← h.cover]; exact subset_union_right.trans subset_union_left
  have hj : J ⊆ V := by rw [← h.cover]; exact subset_union_right.trans subset_union_right
  have size (D T : Finset α) (hd : D ⊆ V) (ht : ∀ x ∈ D, (nbhdIn T N x).card ≤ d) :
      (S D T).card ≤ V.card * d :=
    (card_biUnion_le_card_mul _ _ d (fun x hx => card_image_le.trans (ht x hx))).trans
      (Nat.mul_le_mul_right _ (card_le_card hd))
  have add {x y} {D T : Finset α} (hx : x ∈ D) (hy : y ∈ T) (he : N x y) :
      f x + f y ∈ S D T :=
    mem_biUnion.mpr ⟨x, hx, mem_image_of_mem _ (mem_filter.mpr ⟨hy, he⟩)⟩
  have hI : (S I (I ∪ J)).card ≤ V.card * d := by
    apply size _ _ hi
    intro x hx
    refine (card_le_card ?_).trans (h.wing₁ x hx).2
    intro y hy
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨union_subset hi hj hy, he⟩, ?_⟩
    intro hw
    rcases mem_union.mp hy with hy | hy
    · exact disjoint_left.mp h.first hw hy
    exact disjoint_left.mp h.cross (mem_union_left _ hw) (mem_union_right _ hy)
  have hJ := size J J hj (fun x hx => (h.wing₂ x hx).2)
  have hY := size Y B (hy.trans hj) hn
  let Q := S I (I ∪ J) ∪ S J J ∪ S Y B
  refine ⟨Q, ?_, ?_⟩
  · unfold Q
    linarith only [card_union_le (S I (I ∪ J)) (S J J),
      card_union_le (S I (I ∪ J) ∪ S J J) (S Y B), hI, hJ, hY]
  intro x hx y hy' hxy
  have allowed (x y) (hx : x ∈ V) (hy : y ∈ V) (he : N x y)
      (hp : ¬rectanglePairs L' B' Z' (f x) (f y)) (hb : x ∈ B) : f x + f y ∈ Q := by
    have hx0 : f x ≠ 0 := fun e => hp (Or.inl (mem_insert.mpr (Or.inl e)))
    have hy0 : f y ≠ 0 := fun e => hp (Or.inr (Or.inl (mem_insert.mpr (Or.inl e))))
    have hbx : f x ∈ B' := mem_erase.mpr ⟨hx0, mem_image_of_mem f hb⟩
    rw [← g.cover] at hy
    rcases mem_union.mp hy with h | h
    · rcases mem_union.mp h with h | h
      · exact (hp (Or.inr (Or.inl (mem_insert_of_mem (mem_image_of_mem f h))))).elim
      rw [add_comm]
      have hv : y ∈ V := by rw [← g.cover]; exact hy
      exact mem_union_right _ (add h hb (hsym _ hx _ hv he))
    apply False.elim
    apply hp
    refine Or.inr (Or.inr ⟨Or.inl hbx, Or.inl hbx, ?_⟩)
    exact (mem_union.mp h).imp (fun e => mem_erase.mpr ⟨hy0, mem_image_of_mem _ e⟩)
      (fun e => mem_erase.mpr ⟨hy0, mem_image_of_mem _ e⟩)
  by_cases hp : rectanglePairs L' B' Z' (f x) (f y)
  · exact mem_union_left _ (add_mem_coreSumset
      (mem_insert_of_mem (mem_image_of_mem _ hx)) (mem_insert_of_mem (mem_image_of_mem _ hy')) hp)
  apply mem_union_right
  by_cases xb : x ∈ B
  · exact allowed x y hx hy' hxy hp xb
  by_cases yb : y ∈ B
  · rw [add_comm]
    apply allowed y x hy' hx (hsym _ hx _ hy' hxy) _ yb
    unfold rectanglePairs at hp ⊢
    tauto
  have outside (x) (hx : x ∈ V) (hl : f x ∉ L') (hb : x ∉ B) : x ∈ I ∪ J := by
    rw [← g.cover] at hx
    rcases mem_union.mp hx with e | e
    · have ey := (mem_union.mp e).resolve_left fun h =>
        hl (mem_insert_of_mem (mem_image_of_mem _ h))
      exact mem_union_right _ (hy ey)
    exact hz ((mem_union.mp e).resolve_left hb)
  have ix := outside x hx (fun h => hp (Or.inl h)) xb
  have iy := outside y hy' (fun h => hp (Or.inr (Or.inl h))) yb
  apply mem_union_left
  rcases mem_union.mp ix with i | j
  · exact mem_union_left _ (add i iy hxy)
  rcases mem_union.mp iy with i | k
  · rw [add_comm]; exact mem_union_left _ (add i ix (hsym _ hx _ hy' hxy))
  exact mem_union_right _ (add j k hxy)

/-- The vertices in D have unusually few neighbours in the rows T. Switching to one of them
leaves few members of D in the new second wing. -/
theorem PivotParts.switch (p : PivotParts V N d W I K J u v₀ e)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x)
    (h : ThreeWay V N d) (hi : I.Nonempty)
    (hd : D ⊆ J) (ht : T ⊆ W) (ht' : 8 * (d + e) < T.card)
    (hdeg : ∀ x ∈ T, (nbhdIn D N x).card ≤ l) (hd' : 4 * l + d < D.card) :
    ∃ L B Y Z : Finset α, Frame V N (4 * (d + e)) L Y B Z ∧ K ⊆ L ∧ B ⊆ W ∧
      T.card ≤ 2 * B.card ∧ W ∪ K ⊆ L ∪ B ∧
        (L ∪ B).card ≤ (W ∪ K).card + 2 * d ∧
      Y ⊆ J ∧ Z ⊆ I ∪ J ∧ (∀ x ∈ Y, (nbhdIn B N x).card ≤ d) ∧
      (D ∩ Z).card ≤ 4 * l := by
  obtain ⟨a, ha⟩ := hi
  have hw : W ⊆ V := by rw [← p.cover]; exact subset_union_left.trans subset_union_left
  have hj : J ⊆ V := by rw [← p.cover]; exact subset_union_right.trans subset_union_right
  let S := D.filter fun y => T.card ≤ 4 * (nbhdIn T N y).card
  have hs : S.card ≤ 4 * l := sparse_rows (ht.trans hw) (hd.trans hj) hsym hdeg (by omega)
  have bad := (p.wing₁ a ha).2
  have small := (card_union_le _ _).trans (Nat.add_le_add hs bad)
  obtain ⟨v, hv, hn⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt hd')
  have hv' := hd hv
  have hav : ¬ N a v := fun e => hn (mem_union_right _
    (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj hv', e⟩, fun h =>
      disjoint_left.mp p.cross (mem_union_left _ h) (mem_union_right _ hv')⟩))
  have hsmall : 4 * (nbhdIn T N v).card < T.card :=
    lt_of_not_ge fun h => hn (mem_union_left _ (mem_filter.mpr ⟨hv, h⟩))
  obtain ⟨L, B, Y, Z, g, he, hk, hb, hsize, hy, hz, hout⟩ :=
    p.second_pivot hsym h ha hv' hav
  have inc : T \ B ⊆ nbhdIn T N v := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    rw [he] at hn
    have hn' : x ∈ nbhdIn V N v := by_contra fun e => hn (mem_sdiff.mpr ⟨ht hx, e⟩)
    exact mem_filter.mpr ⟨hx, (mem_filter.mp hn').2⟩
  have miss := card_le_card inc
  have hcount := card_sdiff_add_card T B
  have sub := card_le_card (subset_union_left (s₁ := T) (s₂ := B))
  exact ⟨L, B, Y, Z, g, hk, he ▸ sdiff_subset, by omega, hb, hsize, hy, hz, hout,
    Frame.rare_outside p g hsym hd ht ht' hdeg (by omega)⟩

lemma pull_rows {C : α → α → Prop} [DecidableRel C]
    (f : α → G) (hf : Set.InjOn f ↑V) (hw : W ⊆ V) (hj : J ⊆ V)
    (hc : ∀ x ∈ V, (nbhdIn V C x).card ≤ Δ)
    (hwit : ∀ x ∈ V, ∀ y ∈ V, N x y → ¬C x y → ∃ a ∈ A, a - (f x + f y) ∈ H)
    {T D : Finset G} (ht : T ⊆ insert 0 (W.image f)) (hd : D ⊆ (J.image f).erase 0)
    (deg : ∀ x ∈ T, ((nbhdIn D (fun a b =>
      (A ∩ ({a + b} + H)).Nonempty) x).card : ℝ) ≤ r) :
    ∃ S ⊆ W, ∃ Q ⊆ J, T.card ≤ S.card + 1 ∧ D.card ≤ Q.card ∧
      (∀ x ∈ S, (nbhdIn Q N x).card ≤ Nat.floor r + Δ) ∧
      ∀ Z ⊆ V, (D ∩ (Z.image f).erase 0).card ≤ (Q ∩ Z).card := by
  let S := W.filter fun x => f x ∈ T
  let Q := J.filter fun x => f x ∈ D
  have hs : S ⊆ W := filter_subset _ _
  have hq : Q ⊆ J := filter_subset _ _
  refine ⟨S, hs, Q, hq, ?_, ?_, ?_, ?_⟩
  · refine (card_le_card ?_).trans ((card_insert_le 0 (S.image f)).trans
      (Nat.add_le_add_right card_image_le _))
    intro y hy
    rcases mem_insert.mp (ht hy) with h | h
    · exact mem_insert.mpr (Or.inl h)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact mem_insert_of_mem (mem_image_of_mem f (mem_filter.mpr ⟨hx, hy⟩))
  · refine (card_le_card ?_).trans (card_image_le (s := Q) (f := f))
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_erase.mp (hd hy)).2
    exact mem_image_of_mem f (mem_filter.mpr ⟨hx, hy⟩)
  · intro x hx
    let Y := nbhdIn Q N x \ nbhdIn V C x
    have hy : Y ⊆ V := sdiff_subset.trans ((filter_subset _ _).trans (hq.trans hj))
    have hp : Y.image f ⊆ nbhdIn D (fun a b => (A ∩ ({a + b} + H)).Nonempty) (f x) := by
      intro z hz
      obtain ⟨y, h, rfl⟩ := mem_image.mp hz
      obtain ⟨h', hn⟩ := mem_sdiff.mp h
      obtain ⟨hq, he⟩ := mem_filter.mp h'
      obtain ⟨a, ha, ha'⟩ := hwit x (hw (hs hx)) y (hy h) he
        (fun e => hn (mem_filter.mpr ⟨hy h, e⟩))
      exact mem_filter.mpr ⟨(mem_filter.mp hq).2, a, mem_inter.mpr ⟨ha,
        mem_add.mpr ⟨_, mem_singleton_self _, _, ha', add_sub_cancel _ _⟩⟩⟩
    have hcardY_le : Y.card ≤ Nat.floor r :=
      (card_image_of_injOn (hf.mono (coe_subset.mpr hy))).symm.trans_le
        ((card_le_card hp).trans (Nat.le_floor (deg _ (mem_filter.mp hx).2)))
    have hright := hc x (hw (hs hx))
    have hcard' := card_sdiff_add_card (nbhdIn Q N x) (nbhdIn V C x)
    have hcard := card_le_card (subset_union_left (s₁ := nbhdIn Q N x) (s₂ := nbhdIn V C x))
    unfold Y at hcardY_le
    omega
  intro Z hz
  refine (card_le_card ?_).trans (card_image_le (s := Q ∩ Z) (f := f))
  intro y hy
  obtain ⟨hy, hz'⟩ := mem_inter.mp hy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_erase.mp (hd hy)).2
  obtain ⟨b, hb, he⟩ := mem_image.mp (mem_erase.mp hz').2
  have hb' : a ∈ Z := hf (hz hb) (hj ha) he ▸ hb
  exact mem_image_of_mem f (mem_inter.mpr ⟨mem_filter.mpr ⟨ha, hy⟩, hb'⟩)

/-- Change the pivot while preserving the alphabet. Only a sparse set of previously covered
centres needs to be absorbed again. -/
theorem PivotSource.turn {proper inner : Bool} {e : ℕ} {X W K I J D T : Finset G}
    (src : PivotSource A U E H X W K I J Δ c q m proper e inner)
    (ze : 0 ∈ E) (hd : 1 ≤ Δ) (hΔ : 100 * Δ ≤ q ^ 850)
    (habs : Absorbs A E m (U.card + m) c q)
    (hi : I.Nonempty) (hr : 4 * ((4 * (24 * Δ + e) + Δ + 1 : ℕ) : ℝ) ≤ r)
    (ht : T ⊆ W) (hd' : D ⊆ J) (hT : 64 * r < T.card) (hD : 24 * r < D.card)
    (deg : ∀ x ∈ T, ((nbhdIn D (fun a b => (A ∩ ({a + b} + H)).Nonempty) x).card : ℝ)
      ≤ 2 * r) :
    ∃ (L B Y Z P : Finset G) (b : ℕ),
      let H' := cost2Ball E P b
      let d := 4 * (24 * Δ + e) + Δ + 1
      P.card ≤ 900 * q * c ∧ 1 ≤ b ∧ b ≤ m ^ 362 ∧ RectParts X L B Y Z ∧
      A ⊆ ((L + X) ∪ (B + (B ∪ Z))) + H' ∧ NearFull A H' L Y d ∧ NearFull A H' B Z d ∧
      K ⊆ L ∧ B ⊆ W ∧ 8 * r < B.card ∧ W ∪ K ⊆ L ∪ B ∧
      ((L ∪ B).card : ℝ) ≤ (W ∪ K).card + r ∧ Z ⊆ I ∪ J ∧
      ((D ∩ Z).card : ℝ) ≤ 12 * r := by
  classical
  obtain ⟨V, W, K, I, J, f, N, C, M, Q, a, rfl, rfl, rfl, rfl, rfl, hv, hf, p, hsym,
    hc, _, hwit, three, hm, hq, ha, ha', _, cov, wit⟩ := src
  have hw : W ⊆ V := by rw [← p.cover]; exact subset_union_left.trans subset_union_left
  have hj : J ⊆ V := by rw [← p.cover]; exact subset_union_right.trans subset_union_right
  obtain ⟨S, hs, D₀, hd₀, hS, hD₀, hdeg, counts⟩ :=
    pull_rows f hf hw hj hc hwit ht hd' deg
  have hi' : I.Nonempty := by
    obtain ⟨x, hx⟩ := hi
    obtain ⟨y, hy, _⟩ := mem_image.mp (mem_erase.mp hx).2
    exact ⟨y, hy⟩
  have hSn : (T.card : ℝ) ≤ S.card + (1 : ℝ) := by exact_mod_cast hS
  have hn := Nat.cast_nonneg (α := ℝ) Δ
  have he := Nat.cast_nonneg (α := ℝ) e
  push_cast at hr
  have ht' : 8 * (24 * Δ + e) < S.card := by
    exact_mod_cast (show 8 * (24 * (Δ : ℝ) + e) < S.card by linarith only [hr, hn, he, hSn, hT])
  have hflo := Nat.floor_le (show 0 ≤ 2 * r by linarith only [hn, hr, he])
  have hd'' : 4 * (Nat.floor (2 * r) + Δ) + 24 * Δ < D₀.card := by
    apply lt_of_lt_of_le _ hD₀
    exact_mod_cast (show 4 * ((Nat.floor (2 * r) : ℝ) + Δ) + 24 * Δ < D.card by
      linarith only [hflo, hD, hr, hn, he])
  obtain ⟨L, B, Y, Z, g, hk, hb, wide, sub, size, hy, hz, out, rare⟩ :=
    p.switch hsym three hi' hd₀ hs ht' hdeg hd''
  obtain ⟨R, hR, hp⟩ := g.exceptions p hy hz out hsym f
  obtain ⟨P, b, _, hP, ab, hb', parts, cover, near, near', _⟩ :=
    g.realize f hf hc ze hq ha ha' hΔ hd hv hm habs cov wit hR hp
  have join (S T : Finset (Finset G)) :
      insert 0 (S.image f) ∪ (T.image f).erase 0 = insert 0 ((S ∪ T).image f) := by
    rw [image_union]
    ext x
    simp only [mem_insert, mem_union, mem_erase]
    tauto
  refine ⟨_, _, _, _, P, b, hP, ha.trans ab, hb', parts, cover, near, near',
    (erase_subset _ _).trans ((image_subset_image hk).trans (subset_insert _ _)),
    (erase_subset _ _).trans ((image_subset_image hb).trans (subset_insert _ _)), ?_,
    ?_, ?_, ?_, ?_⟩
  · have eq := card_image_of_injOn (hf.mono (coe_subset.mpr (hb.trans hw)))
    have le : B.card ≤ ((B.image f).erase 0).card + 1 := by
      by_cases e : 0 ∈ B.image f
      · rw [card_erase_of_mem e, eq]; omega
      rw [erase_eq_of_notMem e, eq]; omega
    have hle : (B.card : ℝ) ≤ ((B.image f).erase 0).card + (1 : ℝ) := by exact_mod_cast le
    have hw' : (S.card : ℝ) ≤ 2 * B.card := by exact_mod_cast wide
    linarith only [hr, hn, he, hSn, hT, hw', hle]
  · rw [join, join]
    exact insert_subset_insert _ (image_subset_image sub)
  · rw [join, join]
    have hkV : K ⊆ V := by rw [← p.cover]; exact subset_union_left.trans subset_union_right
    have eq := card_image_of_injOn (hf.mono (coe_subset.mpr (union_subset hw hkV)))
    have lower := eq.symm.trans_le (card_le_card (subset_insert 0 _))
    have upper := (card_insert_le 0 ((L ∪ B).image f)).trans
      (Nat.add_le_add_right (card_image_le.trans size) 1)
    have total : (insert 0 ((L ∪ B).image f)).card ≤
        (insert 0 ((W ∪ K).image f)).card + 2 * (24 * Δ) + 1 := by omega
    apply (Nat.cast_le.mpr total).trans
    push_cast
    linarith only [hr, hn, he]
  · intro x hx
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    rcases mem_union.mp (show x ∈ I.image f ∪ J.image f by
      rw [← image_union]; exact image_subset_image hz hx) with e | e
    · exact mem_union_left _ (mem_erase.mpr ⟨hne, e⟩)
    exact mem_union_right _ (mem_erase.mpr ⟨hne, e⟩)
  have hZ : Z ⊆ V := by rw [← g.cover]; exact subset_union_right.trans subset_union_right
  apply (Nat.cast_le.mpr ((counts Z hZ).trans rare)).trans
  push_cast
  linarith only [hflo, hr, hn, he]

section Tests

variable {V W K I J B X D T L Y Z M : Finset G} {n : ℕ}

/-- Failure of the four prices persists under further admissible marks. -/
def Persistent (X E L : Finset G) (s : ℝ) (n D : ℕ) : Prop :=
  ∀ P : Finset G, L ⊆ P → P.card ≤ n →
    ¬SmallExpansion X (cost2Ball E P (testRadius s D)) s

/-- Tests at a fixed orientation. The smaller error is used for substituting two-letter
expansions into the four-letter test. -/
structure Tested (A X W K I J U H E L : Finset G) (s ε ζ : ℝ) (n D : ℕ) : Prop where
  persist : 8 * (ζ * s) < I.card → 8 * (ζ * s) < J.card → Persistent X E L s n D
  sparsity : ((W ∪ K).card : ℝ) ≤ 1.1 * s →
    ∀ Y ⊆ J, Disjoint Y ((4 : ℕ) • (W ∪ K) + cost2Ball E L (testRadius s D)) →
      ∃ T ⊆ W ∪ K, 128 * (ζ * s) < T.card ∧
        ∀ x ∈ T, ((nbhdIn Y (fun a b => (A ∩ ({a + b} + H)).Nonempty) x).card : ℝ)
          ≤ 2 * (ζ * s)
  tests :
    let F := cost2Ball E L (testRadius s D)
    ∃ H' : Finset G, 0 ∈ H' ∧ H' + H' ⊆ F ∧
      (((I \ ((W ∪ K) + (W ∪ K) + H')).card : ℝ) ≤ 8 * (ζ * s) ∨
       ((J \ ((W ∪ K) + (W ∪ K) + H')).card : ℝ) ≤ 8 * (ζ * s)) ∧
      (Projectable A U W F s (min (ε / 40) (1 / 10000)) (16 * (ζ * s)) →
        ((I \ ((2 : ℕ) • W + (W ∪ (K ∪ J)) + H')).card : ℝ) ≤ 8 * (ζ * s))

/-- Certification available for any marks chosen within the budget. -/
def Obstruction (A U E : Finset G) (s ε ζ : ℝ) (t n D : ℕ) : Prop :=
  ∀ P : Finset G, P.card ≤ n →
    let F := cost2Ball E P (testRadius s D)
    (∀ H : Finset G, 0 ∈ H → H ⊆ F →
      ∃ l : ℕ, 0 < l ∧ 2 ^ l * (l • H).card ^ 2 < 3 ^ l ∧
        ((3 * l) • H).card < (Nat.card G).minFac) ∧
    ∃ R : Finset G, 0 ∈ R ∧ (R.card : ℝ) ≤ ζ * s ∧ Apart U R F t ∧
      ProjectionExcluded A U F R s ε ζ ∧
      ∀ X : Finset G, X ⊆ U → 0 ∈ X →
      ∀ T : Finset G, (T.card : ℝ) ≤ 128 * (ζ * s) →
        (BinaryMoves X (R ∪ T) F →
          (A ⊆ X + X + F → ¬SmallExpansion X F s) ∧
          (A ⊆ X + U + F → 3.2 * s < X.card)) ∧
        (TernaryMoves X (R ∪ T) F → A ⊆ X + U + F → 2.07 * s < X.card)

lemma few_neighbours {S : Finset G} {m : ℕ}
    (hr : (R.card : ℝ) ≤ r) (hm : (m : ℝ) ≤ r) (hT : D ⊆ I)
    (go : ∀ Z : Finset G, (Z.card : ℝ) ≤ 128 * r →
      (∀ x ∈ S \ (R ∪ Z), m < (nbhdIn (D \ (R ∪ Z))
        (fun a b => (A ∩ ({a + b} + H)).Nonempty) x).card) → False)
    (hdis : Disjoint S I) :
    ∃ T ⊆ S, 128 * r < T.card ∧
      ∀ x ∈ T, ((nbhdIn D (fun a b => (A ∩ ({a + b} + H)).Nonempty) x).card : ℝ)
        ≤ 2 * r := by
  let adj (a b : G) := (A ∩ ({a + b} + H)).Nonempty
  let Z := S.filter fun x => ((nbhdIn D adj x).card : ℝ) ≤ 2 * r
  have sub : Z ⊆ S := filter_subset _ _
  refine ⟨Z, sub, ?_, fun x hx => (mem_filter.mp hx).2⟩
  apply lt_of_not_ge
  intro hz
  apply go Z hz
  intro x hx
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  have large : 2 * r < (nbhdIn D adj x).card :=
    lt_of_not_ge fun h => hn (mem_union_right _ (mem_filter.mpr ⟨hx, h⟩))
  have inc : nbhdIn D adj x ⊆ nbhdIn (D \ (R ∪ Z)) adj x ∪ R := by
    intro y hy
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    by_cases h : y ∈ R
    · exact mem_union_right _ h
    refine mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hy, ?_⟩, he⟩)
    intro hn
    exact disjoint_left.mp hdis (sub ((mem_union.mp hn).resolve_left h)) (hT hy)
  have count : ((nbhdIn D adj x).card : ℝ) ≤
      (nbhdIn (D \ (R ∪ Z)) adj x).card + (R.card : ℝ) := by
    exact_mod_cast (card_le_card inc).trans (card_union_le _ _)
  apply Nat.cast_lt (α := ℝ) |>.mp
  change (m : ℝ) < ((nbhdIn (D \ (R ∪ Z)) adj x).card : ℝ)
  linarith only [count, hr, hm, large]

lemma many_deep (p : RectParts X W K I J) (ze : 0 ∈ E) (he : E + E ⊆ F)
    (hc : ((W ∪ K).card : ℝ) ≤ 1.0906 * s) (hr : r ≤ s / 1000000)
    (no : ¬SmallExpansion X F s)
    (hi : ((I \ ((2 : ℕ) • W + (W ∪ (K ∪ J)) + E)).card : ℝ) ≤ 8 * r)
    (one : ((I \ ((W ∪ K) + (W ∪ K) + E)).card : ℝ) ≤ 8 * r ∨
      ((J \ ((W ∪ K) + (W ∪ K) + E)).card : ℝ) ≤ 8 * r) :
    ((I \ ((4 : ℕ) • (W ∪ K) + F)).card : ℝ) ≤ 8 * r ∧
    24 * r < (J \ ((4 : ℕ) • (W ∪ K) + F)).card := by
  let B := W ∪ K
  have hi₂ := one.resolve_right (p.many_distant_second_wing_letters ze he hc hr no hi).not_ge
  have z : (0 : G) ∈ B := mem_union_left _ p.zero
  have zf : 0 ∈ F := he (by simpa using add_mem_add ze ze)
  have inc : B + B + E ⊆ (4 : ℕ) • B + F := by
    rw [← two_smul ℕ B]
    exact add_subset_add (nsmul_subset_nsmul Subset.rfl z (by decide))
      (fun _ h => he (by simpa using add_mem_add h ze))
  let T := (4 : ℕ) • B + F
  have hshort : ((I \ T).card : ℝ) ≤ 8 * r :=
    (Nat.cast_le.mpr (card_le_card (sdiff_subset_sdiff Subset.rfl inc))).trans hi₂
  refine ⟨hshort, ?_⟩
  apply lt_of_not_ge
  intro hj
  let L := B ∪ ((I \ T) ∪ (J \ T))
  have sub : L ⊆ X := by
    rw [p.cover]
    exact union_subset_union Subset.rfl (union_subset_union sdiff_subset sdiff_subset)
  have hcount : (L.card : ℝ) ≤ B.card + ((I \ T).card + ((J \ T).card : ℝ)) := by
    exact_mod_cast (card_union_le B _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  change ((J \ T).card : ℝ) ≤ _ at hj
  change (B.card : ℝ) ≤ _ at hc
  apply no
  refine Or.inr (Or.inl ⟨L, sub, by linarith only [hcount, hc, hshort, hj, hr], ?_⟩)
  have zl : 0 ∈ L := mem_union_left _ z
  intro x hx
  by_cases h : x ∈ T
  · exact add_subset_add (nsmul_subset_nsmul subset_union_left zl le_rfl) Subset.rfl h
  have hl : x ∈ L := by
    rw [p.cover] at hx
    simp only [L, B, mem_sdiff, mem_union] at hx ⊢
    tauto
  have hh := nsmul_subset_nsmul Subset.rfl zl (by decide : 1 ≤ 4)
    (show x ∈ (1 : ℕ) • L by simpa)
  simpa using add_mem_add hh zf

/-- Under the combined core bound the first core has at most `0.7 * s` letters. -/
lemma first_core_card_le {w k i j : ℝ} (p : RectParts X W K I J)
    (h : NormalizedDegrees W K I J s w k i j)
    (hs : 0 < s) (hconst_le : 1000000 ≤ s)
    (hx : 3.281 * s < X.card) (hw : ((W ∪ K).card : ℝ) ≤ 1.0905 * s) :
    (W.card : ℝ) ≤ 0.7 * s := by
  have hc : (X.card : ℝ) ≤ (W ∪ K).card + (I.card + (J.card : ℝ)) := by
    rw [p.cover]
    exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le I J) _)
  have hle : 2 ≤ i + j := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [hx, hw, hc, h.highI, h.highJ, hs]
  have hw' : w ≤ 0.5 := by
    linarith only [mul_le_mul_of_nonneg_left hle h.nw, h.independent,
      mul_le_mul_of_nonneg_right (le_max_left w k) h.nj]
  linarith only [h.highW, mul_le_mul_of_nonneg_right hw' hs.le, hconst_le]

lemma Tested.sparse_witness {d : ℕ} (h : Tested A X W K I J U H E L s ε ζ n b)
    (p : RectParts X W K I J) (hs : 0 < s)
    (hζ : ζ * s ≤ s / 1000000) (hζ_one : 1 ≤ ζ * s)
    (hj : NearFull A H K J d) (hd : 4 * (d : ℝ) ≤ ζ * s)
    (hk : 8 * (ζ * s) < K.card)
    (no : ¬SmallExpansion X (cost2Ball E L (testRadius s b)) s)
    (pr : Projectable A U W (cost2Ball E L (testRadius s b)) s
      (min (ε / 40) (1 / 10000)) (16 * (ζ * s)))
    (small : ((W ∪ K).card : ℝ) ≤ 1.0905 * s) :
    let F := cost2Ball E L (testRadius s b)
    let D := J \ ((4 : ℕ) • (W ∪ K) + F)
    ((I \ ((4 : ℕ) • (W ∪ K) + F)).card : ℝ) ≤ 8 * (ζ * s) ∧ 24 * (ζ * s) < D.card ∧
    ∃ T ⊆ W, 64 * (ζ * s) < T.card ∧
      ∀ x ∈ T, ((nbhdIn D (fun a b => (A ∩ ({a + b} + H)).Nonempty) x).card : ℝ)
        ≤ 2 * (ζ * s) := by
  intro F D
  obtain ⟨G', z, he, one, few⟩ := h.tests
  obtain ⟨hi, hD⟩ := many_deep p z he (by linarith only [hs, small]) hζ no (few pr) one
  refine ⟨hi, hD, ?_⟩
  change 24 * (ζ * s) < D.card at hD
  obtain ⟨T, ht, hT, bad⟩ := h.sparsity (by linarith only [hs, small]) D sdiff_subset
    (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
  have hn : NearFull A H K D d := fun _ h => hj _ (mem_sdiff.mp h).1
  obtain ⟨S, hS, good, _⟩ := hn.many_neighbours hd hk (by linarith only [hD, hζ_one])
  have sub : T ⊆ (T ∩ W) ∪ S := by
    intro x hx
    by_cases e : x ∈ S
    · exact mem_union_right _ e
    have hw := (mem_union.mp (ht hx)).resolve_right fun k =>
      (good.2 x (mem_sdiff.mpr ⟨k, e⟩)).not_ge ((bad x hx).trans (by linarith only [hζ_one]))
    exact mem_union_left _ (mem_inter.mpr ⟨hx, hw⟩)
  have low : (T.card : ℝ) ≤ (T ∩ W).card + 2 * (d : ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hS _))
  exact ⟨T ∩ W, inter_subset_right, by linarith only [low, hd, hT, hζ_one],
    fun _ h => bad _ (mem_inter.mp h).1⟩

lemma Tested.omissions {d : ℕ} (h : Tested A X W K I J U H E L s ε ζ n b)
    (p : RectParts X W K I J) (hs : 0 < s)
    (hζ : ζ * s ≤ s / 1000000) (hζ_one : 1 ≤ ζ * s)
    (hj : NearFull A H K J d) (hd : 4 * (d : ℝ) ≤ ζ * s)
    (hk : 8 * (ζ * s) < K.card)
    (no : ¬SmallExpansion X (cost2Ball E L (testRadius s b)) s)
    (pr : Projectable A U W (cost2Ball E L (testRadius s b)) s
      (min (ε / 40) (1 / 10000)) (16 * (ζ * s)))
    {w k i j : ℝ} (deg : NormalizedDegrees W K I J s w k i j)
    (price : 3.28 ≤ w + k + i + j → 1.09 ≤ w + k →
      w < 0.323 ∧ 0.98 ≤ i ∧ k + j ≤ 2.30 - 2.13 * w ∧
        4 * w + 3 * j < 3.28 ∧ 2 * (w + k) + j < 3.28) :
    let F := cost2Ball E L (testRadius s b)
    let D := J \ ((4 : ℕ) • (W ∪ K) + F)
    ((W ∪ K).card : ℝ) ≤ 1.0905 * s ∧ (W.card : ℝ) ≤ 0.7 * s ∧
    ((I \ ((4 : ℕ) • (W ∪ K) + F)).card : ℝ) ≤ 8 * (ζ * s) ∧ 24 * (ζ * s) < D.card ∧
    ∃ T ⊆ W, 64 * (ζ * s) < T.card ∧
      ∀ x ∈ T, ((nbhdIn D (fun a b => (A ∩ ({a + b} + H)).Nonempty) x).card : ℝ)
        ≤ 2 * (ζ * s) := by
  intro F D
  obtain ⟨G', z, he, one, few⟩ := h.tests
  have small := (p.small_core_and_wing_failure deg z he hs hζ_one hζ no (few pr) one price).1
  have hw := first_core_card_le p deg hs (by linarith only [hζ_one, hζ])
    (lt_of_not_ge (fun h => no (Or.inl h))) small
  exact ⟨small, hw, h.sparse_witness p hs hζ hζ_one hj hd hk no pr small⟩

lemma Tested.after_turn {M' L' : Finset G} {d : ℕ}
    (h : Tested A X L B Y Z U H E L' s ε ζ n b)
    (p : RectParts X L B Y Z) (ze : 0 ∈ E) (hx : X ⊆ U)
    (hcov : A ⊆ ((L + X) ∪ (B + (B ∪ Z))) + H) (hz : NearFull A H B Z d)
    (hd : 4 * (d : ℝ) ≤ ζ * s) (hH : H ⊆ cost2Ball E L' (testRadius s b))
    (hζ_one : 1 ≤ ζ * s) (hr : ζ * s ≤ s / 1000000)
    (small : ((L ∪ B).card : ℝ) ≤ 1.0906 * s)
    (bound : (B.card : ℝ) ≤ 0.7 * s ∨ (B.card : ℝ) ≤ 0.93 * s)
    (no : Persistent X E M' s n b) (sub : M' ⊆ L') (cap : L'.card ≤ n)
    (hZ : Z ⊆ I ∪ J) (hB : W ∪ K ⊆ L ∪ B)
    (hi : ((I \ ((4 : ℕ) • (W ∪ K) + cost2Ball E M' (testRadius s b))).card : ℝ)
      ≤ 8 * (ζ * s))
    (hj : (((J \ ((4 : ℕ) • (W ∪ K) + cost2Ball E M' (testRadius s b))) ∩ Z).card : ℝ)
      ≤ 12 * (ζ * s)) : False := by
  let F := cost2Ball E L' (testRadius s b)
  let D := (4 : ℕ) • (W ∪ K) + cost2Ball E M' (testRadius s b)
  have inc : D ⊆ (4 : ℕ) • (L ∪ B) + F :=
    add_subset_add (nsmul_subset_nsmul hB (mem_union_left _ p.zero) le_rfl)
      (cost_increase ze sub le_rfl)
  have union : Z \ ((4 : ℕ) • (L ∪ B) + F) ⊆ (I \ D) ∪ ((J \ D) ∩ Z) := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    have hn' : x ∉ D := fun e => hn (inc e)
    rcases mem_union.mp (hZ hx) with h | h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h, hn'⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨h, hn'⟩, hx⟩)
  have count : ((Z \ ((4 : ℕ) • (L ∪ B) + F)).card : ℝ) ≤
      (I \ D).card + (((J \ D) ∩ Z).card : ℝ) := by
    exact_mod_cast (card_le_card union).trans (card_union_le _ _)
  obtain ⟨E', z, he, one, few⟩ := h.tests
  rw [card_union_of_disjoint p.wk, Nat.cast_add] at small
  have pr := p.projectable (s := s) (δ := min (ε / 40) (1 / 10000)) (r := 16 * (ζ * s))
    hx hcov hz hH (by linarith only [hd, hζ_one])
    (by rcases bound with bound | bound <;>
      linarith only [small, bound, min_le_left (B.card : ℝ) (Z.card : ℝ), hr, hζ_one])
    (Or.inl (by linarith only [small, hr, hζ_one]))
  have long := (many_deep p z he (by rw [card_union_of_disjoint p.wk, Nat.cast_add]; exact small)
    hr (no L' sub cap) (few pr) one).2
  change 24 * (ζ * s) < (Z \ ((4 : ℕ) • (L ∪ B) + F)).card at long
  change ((I \ D).card : ℝ) ≤ _ at hi
  change (((J \ D) ∩ Z).card : ℝ) ≤ _ at hj
  linarith only [long, count, hi, hj, hζ_one]

lemma switched_errors {q : ℕ} (hd : 100 * Δ ≤ q ^ 850) (hΔ_one : 1 ≤ Δ)
    (hζ : 0 < ζ) (hζ' : 1 / ζ ≤ q) (hs : (q : ℝ) ^ 50000 ≤ s) (hq : 4 ≤ q) :
    4 * ((4 * (24 * Δ) + Δ + 1 : ℕ) : ℝ) ≤ ζ * s := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  calc
    _ ≤ 4 * (q : ℝ) ^ 850 := by
      exact_mod_cast (show 4 * (4 * (24 * Δ) + Δ + 1) ≤ 4 * q ^ 850 by omega)
    _ ≤ (q : ℝ) ^ 851 := by
      rw [pow_succ' (q : ℝ) 850]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (by positivity)
    _ ≤ ζ * ((q : ℝ) * (q : ℝ) ^ 851) := by
      rw [← mul_assoc, mul_comm ζ]
      exact le_mul_of_one_le_left (by positivity) ((div_le_iff₀ hζ).mp hζ')
    _ ≤ ζ * s := by
      rw [← pow_succ']
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hq' (by decide)).trans hs) hζ.le

end Tests

section Single

variable {W K I J : Finset G} {Δ : ℕ}

omit [AddCommGroup G] in
lemma PivotCounts.core_bound (h : PivotCounts W K I J A.card U.card Δ)
    (hs : 2 ≤ s) (ha : (A.card : ℝ) = s ^ 2)
    (hΔ : 4 * ((24 * Δ + Δ + 1 : ℕ) : ℝ) ≤ ζ * s) (hU : ζ * U.card ≤ s) :
    ((W ∪ K).card : ℝ) ≤ 3.2 * s := by
  obtain ⟨w, k, i, j, _, _, hw, hk, _, _, _, _, _, hdeg, _, _⟩ := h
  have hpair : (w : ℝ) ^ 2 + (k : ℝ) ^ 2 ≤ 2 * A.card + (Δ : ℝ) * U.card := by
    exact_mod_cast (show w ^ 2 + k ^ 2 ≤ 2 * A.card + Δ * U.card by omega)
  have hsize : ((W ∪ K).card : ℝ) ≤ w + (k : ℝ) + 1 := by
    exact_mod_cast (show (W ∪ K).card ≤ w + k + 1 by
      have := card_union_le W K
      omega)
  have hl : (Δ : ℝ) * U.card ≤ s ^ 2 := by
    push_cast at hΔ
    have hΔ' : (Δ : ℝ) ≤ ζ * s := by linarith [Nat.cast_nonneg (α := ℝ) Δ]
    linarith only [mul_le_mul_of_nonneg_right hΔ' (Nat.cast_nonneg (α := ℝ) U.card),
      mul_le_mul_of_nonneg_right hU (show 0 ≤ s by linarith)]
  have hle : (w : ℝ) + k ≤ 2.5 * s := by
    nlinarith only [hpair, hl, ha, sq_nonneg ((w : ℝ) - k), hs,
      mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) hs]
  linarith only [hsize, hle, hs]

/-- A full single rectangle at the first scale must have a large core and a large union in
every counterexample. In particular, the original minimum degree inequality is impossible. -/
theorem single_rectangle [Finite G] {A E V W I U : Finset G} {s r : ℝ} {D : ℕ}
    (hu : Uniform A 3 2) (hzero : 0 ∈ E) (hsym : -E = E)
    (hv : V = W ∪ I) (hW_mem : 0 ∈ W) (hwi : Disjoint W I)
    (hcov : A ⊆ W + V + E) (hU : V ⊆ U)
    (hw : 8 * r < W.card) (hi : 8 * r < I.card) (hd' : 4 * (D : ℝ) ≤ r)
    (hne : NearFull A E W I D) (hr : 800 * r ≤ s)
    {l : ℕ} (hl : 0 < l) (hdom : 2 ^ l * (l • E).card ^ 2 < 3 ^ l)
    (hsmall : ((3 * l) • E).card < (Nat.card G).minFac)
    {c d q : ℕ} (hc : 0 < c) (hd : 0 < d) (hcd : V.card ≤ c * d)
    (hq : V.card ^ 12 * d ^ 7 < 4 ^ q)
    (hm : ((7 * (2 * (7 * d ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ r) :
    ∃ P : Finset G, P.card ≤ 56 * q * c ∧
      ∀ (R F : Finset G) (t : ℕ), 0 ∈ R → (R.card : ℝ) ≤ r → 0 ∈ F →
        cost2Ball E P 500 ⊆ F → Apart V R F t →
        (∀ X : Finset G, X ⊆ U → 0 ∈ X →
          ∀ T : Finset G, (T.card : ℝ) ≤ r → TernaryMoves X (R ∪ T) F →
            (A ⊆ X + U + F → 2.07 * s < X.card) ∧
            (A ⊆ X + X + F → ∀ B ⊆ X, X ⊆ (3 : ℕ) • B + F → 1.03 * s < B.card)) →
        1.02 * s < W.card ∧ 2.07 * s < V.card ∧ 2.11 * s ^ 2 < (W.card : ℝ) * V.card := by
  obtain ⟨P, hP, move⟩ := single_rules hu hzero hsym hv hW_mem hwi hcov
    hl hdom hsmall hc hd hcd hq
  refine ⟨P, hP, ?_⟩
  intro R F t zr hR zf hF hap no
  have hEF := (subset_cost_of_pos P hzero (by decide : 0 < 500)).trans hF
  have hwv : W ⊆ V := by rw [hv]; exact subset_union_left
  have hiv : I ⊆ V := by rw [hv]; exact subset_union_right
  have hwf := hcov.trans (add_subset_add_left hEF)
  have hvc := hwf.trans (add_subset_add (add_subset_add hwv Subset.rfl) Subset.rfl)
  have small (T : Finset G) (ht : T.card ≤ 2 * D) : (T.card : ℝ) ≤ r :=
    le_trans (by exact_mod_cast (show T.card ≤ 4 * D by omega)) hd'
  obtain ⟨S, hs, sw, si⟩ := hne.many_neighbours hd' hw hi
  have hz := small S hs
  have mv := (move (R ∪ S) F t zf (mem_union_left _ zr) hF
    (hap.restrict Subset.rfl subset_union_left)).1
    (enough_after_deletion sw hR hz hm).1 (enough_after_deletion si hR hz hm).1
  have bad := no V hU (hwv hW_mem) S hz mv
  have large := bad.1 (hvc.trans (add_subset_add (add_subset_add Subset.rfl hU) Subset.rfl))
  have hs₀ : 0 ≤ s := by linarith only [hd', hr, Nat.cast_nonneg (α := ℝ) D]
  have width : 1.02 * s < W.card := by
    by_contra! hle
    let Y := I \ ((3 : ℕ) • W + F)
    by_cases hy : 8 * r < Y.card
    · have hny : NearFull A E W Y D := fun _ h => hne _ (Finset.mem_sdiff.mp h).1
      obtain ⟨T, ht, tw, _⟩ := hny.many_neighbours hd' hw hy
      have ht' := small T ht
      have cw := (move (R ∪ T) F t zf (mem_union_left _ zr) hF
        (hap.restrict Subset.rfl subset_union_left)).2 Y sdiff_subset
        (disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2)
        (enough_after_deletion tw hR ht' hm).1
      have hl := (no W (hwv.trans hU) hW_mem T ht' cw).1
        (hwf.trans (add_subset_add (add_subset_add Subset.rfl hU) Subset.rfl))
      linarith
    let B := W ∪ Y
    have hB : B ⊆ V := union_subset hwv (sdiff_subset.trans hiv)
    have hx : V ⊆ (3 : ℕ) • B + F := by
      have hzB : 0 ∈ B := mem_union_left _ hW_mem
      have hsub : B ⊆ (3 : ℕ) • B + F := by
        intro x hx
        have h : x ∈ (3 : ℕ) • B :=
          nsmul_subset_nsmul Subset.rfl hzB (by decide : 1 ≤ 3) (by simpa)
        simpa using add_mem_add h zf
      intro x hx
      rw [hv] at hx
      rcases mem_union.mp hx with hx | hx
      · exact hsub (mem_union_left _ hx)
      by_cases e : x ∈ (3 : ℕ) • W + F
      · exact add_subset_add (nsmul_subset_nsmul subset_union_left hzB le_rfl) Subset.rfl e
      exact hsub (mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, e⟩))
    have hle' : (B.card : ℝ) ≤ W.card + (Y.card : ℝ) := by exact_mod_cast card_union_le W Y
    linarith only [bad.2 hvc B hB hx, hle', hle, not_lt.mp hy, hr]
  refine ⟨width, large, ?_⟩
  have hmul := mul_lt_mul'' width large (by positivity)
    (by positivity)
  nlinarith only [hmul, sq_nonneg s]

end Single

end TripleSums
