/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Tests
import all TripleSums.CostGraph

/-!
We select a sparse induced subgraph and use it to construct the initial frame for the incidence
argument. (Section 11 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {α : Type*} [DecidableEq α]
    {V B S T R Y W I K J : Finset α} {N : α → α → Prop} [DecidableRel N]
    {d e u v : ℕ} {g r s θ : ℝ}

/-- A large collection of large sets has one member with many substantial intersections. The
exceptional set can depend on that member. -/
lemma overlap_sum (F : α → Finset α) (hb : ∀ x ∈ R, F x ⊆ V)
    (hr : 0 < r) (hR' : r < R.card) (h : ∀ x ∈ R, r < (F x).card)
    (hupper : ∀ x ∈ R, ∑ y ∈ R, ((F x ∩ F y).card : ℝ) ≤ g) :
    r ^ 3 < V.card * g := by
  let f (x z : α) : ℝ := if z ∈ F x then 1 else 0
  let a (z : α) := ∑ x ∈ R, f x z
  have mass : R.card * r ≤ ∑ z ∈ V, a z := by
    unfold a
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    simp only [f, sum_ite_mem, inter_eq_right.mpr (hb x hx), sum_const, nsmul_eq_mul,
      mul_one]
    exact (h x hx).le
  have prod (x y : α) (hx : x ∈ R) :
      ∑ z ∈ V, f x z * f y z = ((F x ∩ F y).card : ℝ) := by
    have he (z) : f x z * f y z = (if z ∈ F x ∩ F y then (1 : ℝ) else 0) := by
      simp only [f, mem_inter]; split_ifs <;> simp only [mul_one, mul_zero] <;> tauto
    simp_rw [he, sum_ite_mem, inter_eq_right.mpr (inter_subset_left.trans (hb x hx)),
      sum_const, nsmul_eq_mul, mul_one]
  have energy : ∑ z ∈ V, a z ^ 2 ≤ R.card * g := by
    simp only [a, sq, sum_mul]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    simp only [mul_sum]
    rw [sum_comm]
    simpa only [prod x _ hx] using hupper x hx
  have cs := sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℝ)) a
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  have upper := ((pow_le_pow_left₀ (by positivity) mass 2).trans cs).trans
    (mul_le_mul_of_nonneg_left energy (Nat.cast_nonneg _))
  have hp := hr.trans hR'
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [upper, mul_lt_mul_of_pos_left hR' (show 0 < R.card * r ^ 2 by positivity)]

lemma many_holes (F : α → Finset α) (hR : R ⊆ V) (hb : ∀ x ∈ R, F x ⊆ V)
    (hr : 0 < r) (hR' : r < R.card) (h : ∀ x ∈ R, r < (F x).card)
    (hg : 0 < g) (budget : 200000 * g * V.card ^ 2 ≤ r ^ 3)
    (L : α → Finset α)
    (common : ∀ x ∈ R, ∀ y ∈ R, y ∉ L x → ((F x ∩ F y).card : ℝ) ≤ 20 * g) :
    ∃ x ∈ R, 150000 * g < (L x).card := by
  by_contra! few
  apply (overlap_sum F hb hr hR' h (g := 200000 * g * V.card) ?_).not_ge
  · convert budget using 1
    ring
  intro x hx
  have b := hb x hx
  calc
    _ ≤ ∑ y ∈ R, ((if y ∈ L x then (V.card : ℝ) else 0) + 20 * g) := by
      apply sum_le_sum
      intro y hy
      split
      · exact le_add_of_le_of_nonneg
          (Nat.cast_le.mpr (card_le_card (inter_subset_left.trans b))) (by positivity)
      · rw [zero_add]; exact common x hx y hy ‹_›
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_mem, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have small := (Nat.cast_le.mpr (card_le_card (inter_subset_right (s₁ :=
        R)))).trans (few x hx)
      linarith only [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α := ℝ) V.card),
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hR)) hg.le,
        mul_nonneg hg.le (Nat.cast_nonneg (α := ℝ) V.card)]

variable {h : ℕ}

/-- The vertices whose neighbourhoods differ from that of x in at most d places. -/
def twinsIn (V : Finset α) (N : α → α → Prop) [DecidableRel N] (d : ℕ)
    (S : Finset α) (x : α) : Finset α :=
  S.filter fun y => (symmDiff (nbhdIn V N x) (nbhdIn V N y)).card ≤ d

/-- A sparse set in the original graph and the numerical bounds used to select a new pair of
pivots. -/
structure SparseSide (V : Finset α) (N : α → α → Prop) [DecidableRel N]
    (S : Finset α) (d e h u : ℕ) : Prop where
  symm : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x
  three : ThreeWay V N d
  sub : S ⊆ V
  large : 200000 * h ≤ S.card
  sparse : ∀ x ∈ S, (nbhdIn S N x).card ≤ 2 * e
  pos : 1 ≤ h
  tiny : 2 * d ≤ e
  trim : 4 * d * V.card ≤ e * h
  small : 4 * e ≤ h
  gap : 200000 * h ≤ u
  budget : 200000 * (h : ℝ) * V.card ^ 2 ≤ (u : ℝ) ^ 3

/-- Outside B the graph is sparse. Large common omissions from B force two nonadjacent vertices
to be twins. -/
structure Anchored (V : Finset α) (N : α → α → Prop) [DecidableRel N]
    (S B Y : Finset α) (d e h : ℕ) : Prop where
  cover : B ∪ Y = V
  disj : Disjoint B Y
  loss : (S ∩ B).card ≤ 12 * h
  sparse : ∀ x ∈ Y, (nbhdIn Y N x).card ≤ 2 * e
  common : ∀ x ∈ Y, ∀ y ∈ Y, ¬N x y →
    d < (symmDiff (nbhdIn V N x) (nbhdIn V N y)).card →
    ((B \ nbhdIn V N x) \ nbhdIn V N y).card ≤ 20 * h
  remain : ∀ x ∈ Y, 200000 * h < (B \ nbhdIn V N x).card →
    30000 * h ≤ (Y \ twinsIn V N d Y x).card

lemma ThreeWay.induce (p : ThreeWay V N d) (h : B ⊆ V) : ThreeWay B N d := by
  intro a ha b hb c hc hab hac hbc hd
  have grow : symmDiff (nbhdIn B N a) (nbhdIn B N b) ⊆
      symmDiff (nbhdIn V N a) (nbhdIn V N b) := by
    intro x hx
    simp only [Finset.symmDiff_def, mem_union, mem_sdiff, nbhdIn, mem_filter] at *
    grind
  refine le_trans (card_le_card ?_) (p _ (h ha) _ (h hb) _ (h hc) hab hac hbc
    (hd.trans_le (card_le_card grow)))
  intro x hx
  simp only [mem_sdiff, mem_union, nbhdIn, mem_filter] at hx ⊢
  have := h hx.1.1
  tauto

lemma ThreeWay.weaken (p : ThreeWay V N d) (h : d ≤ e) : ThreeWay V N e := by
  intro a ha b hb c hc ab ac bc diff
  exact (p _ ha _ hb _ hc ab ac bc (h.trans_lt diff)).trans h

/-- The sum of two subset sizes exceeds the ambient size by at most their overlap. -/
lemma card_add_card_le_of_subsets (h : S ⊆ V) (h' : T ⊆ V) :
    S.card + T.card ≤ V.card + (S ∩ T).card := by
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add_right (card_le_card (union_subset h h')) _

/-- Remove the vertices of the two wings whose degree within the wings exceeds the second
sparsity threshold. -/
lemma PivotParts.thin_side {a b : ℕ} (p : PivotParts V N d W I K J a b)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x) (he : d ≤ e)
    (ht : 2 * d * V.card ≤ e * h) :
    ∃ T ⊆ J, T.card ≤ h ∧ ∀ x ∈ I ∪ (J \ T),
      (nbhdIn (I ∪ (J \ T)) N x).card ≤ 2 * e := by
  let T := J.filter fun x => e < (nbhdIn I N x).card
  have tj : T ⊆ J := filter_subset _ _
  have hv : I ⊆ V := by rw [← p.cover]; exact subset_union_right.trans subset_union_left
  have jv : J ⊆ V := by rw [← p.cover]; exact subset_union_right.trans subset_union_right
  have out (x) (hx : x ∈ I) : (nbhdIn (I ∪ J) N x).card ≤ d := by
    refine (card_le_card ?_).trans (p.wing₁ x hx).2
    intro y hy
    obtain ⟨hy, ny⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨union_subset hv jv hy, ny⟩, fun hw => ?_⟩
    rcases mem_union.mp hy with hi | hj
    · exact disjoint_left.mp p.first hw hi
    exact disjoint_left.mp p.cross (mem_union_left _ hw) (mem_union_right _ hj)
  refine ⟨T, tj, ?_, ?_⟩
  · have big : (e + 1) * T.card ≤ incidences N T I :=
      le_incidences_of_min_degree fun _ hx => (mem_filter.mp hx).2
    rw [incidences_comm hsym (tj.trans jv) hv] at big
    have sub : T ⊆ I ∪ J := tj.trans subset_union_right
    have low : incidences N I T ≤ d * I.card :=
      incidences_le_of_max_degree fun x hx =>
        (card_le_card (filter_subset_filter _ sub)).trans (out x hx)
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos e)
    have hi := Nat.mul_le_mul_left d (card_le_card hv)
    rw [mul_assoc, two_mul] at ht
    exact big.trans (low.trans (hi.trans (by rw [Nat.succ_mul]; omega)))
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact (card_le_card (filter_subset_filter _
      (union_subset_union Subset.rfl sdiff_subset))).trans ((out x hx).trans (by omega))
  obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
  have le : (nbhdIn I N x).card ≤ e :=
    le_of_not_gt fun h => hn (mem_filter.mpr ⟨hx, h⟩)
  have hj := (p.wing₂ x hx).2
  have cut : (nbhdIn (J \ T) N x).card ≤ d :=
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans hj
  unfold nbhdIn at *
  rw [filter_union]
  exact (card_union_le _ _).trans (by omega)

lemma SparseSide.shared_holes (a : SparseSide V N S d e h u)
    {p x y : α} (hp : p ∈ V) (hx : x ∈ V) (hy : y ∈ V)
    (xp : x ∉ nbhdIn V N p) (yp : y ∉ nbhdIn V N p)
    (xy : ¬N x y) (diff : d < (symmDiff (nbhdIn V N x) (nbhdIn V N y)).card) :
    ((nbhdIn V N p \ nbhdIn V N x) \ nbhdIn V N y).card ≤ d := by
  have px : ¬N x p := fun t => xp (mem_filter.mpr ⟨hx, a.symm x hx p hp t⟩)
  have py : ¬N y p := fun t => yp (mem_filter.mpr ⟨hy, a.symm y hy p hp t⟩)
  apply le_trans (card_le_card ?_) (a.three x hx y hy p hp xy px py diff)
  intro z hz
  simp only [mem_sdiff, mem_union] at hz ⊢
  tauto

lemma SparseSide.union_anchor (a : SparseSide V N S d e h u)
    (few : ∀ x ∈ V, (twinsIn V N d S x).card ≤ 50000 * h) :
    ∃ B Y, Anchored V N S B Y d e h := by
  have small := a.small
  have tiny := a.tiny
  have big := a.large
  have pos := a.pos
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < S.card by omega)
  let T := nbhdIn S N p ∪ twinsIn V N d S p
  have ht : T.card < S.card :=
    (card_union_le _ _).trans_lt ((Nat.add_le_add (a.sparse p hp) (few p (a.sub hp))).trans_lt
      (by omega))
  obtain ⟨q, hq, hq'⟩ := exists_mem_notMem_of_card_lt_card ht
  have pq : ¬N p q := fun t => hq' (mem_union_left _ (mem_filter.mpr ⟨hq, t⟩))
  have diff : d < (symmDiff (nbhdIn V N p) (nbhdIn V N q)).card :=
    lt_of_not_ge fun t => hq' (mem_union_right _ (mem_filter.mpr ⟨hq, t⟩))
  let B := nbhdIn V N p ∪ nbhdIn V N q
  let Y := V \ B
  have vb : B ⊆ V := union_subset (filter_subset _ _) (filter_subset _ _)
  have cover : B ∪ Y = V := union_sdiff_of_subset vb
  have loss : (S ∩ B).card ≤ 12 * h := by
    have sub : S ∩ B ⊆ nbhdIn S N p ∪ nbhdIn S N q := by
      intro z hz
      simp only [B, mem_inter, mem_union, nbhdIn, mem_filter] at hz ⊢
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (a.sparse _ hp) (a.sparse _ hq)).trans (by omega)))
  have out (x) (hx : x ∈ Y) : x ∈ V ∧ x ∉ nbhdIn V N p ∧ x ∉ nbhdIn V N q := by
    simpa only [Y, B, mem_sdiff, mem_union, not_or] using hx
  refine ⟨B, Y, cover, disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx),
    loss, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨xv, xp, xq⟩ := out x hx
    have low := a.three p (a.sub hp) q (a.sub hq) x xv pq
      (fun h => xp (mem_filter.mpr ⟨xv, h⟩)) (fun h => xq (mem_filter.mpr ⟨xv, h⟩)) diff
    refine (card_le_card ?_).trans (low.trans (by omega))
    intro z hz
    change z ∈ nbhdIn V N x \ B
    simp only [Y, mem_sdiff, nbhdIn, mem_filter] at hz ⊢
    tauto
  · intro x hx y hy xy ne
    obtain ⟨xv, xp, xq⟩ := out x hx
    obtain ⟨yv, yp, yq⟩ := out y hy
    have lp := a.shared_holes (a.sub hp) xv yv xp yp xy ne
    have lq := a.shared_holes (a.sub hq) xv yv xq yq xy ne
    refine (card_le_card ?_).trans ((card_union_le _ _).trans
      ((Nat.add_le_add lp lq).trans (by omega)))
    intro z hz
    simp only [B, mem_sdiff, mem_union] at hz ⊢
    tauto
  intro x hx _
  have sub : S ⊆ (S ∩ B) ∪ (twinsIn V N d S x ∪ (Y \ twinsIn V N d Y x)) := by
    intro z hz
    have := a.sub hz
    simp only [Y, twinsIn, mem_filter, mem_sdiff, mem_inter, mem_union]
    tauto
  have hs := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add loss ((card_union_le _ _).trans (Nat.add_le_add_right (few x (out _ hx).1) _))))
  omega

lemma diff_triangle (A B C : Finset α) :
    (symmDiff A C).card ≤ (symmDiff B A).card + (symmDiff B C).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro z hz
  simp only [Finset.symmDiff_def, mem_union, mem_sdiff] at hz ⊢
  tauto

lemma SparseSide.anchor_class (a : SparseSide V N S d e h u)
    {p : α} (hp : p ∈ S) (hw : W = nbhdIn V N p)
    (b : PivotParts V N (2 * d) W I K J 0) (hi : 49000 * h ≤ I.card)
    (hk : K.card ≤ 10 * h) : ∃ B Y, Anchored V N S B Y d e h := by
  have small := a.small
  have tiny := a.tiny
  obtain ⟨T, tj, ht, low⟩ := b.thin_side a.symm tiny (by
    rw [← mul_assoc, show 2 * 2 = 4 from rfl]
    exact a.trim)
  let B := W ∪ (K ∪ T)
  let Y := I ∪ (J \ T)
  have vv : B ∪ Y = V := by
    rw [← b.cover]
    ext x
    have := @tj x
    simp only [B, Y, mem_union, mem_sdiff]
    tauto
  have dis : Disjoint B Y := by
    have hwi := disjoint_left.mp b.first
    have hkj := disjoint_left.mp b.second
    have cr := disjoint_left.mp b.cross
    apply disjoint_left.mpr
    intro x hx hy
    have h := @cr x
    have := @tj x
    specialize hwi (a := x)
    specialize hkj (a := x)
    simp only [B, Y, mem_union, mem_sdiff] at hx hy h
    tauto
  have kt : (K ∪ T).card ≤ 11 * h := (card_union_le _ _).trans (by omega)
  have outside (x) (hx : x ∈ Y) : x ∉ nbhdIn V N p := by
    rw [← hw]
    exact fun t => disjoint_left.mp dis (mem_union_left _ t) hx
  refine ⟨B, Y, vv, dis, ?_, low, ?_, ?_⟩
  · have cut : S ∩ B ⊆ nbhdIn S N p ∪ (K ∪ T) := by
      intro x hx
      simp only [B, hw, mem_inter, mem_union, nbhdIn, mem_filter] at hx ⊢
      tauto
    exact (card_le_card cut).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (a.sparse p hp) kt).trans (by omega)))
  · intro x hx y hy xy diff
    have yv : Y ⊆ V := by rw [← vv]; exact subset_union_right
    have hxy := a.shared_holes (a.sub hp) (yv hx) (yv hy) (outside x hx) (outside y hy) xy diff
    refine (card_le_card ?_).trans ((card_union_le _ _).trans
      ((Nat.add_le_add hxy kt).trans (by omega)))
    intro z hz
    simp only [B, hw, mem_sdiff, mem_union] at hz ⊢
    tauto
  intro x hx miss
  have sub : I ⊆ Y \ twinsIn V N d Y x := by
    intro y hy
    refine mem_sdiff.mpr ⟨mem_union_left _ hy, fun eq => ?_⟩
    have hyx := (mem_filter.mp eq).2
    rw [Finset.symmDiff_def] at hyx
    have cut : B \ nbhdIn V N x ⊆ (W \ nbhdIn V N y) ∪
        (nbhdIn V N y \ nbhdIn V N x) ∪ (K ∪ T) := by
      intro z hz
      simp only [B, mem_union, mem_sdiff] at hz ⊢
      tauto
    have large := (card_le_card cut).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (b.wing₁ _ hy).1
        ((card_le_card subset_union_right).trans hyx))) kt))
    omega
  exact le_trans (by omega : 30000 * h ≤ I.card) (card_le_card sub)

lemma SparseSide.first_width (a : SparseSide V N S d e h u)
    {p : α} (hp : p ∈ S) (hw : W = nbhdIn V N p)
    (b : PivotParts V N (2 * d) W I K J 0) :
    W.card + K.card + S.card ≤ V.card + h := by
  let R := K ∪ J
  have rv : R ⊆ V := by rw [← b.cover]; exact subset_union_right
  have vw : W ⊆ V := by rw [← b.cover]; exact subset_union_left.trans subset_union_left
  have dis : Disjoint W R := b.cross.mono_left subset_union_left
  have low : K.card ≤ (R \ S).card + 2 * e := by
    by_cases hn : (R ∩ S).Nonempty
    · obtain ⟨x, hx⟩ := hn
      obtain ⟨xr, xs⟩ := mem_inter.mp hx
      have sub : nbhdIn R N x ⊆ (R \ S) ∪ nbhdIn S N x := by
        intro z hz
        simp only [mem_union, mem_sdiff, nbhdIn, mem_filter] at hz ⊢
        tauto
      exact (b.internal x xr).trans ((card_le_card sub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (a.sparse x xs) _)))
    have sub : K ⊆ R \ S := fun x hx =>
      mem_sdiff.mpr ⟨mem_union_left _ hx, fun t => hn ⟨x,
        mem_inter.mpr ⟨mem_union_left _ hx, t⟩⟩⟩
    exact (card_le_card sub).trans (Nat.le_add_right _ _)
  have loss : S ∩ (W ∪ (R \ S)) ⊆ nbhdIn S N p := by
    intro x hx
    simp only [hw, mem_inter, mem_union, mem_sdiff, nbhdIn, mem_filter] at hx ⊢
    tauto
  have bound := (card_add_card_le_of_subsets a.sub (union_subset vw (sdiff_subset.trans rv))).trans
    (Nat.add_le_add_left ((card_le_card loss).trans (a.sparse p hp)) _)
  rw [card_union_of_disjoint (dis.mono_right sdiff_subset)] at bound
  have := a.small
  omega

/-- Test for a class before choosing the two nonadjacent vertices. This keeps the second wing
large when the union is used. -/
theorem SparseSide.pivot_fork (a : SparseSide V N S d e h u) :
    (∃ B Y, Anchored V N S B Y d e h) ∨
    ∃ p ∈ S, ∃ W I K J, W = nbhdIn V N p ∧ PivotParts V N (2 * d) W I K J 0 ∧
      49000 * h ≤ I.card ∧ 10 * h < K.card ∧ W.card + K.card + S.card ≤ V.card + h := by
  by_cases few : ∀ x ∈ V, (twinsIn V N d S x).card ≤ 50000 * h
  · exact Or.inl (a.union_anchor few)
  push Not at few
  obtain ⟨x, _, big⟩ := few
  obtain ⟨p, hp⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
  obtain ⟨ps, px⟩ := mem_filter.mp hp
  let W := nbhdIn V N p
  let I := twinsIn V N (2 * d) (V \ W) p
  obtain ⟨K, J, b⟩ := (a.three.weaken (show d ≤ 2 * d by omega)).pivot_at a.symm (a.sub ps)
    (u := 0) (fun _ _ => Nat.zero_le _)
  have sub : twinsIn V N d S x ⊆ nbhdIn S N p ∪ I := by
    intro y hy
    obtain ⟨ys, yx⟩ := mem_filter.mp hy
    by_cases t : N p y
    · exact mem_union_left _ (mem_filter.mpr ⟨ys, t⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨a.sub ys, fun h => t (mem_filter.mp h).2⟩,
      (diff_triangle _ _ _).trans ((Nat.add_le_add px yx).trans (by omega))⟩)
  have hi : 49000 * h ≤ I.card := by
    have small := a.small
    have bound := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (a.sparse _ ps) _))
    omega
  by_cases hk : K.card ≤ 10 * h
  · exact Or.inl (a.anchor_class ps rfl b hi hk)
  exact Or.inr ⟨p, ps, W, I, K, J, rfl, b, hi, lt_of_not_ge hk, a.first_width ps rfl b⟩

lemma Anchored.many_omissions (a : SparseSide V N S d e h u)
    (b : Anchored V N S B Y d e h)
    (big : u < (Y.filter fun x => u < (B \ nbhdIn V N x).card).card) :
    ∃ x ∈ Y, u < (B \ nbhdIn V N x).card ∧
      100000 * h < (twinsIn V N d (Y \ nbhdIn V N x) x).card := by
  let F (x) := B \ nbhdIn V N x
  let R := Y.filter fun x => u < (F x).card
  let L (x) := nbhdIn Y N x ∪ twinsIn V N d (Y \ nbhdIn V N x) x
  have yv : Y ⊆ V := by rw [← b.cover]; exact subset_union_right
  have bv : B ⊆ V := by rw [← b.cover]; exact subset_union_left
  have ry : R ⊆ Y := filter_subset _ _
  have hp := a.pos
  have gap := a.gap
  have common (x) (hx : x ∈ R) (y) (hy : y ∈ R) (hn : y ∉ L x) :
      ((F x ∩ F y).card : ℝ) ≤ 20 * h := by
    have nn : ¬N x y := fun t => hn (mem_union_left _ (mem_filter.mpr ⟨ry hy, t⟩))
    have far : d < (symmDiff (nbhdIn V N x) (nbhdIn V N y)).card := by
      apply lt_of_not_ge
      exact fun ht => hn (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨ry hy, fun t => nn (mem_filter.mp t).2⟩, ht⟩))
    have sub : F x ∩ F y ⊆ (B \ nbhdIn V N x) \ nbhdIn V N y := fun _ ht =>
      mem_sdiff.mpr ⟨(mem_inter.mp ht).1, (mem_sdiff.mp (mem_inter.mp ht).2).2⟩
    exact_mod_cast (card_le_card sub).trans (b.common x (ry hx) y (ry hy) nn far)
  obtain ⟨x, hx, large⟩ := many_holes F (ry.trans yv) (fun _ _ => sdiff_subset.trans bv)
    (by exact_mod_cast (show 0 < u by omega)) (by exact_mod_cast big)
    (fun _ ht => Nat.cast_lt.mpr (mem_filter.mp ht).2) (by exact_mod_cast hp) a.budget L common
  have large' : 150000 * h < (L x).card := by exact_mod_cast large
  have hsize := large'.trans_le ((card_union_le _ _).trans
    (Nat.add_le_add_right (b.sparse x (ry hx)) _))
  have := a.small
  exact ⟨x, ry hx, (mem_filter.mp hx).2, by omega⟩

lemma Anchored.split_pair (a : SparseSide V N S d e h u)
    (b : Anchored V N S B Y d e h)
    {x : α} (hx : x ∈ Y) (big : u < (B \ nbhdIn V N x).card)
    (hi : 100000 * h < (twinsIn V N d (Y \ nbhdIn V N x) x).card) :
    let W := nbhdIn V N x
    ∃ I K J, PivotParts V N (24 * e) W I K J 0 0 (20 * h) ∧
      W.card + K.card + S.card ≤ V.card + 13 * h ∧
      20000 * h < I.card ∧ 20000 * h < K.card ∧ 20000 * h < J.card := by
  intro W
  let I := twinsIn V N d (Y \ W) x
  let K := B \ W
  let J := (Y \ W) \ I
  have yv : Y ⊆ V := by rw [← b.cover]; exact subset_union_right
  have iw : I ⊆ Y \ W := filter_subset _ _
  have jy : J ⊆ Y := sdiff_subset.trans sdiff_subset
  have small := a.small
  have tiny := a.tiny
  have pos := a.pos
  have gap := a.gap
  have common (y) (hy : y ∈ J) : (K \ nbhdIn V N y).card ≤ 20 * h := by
    obtain ⟨yw, nt⟩ := mem_sdiff.mp hy
    have yx := (mem_sdiff.mp yw).2
    exact b.common x hx y (jy hy) (fun t => yx (mem_filter.mpr ⟨yv (jy hy), t⟩))
      (lt_of_not_ge fun t => nt (mem_filter.mpr ⟨yw, t⟩))
  have largeJ : 20000 * h < J.card := by
    have sub : Y \ twinsIn V N d Y x ⊆ nbhdIn Y N x ∪ J := by
      intro y hy
      obtain ⟨hy, nt⟩ := mem_sdiff.mp hy
      by_cases t : N x y
      · exact mem_union_left _ (mem_filter.mpr ⟨hy, t⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy, fun h =>
        t (mem_filter.mp h).2⟩,
        fun h => nt (mem_filter.mpr ⟨hy, (mem_filter.mp h).2⟩)⟩)
    have le := (b.remain x hx (gap.trans_lt big)).trans ((card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (b.sparse x hx) _)))
    omega
  have width : W.card + K.card + S.card ≤ V.card + 13 * h := by
    have sub : W ⊆ B ∪ nbhdIn Y N x := by
      intro y hy
      have vy := (mem_filter.mp hy).1
      rw [← b.cover] at vy
      exact mem_union.mpr ((mem_union.mp vy).imp_right fun t =>
        mem_filter.mpr ⟨t, (mem_filter.mp hy).2⟩)
    have join : W ∪ K ⊆ B ∪ nbhdIn Y N x :=
      union_subset sub (sdiff_subset.trans subset_union_left)
    have le := (card_le_card join).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (b.sparse x hx) _))
    rw [card_union_of_disjoint (show Disjoint W K from
      disjoint_left.mpr fun _ hw hk => (mem_sdiff.mp hk).2 hw)] at le
    have bv : B ⊆ V := by rw [← b.cover]; exact subset_union_left
    have bound := (card_add_card_le_of_subsets a.sub bv).trans (Nat.add_le_add_left b.loss _)
    omega
  refine ⟨I, K, J, ?_, width, ?_, ?_, largeJ⟩
  · refine ⟨?_, ?_, ?_, ?_, fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, ?_, ?_⟩
    · have sub : W ⊆ V := filter_subset _ _
      ext y
      have all : y ∈ V ↔ y ∈ B ∨ y ∈ Y := by rw [← b.cover, mem_union]
      have ht := @iw y
      have := @sub y
      simp only [K, J, mem_union, mem_sdiff] at ht ⊢
      tauto
    · exact disjoint_left.mpr fun _ w i => (mem_sdiff.mp (iw i)).2 w
    · exact b.disj.mono sdiff_subset jy
    · apply disjoint_left.mpr
      intro y hy hz
      rcases mem_union.mp hz with k | j
      · exact (mem_union.mp hy).elim (mem_sdiff.mp k).2
          (fun i => disjoint_left.mp b.disj (mem_sdiff.mp k).1 (mem_sdiff.mp (iw i)).1)
      exact (mem_union.mp hy).elim (mem_sdiff.mp (mem_sdiff.mp j).1).2 (mem_sdiff.mp j).2
    · intro y hy
      have ht := (mem_filter.mp hy).2
      rw [Finset.symmDiff_def] at ht
      exact ⟨(card_le_card subset_union_left).trans (ht.trans (by omega)),
        (card_le_card subset_union_right).trans (ht.trans (by omega))⟩
    · intro y hy
      exact ⟨(common y hy).trans (Nat.le_add_left _ _),
        (card_le_card (filter_subset_filter _ jy)).trans ((b.sparse y (jy hy)).trans (by omega))⟩
  · exact lt_of_le_of_lt (by omega) hi
  exact lt_of_le_of_lt (by omega) big

lemma Anchored.initial_frame (a : SparseSide V N S d e h u)
    (b : Anchored V N S B Y d e h)
    (few : (Y.filter fun x => u < (B \ nbhdIn V N x).card).card ≤ u) :
    ∃ W I, PivotParts V N (24 * e) W I ∅ ∅ 0 0 (2 * u) ∧
      S.card ≤ (S ∩ I).card + 12 * h + u := by
  let T := Y.filter fun x => u < (B \ nbhdIn V N x).card
  let W := B ∪ T
  let I := Y \ T
  have ty : T ⊆ Y := filter_subset _ _
  have vi : I ⊆ Y := sdiff_subset
  have cover : W ∪ I = V := by
    rw [← b.cover, show W = B ∪ T from rfl, union_assoc, union_sdiff_of_subset ty]
  have loss : S ⊆ (S ∩ I) ∪ (S ∩ B) ∪ T := by
    intro x hx
    have := a.sub hx
    rw [← b.cover] at this
    simp only [I, mem_union, mem_inter, mem_sdiff] at this ⊢
    tauto
  refine ⟨W, I, ?_, (card_le_card loss).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left b.loss _)) few))⟩
  have dis : Disjoint W I := disjoint_union_left.mpr
    ⟨b.disj.mono_right vi, disjoint_left.mpr fun _ t i => (mem_sdiff.mp i).2 t⟩
  refine ⟨by simpa using cover, dis, by simp, by simp, fun _ _ => Nat.zero_le _,
    by simp, ?_, by simp⟩
  intro x hx
  have miss : (B \ nbhdIn V N x).card ≤ u :=
    le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨vi hx, h⟩)
  constructor
  · have cut : W \ nbhdIn V N x ⊆ (B \ nbhdIn V N x) ∪ T := by
      intro z hz
      simp only [W, mem_sdiff, mem_union] at hz ⊢
      tauto
    exact (card_le_card cut).trans ((card_union_le _ _).trans
      ((Nat.add_le_add miss few).trans (by omega)))
  have sub : nbhdIn V N x \ W ⊆ nbhdIn Y N x := by
    intro z hz
    obtain ⟨hn, hw⟩ := mem_sdiff.mp hz
    obtain ⟨vz, nz⟩ := mem_filter.mp hn
    rw [← b.cover] at vz
    exact mem_filter.mpr ⟨(mem_union.mp vz).resolve_left fun t => hw (mem_union_left _ t), nz⟩
  exact (card_le_card sub).trans ((b.sparse _ (vi hx)).trans (by omega))

end TripleSums
