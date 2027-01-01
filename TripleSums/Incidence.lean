/-
Copyright (c) 2027 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Selection
import all TripleSums.CostGraph

/-!
We apply the selection estimate to the second side of the graph and count incidences to obtain
the final contradiction. (Section 11 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {α : Type*} [DecidableEq α]
    {V B S T R Y W I K J : Finset α} {N : α → α → Prop} [DecidableRel N]
    {d e u v : ℕ} {g r s θ : ℝ}

variable {h : ℕ}

/-- A long alphabet and a wide pair of cores are both necessary for two full rectangles with
large wings. -/
def WidthTests (V W K : Finset α) (s : ℝ) : Prop :=
  3.28 * s < V.card ∧ 0.925 * s < (W.card : ℝ) + K.card

/-- The incidence estimates and the three consequences of the price tests needed in the last
graph argument. All degrees count loops once. -/
structure CostGraph (V : Finset α) (N : α → α → Prop) [DecidableRel N]
    (d e h u : ℕ) (s : ℝ) : Prop where
  symm : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x
  three : ThreeWay V N d
  pos : 1 ≤ h
  tiny : 2 * d ≤ e
  trim : 4 * d * V.card ≤ e * h
  small : 4 * e ≤ h
  gap : 200000 * h ≤ u
  scale : 1000000 ≤ s
  few : (u : ℝ) ≤ 0.000001 * s
  low : (u : ℝ) * V.card ≤ 0.000001 * s ^ 2
  budget : 200000 * (h : ℝ) * V.card ^ 2 ≤ (u : ℝ) ^ 3
  minimum : ∀ x ∈ V, 400 * u < (nbhdIn V N x).card
  size : 2.069 * s < V.card
  cost : (incidences N V V : ℝ) ≤ 2.000001 * s ^ 2
  single : ∀ W I, PivotParts V N (24 * e) W I ∅ ∅ 0 0 (2 * u) →
    300 * u < W.card → 300 * u < I.card → 1.019 * s < W.card
  pair : ∀ W I K J, PivotParts V N (24 * e) W I K J 0 0 (20 * h) →
    20000 * h < W.card → 20000 * h < I.card → 20000 * h < K.card → 20000 * h < J.card →
    (W.card : ℝ) + K.card ≤ 3.1 * s → WidthTests V W K s
  pivot : ∀ W I K J, PivotParts V N (2 * d) W I K J 0 →
    20000 * h < W.card → 49000 * h ≤ I.card → 10 * h < K.card →
    (W.card : ℝ) + K.card ≤ 3.1 * s →
    WidthTests V W K s ∨ (J.card ≤ 10 * h ∧
      3.27 * s < (V.card : ℝ) + 0.59 * (K.card + (J.card : ℝ)) ∧
      0.99 * s < (W.card : ℝ) + K.card)

/-- Conditions on the complement of the sparse set for either application. -/
structure SelectedSide (V : Finset α) (N : α → α → Prop) [DecidableRel N]
    (S : Finset α) (e : ℕ) (s : ℝ) : Prop where
  sub : S ⊆ V
  large : 0.05 * s ≤ S.card
  sparse : ∀ x ∈ S, (nbhdIn S N x).card ≤ 2 * e
  width : (V.card : ℝ) - S.card ≤ 2.002 * s
  long : 3.28 * s < V.card → (V.card : ℝ) - S.card ≤ 0.92 * s
  degree : (V.card : ℝ) ≤ 2.16 * s ∨
    ∀ x ∈ S, (V.card : ℝ) - S.card ≤ 2 * (nbhdIn V N x).card + 0.001 * s

lemma far_clique {w k i j n : ℝ} (hs : 0 < s)
    (hw : 0 ≤ w) (hi : 0 ≤ i) (hj : 0 ≤ j) (hn : n = w + i + (k + j))
    (wide : 0.99 * s < w + k) (cost : 2 * w * i + (k + j) ^ 2 ≤ 2.001 * s ^ 2)
    (width : w + k + j ≤ 2.01 * s) (size : 3.27 * s < n + 0.59 * (k + j))
    (deg : n ≤ 2.16 * s ∨ k + j ≤ w + 0.002 * s) : False := by
  rcases deg with low | low
  · have big : 1.42 * s < k + j := by linarith
    linarith only [cost, sq_pos_of_pos hs, mul_nonneg hw hi, mul_nonneg
      (sub_nonneg.mpr big.le) (show 0 ≤ k + j + 1.42 * s by linarith)]
  have left : 0.45 * s ≤ w := by linarith
  by_cases right : w ≤ 1.1 * s
  · have cross := mul_nonneg (sub_nonneg.mpr low)
      (show 0 ≤ 2.18 * w - (k + j) - 0.002 * s by linarith)
    linarith only [cost, cross, mul_lt_mul_of_pos_left size (show 0 < w by linarith),
      congrArg (fun n => w * n) hn,
      mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr right),
      mul_nonneg hs.le (sub_nonneg.mpr left), sq_nonneg s]
  have big : 1.26 * s < i + 0.59 * (k + j) := by linarith
  linarith only [cost, mul_nonneg (sub_nonneg.mpr (le_of_not_ge right)) hi,
    mul_lt_mul_of_pos_left big hs, sq_nonneg (k + j - 0.649 * s), sq_nonneg s]

lemma PivotParts.clique_width (b : PivotParts V N d W I K J 0)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x) :
    2 * W.card * I.card + (K.card + J.card) ^ 2 ≤
      incidences N V V + (2 * d + J.card) * V.card := by
  have hv : I ⊆ V := by rw [← b.cover]; exact subset_union_right.trans subset_union_left
  have hw : W ⊆ V := by rw [← b.cover]; exact subset_union_left.trans subset_union_left
  have hr : K ∪ J ⊆ V := by rw [← b.cover]; exact subset_union_right
  have cnt := card_le_card hr
  rw [card_union_of_disjoint b.second] at cnt
  have hi : W.card * I.card ≤ incidences N I W + d * I.card := by
    rw [mul_comm W.card, mul_comm d, ← smul_eq_mul, ← smul_eq_mul, ← sum_const,
      ← sum_const, incidences, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have sub : W ⊆ nbhdIn W N x ∪ (W \ nbhdIn V N x) := by
      intro y hy
      simp only [mem_union, nbhdIn, mem_filter, mem_sdiff]
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (b.wing₁ x hx).1 _))
  have i' : incidences N I W ≤ incidences N I V :=
    sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ hw)
  have w' : incidences N I W ≤ incidences N W V := by
    rw [incidences_comm hsym hv hw]
    exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ hv)
  have k' : K.card * (K ∪ J).card ≤ incidences N (K ∪ J) V :=
    le_incidences_of_min_degree fun _ hx =>
      (b.internal _ hx).trans (card_le_card (filter_subset_filter _ hr))
  rw [card_union_of_disjoint b.second] at k'
  have eq : incidences N W V + incidences N I V + incidences N (K ∪ J) V = incidences N V V := by
    rw [← incidences_union_left b.first, ← incidences_union_left b.cross, b.cover]
  linarith only [hi, i', w', k', eq, Nat.mul_le_mul_left J.card cnt,
    Nat.mul_le_mul_left d (card_le_card hv)]

lemma CostGraph.close_clique (a : CostGraph V N d e h u s)
    (t : SelectedSide V N S e s) {p : α} (hp : p ∈ S) (hw : W = nbhdIn V N p)
    (b : PivotParts V N (2 * d) W I K J 0)
    (bound : (W.card : ℝ) + K.card + S.card ≤ V.card + (u : ℝ))
    (few : J.card ≤ 10 * h)
    (long : 3.27 * s < (V.card : ℝ) + 0.59 * (K.card + (J.card : ℝ)))
    (wide : 0.99 * s < (W.card : ℝ) + K.card) : False := by
  have hs := a.scale
  have gap := a.gap
  have small := a.small
  have tiny := a.tiny
  have j : (J.card : ℝ) ≤ u := by exact_mod_cast (show J.card ≤ u by omega)
  have vn : V.card = W.card + I.card + (K.card + J.card) := by
    rw [← b.cover, card_union_of_disjoint b.cross, card_union_of_disjoint b.first,
      card_union_of_disjoint b.second]
  have cost := (b.clique_width a.symm).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right V.card (show 2 * (2 * d) + J.card ≤ u by omega)) _)
  have cost' : 2 * (W.card : ℝ) * I.card + (K.card + (J.card : ℝ)) ^ 2 ≤
      incidences N V V + (u : ℝ) * V.card := by exact_mod_cast cost
  refine far_clique (w := W.card) (k := K.card) (i := I.card) (j := J.card)
    (by linarith only [hs]) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast vn) wide ?_ ?_ long ?_
  · linarith only [cost', a.low, a.cost, sq_nonneg s]
  · linarith only [a.few, hs, t.width, j, bound]
  rcases t.degree with h | h
  · exact Or.inl h
  have deg := h p hp
  rw [← hw] at deg
  exact Or.inr (by linarith only [deg, bound, j, a.few, hs])

/-- Either use of the selection argument must end in a single rectangle. -/
theorem CostGraph.graph_selection (a : CostGraph V N d e h u s)
    (t : SelectedSide V N S e s) :
    ∃ B Y, PivotParts V N (24 * e) B Y ∅ ∅ 0 0 (2 * u) ∧
      S.card ≤ (S ∩ Y).card + 12 * h + u ∧ 1.019 * s < B.card := by
  have hs := a.scale
  have gap := a.gap
  have small := a.small
  have pos := a.pos
  have lg : 200000 * h ≤ S.card := gap.trans (by
    exact_mod_cast (show (u : ℝ) ≤ S.card by linarith only [a.few, hs, t.large]))
  have side : SparseSide V N S d e h u :=
    ⟨a.symm, a.three, t.sub, lg, t.sparse, pos, a.tiny, a.trim, small, gap, a.budget⟩
  have width {W K : Finset α} (bound : (W.card : ℝ) + K.card + S.card ≤ V.card + (u : ℝ)) :
      (W.card : ℝ) + K.card ≤ 3.1 * s ∧ ¬ WidthTests V W K s := by
    refine ⟨by linarith only [bound, t.width, a.few, hs], ?_⟩
    rintro ⟨l, w⟩
    linarith only [bound, t.long l, a.few, w, hs]
  rcases side.pivot_fork with ⟨B, Y, b⟩ | ⟨p, hp, W, I, K, J, hw, b, hi, hk, size⟩
  · by_cases few : (Y.filter fun x => u < (B \ nbhdIn V N x).card).card ≤ u
    · obtain ⟨W, I, p, keep⟩ := b.initial_frame side few
      have lost : S.card ≤ I.card + 2 * u := keep.trans (by
        have : (S ∩ I).card ≤ I.card := card_le_card inter_subset_right
        omega)
      have loss : (S.card : ℝ) ≤ I.card + 2 * (u : ℝ) := by exact_mod_cast lost
      have big : 300 * u < I.card := by
        exact_mod_cast (show 300 * (u : ℝ) < I.card by linarith only [loss, a.few, t.large, hs])
      obtain ⟨x, hx⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) big)
      have xv : x ∈ V := by rw [← p.cover]; exact mem_union_left _ (mem_union_right _ hx)
      have cut : nbhdIn V N x ⊆ W ∪ (nbhdIn V N x \ W) := by
        intro y hy
        simp only [mem_union, mem_sdiff]
        tauto
      have le := (a.minimum x xv).trans_le ((card_le_card cut).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left (p.wing₁ x hx).2 _)))
      exact ⟨W, I, p, keep, a.single W I p (by omega) big⟩
    obtain ⟨x, hx, big, hi⟩ := b.many_omissions side (lt_of_not_ge few)
    obtain ⟨I, K, J, p, size, hi, hk, hj⟩ := b.split_pair side hx big hi
    have xv : x ∈ V := by rw [← b.cover]; exact mem_union_right _ hx
    have hmin := a.minimum x xv
    have size' := size.trans (Nat.add_le_add_left (show 13 * h ≤ u by omega) _)
    obtain ⟨w, no⟩ := width (W := nbhdIn V N x) (K := K) (by exact_mod_cast size')
    exact (no (a.pair _ _ _ _ p (by omega) hi hk hj w)).elim
  have hmin := a.minimum p (t.sub hp)
  rw [← hw] at hmin
  have bound : (W.card : ℝ) + K.card + S.card ≤ V.card + (u : ℝ) := by
    exact_mod_cast size.trans (Nat.add_le_add_left (show h ≤ u by omega) _)
  obtain ⟨w, no⟩ := width bound
  obtain ⟨few, long, wide⟩ := (a.pivot _ _ _ _ b (by omega) hi hk w).resolve_left no
  exact (a.close_clique t hp hw b bound few long wide).elim

lemma CostGraph.initial_side (a : CostGraph V N d e h u s)
    (p : PivotParts V N d W I K J) (hi : I.card ≤ 10 * h) :
    SelectedSide V N J e s := by
  have hs := a.scale
  have tiny := a.tiny
  have small := a.small
  have gap := a.gap
  have hv : V.card = W.card + I.card + (K.card + J.card) := by
    rw [← p.cover, card_union_of_disjoint p.cross, card_union_of_disjoint p.first,
      card_union_of_disjoint p.second]
  have ve : (V.card : ℝ) = W.card + (I.card : ℝ) + (K.card + (J.card :
    ℝ)) := by exact_mod_cast hv
  have i : (I.card : ℝ) ≤ u := by exact_mod_cast (show I.card ≤ u by omega)
  obtain ⟨core, _, both⟩ := p.degree_inequalities a.symm
  have short : (W.card : ℝ) + K.card ≤ 2.001 * s := by
    have c : (W.card : ℝ) ^ 2 + (K.card : ℝ) ^ 2 ≤ incidences N V V := by
      exact_mod_cast (show W.card ^ 2 + K.card ^ 2 ≤ incidences N V V from
        (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans core))
    by_contra! large
    linarith only [c, a.cost, sq_nonneg ((W.card : ℝ) - K.card),
      mul_pos (sub_pos.mpr large)
        (show 0 < (W.card : ℝ) + K.card + 2.001 * s by linarith only [large, hs])]
  refine ⟨by rw [← p.cover]; exact subset_union_right.trans subset_union_right,
    by linarith only [ve, i, short, a.size, a.few, hs],
    fun _ hx => (p.wing₂ _ hx).2.trans (by omega),
    by linarith only [ve, i, short, a.few, hs], ?_, Or.inr ?_⟩
  · intro l
    have extra : d * (2 * I.card + J.card) ≤ u * V.card := by
      apply le_trans (Nat.mul_le_mul_left d (show 2 * I.card + J.card ≤ 2 * V.card by omega))
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have b : (W.card + (K.card : ℝ)) * J.card ≤ incidences N V V + (u : ℝ) * V.card := by
      have ww := Nat.mul_le_mul_right J.card (le_max_left W.card K.card)
      have kk := Nat.mul_le_mul_right J.card (le_max_right W.card K.card)
      change 2 * _ ≤ incidences N V V + _ at both
      exact_mod_cast (show (W.card + K.card) * J.card ≤ incidences N V V + u * V.card by
        rw [add_mul]; omega)
    by_contra! large
    have lo : 0.919 * s ≤ (W.card : ℝ) + K.card := by linarith only [ve, large, i, a.few, hs]
    have high : 3.279 * s < W.card + (K.card : ℝ) + J.card :=
      by linarith only [l, ve, i, a.few, hs]
    linarith only [b, a.cost, a.low, sq_nonneg s,
      mul_lt_mul_of_pos_left high (show 0 < (W.card : ℝ) + K.card by linarith),
      mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr short),
      mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr lo)]
  intro x hx
  have rv : K ∪ J ⊆ V := by rw [← p.cover]; exact subset_union_right
  have xr := mem_union_right K hx
  have w := p.degree _ (rv xr)
  have k : K.card ≤ (nbhdIn V N x).card :=
    (p.internal x xr).trans (card_le_card (filter_subset_filter _ rv))
  linarith only [ve, i, a.few, hs, (Nat.cast_le (α := ℝ)).mpr w, (Nat.cast_le (α := ℝ)).mpr k]

omit [DecidableEq α] in
/-- Enlarging either set of vertices can only increase the incidence count. -/
lemma incidences_mono (hS : S ⊆ B) (hT : T ⊆ Y) :
    incidences N S T ≤ incidences N B Y := by
  unfold incidences
  exact (sum_le_sum (s := S) fun x _ => card_le_card (filter_subset_filter (N x) hT)).trans
    (sum_le_sum_of_subset hS)

lemma PivotParts.cost_rows {a b : ℕ} (p : PivotParts V N d W I K J a b e)
    (hT : T ⊆ I) (hB : B ⊆ W) :
    B.card * T.card ≤ incidences N T B + (d + e) * T.card := by
  rw [mul_comm B.card, mul_comm (d + e), ← smul_eq_mul, ← smul_eq_mul, ← sum_const,
    ← sum_const, incidences, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have sub : B ⊆ nbhdIn B N x ∪ (W \ nbhdIn V N x) := by
    intro y hy
    have := hB hy
    simp only [mem_union, mem_sdiff, nbhdIn, mem_filter]
    tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (p.wing₁ x (hT hx)).1 _))

lemma PivotParts.degree_payment (p : PivotParts V N d W I K J) (ht : T ⊆ J) :
    W.card ^ 2 + K.card ^ 2 + incidences N T V ≤ incidences N V V := by
  have hw : W ⊆ V := by rw [← p.cover]; exact subset_union_left.trans subset_union_left
  have hr : K ∪ J ⊆ V := by rw [← p.cover]; exact subset_union_right
  have w : W.card * W.card ≤ incidences N W V :=
    le_incidences_of_min_degree fun _ hx => p.degree _ (hw hx)
  have k : K.card * K.card ≤ incidences N K V := le_incidences_of_min_degree fun _ hx =>
    (p.internal _ (mem_union_left _ hx)).trans (card_le_card (filter_subset_filter _ hr))
  rw [sq, sq]
  have eq : incidences N W V + incidences N I V + (incidences N K V + incidences N J V) =
      incidences N V V := by
    rw [← incidences_union_left p.first, ← incidences_union_left p.second,
      ← incidences_union_left p.cross, p.cover]
  have t := incidences_mono (N := N) ht (Subset.rfl (s := V))
  omega

lemma PivotParts.cut_cost (p : PivotParts V N d B Y ∅ ∅ 0 0 e)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x) :
    2 * B.card * Y.card + incidences N B B ≤ incidences N V V + 2 * (d + e) * Y.card := by
  have vv : B ∪ Y = V := by simpa using p.cover
  have bv : B ⊆ V := by rw [← vv]; exact subset_union_left
  have yv : Y ⊆ V := by rw [← vv]; exact subset_union_right
  have eq : incidences N V V = incidences N B B + incidences N B Y + incidences N Y V := by
    rw [← incidences_union_right p.first, vv, ← incidences_union_left p.first, vv]
  rw [incidences_comm hsym bv yv] at eq
  have cut := p.cost_rows Subset.rfl Subset.rfl
  have le := incidences_mono (N := N) (Subset.rfl (s := Y)) bv
  linarith only [cut, eq, le]

lemma CostGraph.first_cost (a : CostGraph V N d e h u s)
    (p : PivotParts V N d W I K J) (hi : I.card ≤ 10 * h)
    (b : PivotParts V N (24 * e) B Y ∅ ∅ 0 0 (2 * u))
    (keep : J.card ≤ (J ∩ Y).card + 12 * h + u) :
    (B.card : ℝ) ^ 2 + 2 * (B.card : ℝ) * Y.card ≤ 4.002 * s ^ 2 ∧
      2 * (B.card : ℝ) * Y.card + incidences N B B ≤ 2.001 * s ^ 2 := by
  have small := a.small
  have gap := a.gap
  have vv : B ∪ Y = V := by simpa using b.cover
  have ve : V.card = B.card + Y.card := by rw [← vv, card_union_of_disjoint b.first]
  have err : 24 * e + 2 * u ≤ 3 * u := by omega
  constructor
  · let T := J ∩ Y
    have vt : T.card ≤ V.card := (card_le_card inter_subset_right).trans (by omega)
    have cnt : V.card = W.card + I.card + (K.card + J.card) := by
      rw [← p.cover, card_union_of_disjoint p.cross, card_union_of_disjoint p.first,
        card_union_of_disjoint p.second]
    have rows := b.cost_rows (show T ⊆ Y from inter_subset_right) Subset.rfl
    have cost := p.degree_payment (show T ⊆ J from inter_subset_left)
    have bv : B ⊆ V := by rw [← vv]; exact subset_union_left
    have sub := incidences_mono (N := N) (Subset.rfl (s := T)) bv
    have diff : V.card ≤ W.card + K.card + T.card + 3 * u := by unfold T; omega
    have total : (W.card : ℝ) ^ 2 + (K.card : ℝ) ^ 2 + (B.card : ℝ) * V.card ≤
        incidences N V V + (B.card : ℝ) * W.card + (B.card : ℝ) * K.card +
          6 * (u : ℝ) * V.card := by
      exact_mod_cast (show W.card ^ 2 + K.card ^ 2 + B.card * V.card ≤
        incidences N V V + B.card * W.card + B.card * K.card + 6 * u * V.card by
        linarith only [rows, cost, sub, Nat.mul_le_mul err vt, Nat.mul_le_mul_left B.card diff,
          Nat.mul_le_mul_left (3 * u) (card_le_card bv)])
    rw [ve, Nat.cast_add] at total
    have low := a.low
    rw [ve, Nat.cast_add] at low
    linarith only [total, low, a.cost, sq_nonneg s, sq_nonneg ((W.card : ℝ) - K.card),
      sq_nonneg ((B.card : ℝ) - W.card - K.card)]
  have cut := b.cut_cost a.symm
  have c : 2 * (B.card : ℝ) * Y.card + incidences N B B ≤
      incidences N V V + 2 * (3 * (u : ℝ)) * V.card := by
    exact_mod_cast cut.trans (Nat.add_le_add_left (Nat.mul_le_mul
      (Nat.mul_le_mul_left 2 err) (show Y.card ≤ V.card by omega)) _)
  linarith only [c, a.low, a.cost, sq_nonneg s]

lemma window_bounds {b y z : ℝ} (hs : 0 < s) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (big : 1.019 * s < b) (size : 2.069 * s < b + y)
    (total : b ^ 2 + 2 * b * y ≤ 4.002 * s ^ 2)
    (cut : 2 * b * y + z ≤ 2.001 * s ^ 2) :
    b + y ≤ 2.16 * s ∧
    ((y ≤ 0.65 * s ∧ 1.419 * s ≤ b ∧ z ≤ 0.38 * s ^ 2) ∨
     (y ≤ 0.78 * s ∧ 1.29 * s ≤ b ∧ z ≤ 0.16 * s ^ 2)) := by
  have bp : 0 < b := by linarith
  have b0 : 1.29 * s ≤ b := by
    by_contra! h
    linarith only [mul_lt_mul_of_pos_left size bp, cut, hz, sq_nonneg s,
      mul_nonneg (sub_nonneg.mpr big.le) (sub_nonneg.mpr h.le),
      mul_nonneg hs.le (sub_nonneg.mpr h.le)]
  have up : y ≤ 0.78 * s := by
    by_contra! h
    linarith only [cut, hz, mul_le_mul b0 h.le (by positivity) bp.le, sq_pos_of_pos hs]
  have down : 0.527 * s ≤ y := by
    by_contra! h
    linarith only [total, mul_self_lt_mul_self (by positivity) size,
      mul_self_lt_mul_self hy h, sq_nonneg s]
  have bound (a : ℝ) (h : a * s ≤ y) (ha : a ≤ 0.65) :
      z ≤ 2.001 * s ^ 2 - 2 * (2.069 * s - a * s) * (a * s) := by
    have nonneg : 0 ≤ 2.069 * s - y - a * s := by
      linarith only [up, hs, mul_le_mul_of_nonneg_right ha hs.le]
    linarith only [cut, mul_nonneg (sub_nonneg.mpr h) nonneg,
      mul_le_mul_of_nonneg_right size.le hy]
  constructor
  · by_contra! h
    linarith only [total, mul_self_lt_mul_self (by positivity) h, mul_self_le_mul_self hy up,
      sq_nonneg s]
  rcases le_total y (0.65 * s) with h | h
  · exact Or.inl ⟨h, by linarith, by linarith only [bound _ down (by norm_num), sq_nonneg s]⟩
  exact Or.inr ⟨up, b0, by linarith only [bound _ h le_rfl, sq_nonneg s]⟩

lemma PivotParts.inside_cost {L Z : Finset α} (p : PivotParts V N d L Z ∅ ∅ 0 0 e)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, N x y → N y x)
    (hv : B ∪ Y = V) (ht : T ⊆ B) (hz : T ⊆ Z) :
    2 * L.card * T.card ≤ incidences N B B + 2 * (Y.card + (d + e)) * T.card := by
  have all : L ∪ Z = V := by simpa using p.cover
  have lv : L ⊆ V := by rw [← all]; exact subset_union_left
  have bv : B ⊆ V := by rw [← hv]; exact subset_union_left
  have cut : L ⊆ (L ∩ B) ∪ Y := by
    intro x hx
    have := lv hx
    rw [← hv] at this
    simp only [mem_union, mem_inter] at this ⊢
    tauto
  have le := Nat.mul_le_mul_right T.card ((card_le_card cut).trans (card_union_le _ _))
  have low := p.cost_rows hz (show L ∩ B ⊆ L from inter_subset_left)
  have eq := incidences_comm (N := N) (T := L ∩ B) hsym (ht.trans bv) (inter_subset_left.trans lv)
  have sub := incidences_mono (N := N) (union_subset ht
    (show L ∩ B ⊆ B from inter_subset_right))
    (Subset.rfl (s := B))
  have dis := p.first.symm.mono hz (show L ∩ B ⊆ L from inter_subset_left)
  rw [incidences_union_left dis] at sub
  have t := incidences_mono (N := N) (Subset.rfl (s := T))
    (show L ∩ B ⊆ B from inter_subset_right)
  have l := incidences_mono (N := N) (Subset.rfl (s := L ∩ B)) ht
  linarith only [low, le, t, l, sub, eq]

lemma second_cost {b y z w l i : ℝ} (hs : 0 < s)
    (win : (y ≤ 0.65 * s ∧ 1.419 * s ≤ b ∧ z ≤ 0.38 * s ^ 2) ∨
      (y ≤ 0.78 * s ∧ 1.29 * s ≤ b ∧ z ≤ 0.16 * s ^ 2))
    (hcore : w ^ 2 ≤ 2 * z) (keep : b ≤ w + i + 0.001 * s)
    (big : 1.019 * s < l) (cost : 2 * l * i ≤ z + 2 * y * i + 0.001 * s ^ 2) : False := by
  rcases win with ⟨ht, hb, he⟩ | ⟨ht, hb, he⟩
  · have small : w ≤ 0.88 * s := by
      by_contra! h
      linarith only [mul_self_lt_mul_self (by positivity) h, hcore, he, sq_nonneg s]
    have many : 0.537 * s < i := by linarith
    linarith only [cost, he, mul_le_mul_of_nonneg_right ht (show 0 ≤ i by linarith),
      mul_lt_mul_of_pos_right big (show 0 < i by linarith),
      mul_lt_mul_of_pos_left many hs, sq_nonneg s]
  have small : w ≤ 0.57 * s := by
    by_contra! h
    linarith only [mul_self_lt_mul_self (by positivity) h, hcore, he, sq_nonneg s]
  have many : 0.71 * s < i := by linarith
  linarith only [cost, he, mul_le_mul_of_nonneg_right ht (show 0 ≤ i by linarith),
    mul_lt_mul_of_pos_right big (show 0 < i by linarith),
    mul_lt_mul_of_pos_left many hs, sq_nonneg s]

/-- Apply selection to the old second wing, and then to the independent parts inside the core
of the resulting single rectangle. -/
theorem CostGraph.no_small_first_wing (a : CostGraph V N d e h u s)
    (p : PivotParts V N d W I K J) (hi : I.card ≤ 10 * h) : False := by
  obtain ⟨B, Y, b, keep, big⟩ := a.graph_selection (a.initial_side p hi)
  obtain ⟨total, cut⟩ := a.first_cost p hi b keep
  have vv : B ∪ Y = V := by simpa using b.cover
  have bv : B ⊆ V := by rw [← vv]; exact subset_union_left
  have n : (V.card : ℝ) = B.card + (Y.card : ℝ) := by
    rw [← vv, card_union_of_disjoint b.first, Nat.cast_add]
  have hs := a.scale
  have pos : 0 < s := by linarith
  obtain ⟨width, win⟩ := window_bounds pos (by positivity) (by positivity) big
    (n ▸ a.size : 2.069 * s < B.card + (Y.card : ℝ)) total cut
  have symm (x) (hx : x ∈ B) (y) (hy : y ∈ B) := a.symm x (bv hx) y (bv hy)
  obtain ⟨W', I', K', J', r⟩ := (a.three.induce bv).pivots symm
  have tiny := a.tiny
  have small := a.small
  have gap := a.gap
  obtain ⟨T, tj, ht, low⟩ := r.thin_side symm (show d ≤ e by omega)
    ((Nat.mul_le_mul (show 2 * d ≤ 4 * d by omega) (card_le_card bv)).trans a.trim)
  let S := I' ∪ (J' \ T)
  have sv : S ⊆ B := by
    rw [← r.cover]
    exact union_subset (subset_union_right.trans subset_union_left)
      (sdiff_subset.trans (subset_union_right.trans subset_union_right))
  have size : B.card ≤ W'.card + K'.card + S.card + h := by
    have sub : B ⊆ W' ∪ K' ∪ S ∪ T := by
      intro x hx
      rw [← r.cover] at hx
      simp only [S, mem_union, mem_sdiff] at hx ⊢
      tauto
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) ht))
  have core : ((W'.card : ℝ) + K'.card) ^ 2 ≤ 2 * incidences N B B := by
    have cost := (r.degree_inequalities symm).1
    have c : (W'.card : ℝ) ^ 2 + (K'.card : ℝ) ^ 2 ≤ incidences N B B := by
      exact_mod_cast (show W'.card ^ 2 + K'.card ^ 2 ≤ incidences N B B from
        (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans cost))
    linarith only [c, sq_nonneg ((W'.card : ℝ) - K'.card)]
  have large : 0.3 * s ≤ S.card := by
    have z : (incidences N B B : ℝ) ≤ 0.38 * s ^ 2 := by
      rcases win with h | h <;> linarith only [h.2.2, sq_nonneg s]
    have short : (W'.card : ℝ) + K'.card ≤ 0.88 * s := by
      by_contra! l
      linarith only [core, z, mul_self_lt_mul_self (by positivity) l, sq_nonneg s]
    have le : (B.card : ℝ) ≤ W'.card + (K'.card : ℝ) + S.card + (u : ℝ) := by
      exact_mod_cast size.trans (Nat.add_le_add_left (show h ≤ u by omega) _)
    rcases win with h | h <;> linarith only [short, le, h.2.1, a.few, hs]
  have side : SelectedSide V N S e s :=
    ⟨sv.trans bv, by linarith only [large, hs], low, by linarith only [width, n, large, hs],
      by intro l; linarith only [width, n, l, hs], Or.inl (by linarith only [n, width])⟩
  obtain ⟨L, Z, l, keep', big'⟩ := a.graph_selection side
  have count := l.inside_cost a.symm vv (inter_subset_left.trans sv) inter_subset_right
  apply second_cost pos win core _ big' (i := (S ∩ Z).card)
  · have extra : 2 * (24 * e + 2 * u) * (S ∩ Z).card ≤ 6 * u * V.card :=
      Nat.mul_le_mul (by omega) (card_le_card (inter_subset_left.trans (sv.trans bv)))
    have pay : 2 * (L.card : ℝ) * (S ∩ Z).card ≤ incidences N B B +
        2 * (Y.card : ℝ) * (S ∩ Z).card + 6 * (u : ℝ) * V.card := by
      exact_mod_cast (show 2 * L.card * (S ∩ Z).card ≤ incidences N B B +
        2 * Y.card * (S ∩ Z).card + 6 * u * V.card by linarith only [count, extra])
    linarith only [pay, a.low, sq_nonneg s]
  have le : (B.card : ℝ) ≤ W'.card + (K'.card : ℝ) + (S ∩ Z).card + 2 * (u : ℝ) := by
    exact_mod_cast (show B.card ≤ W'.card + K'.card + (S ∩ Z).card + 2 * u by omega)
  linarith only [le, a.few, hs]

end TripleSums
