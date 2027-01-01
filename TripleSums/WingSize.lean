/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.LongSums

/-!
We compare the volumes on the two sides of the rectangle and bound the size of the second wing.
(Section 7 of the paper.)
-/

@[expose] public section
namespace TripleSums
open Filter Finset Real
open scoped Pointwise
variable {n d h f c q : ℕ} {s ε : ℝ}
variable {H : Type} [AddCommGroup H] [Finite H] [DecidableEq H]
variable {A V E S U I W X D : Finset H} {B : MatchingBalls V E 1 d}
variable {l : ℕ}
lemma radix_rates : Real.log 3 < 1.1 ∧ 2.24 < Real.sqrt 2 * Real.log 5 := by
  constructor
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.1) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have h : (1.4 : ℝ) < Real.sqrt 2 := by norm_num [Real.lt_sqrt]
  exact lt_of_eq_of_lt (by norm_num : (2.24 : ℝ) = 1.4 * 1.6)
    (mul_lt_mul_of_pos_of_nonneg' h log5_gt_16'.le (by norm_num) (by norm_num))

lemma slow_rules_impossible (hs : 0 < s) (he : ε ≤ 0.001) {a : ℕ}
    (h : Real.sqrt 2 * Real.log 5 * s ≤ a * Real.log 3 + 5 * (ε * s)) :
    2.01 * s < (a : ℝ) := by
  linarith only [h, mul_le_mul_of_nonneg_right he hs.le,
    mul_lt_mul_of_pos_right radix_rates.2 hs,
    mul_le_mul_of_nonneg_left radix_rates.1.le (Nat.cast_nonneg (α := ℝ) a), hs]

omit [Finite H] in
lemma missing_scale (hw : I.card ≤ 10 ^ 9 * n) (hh : 1 ≤ h)
    (he : 4 ≤ n / h) (hl : 10 ^ 11 * h * h * l ≤ n)
    (hd : ∀ t ∈ I, U.card ≤ (occupied A E U t).card + l) :
    l ≤ n / h / 2 ∧
    h * (U.filter fun a => (occupied A E I a).card + n / h / 2 < I.card).card ≤ n := by
  let m := n / h / 2
  have hm : 0 < m := by unfold m; omega
  have hh_le : 10 ^ 9 * h * l ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * h by positivity)
    calc
      4 * h * (10 ^ 9 * h * l) = (4 * 10 ^ 9) * h * h * l := by ring
      _ ≤ 10 ^ 11 * h * h * l := by gcongr; norm_num
      _ ≤ n := hl
      _ ≤ h * (n / h + 1) := (Nat.lt_mul_div_succ n hh).le
      _ ≤ h * (4 * m) := Nat.mul_le_mul_left _ (by unfold m; omega)
      _ = 4 * h * m := by ring
  refine ⟨(Nat.le_mul_of_pos_left _ (by positivity : 0 < 10 ^ 9 * h)).trans hh_le, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left h (few_missing (m := m) hd)).trans
  calc
    h * (I.card * l) ≤ h * (10 ^ 9 * n * l) := by gcongr
    _ = n * (10 ^ 9 * h * l) := by ring
    _ ≤ n * m := Nat.mul_le_mul_left _ hh_le

lemma Tests.neighbours (m : Tests A V E S n d h B) {a : H} (ht : X ⊆ I)
    (he : 2 * (7 * (14 * d ^ 7 + 1) ^ 6 + 1) ≤ n / h)
    (hd : I.card ≤ (occupied A E I a).card + n / h / 2)
    (hx : n / h ≤ X.card) :
    ∃ T ⊆ X, 7 * (14 * d ^ 7 + 1) ^ 6 < T.card ∧
      ∀ t ∈ T, ∃ z ∈ A, a + t - z ∈ ballOn E 1 := by
  refine ⟨occupied A E X a, filter_subset _ _, ?_,
    fun t ht => m.occupied_iff.mp (mem_filter.mp ht).2⟩
  have := degree_after_deletion (A := A) (B := E) ht a
  omega

lemma Volumes.large_left (b : Volumes V B.P₃ n d h f c q s ε) (m : Tests A V E S n d h B)
    (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 0.001) (ha : A.Nonempty)
    (hp : Real.sqrt 2 * Real.log 5 * s < Real.log ((Nat.card H).minFac : ℝ))
    (hc : A ⊆ W + V + E) :
    5 * n < h * W.card := by
  by_contra! hsmall
  have h' := (log_ball (Subset.rfl : W ⊆ W) (Nat.mul_le_mul_right n
    (rule_length (h := h) f).2.1)).trans (b.roots W (by norm_num; omega))
  have hw := b.lower hs he ha m.uniform hp m.zero (m.lift hc)
  linarith only [h', hw, mul_le_mul_of_nonneg_right he' hs.le,
    mul_lt_mul_of_pos_right radix_rates.2 hs, hs]

/-- At most five times the packing threshold can lie off the first summand, provided the
projected degree budget bounds one of the two candidate costs for the trichotomy. -/
lemma Volumes.wing (b : Volumes V B.P₃ n d h f c q s ε) (m : Tests A V E S n d h B)
    (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 0.001) (ha : A.Nonempty)
    (hp : Real.sqrt 2 * Real.log 5 * s < Real.log ((Nat.card H).minFac : ℝ))
    (hc : A ⊆ U + V + E) (hu : U ⊆ V)
    (hsize : 2 * (U.card : ℝ) ≤ 2.01 * s ∨ (V.card : ℝ) ≤ 2.01 * s)
    (hb : h * (V \ S).card ≤ 2 * n)
    (hex : 2 * (7 * (14 * d ^ 7 + 1) ^ 6 + 1) ≤ n / h)
    (hl : 10 ^ 11 * h * h * l ≤ n)
    (hd : ∀ t ∈ V \ U, U.card ≤ (occupied A E U t).card + l) :
    h * (V \ U).card ≤ 5 * n := by
  let W := U ∪ (V \ S)
  let I := V \ W
  have hwv : W ⊆ V := union_subset hu sdiff_subset
  have hiv : I ⊆ V := sdiff_subset
  have hiu : I ⊆ V \ U := sdiff_subset_sdiff Subset.rfl subset_union_left
  have his : I ⊆ S := by
    intro a ha
    obtain ⟨ha, h⟩ := mem_sdiff.mp ha
    by_contra hn
    exact h (mem_union_right _ (mem_sdiff.mpr ⟨ha, hn⟩))
  have hc' : A ⊆ W + V + E :=
    hc.trans (add_subset_add_right (add_subset_add_right subset_union_left))
  have hh := m.depth
  have hdiv := Nat.div_mul_le_self n h
  have hconst_le : 4 ≤ n / h := by
    have : 1 ≤ (14 * d ^ 7 + 1) ^ 6 := Nat.one_le_pow _ _ (by omega)
    omega
  by_cases hib : I.card < 3 * (n / h)
  · have hm : V \ U ⊆ I ∪ (V \ S) := by
      intro x hx
      obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
      by_cases hb : x ∈ V \ S
      · exact mem_union_right _ hb
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx, fun e => (mem_union.mp e).elim hn hb⟩)
    have hh' := Nat.mul_le_mul_left h ((card_le_card hm).trans (card_union_le _ _))
    have hh'' := Nat.mul_le_mul_left h hib.le
    rw [mul_add] at hh'
    rw [mul_left_comm, mul_comm h (n / h)] at hh''
    omega
  let M := U.filter fun a => (occupied A E I a).card + n / h / 2 < I.card
  let D := (V \ S) ∪ M
  let X := W \ D
  have hmi : M ⊆ U := filter_subset _ _
  obtain ⟨hfst, hsnd⟩ := missing_scale ((card_le_card hiv).trans b.width) hh hconst_le hl
    (fun t ht => hd t (hiu ht))
  change h * M.card ≤ n at hsnd
  have hD : h * D.card ≤ 3 * n := by
    have h' := Nat.mul_le_mul_left h (card_union_le (V \ S) M)
    rw [mul_add] at h'
    unfold D
    omega
  have hdw : D ⊆ W := union_subset subset_union_right (hmi.trans subset_union_left)
  have hwd : W = X ∪ D := (sdiff_union_of_subset hdw).symm
  have hx : X ⊆ U := by
    intro x hx
    obtain ⟨hx, h⟩ := mem_sdiff.mp hx
    exact (mem_union.mp hx).resolve_right (fun ha => h (mem_union_left _ ha))
  have hxs : X ⊆ S := by
    intro a ha
    by_contra hn
    exact (mem_sdiff.mp ha).2 (mem_union_left _ (mem_sdiff.mpr ⟨hu (hx ha), hn⟩))
  have hxb : n / h ≤ X.card := by
    have h' := b.large_left m hs he he' ha hp hc'
    have h'' := Nat.mul_le_mul_left h ((congrArg card hwd).le.trans (card_union_le X D))
    rw [mul_add] at h''
    exact Nat.le_of_mul_le_mul_right (by rw [mul_comm X.card]; omega) hh
  have left : ∀ w ∈ X, ∀ Y ⊆ I, n / h ≤ Y.card →
      ∃ T ⊆ Y, 7 * (14 * d ^ 7 + 1) ^ 6 < T.card ∧
        ∀ t ∈ T, ∃ a ∈ A, w + t - a ∈ ballOn E 1 := by
    intro w hw Y hY hsize
    apply m.neighbours hY hex _ hsize
    exact le_of_not_gt fun e => (mem_sdiff.mp hw).2
      (mem_union_right _ (mem_filter.mpr ⟨hx hw, e⟩))
  have right : ∀ t ∈ I, ∃ T ⊆ X, 7 * (14 * d ^ 7 + 1) ^ 6 < T.card ∧
      ∀ w ∈ T, ∃ a ∈ A, w + t - a ∈ ballOn E 1 := by
    intro t ht
    obtain ⟨T, hT, hb, ho⟩ := m.neighbours (a := t) hx hex
      ((hd t (hiu ht)).trans (Nat.add_le_add_left hfst _)) hxb
    exact ⟨T, hT, hb, fun w hw => by rw [add_comm w]; exact ho w hw⟩
  have hvw : V = W ∪ I := (union_sdiff_of_subset hwv).symm
  have hz : (0 : H) ∈ D :=
    mem_union_left _ (mem_sdiff.mpr ⟨m.zero, m.nonzero⟩)
  have hr : 10 * B.r₁₃ ≤ 10000 * 90 ^ h * B.r₃ :=
    (matchingBalls_subset B).2.2.2.2.1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨W', R, k, hw, hv, hr, hz, hx', hR, hlo, hup, links, hcost⟩ :=
    trichotomy_with_missing_edges m.pos hh m.uniform m.prime hz hwd hvw m.iso m.nonzero
      hxs his (disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2)
      (disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2) (m.orient hc') left right
      m.dom m.logp B m.far hr (le_of_not_gt hib)
  have hr' : h * R.card ≤ 10 * n := by
    have := Nat.mul_le_mul_left h hR
    rw [mul_add, mul_left_comm h, mul_comm h (n / h)] at this
    omega
  rw [← hx'] at links
  have hvol := b.normalize m hv hr hz (hx'.subset.trans hxs) hr' hlo hup links
  have hlow := b.lower hs he ha m.uniform hp m.zero
    (m.lift (hc'.trans (add_subset_add_right (add_subset_add_right hw))))
  rw [hx'] at hvol
  have hbig := slow_rules_impossible (a := X.card + min X.card I.card) hs he' (by
    linarith only [hlow, hvol, hcost])
  have hU := card_le_card hx
  have hW : X.card ≤ W.card := card_le_card sdiff_subset
  have heq : I.card + W.card = V.card := card_sdiff_add_card_eq_card hwv
  rcases hsize with hsize | hsize
  · have hh' : ((X.card + min X.card I.card : ℕ) : ℝ) ≤ 2 * (U.card : ℝ) := by
      exact_mod_cast (by omega : X.card + min X.card I.card ≤ 2 * U.card)
    exact (hbig.not_ge (hh'.trans hsize)).elim
  have hh' : X.card + min X.card I.card ≤ V.card := by omega
  exact (hbig.not_ge ((Nat.cast_le.mpr hh').trans hsize)).elim

end TripleSums
