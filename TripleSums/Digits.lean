/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Balls

/-!
Section 4 counts letters by allowing a range of digits at each letter. We bound the size of the
resulting sumset in terms of the radix and the number of letters.
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

section Core

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A length-preserving substitution step `r • x - (y + b) ∈ ballOn P L` with `b ∈ (r - 1) •
V`. -/
def DigitArrow (V P : Finset G) (r L : ℕ) (x y : G) : Prop :=
  ∃ b ∈ (r - 1) • V, r • x - (y + b) ∈ ballOn P L

/-- Any length-preserving changed multiset rule for `x` produces an `DigitArrow` to some `y ≠
x`. -/
lemma arrow_of_changed_multiset {V P : Finset G} {r L : ℕ} {x : G}
    {w : Multiset G} (hw_card : w.card = r) (hw_sub : ∀ z ∈ w, z ∈ V)
    (hw_ne : w ≠ Multiset.replicate r x)
    (hw_err : r • x - w.sum ∈ ballOn P L) :
    ∃ y ∈ V, y ≠ x ∧ DigitArrow V P r L x y := by
  have hex : ∃ y ∈ w, y ≠ x := by
    by_contra hall
    push Not at hall
    exact hw_ne (Multiset.eq_replicate.mpr ⟨hw_card, hall⟩)
  obtain ⟨y, hyw, hyx⟩ := hex
  obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem hyw
  rw [Multiset.card_cons] at hw_card
  rw [Multiset.sum_cons] at hw_err
  refine ⟨y, hw_sub y (Multiset.mem_cons_self y b), hyx, b.sum, ?_, hw_err⟩
  have hb_card : b.card = r - 1 := by omega
  have hb_sub : ∀ z ∈ b, z ∈ V := fun z hz => hw_sub z (Multiset.mem_cons_of_mem hz)
  rw [← hb_card]
  clear hw_card hw_sub hw_ne hw_err hyw hyx hb_card
  induction b using Multiset.induction_on with
  | empty => simp [Finset.mem_zero]
  | @cons a s ih =>
    rw [Multiset.card_cons, Multiset.sum_cons, succ_nsmul']
    exact Finset.add_mem_add (hb_sub a (Multiset.mem_cons_self a s))
      (ih fun z hz => hb_sub z (Multiset.mem_cons_of_mem hz))

/-- A set is a trap if no arrow leaves it. -/
def Trap (E : G → G → Prop) (U : Finset G) : Prop :=
  ∀ x ∈ U, ∀ y, E x y → y ∈ U

/-- Every element of `n • V` is the sum of an `n`-element multiset of elements of `V`. -/
private lemma multiset_of_mem_multiple {V : Finset G} {n : ℕ} {x : G} (hx : x ∈ n • V) :
    ∃ s : Multiset G, s.card = n ∧ (∀ z ∈ s, z ∈ V) ∧ s.sum = x := by
  obtain ⟨u, hu, rfl⟩ := exists_tuple_of_mem_nsmul hx
  refine ⟨↑(List.ofFn u), by simp, ?_, by simp [List.sum_ofFn]⟩
  intro z hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hz)
  exact hu i

/-- Total weight of a multiset under a vertex weight `w : G → ℕ`. -/
private def mWeight (w : G → ℕ) (s : Multiset G) : ℕ := (s.map w).sum

/-- Normalisation of a multiset under strictly weight-increasing substitution rules. -/
private lemma normal_mixed {V P R : Finset G} {k : G → ℕ} {T L n : ℕ}
    (hk : ∀ x, 1 ≤ k x) (w : G → ℕ) (hw : ∀ x, w x ≤ T)
    (hrule : ∀ x ∈ V, x ∉ R → ∃ y ∈ V, DigitArrow V P (k x) L x y ∧ k x * w x < w y)
    (j : ℕ) (s : Multiset G) (hs : ∀ z ∈ s, z ∈ V) (hc : s.card = n)
    (hbudget : n * T ≤ mWeight w s + j) :
    ∃ u : Multiset G, u.card = n ∧ (∀ z ∈ u, z ∈ V) ∧
      (∀ z, z ∉ R → u.count z < k z) ∧ s.sum - u.sum ∈ ballOn P (j * L) := by
  induction j using Nat.strong_induction_on generalizing s with
  | h j ih =>
    by_cases hdone : ∀ z, z ∉ R → s.count z < k z
    · exact ⟨s, hc, hs, hdone, by rw [sub_self]; exact zero_mem_ballOn _ _⟩
    push Not at hdone
    obtain ⟨x, hxR, hmany⟩ := hdone
    have hxV : x ∈ V := hs x (Multiset.count_pos.mp (by have := hk x; omega))
    obtain ⟨y, hyV, ⟨bval, hbmem, herr⟩, hgain⟩ := hrule x hxV hxR
    obtain ⟨b, hb_card, hb_sub, rfl⟩ := multiset_of_mem_multiple hbmem
    have hle : Multiset.replicate (k x) x ≤ s := by
      rw [Multiset.le_iff_count]
      intro a
      rw [Multiset.count_replicate]
      split_ifs with hax
      · subst hax; exact hmany
      · exact Nat.zero_le _
    obtain ⟨c, rfl⟩ := exists_add_of_le hle
    let u := (y ::ₘ b) + c
    have hu_sub : ∀ z ∈ u, z ∈ V := by
      intro z hz
      rcases Multiset.mem_add.mp hz with hz | hz
      · rcases Multiset.mem_cons.mp hz with rfl | hz
        · exact hyV
        · exact hb_sub z hz
      · exact hs z (Multiset.mem_add.mpr (Or.inr hz))
    have hkx : 1 ≤ k x := hk x
    have hcu : u.card = n := by
      simp only [Multiset.card_add, Multiset.card_replicate] at hc
      simp only [u, Multiset.card_add, Multiset.card_cons, hb_card]
      omega
    have hup : mWeight w u ≤ n * T := by
      have h := Multiset.sum_le_card_nsmul (u.map w) T fun a ha => by
        obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp ha
        exact hw z
      rwa [Multiset.card_map, hcu, smul_eq_mul] at h
    have hinc : mWeight w (Multiset.replicate (k x) x + c) < mWeight w u := by
      simp only [mWeight, u, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, smul_eq_mul, Multiset.map_cons, Multiset.sum_cons]
      omega
    have hj_pos : 1 ≤ j := by omega
    obtain ⟨v, hv_card, hv_sub, hv_cap, hv_err⟩ :=
      ih (j - 1) (by omega) u hu_sub hcu (by omega)
    refine ⟨v, hv_card, hv_sub, hv_cap, ?_⟩
    have hsum_eq : (Multiset.replicate (k x) x + c).sum - v.sum =
        (k x • x - (y + b.sum)) + (u.sum - v.sum) := by
      simp only [u, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_cons]
      abel
    have hrad : L + (j - 1) * L = j * L := by
      rw [add_comm L, ← Nat.succ_mul]
      congr 1
      omega
    rw [hsum_eq, ← hrad]
    exact add_mem_ballOn herr hv_err

/-- Reachability layers from a root `a ∈ V` under a relation `E`. -/
private def reachLayer (V : Finset G) (E : G → G → Prop) [DecidableRel E] (a : G) :
    ℕ → Finset G
  | 0 => {a}
  | t + 1 => reachLayer V E a t ∪ V.filter fun x => ∃ y ∈ reachLayer V E a t, E x y

omit [AddCommGroup G] in
private lemma reachLayer_subset (V : Finset G) (E : G → G → Prop) [DecidableRel E]
    {a : G} (ha : a ∈ V) (t : ℕ) : reachLayer V E a t ⊆ V := by
  induction t with
  | zero => exact Finset.singleton_subset_iff.mpr ha
  | succ t ih => exact Finset.union_subset ih (Finset.filter_subset _ _)

omit [AddCommGroup G] in
private lemma reachLayer_mono (V : Finset G) (E : G → G → Prop) [DecidableRel E]
    (a : G) (t : ℕ) : reachLayer V E a t ⊆ reachLayer V E a (t + 1) :=
  Finset.subset_union_left

omit [AddCommGroup G] in
/-- If every nonempty `U ⊆ V \ {a}` has an `E`-edge leaving `U` into `V`, then every vertex of
`V` reaches `a` in fewer than `V.card` steps. -/
private lemma reachLayer_all (V : Finset G) (E : G → G → Prop) [DecidableRel E]
    {a : G} (ha : a ∈ V)
    (hesc : ∀ U ⊆ V, U.Nonempty → a ∉ U → ∃ z ∈ U, ∃ b ∈ V, b ∉ U ∧ E z b) :
    ∀ x ∈ V, ∃ t < V.card, x ∈ reachLayer V E a t := by
  have ha_reach : ∀ m : ℕ, a ∈ reachLayer V E a m := by
    intro m
    induction m with
    | zero => simp [reachLayer]
    | succ s ihs => exact reachLayer_mono V E a s ihs
  have hgrow : ∀ t : ℕ, reachLayer V E a t = V ∨ t + 1 ≤ (reachLayer V E a t).card := by
    intro t
    induction t with
    | zero => right; simp [reachLayer]
    | succ t ih =>
      rcases ih with heq | hge
      · left
        exact Finset.Subset.antisymm (reachLayer_subset V E ha (t + 1))
          (heq.symm.trans_subset (reachLayer_mono V E a t))
      · by_cases hfull : reachLayer V E a t = V
        · left
          exact Finset.Subset.antisymm (reachLayer_subset V E ha (t + 1))
            (hfull.symm.trans_subset (reachLayer_mono V E a t))
        · right
          let U := V \ reachLayer V E a t
          have hU_ne : U.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
            exact hfull (Finset.Subset.antisymm (reachLayer_subset V E ha t) hemp)
          have ha_not_U : a ∉ U := fun h => (Finset.mem_sdiff.mp h).2 (ha_reach t)
          obtain ⟨z, hzU, b, hbV, hb_not_U, hEzb⟩ := hesc U Finset.sdiff_subset hU_ne ha_not_U
          have hb_reach : b ∈ reachLayer V E a t := by
            by_contra hnot
            exact hb_not_U (Finset.mem_sdiff.mpr ⟨hbV, hnot⟩)
          have hz_next : z ∈ reachLayer V E a (t + 1) :=
            Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨(Finset.mem_sdiff.mp hzU).1, b, hb_reach, hEzb⟩)
          have hss : reachLayer V E a t ⊂ reachLayer V E a (t + 1) :=
            (Finset.ssubset_iff_of_subset (reachLayer_mono V E a t)).mpr
              ⟨z, hz_next, (Finset.mem_sdiff.mp hzU).2⟩
          have hlt := Finset.card_lt_card hss
          omega
  have hall : reachLayer V E a (V.card - 1) = V := by
    have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨a, ha⟩
    rcases hgrow (V.card - 1) with heq | hge
    · exact heq
    · exact Finset.eq_of_subset_of_card_le (reachLayer_subset V E ha _) (by omega)
  intro x hx
  have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨a, ha⟩
  exact ⟨V.card - 1, by omega, by rwa [hall]⟩

omit [AddCommGroup G] [DecidableEq G] in
/-- Level cut with base `B = R_max + 1`: every vertex outside a cut set `F` of size `d * F.card
≤ V.card + d` steps strictly upward in weight `w ≤ B ^ d`. When `V.card < d`, no extra cut
vertices beyond `a` are needed (`F = {a}`). -/
private lemma cut_levels {V : Finset G} (E : G → G → Prop)
    {a : G} (ha : a ∈ V) {R_max d : ℕ} (hd : 1 ≤ d)
    (hesc : ∀ U ⊆ V, U.Nonempty → a ∉ U → ∃ z ∈ U, ∃ b ∈ V, b ∉ U ∧ E z b) :
    ∃ F ⊆ V, a ∈ F ∧ d * F.card ≤ V.card + d ∧
      (V.card < d → F = {a}) ∧
      ∃ w : G → ℕ, (∀ x, w x ≤ (R_max + 1) ^ d) ∧
        ∀ x ∈ V, x ∉ F → ∃ y ∈ V, E x y ∧ R_max * w x < w y := by
  classical
  let B := R_max + 1
  have hreach := reachLayer_all V E ha hesc
  let dist (x : G) : ℕ :=
    if hx : ∃ t, x ∈ reachLayer V E a t then Nat.find hx else 0
  have hdist_mem : ∀ x ∈ V, x ∈ reachLayer V E a (dist x) := by
    intro x hx
    have hex : ∃ t, x ∈ reachLayer V E a t := let ⟨t, _, ht⟩ := hreach x hx; ⟨t, ht⟩
    simpa only [dist, dite_eq_left hex] using Nat.find_spec hex
  have hdist_lt : ∀ x ∈ V, dist x < V.card := by
    intro x hx
    obtain ⟨t, ht_lt, ht_mem⟩ := hreach x hx
    have hex : ∃ s, x ∈ reachLayer V E a s := ⟨t, ht_mem⟩
    have hle : Nat.find hex ≤ t := Nat.find_min' hex ht_mem
    simpa only [dist, dite_eq_left hex] using hle.trans_lt ht_lt
  have hdist_zero_iff : ∀ x ∈ V, dist x = 0 ↔ x = a := by
    intro x hx
    constructor
    · intro hzero
      have hm := hdist_mem x hx
      rw [hzero] at hm
      exact Finset.mem_singleton.mp hm
    · intro hxa
      rw [hxa]
      have hex : ∃ t, a ∈ reachLayer V E a t := ⟨0, Finset.mem_singleton_self a⟩
      have hle : Nat.find hex ≤ 0 := Nat.find_min' hex (Finset.mem_singleton_self a)
      simpa only [dist, dite_eq_left hex] using Nat.eq_zero_of_le_zero hle
  have hstep : ∀ x ∈ V, x ≠ a → ∃ y ∈ V, E x y ∧ dist y + 1 = dist x := by
    intro x hx hxa
    have hpos : 0 < dist x := Nat.pos_of_ne_zero fun hzero => hxa ((hdist_zero_iff x hx).mp hzero)
    have hm := hdist_mem x hx
    have hprev_eq : dist x = (dist x - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    rw [hprev_eq, reachLayer] at hm
    have hnot_prev : x ∉ reachLayer V E a (dist x - 1) := by
      have hex : ∃ t, x ∈ reachLayer V E a t := ⟨dist x, hdist_mem x hx⟩
      have hlt : dist x - 1 < Nat.find hex := by
        have : dist x = Nat.find hex := by simp [dist, dite_eq_left hex]
        omega
      exact Nat.find_min hex hlt
    rcases Finset.mem_union.mp hm with hleft | hright
    · exact (hnot_prev hleft).elim
    obtain ⟨_, y, hy_prev, hExy⟩ := Finset.mem_filter.mp hright
    have hyV : y ∈ V := reachLayer_subset V E ha (dist x - 1) hy_prev
    have hex_y : ∃ t, y ∈ reachLayer V E a t := ⟨dist x - 1, hy_prev⟩
    have hdy_le : dist y ≤ dist x - 1 := by
      simpa only [dist, dite_eq_left hex_y] using Nat.find_min' hex_y hy_prev
    have hdy_ge : dist x - 1 ≤ dist y := by
      by_contra hlt
      push Not at hlt
      have hx_early : x ∈ reachLayer V E a (dist y + 1) :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, y, hdist_mem y hyV, hExy⟩)
      have hex_x : ∃ t, x ∈ reachLayer V E a t := ⟨dist y + 1, hx_early⟩
      have hle := Nat.find_min' hex_x hx_early
      have hdx : dist x = Nat.find hex_x := by simp [dist, dite_eq_left hex_x]
      omega
    exact ⟨y, hyV, hExy, by omega⟩
  -- Pick the smallest residue class modulo `d` (or `r₀ = 0` when `V.card < d`).
  have hr₀_ex : ∃ r₀ : Fin d,
      d * (V.filter fun x => x ≠ a ∧ dist x % d = r₀.val).card ≤ V.card ∧
      (V.card < d → r₀.val = 0) := by
    by_cases hsmall : V.card < d
    · refine ⟨⟨0, by omega⟩, ?_, fun _ => rfl⟩
      have hemp : (V.filter fun x => x ≠ a ∧ dist x % d = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx ⟨hxa, hmod⟩
        have hlt := hdist_lt x hx
        have hpos : 0 < dist x := Nat.pos_of_ne_zero fun hzero => hxa ((hdist_zero_iff
          x hx).mp hzero)
        rw [Nat.mod_eq_of_lt (by omega)] at hmod
        omega
      simp [hemp]
    · have hd0 : (Finset.univ : Finset (Fin d)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
      obtain ⟨r₀, _, hr₀_min⟩ := Finset.univ.exists_min_image
        (fun r : Fin d => (V.filter fun x => x ≠ a ∧ dist x % d = r.val).card) hd0
      refine ⟨r₀, ?_, fun h => (hsmall h).elim⟩
      have hsum : ∑ r : Fin d, (V.filter fun x => x ≠ a ∧ dist x % d = r.val).card =
          (V.erase a).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
            Finset.mem_erase]
          constructor
          · rintro ⟨_, hxV, hxa, _⟩; exact ⟨hxa, hxV⟩
          · rintro ⟨hxa, hxV⟩
            exact ⟨⟨dist x % d, Nat.mod_lt _ (by omega)⟩, hxV, hxa, rfl⟩
        · intro r₁ _ r₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          exact hne (Fin.ext ((Finset.mem_filter.mp hx₁).2.2.symm.trans
            (Finset.mem_filter.mp hx₂).2.2))
      calc d * (V.filter fun x => x ≠ a ∧ dist x % d = r₀.val).card
          = ∑ _r : Fin d, (V.filter fun x => x ≠ a ∧ dist x % d = r₀.val).card := by simp
        _ ≤ ∑ r : Fin d, (V.filter fun x => x ≠ a ∧ dist x % d = r.val).card :=
            Finset.sum_le_sum fun r _ => hr₀_min r (Finset.mem_univ r)
        _ = (V.erase a).card := hsum
        _ ≤ V.card := Finset.card_erase_le
  obtain ⟨r₀, hr₀_card, hr₀_small⟩ := hr₀_ex
  let F := insert a (V.filter fun x => x ≠ a ∧ dist x % d = r₀.val)
  have hF_sub : F ⊆ V := Finset.insert_subset ha (Finset.filter_subset _ _)
  have hF_card : d * F.card ≤ V.card + d := by
    have hleft := Nat.mul_le_mul_left d
      (Finset.card_insert_le a (V.filter fun x => x ≠ a ∧ dist x % d = r₀.val))
    change d * (insert a (V.filter fun x => x ≠ a ∧ dist x % d = r₀.val)).card ≤ V.card + d
    rw [mul_add, mul_one] at hleft
    omega
  have hF_small : V.card < d → F = {a} := by
    intro hlt
    have hr0 : r₀.val = 0 := hr₀_small hlt
    have hemp : (V.filter fun x => x ≠ a ∧ dist x % d = r₀.val) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx ⟨hxa, hmod⟩
      have hdl := hdist_lt x hx
      have hpos : 0 < dist x := Nat.pos_of_ne_zero fun hzero => hxa ((hdist_zero_iff x hx).mp hzero)
      rw [hr0, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    simp [F, hemp]
  let rem (t : ℕ) : ℕ := (t + d - r₀.val) % d
  let w (x : G) : ℕ := if x ∈ F then B ^ d else B ^ (d - rem (dist x))
  have hw_le : ∀ x, w x ≤ B ^ d := by
    intro x
    dsimp only [w]
    split_ifs
    · exact le_rfl
    · exact Nat.pow_le_pow_right (by omega) (Nat.sub_le d _)
  refine ⟨F, hF_sub, Finset.mem_insert_self a _, hF_card, hF_small, w, hw_le, ?_⟩
  intro x hxV hxF
  have hxa : x ≠ a := fun h => hxF (h ▸ Finset.mem_insert_self a _)
  have hmod_ne : dist x % d ≠ r₀.val := fun hmod =>
    hxF (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxV, hxa, hmod⟩))
  obtain ⟨y, hyV, hExy, hdy⟩ := hstep x hxV hxa
  refine ⟨y, hyV, hExy, ?_⟩
  have hrem_pos : 1 ≤ rem (dist x) := by
    by_contra hzero
    have hrem0 : (dist x + d - r₀.val) % d = 0 := by dsimp only [rem] at hzero; omega
    have hdvd : d ∣ dist x + d - r₀.val := Nat.dvd_of_mod_eq_zero hrem0
    obtain ⟨q, hq⟩ := hdvd
    have hrlt : r₀.val < d := r₀.isLt
    have hdx_eq : dist x + d = d * q + r₀.val := by omega
    have hmod_eq : dist x % d = r₀.val := by
      have hleft : (dist x + d) % d = dist x % d := Nat.add_mod_right _ _
      rw [hdx_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt] at hleft
      exact hleft.symm
    exact hmod_ne hmod_eq
  have hrem_lt : rem (dist x) < d := Nat.mod_lt _ (by omega)
  have hwx : w x = B ^ (d - rem (dist x)) := by simp [w, hxF]
  have hwy_ge : B * w x ≤ w y := by
    rw [hwx]
    dsimp only [w]
    split_ifs with hyF
    · have hexp : (d - rem (dist x)) + 1 ≤ d := by omega
      calc B * B ^ (d - rem (dist x)) = B ^ ((d - rem (dist x)) + 1) := (pow_succ' B _).symm
        _ ≤ B ^ d := Nat.pow_le_pow_right (by omega) hexp
    · have hrem_y : rem (dist y) + 1 = rem (dist x) := by
        have hlt_r : r₀.val < d := r₀.isLt
        have hadd : (dist y + d - r₀.val) + 1 = dist x + d - r₀.val := by omega
        have hmod_step : ((dist y + d - r₀.val) % d + 1) % d = (dist x + d - r₀.val) % d := by
          rw [← hadd, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hne_top : (dist y + d - r₀.val) % d + 1 ≠ d := by
          intro htop
          rw [htop, Nat.mod_self] at hmod_step
          dsimp only [rem] at hrem_pos
          omega
        have hlt_d : (dist y + d - r₀.val) % d + 1 < d := by
          have := Nat.mod_lt (dist y + d - r₀.val) (show 0 < d by omega)
          omega
        rw [Nat.mod_eq_of_lt hlt_d] at hmod_step
        exact hmod_step
      have hexp : (d - rem (dist x)) + 1 = d - rem (dist y) := by omega
      rw [← pow_succ', hexp]
  have hwx_pos : 0 < w x := by rw [hwx]; exact pow_pos (by omega) _
  have hlt_B : R_max * w x < B * w x := Nat.mul_lt_mul_of_pos_right (by omega) hwx_pos
  exact hlt_B.trans_le hwy_ge

/-- Centered difference formula for a multiset `s` supported in `U`. -/
private lemma centered_sum {U : Finset G} (s : Multiset G) (hs : ∀ z ∈ s, z ∈ U) (a : G) :
    s.sum - s.card • a = ∑ z ∈ U, s.count z • (z - a) := by
  have hsub : s.toFinset ⊆ U := fun z hz => hs z (Multiset.mem_toFinset.mp hz)
  rw [← Finset.sum_subset hsub (f := fun z => s.count z • (z - a)) fun z _ hn => by
    simp [Multiset.count_eq_zero.mpr fun h => hn (Multiset.mem_toFinset.mpr h)]]
  rw [← Finset.sum_multiset_map_count s (fun z => z - a)]
  clear hsub hs
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Multiset.map_cons,
      Multiset.sum_cons, ← ih, succ_nsmul]
    abel

/-- Small-trap denominator bound: a trap of size `< d` yields a short multiple relation `j • (x
- a) ∈ ballOn P (2 * (R_max ^ d * (R_max + 1) ^ d * L))` with `1 ≤ j ≤ R_max ^ d`. -/
private lemma trap_denominator {U P : Finset G} {k : G → ℕ} {R_max d L : ℕ} {a x : G}
    (hlo : ∀ z, 1 ≤ k z) (hhi : ∀ z, k z ≤ R_max) (hRmax : 1 ≤ R_max) (hd : 1 ≤ d)
    (hsmall : U.card < d) (ha : a ∈ U) (hx : x ∈ U)
    (hesc : ∀ W ⊆ U, W.Nonempty → a ∉ W →
      ∃ z ∈ W, ∃ b ∈ U, b ∉ W ∧ DigitArrow U P (k z) L z b) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ R_max ^ d ∧
      j • (x - a) ∈ ballOn P (2 * (R_max ^ d * (R_max + 1) ^ d * L)) := by
  classical
  obtain ⟨F, _, _, _, hF_small, w, hw, hsteps⟩ :=
    cut_levels (R_max := R_max) (fun z b => DigitArrow U P (k z) L z b) ha hd hesc
  have hFa : F = {a} := hF_small hsmall
  let N := R_max ^ d
  let T := N * (R_max + 1) ^ d * L
  have hmake : ∀ i : Fin (N + 1),
      ∃ s : Multiset G, s.card = N ∧ (∀ z ∈ s, z ∈ U) ∧
        (∀ z ∈ U, z ≠ a → s.count z < k z) ∧
        i.val • (x - a) - (s.sum - N • a) ∈ ballOn P T := by
    intro i
    let m := Multiset.replicate i.val x + Multiset.replicate (N - i.val) a
    have hle : i.val ≤ N := Nat.lt_succ_iff.mp i.isLt
    have hsz : m.card = N := by simp [m, Nat.add_sub_of_le hle]
    have hsub : ∀ z ∈ m, z ∈ U := by
      intro z hz
      rcases Multiset.mem_add.mp hz with h | h
      · exact (Multiset.eq_of_mem_replicate h).symm ▸ hx
      · exact (Multiset.eq_of_mem_replicate h).symm ▸ ha
    have hrule : ∀ z ∈ U, z ∉ F → ∃ y ∈ U, DigitArrow U P (k z) L z y ∧
      k z * w z < w y := by
      intro z hz hzf
      obtain ⟨y, hy, harr, hgt⟩ := hsteps z hz hzf
      exact ⟨y, hy, harr, lt_of_le_of_lt (Nat.mul_le_mul_right _ (hhi z)) hgt⟩
    obtain ⟨s, hc, hs, hcap, herr⟩ :=
      normal_mixed hlo w hw hrule (N * (R_max + 1) ^ d) m hsub hsz (by omega)
    refine ⟨s, hc, hs, fun z _ hza => hcap z (by simp [hFa, hza]), ?_⟩
    have heq : i.val • (x - a) - (s.sum - N • a) = m.sum - s.sum := by
      simp only [m, Multiset.sum_add, Multiset.sum_replicate, smul_sub]
      nth_rw 1 [show N • a = i.val • a + (N - i.val) • a by rw [← add_smul,
        Nat.add_sub_of_le hle]]
      abel
    rwa [heq]
  choose s hc hs hcap herr using hmake
  let f (i : Fin (N + 1)) (z : U) : Fin R_max :=
    ⟨(s i).count z.val % R_max, Nat.mod_lt _ (by omega)⟩
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact Nat.lt_succ_of_le (Nat.pow_le_pow_right hRmax hsmall.le))
  have hsame : (s i).sum - N • a = (s j).sum - N • a := by
    have hu (b : Fin (N + 1)) := centered_sum (s b) (hs b) a
    simp only [hc] at hu
    rw [hu i, hu j]
    refine Finset.sum_congr rfl fun z hz => ?_
    by_cases hza : z = a
    · simp [hza]
    have heq' := congrArg Fin.val (congrFun heq ⟨z, hz⟩)
    simp only [f, Nat.mod_eq_of_lt ((hcap i z hz hza).trans_le (hhi z)),
      Nat.mod_eq_of_lt ((hcap j z hz hza).trans_le (hhi z))] at heq'
    rw [heq']
  have hdiff := sub_mem_ballOn (herr i) (herr j)
  rw [hsame, sub_sub_sub_cancel_right, ← two_mul] at hdiff
  have hdecr (l m : ℕ) (hle : m ≤ l) : (l - m) • (x - a) = l • (x - a) - m • (x - a) := by
    apply eq_sub_iff_add_eq.mpr
    rw [← add_smul, Nat.sub_add_cancel hle]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hlt' : i.val < j.val := hlt
    refine ⟨j.val - i.val, by omega, by omega, ?_⟩
    rw [hdecr _ _ hlt'.le]
    exact ballOn_sub_symm hdiff
  · have hlt' : j.val < i.val := hlt
    refine ⟨i.val - j.val, by omega, by omega, ?_⟩
    rw [hdecr _ _ hlt'.le]
    exact hdiff

omit [AddCommGroup G] [DecidableEq G] in
/-- Extracting one root from every minimal trap of size at least `d`. -/
private lemma trap_roots (E : G → G → Prop) (V : Finset G) {d : ℕ}
    (hbig : ∀ U ⊆ V, U.Nonempty → Trap E U → d ≤ U.card) :
    ∃ B ⊆ V, d * B.card ≤ V.card ∧
      ∀ U ⊆ V, U.Nonempty → Trap E U → ∃ a ∈ U, a ∈ B := by
  classical
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    let F := V.powerset.filter fun U => U.Nonempty ∧ Trap E U
    by_cases hok : F.Nonempty
    case neg =>
      exact ⟨∅, Finset.empty_subset _, by simp, fun U hu hne ht =>
        (hok ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu, hne, ht⟩⟩).elim⟩
    obtain ⟨U, hu, hmin⟩ := F.exists_min_image Finset.card hok
    obtain ⟨hu_pow, hne, hct⟩ := Finset.mem_filter.mp hu
    have huv := Finset.mem_powerset.mp hu_pow
    obtain ⟨a, ha⟩ := hne
    have hlt : V \ U ⊂ V := (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
      ⟨a, huv ha, fun h => (Finset.mem_sdiff.mp h).2 ha⟩
    obtain ⟨B, hB_sub, hB_card, hhit⟩ := ih (V \ U) hlt fun W hW =>
      hbig W (hW.trans Finset.sdiff_subset)
    refine ⟨insert a B, Finset.insert_subset (huv ha) (hB_sub.trans Finset.sdiff_subset),
      ?_, ?_⟩
    · have hleft := Nat.mul_le_mul_left d (Finset.card_insert_le a B)
      rw [mul_add, mul_one] at hleft
      have hbigSpec := hbig U huv ⟨a, ha⟩ hct
      have hcard := Finset.card_sdiff_add_card_eq_card huv
      omega
    intro W hW hWn hWt
    by_cases hn : (U ∩ W).Nonempty
    · have hi : Trap E (U ∩ W) := fun x hx y hy => Finset.mem_inter.mpr
        ⟨hct x (Finset.mem_inter.mp hx).1 y hy, hWt x (Finset.mem_inter.mp hx).2 y hy⟩
      have hl := hmin (U ∩ W) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.inter_subset_left.trans huv), hn, hi⟩)
      have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hl
      exact ⟨a, (Finset.mem_inter.mp (show a ∈ U ∩ W by rwa [heq])).2,
        Finset.mem_insert_self _ _⟩
    have hsub : W ⊆ V \ U := fun x hx => Finset.mem_sdiff.mpr
      ⟨hW hx, fun h => hn ⟨x, Finset.mem_inter.mpr ⟨h, hx⟩⟩⟩
    obtain ⟨b, hbW, hbB⟩ := hhit W hsub hWn hWt
    exact ⟨b, hbW, Finset.mem_insert_of_mem hbB⟩

/-- Directed edge induced by the `k x`-length rule on `V`. -/
def DigitLinks (k : G → ℕ) (V P : Finset G) (L : ℕ) (x y : G) : Prop :=
  y ∈ V ∧ DigitArrow V P (k x) L x y

private lemma outsider {U V : Finset G} {m : ℕ} {w : G}
    (hwV : w ∈ m • V) (hwU : w ∉ m • U) :
    ∃ z ∈ V, z ∉ U ∧ ∃ b ∈ (m - 1) • V, w = z + b := by
  induction m generalizing w with
  | zero =>
    rw [zero_nsmul] at hwV hwU
    exact (hwU hwV).elim
  | succ m ih =>
    rw [succ_nsmul'] at hwV
    obtain ⟨a, haV, b, hbV, rfl⟩ := Finset.mem_add.mp hwV
    by_cases haU : a ∈ U
    · have hbU : b ∉ m • U := fun hb =>
        hwU (by rw [succ_nsmul']; exact Finset.add_mem_add haU hb)
      obtain ⟨z, hzV, hzU, c, hcV, rfl⟩ := ih hbV hbU
      refine ⟨z, hzV, hzU, a + c, ?_, by abel⟩
      have hm1 : 1 ≤ m := by
        by_contra hzero
        have hm0 : m = 0 := by omega
        subst hm0; rw [zero_nsmul] at hbV hbU; exact hbU hbV
      have hadd := Finset.add_mem_add haV hcV
      rw [← succ_nsmul', Nat.sub_add_cancel hm1] at hadd
      simpa using hadd
    · exact ⟨a, haV, haU, b, by simpa using hbV, rfl⟩

private lemma restrict_arrow {U V P : Finset G} {k : G → ℕ} {L : ℕ} {x a : G}
    (hct : Trap (DigitLinks k V P L) U) (hxU : x ∈ U) (hlink : DigitLinks k V P L x a) :
    DigitArrow U P (k x) L x a := by
  obtain ⟨haV, w, hwV, herr⟩ := hlink
  refine ⟨w, ?_, herr⟩
  by_contra hwU
  obtain ⟨z, hzV, hzU, b, hbV, rfl⟩ := outsider hwV hwU
  have hpos : 1 ≤ k x - 1 := by
    by_contra hzero
    have heq0 : k x - 1 = 0 := by omega
    rw [heq0, zero_nsmul] at hwV hwU
    exact hwU hwV
  apply hzU
  apply hct x hxU z
  refine ⟨hzV, b + a, ?_, ?_⟩
  · have hm := Finset.add_mem_add hbV haV
    rwa [← succ_nsmul, Nat.sub_add_cancel hpos] at hm
  · rwa [show z + (b + a) = a + (z + b) by abel]

private lemma trap_size_ge {V P R₀ : Finset G} {k : G → ℕ} {R_max d L : ℕ}
    (hlo : ∀ x, 1 ≤ k x) (hhi : ∀ x, k x ≤ R_max) (hRmax : 1 ≤ R_max) (hd : 1 ≤ d)
    (hmove : ∀ x ∈ V \ R₀, ∃ y, y ≠ x ∧ DigitLinks k V P L x y)
    (hfar : ∀ x ∈ V \ R₀, ∀ a ∈ V, x ≠ a → ∀ j : ℕ,
      1 ≤ j → j ≤ R_max ^ d →
      j • (x - a) ∉ ballOn P (2 * (R_max ^ d * (R_max + 1) ^ d * L)))
    (U : Finset G) (hU_sub : U ⊆ V \ R₀) (hU_ne : U.Nonempty)
    (hct : Trap (DigitLinks k V P L) U) : d ≤ U.card := by
  classical
  let E := DigitLinks k V P L
  let F := U.powerset.filter fun W => W.Nonempty ∧ Trap E W
  obtain ⟨W, hw, hmin⟩ := F.exists_min_image Finset.card
    ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hU_ne, hct⟩⟩
  obtain ⟨hsw, ⟨x, hxW⟩, hwc⟩ := Finset.mem_filter.mp hw
  have hwu := Finset.mem_powerset.mp hsw
  have hxV := hU_sub (hwu hxW)
  obtain ⟨a, hax, hlink⟩ := hmove x hxV
  have haW : a ∈ W := hwc x hxW a hlink
  apply le_trans _ (Finset.card_le_card hwu)
  by_contra hsm
  push Not at hsm
  have hesc : ∀ J ⊆ W, J.Nonempty → a ∉ J →
      ∃ z ∈ J, ∃ b ∈ W, b ∉ J ∧ DigitArrow W P (k z) L z b := by
    intro J hJ hJn haJ
    by_contra hno
    push Not at hno
    have hJc : Trap E J := fun z hz b hl => Classical.byContradiction fun hbJ =>
      hno z hz b (hwc z (hJ hz) b hl) hbJ (restrict_arrow hwc (hJ hz) hl)
    have hle := hmin J (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hJ.trans hwu), hJn, hJc⟩)
    exact haJ (Finset.eq_of_subset_of_card_le hJ hle ▸ haW)
  obtain ⟨j, hj1, hjd, herr⟩ := trap_denominator hlo hhi hRmax hd hsm haW hxW hesc
  exact hfar x hxV a hlink.1 hax.symm j hj1 hjd herr

/-- Separate root letters from a multiset `s`, moving them into `s.card • ballOn R₁ 1`. -/
private lemma separate_roots (R : Finset G) (s : Multiset G) :
    ∃ u ≤ s, (∀ a ∈ u, a ∉ R) ∧ s.sum - u.sum ∈ ballOn R s.card := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp, by simp [zero_mem_ballOn]⟩
  | @cons a s ih =>
    obtain ⟨u, hu, hno, hmem⟩ := ih
    rw [Multiset.card_cons, Multiset.sum_cons, add_comm s.card 1]
    by_cases ha : a ∈ R
    · refine ⟨u, hu.trans (Multiset.le_cons_self _ _), hno, ?_⟩
      rw [show a + s.sum - u.sum = a + (s.sum - u.sum) by abel]
      exact add_mem_ballOn (mem_ballOn_one ha) hmem
    · refine ⟨a ::ₘ u, Multiset.cons_le_cons a hu, ?_, ?_⟩
      · intro z hz
        rcases Multiset.mem_cons.mp hz with rfl | hz
        · exact ha
        · exact hno z hz
      · rw [Multiset.sum_cons, add_sub_add_left_eq_sub]
        exact ballOn_mono Subset.rfl (by omega) hmem

/-- The sum with coefficient function `f` on `V`. -/
def valOn (V : Finset G) (f : G → ℕ) : G := ∑ a ∈ V, f a • a

/-- Sums with each digit strictly below its radix. -/
def digitBox (V : Finset G) (k : G → ℕ) : Finset G :=
  Finset.univ.image fun f : (a : V) → Fin (k a.val) =>
    valOn V fun x => if hx : x ∈ V then (f ⟨x, hx⟩).val else 0

lemma valOn_mem_digitBox {V : Finset G} {k : G → ℕ} {f : G → ℕ}
    (hf : ∀ a ∈ V, f a < k a) : valOn V f ∈ digitBox V k := by
  refine Finset.mem_image.mpr ⟨fun a => ⟨f a.val, hf a.val a.prop⟩, Finset.mem_univ _, ?_⟩
  exact Finset.sum_congr rfl fun a ha => by simp [ha]

lemma card_digitBox_le (V : Finset G) (k : G → ℕ) :
    (digitBox V k).card ≤ ∏ a ∈ V, k a := by
  unfold digitBox
  calc (Finset.univ.image _).card
      ≤ (Finset.univ : Finset ((a : V) → Fin (k a.val))).card := Finset.card_image_le
    _ = ∏ a : V, k a.val := by simp
    _ = ∏ a ∈ V, k a := Finset.prod_coe_sort V k

private lemma complement_mem {V : Finset G} {k : G → ℕ} {R_max : ℕ}
    (hV_mem : 0 ∈ V) (hhi : ∀ x, k x ≤ R_max) {f : G → ℕ} (hf : ∀ a ∈ V, f a < k a) :
    valOn V (fun a => k a - 1) - valOn V f ∈ (R_max * V.card) • V := by
  simp only [valOn, ← Finset.sum_sub_distrib]
  suffices ∀ U ⊆ V, ∑ a ∈ U, ((k a - 1) • a - f a • a) ∈ (R_max * U.card) • V from
    this V Subset.rfl
  intro U
  induction U using Finset.induction_on with
  | empty => simp [Finset.mem_zero]
  | @insert a U ha ih =>
    intro hsub
    obtain ⟨haV, hUV⟩ := Finset.insert_subset_iff.mp hsub
    have heq : (k a - 1) • a - f a • a = (k a - 1 - f a) • a := by
      apply sub_eq_iff_eq_add.mpr
      rw [← add_smul, Nat.sub_add_cancel (by have := hf a haV; omega)]
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, mul_add, mul_one,
      add_comm (R_max * U.card), add_nsmul, heq]
    refine Finset.add_mem_add ?_ (ih hUV)
    have hle : k a - 1 - f a ≤ R_max := by have := hhi a; omega
    have hz : (0 : G) ∈ (R_max - (k a - 1 - f a)) • V := by
      have := sum_mem_nsmul_of_mem (h := R_max - (k a - 1 - f a)) (u := fun _ => (0 : G))
        (fun _ => hV_mem)
      simpa using this
    have hadd := Finset.add_mem_add hz (Finset.nsmul_mem_nsmul (n := k a - 1 - f a) haV)
    rw [zero_add, ← add_nsmul, Nat.sub_add_cancel hle] at hadd
    exact hadd

/-- Finite signed-sum normalisation for arbitrary maximum radix `R_max ≥ 1`. Produces an
enlarged root set `R₁ ⊆ V` with `d * R₁.card ≤ 2 * V.card + d * (R₀.card +
  1)` such that for
every `N : ℕ` (with `T = 2 * N + R_max * V.card`), `(ballOn V N).card ≤
  (∏ x ∈ V \ R₀, k x) *
(ballOn R₁ T).card * (ballOn P (T * (R_max + 1) ^ d * L)).card`. -/
theorem digit_growth {V P R₀ : Finset G} {k : G → ℕ} {R_max d L : ℕ}
    (h0V : 0 ∈ V) (hR₀_sub : R₀ ⊆ V)
    (hlo : ∀ x, 1 ≤ k x) (hhi : ∀ x, k x ≤ R_max) (hRmax : 1 ≤ R_max) (hd : 1 ≤ d)
    (hmove : ∀ x ∈ V \ R₀, ∃ y, y ≠ x ∧ DigitLinks k V P L x y)
    (hfar : ∀ x ∈ V \ R₀, ∀ a ∈ V, x ≠ a → ∀ j : ℕ,
      1 ≤ j → j ≤ R_max ^ d →
      j • (x - a) ∉ ballOn P (2 * (R_max ^ d * (R_max + 1) ^ d * L))) :
    ∃ R₁ ⊆ V, R₀ ⊆ R₁ ∧ d * R₁.card ≤ 2 * V.card + d * (R₀.card + 1) ∧
      ∀ N : ℕ, let T := 2 * N + R_max * V.card
        (ballOn V N).card ≤
          (∏ a ∈ V \ R₀, k a) * (ballOn R₁ T).card *
            (ballOn P (T * (R_max + 1) ^ d * L)).card := by
  classical
  have hbig := trap_size_ge hlo hhi hRmax hd hmove hfar
  obtain ⟨B, hB_sub, hB_card, hB_hit⟩ := trap_roots (DigitLinks k V P L) (V \ R₀) hbig
  let E := fun x y => (x ∈ B ∪ R₀ ∧ y = 0) ∨ DigitArrow V P (k x) L x y
  have hleave : ∀ U ⊆ V, U.Nonempty → (0 : G) ∉ U →
      ∃ z ∈ U, ∃ b ∈ V, b ∉ U ∧ E z b := by
    intro U hU hUn h0U
    by_contra hno
    push Not at hno
    have hout : ∀ x ∈ U, x ∉ B ∪ R₀ := fun x hx h =>
      hno x hx 0 h0V h0U (Or.inl ⟨h, rfl⟩)
    have hct : Trap (DigitLinks k V P L) U := fun x hx y hl => Classical.byContradiction fun hyU =>
      hno x hx y hl.1 hyU (Or.inr hl.2)
    obtain ⟨a, haU, haB⟩ := hB_hit U (fun x hx => Finset.mem_sdiff.mpr
      ⟨hU hx, fun h => hout x hx (Finset.mem_union_right _ h)⟩) hUn hct
    exact hout a haU (Finset.mem_union_left _ haB)
  obtain ⟨F, hF_sub, _, hF_card, _, w, hw, hsteps⟩ := cut_levels (R_max :=
    R_max) E h0V hd hleave
  let R₁ := F ∪ (B ∪ R₀)
  have hR₁_sub : R₁ ⊆ V :=
    Finset.union_subset hF_sub (Finset.union_subset (hB_sub.trans Finset.sdiff_subset) hR₀_sub)
  have hR₀_le : R₀ ⊆ R₁ := Finset.subset_union_right.trans Finset.subset_union_right
  have hR₁_card : d * R₁.card ≤ 2 * V.card + d * (R₀.card + 1) := by
    have hcardd_le : d * R₁.card ≤ d * F.card + d * B.card + d * R₀.card := by
      have hu := (Finset.card_union_le F (B ∪ R₀)).trans
        (Nat.add_le_add_left (Finset.card_union_le B R₀) _)
      have hm := Nat.mul_le_mul_left d hu
      simpa only [R₁, mul_add, add_assoc] using hm
    have hcardd_le' : d * B.card ≤ V.card :=
      hB_card.trans (Finset.card_le_card Finset.sdiff_subset)
    rw [mul_add, mul_one]
    omega
  have hrule : ∀ x ∈ V, x ∉ R₁ → ∃ y ∈ V, DigitArrow V P (k x) L x y ∧
    k x * w x < w y := by
    intro x hxV hxR₁
    obtain ⟨y, hyV, hExy, hgt⟩ := hsteps x hxV fun h => hxR₁ (Finset.mem_union_left _ h)
    refine ⟨y, hyV, hExy.resolve_left fun h => hxR₁ (Finset.mem_union_right _ h.1),
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (hhi x)) hgt⟩
  -- Set digit cap `k' x = 1` on `R₁` so `∏ a ∈ V, k' a = ∏ a ∈ V \ R₁, k a ≤ ∏
  -- a ∈ V \ R₀, k a`.
  let k' : G → ℕ := fun x => if x ∈ R₁ then 1 else k x
  have hk'_lo : ∀ x, 1 ≤ k' x := fun x => by
    dsimp only [k']; split_ifs
    · exact le_rfl
    · exact hlo x
  have hk'_hi : ∀ x, k' x ≤ R_max := fun x => by
    dsimp only [k']; split_ifs
    · exact hRmax
    · exact hhi x
  have hprod_le : ∏ a ∈ V, k' a ≤ ∏ a ∈ V \ R₀, k a := by
    have hsplit : ∏ a ∈ V, k' a = (∏ a ∈ V \ R₀, k' a) * ∏ a ∈ R₀, k' a := by
      have hun : (V \ R₀) ∪ R₀ = V := Finset.sdiff_union_of_subset hR₀_sub
      rw [← Finset.prod_union disjoint_sdiff_self_left, hun]
    rw [hsplit]
    have hR₀_one : ∏ a ∈ R₀, k' a = 1 :=
      Finset.prod_eq_one fun a ha => by simp [k', hR₀_le ha]
    rw [hR₀_one, mul_one]
    exact Finset.prod_le_prod fun a _ => by
      dsimp only [k']; split_ifs
      · exact hlo a
      · exact le_rfl
  -- Positive-word normalisation into `k'`-digits + `R₁`-roots + `P`-errors.
  have hpos_norm : ∀ {n : ℕ} {a : G}, a ∈ n • V →
      ∃ f : G → ℕ, (∀ x ∈ V, f x < k' x) ∧ ∃ r ∈ ballOn R₁ n,
        a - (valOn V f + r) ∈ ballOn P (n * (R_max + 1) ^ d * L) := by
    intro n a ha
    obtain ⟨s, hs_card, hs_sub, rfl⟩ := multiset_of_mem_multiple ha
    obtain ⟨u, hu_card, hu_sub, hu_cap, hu_err⟩ :=
      normal_mixed hlo w hw hrule (n * (R_max + 1) ^ d) s hs_sub hs_card (by omega)
    obtain ⟨v, hv_le, hv_free, hv_mem⟩ := separate_roots R₁ u
    rw [hu_card] at hv_mem
    have hcount : ∀ x ∈ V, v.count x < k' x := by
      intro x _
      dsimp only [k']
      split_ifs with hxR₁
      · rw [Multiset.count_eq_zero.mpr fun hv => hv_free x hv hxR₁]
        exact Nat.zero_lt_one
      · exact lt_of_le_of_lt (Multiset.le_iff_count.mp hv_le x) (hu_cap x hxR₁)
    have hveq : v.sum = valOn V (fun z => v.count z) := by
      have hl : v.sum = ∑ z ∈ v.toFinset, v.count z • z := by
        simpa using Finset.sum_multiset_map_count v (fun z => z)
      rw [hl]
      exact Finset.sum_subset (fun z hz => hu_sub z (Multiset.mem_of_le hv_le
        (Multiset.mem_toFinset.mp hz))) fun z _ hz => by
          simp [Multiset.count_eq_zero.mpr fun h => hz (Multiset.mem_toFinset.mpr h)]
    refine ⟨fun z => v.count z, hcount, u.sum - v.sum, hv_mem, ?_⟩
    rw [← hveq, show s.sum - (v.sum + (u.sum - v.sum)) = s.sum - u.sum by abel]
    exact hu_err
  refine ⟨R₁, hR₁_sub, hR₀_le, hR₁_card, fun N => ?_⟩
  intro T
  have hgen_sub : ({0} ∪ V ∪ -V) ⊆ V - V := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_neg] at hx
    rcases hx with (rfl | hx) | ⟨y, hy, rfl⟩
    · exact Finset.mem_sub.mpr ⟨0, h0V, 0, h0V, sub_self 0⟩
    · exact Finset.mem_sub.mpr ⟨x, hx, 0, h0V, sub_zero x⟩
    · exact Finset.mem_sub.mpr ⟨0, h0V, y, hy, zero_sub y⟩
  let shift := valOn V fun a => k' a - 1
  have hincl : ballOn V N + {shift} ⊆
      digitBox V k' + ballOn R₁ T + ballOn P (T * (R_max + 1) ^ d * L) := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    obtain rfl := Finset.mem_singleton.mp hv
    rw [ballOn_eq_nsmul] at hu
    have hu' : u ∈ N • (V - V) := Finset.nsmul_subset_nsmul_left hgen_sub hu
    have hns_sub : ∀ n : ℕ, n • (V - V) = n • V - n • V := by
      intro n
      induction n with
      | zero => ext y; simp [Finset.mem_zero]
      | succ n ih =>
        rw [succ_nsmul, succ_nsmul, ih]
        ext y
        simp only [Finset.mem_add, Finset.mem_sub]
        constructor
        · rintro ⟨_, ⟨a₁, ha₁, b₁, hb₁, rfl⟩, _, ⟨a₂,
            ha₂, b₂, hb₂, rfl⟩, rfl⟩
          exact ⟨a₁ + a₂, Finset.mem_add.mp (Finset.add_mem_add ha₁ ha₂),
            b₁ + b₂, Finset.mem_add.mp (Finset.add_mem_add hb₁ hb₂), by abel⟩
        · rintro ⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, _, ⟨b₁,
            hb₁, b₂, hb₂, rfl⟩, rfl⟩
          exact ⟨a₁ - b₁, ⟨a₁, ha₁, b₁, hb₁, rfl⟩,
            a₂ - b₂, ⟨a₂, ha₂, b₂, hb₂, rfl⟩, by abel⟩
    rw [hns_sub N] at hu'
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hu'
    obtain ⟨f, hf, r, hr, herr⟩ := hpos_norm hb
    have hpos_mem : a + (shift - valOn V f) ∈ (N + R_max * V.card) • V := by
      rw [add_nsmul]
      exact Finset.add_mem_add ha (complement_mem h0V hk'_hi hf)
    obtain ⟨g, hg, s, hs, hcerr⟩ := hpos_norm hpos_mem
    have hrt : s - r ∈ ballOn R₁ T := by
      have hsub := sub_mem_ballOn hs hr
      rwa [show (N + R_max * V.card) + N = T by unfold T; omega] at hsub
    have her : (a + (shift - valOn V f) - (valOn V g + s)) - (b - (valOn V f + r)) ∈
        ballOn P (T * (R_max + 1) ^ d * L) := by
      have hsub := sub_mem_ballOn hcerr herr
      rwa [← add_mul, ← add_mul, show (N + R_max * V.card) + N = T by unfold T; omega] at hsub
    refine Finset.mem_add.mpr ⟨valOn V g + (s - r),
      Finset.add_mem_add (valOn_mem_digitBox hg) hrt,
      (a + (shift - valOn V f) - (valOn V g + s)) - (b - (valOn V f + r)), her, ?_⟩
    abel
  calc (ballOn V N).card
      = (ballOn V N + {shift}).card := by simp
    _ ≤ (digitBox V k' + ballOn R₁ T + ballOn P (T * (R_max + 1) ^ d * L)).card :=
        Finset.card_le_card hincl
    _ ≤ (digitBox V k' + ballOn R₁ T).card *
          (ballOn P (T * (R_max + 1) ^ d * L)).card := Finset.card_add_le
    _ ≤ (digitBox V k').card * (ballOn R₁ T).card *
          (ballOn P (T * (R_max + 1) ^ d * L)).card :=
        Nat.mul_le_mul_right _ Finset.card_add_le
    _ ≤ (∏ a ∈ V, k' a) * (ballOn R₁ T).card *
          (ballOn P (T * (R_max + 1) ^ d * L)).card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_digitBox_le V k'))
    _ ≤ (∏ a ∈ V \ R₀, k a) * (ballOn R₁ T).card *
          (ballOn P (T * (R_max + 1) ^ d * L)).card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hprod_le)

end Core

end TripleSums
