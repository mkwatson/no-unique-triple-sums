/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Diagonal

/-!
We charge changes of the digit count to a decrease of the alphabet and trim the exceptional
letters. (Section 7 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

variable {U Y L Q : Finset G} {p v : Multiset G} {n : ℕ}

/-- The letters still under consideration on which two words differ. -/
def changes (U : Finset G) (p v : Multiset G) :=
  U.filter fun a => p.count a ≠ v.count a

/-- A comparison of the kind tested by `CountRigidity`. -/
structure Comparison (Y L Q : Finset G) (p v : Multiset G) : Prop where
  small_left : p.card ≤ 6
  small_right : v.card ≤ 6
  left : ∀ a ∈ p, a ∈ Y
  right : ∀ a ∈ v, a ∈ Y
  error : p.sum - v.sum ∈ Q
  digits : ∀ a ∈ L, p.count a ≤ v.count a + 4 ∧ v.count a ≤ p.count a + 4

/-- The cost of a change restricted to `U`, with at most six omitted letters on each side. -/
def changeError (Y U Q : Finset G) :=
  Q + ((6 : ℕ) • insert 0 (Y \ U) - (6 : ℕ) • insert 0 (Y \ U))

/-- At step `n`, any digit saving on disjoint sets of size at most twelve can pay for deleting
at most the difference between two successive budgets. -/
def DigitBudget (Y Q : Finset G) (b : ℕ → ℕ) : Prop :=
  ∀ n < 12, ∀ U ⊆ Y, Y.card ≤ U.card + b (n + 1) → ∀ m ≤ Y.card, ∀ C : Finset G,
    digitBox Y (fun _ => 5) ⊆ C + m • changeError Y U Q →
    C.card * (5 ^ 12) ^ m ≤ 5 ^ Y.card * (5 ^ 12 - 1) ^ m →
    b (n + 1) + m * 12 ≤ b n

omit [AddCommGroup G] in
lemma changes_size (hp : p.card ≤ 6) (hv : v.card ≤ 6) : (changes U p v).card ≤ 12 := by
  have hu : changes U p v ⊆ p.toFinset ∪ v.toFinset := by
    intro a ha
    by_contra hn
    simp only [mem_union, Multiset.mem_toFinset, not_or] at hn
    exact (mem_filter.mp ha).2 (by simp [hn.1, hn.2])
  have := (card_le_card hu).trans (card_union_le _ _)
  have := p.toFinset_card_le
  have := v.toFinset_card_le
  omega

lemma omitted (hp : p.card ≤ 6) (hy : ∀ a ∈ p, a ∈ Y) :
    p.sum - valOn U (fun a => p.count a) ∈ (6 : ℕ) • insert 0 (Y \ U) := by
  let t := p.filter fun a => a ∈ U
  let w := p.filter fun a => a ∉ U
  have ht : t.toFinset ⊆ U := fun a ha =>
    (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ha)).2
  have eq : t.sum = valOn U (fun a => p.count a) := by
    rw [sum_multiset_count_of_subset t U ht]
    exact sum_congr rfl fun a ha => by simp [t, ha]
  have he : t + w = p := Multiset.filter_add_not _ _
  have hw : w.card ≤ 6 := by
    rw [← he, Multiset.card_add] at hp
    omega
  rw [← eq, show p.sum = t.sum + w.sum by rw [← Multiset.sum_add, he], add_sub_cancel_left]
  apply nsmul_subset_nsmul_of_zero (mem_insert_self _ _) hw
  refine multiset_sum_mem_nsmul rfl ?_
  intro a ha
  obtain ⟨h, h'⟩ := Multiset.mem_filter.mp ha
  exact mem_insert_of_mem (mem_sdiff.mpr ⟨hy a h, h'⟩)

lemma Comparison.pattern (h : Comparison Y L Q p v) (hu : U ⊆ L) (hl : L ⊆ Y) :
    ∃ f g : G → ℕ, (∀ a ∈ Y, f a < 5) ∧ (∀ a ∈ Y, g a < 5) ∧
      valOn Y f - valOn Y g ∈ changeError Y U Q ∧
      (Y.filter fun a => f a ≠ g a) = changes U p v := by
  let f (a : G) := if a ∈ U then p.count a - v.count a else 0
  let g (a : G) := if a ∈ U then v.count a - p.count a else 0
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · intro a _
    by_cases ha : a ∈ U
    · simp only [f, ite_eq_left ha]
      have := h.digits a (hu ha)
      omega
    simp [f, ha]
  · intro a _
    by_cases ha : a ∈ U
    · simp only [g, ite_eq_left ha]
      have := h.digits a (hu ha)
      omega
    simp [g, ha]
  · have eq : valOn Y f - valOn Y g =
        valOn U (fun a => p.count a) - valOn U (fun a => v.count a) := by
      unfold valOn
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine (sum_subset (hu.trans hl) (f := fun a => f a • a - g a • a)
        (fun a _ ha => by simp [f, g, ha])).symm.trans ?_
      refine sum_congr rfl fun a ha => ?_
      simp only [f, g, ite_eq_left ha]
      rcases le_total (p.count a) (v.count a) with h | h
      · rw [Nat.sub_eq_zero_of_le h, zero_smul, sub_nsmul a h]
        abel
      rw [Nat.sub_eq_zero_of_le h, zero_smul, sub_nsmul a h, sub_zero, sub_eq_add_neg]
    rw [eq, changeError]
    convert add_mem_add h.error (sub_mem_sub (omitted (U := U) h.small_right h.right)
      (omitted (U := U) h.small_left h.left)) using 1
    abel
  ext a
  by_cases ha : a ∈ U
  · simp only [changes, mem_filter, f, g, hl (hu ha), ha, true_and, ite_true]
    omega
  simp [f, g, ha, changes]

omit [AddCommGroup G] in
lemma maximal_changes {S : Finset (Finset G)} :
    ∃ I ⊆ S, (I : Set (Finset G)).PairwiseDisjoint id ∧
      ∀ X ∈ S, X.Nonempty → ¬ X ⊆ U \ I.biUnion id := by
  classical
  let F := S.powerset.filter fun (I : Finset (Finset G)) => (I : Set (Finset G)).PairwiseDisjoint id
  have hem : ∅ ∈ F := by simp [F]
  obtain ⟨I, hi, hbest⟩ := exists_max_image F card ⟨_, hem⟩
  obtain ⟨hi, hd⟩ := mem_filter.mp hi
  refine ⟨I, mem_powerset.mp hi, hd, ?_⟩
  intro X hx hn hsub
  have hdis : ∀ Y ∈ I, Disjoint X Y := by
    intro Y hy
    exact disjoint_left.mpr fun a ha ha' => (mem_sdiff.mp (hsub ha)).2
      (mem_biUnion.mpr ⟨Y, hy, ha'⟩)
  have hxi : X ∉ I := fun h => by
    obtain ⟨a, ha⟩ := hn
    exact disjoint_left.mp (hdis X h) ha ha
  have hnew : insert X I ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx (mem_powerset.mp hi)), ?_⟩
    rw [coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨hd, fun Y hy _ => hdis Y hy⟩
  simpa [hxi] using hbest _ hnew

omit [AddCommGroup G] in
lemma changes_shrink {I : Finset (Finset G)} (h : (changes U p v).card ≤ n + 1)
    (hit : (changes U p v).Nonempty → ¬ changes U p v ⊆ U \ I.biUnion id) :
    (changes (U \ I.biUnion id) p v).card ≤ n := by
  have hs : changes (U \ I.biUnion id) p v ⊆ changes U p v := by
    exact fun a ha => mem_filter.mpr
      ⟨sdiff_subset (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
  obtain he | he := (changes U p v).eq_empty_or_nonempty
  · exact (card_le_card hs).trans (by simp [he] : (changes U p v).card ≤ n)
  have hlt := card_lt_card (show changes (U \ I.biUnion id) p v ⊂ changes U p v from
    ⟨hs, fun h' => hit he (h'.trans (filter_subset _ _))⟩)
  omega

/-- At each of twelve steps, the decrease in `b` covers twelve times the number of pairwise
disjoint nonempty change sets. -/
def PaysForChanges (Y L Q : Finset G) (b : ℕ → ℕ) : Prop :=
  ∀ n < 12, ∀ U ⊆ L, Y.card ≤ U.card + b (n + 1) → ∀ I : Finset (Finset G),
    (I : Set (Finset G)).PairwiseDisjoint id →
    (∀ X ∈ I, X.Nonempty ∧ ∃ p v, Comparison Y L Q p v ∧ X = changes U p v) →
    b (n + 1) + I.card * 12 ≤ b n
/-- A maximal disjoint family decreases the maximum remaining size of every nonempty support by
one. Apply this to the original comparisons each time. -/
lemma trim_changes {b : ℕ → ℕ} (hp : PaysForChanges Y L Q b)
    (hn : n ≤ 12) (hu : U ⊆ L) (hb : Y.card ≤ U.card + b n)
    (hs : ∀ p v, Comparison Y L Q p v → (changes U p v).card ≤ n) :
    ∃ Z ⊆ L, Y.card ≤ Z.card + b 0 ∧ CountRigidity Y L Z Q := by
  classical
  induction n generalizing U with
  | zero =>
    refine ⟨U, hu, hb, ?_⟩
    intro p v hl hr hleft hright he hd a ha
    by_contra h
    exact (not_lt_of_ge (hs p v ⟨hl, hr, hleft, hright, he, hd⟩))
      (card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, h⟩⟩)
  | succ n ih =>
    let S := U.powerset.filter fun X =>
      X.Nonempty ∧ ∃ p v, Comparison Y L Q p v ∧ X = changes U p v
    obtain ⟨I, hi, hd, hmax⟩ := maximal_changes (U := U) (S := S)
    have hmem := fun X (hx : X ∈ I) => (mem_filter.mp (hi hx)).2
    have hcost := hp n hn U hu hb I hd hmem
    have hcard : (I.biUnion id).card ≤ I.card * 12 := by
      apply card_biUnion_le_card_mul
      intro X hx
      obtain ⟨p, v, h, rfl⟩ := (hmem X hx).2
      exact changes_size h.small_left h.small_right
    refine ih (by omega) (U := U \ I.biUnion id) (sdiff_subset.trans hu) ?_ ?_
    · have := card_le_card_sdiff_add_card (s := U) (t := I.biUnion id)
      omega
    intro p v h
    apply changes_shrink (hs p v h)
    intro hw
    exact hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      hw, p, v, h, rfl⟩) hw

end TripleSums
