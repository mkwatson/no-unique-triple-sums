/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Tactic
public import TripleSums.Basic

/-!
We partition pairs by the locations of their endpoints and select a large class of pairs in a
split core. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset

/-! ### 3-label split-core pigeonhole -/

private lemma count_le_of_mem_splitCorePairs (a b : Fin 3)
    (h : (a, b) ∈ splitCorePairs) :
    ({a, b} : Multiset (Fin 3)).count 2 ≤ ({a, b} : Multiset (Fin 3)).count 0 := by
  fin_cases a <;> fin_cases b <;> revert h <;> decide

private lemma count_of_not_mem_splitCorePairs (a b : Fin 3)
    (h : (a, b) ∉ splitCorePairs) :
    ({a, b} : Multiset (Fin 3)).count 0 = 0 ∧
      1 ≤ ({a, b} : Multiset (Fin 3)).count 2 := by
  fin_cases a <;> fin_cases b <;> revert h <;> decide

/-- Count a label in six entries by summing over the three pairs. -/
private lemma count_three_pairs_fin_three (a₁ b₁ a₂ b₂ a₃ b₃ t : Fin 3) :
    ({a₁, b₁, a₂, b₂, a₃, b₃} : Multiset (Fin 3)).count t =
      ({a₁, b₁} : Multiset (Fin 3)).count t +
      ({a₂, b₂} : Multiset (Fin 3)).count t +
      ({a₃, b₃} : Multiset (Fin 3)).count t := by
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

/-- Count a label in four entries by summing over the two pairs. -/
private lemma count_two_pairs_fin_three (a₁ b₁ a₂ b₂ t : Fin 3) :
    ({a₁, b₁, a₂, b₂} : Multiset (Fin 3)).count t =
      ({a₁, b₁} : Multiset (Fin 3)).count t +
      ({a₂, b₂} : Multiset (Fin 3)).count t := by
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

/-- Pigeonhole principle for repartitioning pairs on `splitCorePairs`. -/
theorem split_core_pigeonhole :
    (∀ (a₁ b₁ a₂ b₂ a₃ b₃ : Fin 3),
      (a₁, b₁) ∈ splitCorePairs → (a₂, b₂) ∈ splitCorePairs →
      (a₃, b₃) ∈ splitCorePairs →
      ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : Fin 3),
        ({a₁, b₁, a₂, b₂, a₃, b₃} : Multiset (Fin 3)) =
          {x₁, y₁, x₂, y₂, x₃, y₃} →
        (x₁, y₁) ∉ splitCorePairs →
        (x₂, y₂) ∈ splitCorePairs ∨ (x₃, y₃) ∈ splitCorePairs) ∧
    (∀ (a₁ b₁ a₂ b₂ : Fin 3),
      (a₁, b₁) ∈ splitCorePairs → (a₂, b₂) ∈ splitCorePairs →
      ∀ (x₁ y₁ x₂ y₂ : Fin 3),
        ({a₁, b₁, a₂, b₂} : Multiset (Fin 3)) = {x₁, y₁, x₂, y₂} →
        (x₁, y₁) ∈ splitCorePairs ∨ (x₂, y₂) ∈ splitCorePairs) := by
  constructor
  · intro a₁ b₁ a₂ b₂ a₃ b₃ hleft hright hthird x₁ y₁ x₂ y₂ x₃ y₃ heq hx1
    by_contra hnone
    push Not at hnone
    obtain ⟨hx2, hx3⟩ := hnone
    have ha1 := count_le_of_mem_splitCorePairs a₁ b₁ hleft
    have ha2 := count_le_of_mem_splitCorePairs a₂ b₂ hright
    have ha3 := count_le_of_mem_splitCorePairs a₃ b₃ hthird
    have hb1 := count_of_not_mem_splitCorePairs x₁ y₁ hx1
    have hb2 := count_of_not_mem_splitCorePairs x₂ y₂ hx2
    have hb3 := count_of_not_mem_splitCorePairs x₃ y₃ hx3
    have hc0 := congrArg (Multiset.count (0 : Fin 3)) heq
    have hc2 := congrArg (Multiset.count (2 : Fin 3)) heq
    rw [count_three_pairs_fin_three, count_three_pairs_fin_three] at hc0 hc2
    omega
  · intro a₁ b₁ a₂ b₂ hleft hright x₁ y₁ x₂ y₂ heq
    by_contra hnone
    push Not at hnone
    obtain ⟨hx1, hx2⟩ := hnone
    have ha1 := count_le_of_mem_splitCorePairs a₁ b₁ hleft
    have ha2 := count_le_of_mem_splitCorePairs a₂ b₂ hright
    have hb1 := count_of_not_mem_splitCorePairs x₁ y₁ hx1
    have hb2 := count_of_not_mem_splitCorePairs x₂ y₂ hx2
    have hc0 := congrArg (Multiset.count (0 : Fin 3)) heq
    have hc2 := congrArg (Multiset.count (2 : Fin 3)) heq
    rw [count_two_pairs_fin_three, count_two_pairs_fin_three] at hc0 hc2
    omega

/-! ### 4-label split-core pigeonhole for `(W₁ × K) ∪ (U₂ × (U₂ ∪ I₂))` -/

/-- The allowed label pairs on `Fin 4` modeling `(W₁ × K) ∪ (U₂ × (U₂ ∪
  I₂))`, with label `0`
for `W₁`, label `1` for `U₂`, label `2` for `I₁`, and label `3` for `I₂`. -/
def fourPartPairs : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p =>
    p.1 = 0 ∨ p.2 = 0 ∨ ((p.1 = 1 ∨ p.2 = 1) ∧ p.1 ≠ 2 ∧ p.2 ≠ 2)

/-- An allowed pair has enough core labels to balance its wing labels. -/
private lemma count_of_mem_fourPartPairs (a b : Fin 4) (h : (a, b) ∈ fourPartPairs) :
    ({a, b} : Multiset (Fin 4)).count 2 ≤ ({a, b} : Multiset (Fin 4)).count 0 ∧
      ({a, b} : Multiset (Fin 4)).count 2 + ({a, b} : Multiset (Fin 4)).count 3 ≤
        ({a, b} : Multiset (Fin 4)).count 0 + ({a, b} : Multiset (Fin 4)).count 1 := by
  fin_cases a <;> fin_cases b <;> revert h <;> decide

/-- A forbidden pair misses label zero and meets one of the two wings. -/
private lemma count_of_not_mem_fourPartPairs (a b : Fin 4) (h : (a, b) ∉ fourPartPairs) :
    ({a, b} : Multiset (Fin 4)).count 0 = 0 ∧
      (1 ≤ ({a, b} : Multiset (Fin 4)).count 2 ∨
        (({a, b} : Multiset (Fin 4)).count 1 = 0 ∧
          2 ≤ ({a, b} : Multiset (Fin 4)).count 3)) := by
  fin_cases a <;> fin_cases b <;> revert h <;> decide

/-- Count a label in six entries by summing over the three pairs. -/
private lemma count_three_pairs_fin_four (a₁ b₁ a₂ b₂ a₃ b₃ t : Fin 4) :
    ({a₁, b₁, a₂, b₂, a₃, b₃} : Multiset (Fin 4)).count t =
      ({a₁, b₁} : Multiset (Fin 4)).count t +
      ({a₂, b₂} : Multiset (Fin 4)).count t +
      ({a₃, b₃} : Multiset (Fin 4)).count t := by
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

/-- Count a label in four entries by summing over the two pairs. -/
private lemma count_two_pairs_fin_four (a₁ b₁ a₂ b₂ t : Fin 4) :
    ({a₁, b₁, a₂, b₂} : Multiset (Fin 4)).count t =
      ({a₁, b₁} : Multiset (Fin 4)).count t +
      ({a₂, b₂} : Multiset (Fin 4)).count t := by
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  ring

/-- Four-label split-core pair partition pigeonhole, needed whenever Proposition 2.3 absorbs
into the four-part core `(W₁ + K) ∪ (U₂ + (U₂ ∪ I₂))`. -/
theorem split_core_pigeonhole_four :
    (∀ (a₁ b₁ a₂ b₂ a₃ b₃ : Fin 4),
      (a₁, b₁) ∈ fourPartPairs → (a₂, b₂) ∈ fourPartPairs →
      (a₃, b₃) ∈ fourPartPairs →
      ∀ (x₁ y₁ x₂ y₂ x₃ y₃ : Fin 4),
        ({a₁, b₁, a₂, b₂, a₃, b₃} : Multiset (Fin 4)) =
          {x₁, y₁, x₂, y₂, x₃, y₃} →
        (x₁, y₁) ∉ fourPartPairs →
        (x₂, y₂) ∈ fourPartPairs ∨ (x₃, y₃) ∈ fourPartPairs) ∧
    (∀ (a₁ b₁ a₂ b₂ : Fin 4),
      (a₁, b₁) ∈ fourPartPairs → (a₂, b₂) ∈ fourPartPairs →
      ∀ (x₁ y₁ x₂ y₂ : Fin 4),
        ({a₁, b₁, a₂, b₂} : Multiset (Fin 4)) = {x₁, y₁, x₂, y₂} →
        (x₁, y₁) ∈ fourPartPairs ∨ (x₂, y₂) ∈ fourPartPairs) := by
  constructor
  · intro a₁ b₁ a₂ b₂ a₃ b₃ hleft hright hthird x₁ y₁ x₂ y₂ x₃ y₃ heq hx1
    by_contra hnone
    push Not at hnone
    obtain ⟨hx2, hx3⟩ := hnone
    have ha1 := count_of_mem_fourPartPairs a₁ b₁ hleft
    have ha2 := count_of_mem_fourPartPairs a₂ b₂ hright
    have ha3 := count_of_mem_fourPartPairs a₃ b₃ hthird
    have hb1 := count_of_not_mem_fourPartPairs x₁ y₁ hx1
    have hb2 := count_of_not_mem_fourPartPairs x₂ y₂ hx2
    have hb3 := count_of_not_mem_fourPartPairs x₃ y₃ hx3
    have hc0 := congrArg (Multiset.count (0 : Fin 4)) heq
    have hc1 := congrArg (Multiset.count (1 : Fin 4)) heq
    have hc2 := congrArg (Multiset.count (2 : Fin 4)) heq
    have hc3 := congrArg (Multiset.count (3 : Fin 4)) heq
    rw [count_three_pairs_fin_four, count_three_pairs_fin_four] at hc0 hc1 hc2 hc3
    omega
  · intro a₁ b₁ a₂ b₂ hleft hright x₁ y₁ x₂ y₂ heq
    by_contra hnone
    push Not at hnone
    obtain ⟨hx1, hx2⟩ := hnone
    have ha1 := count_of_mem_fourPartPairs a₁ b₁ hleft
    have ha2 := count_of_mem_fourPartPairs a₂ b₂ hright
    have hb1 := count_of_not_mem_fourPartPairs x₁ y₁ hx1
    have hb2 := count_of_not_mem_fourPartPairs x₂ y₂ hx2
    have hc0 := congrArg (Multiset.count (0 : Fin 4)) heq
    have hc1 := congrArg (Multiset.count (1 : Fin 4)) heq
    have hc2 := congrArg (Multiset.count (2 : Fin 4)) heq
    have hc3 := congrArg (Multiset.count (3 : Fin 4)) heq
    rw [count_two_pairs_fin_four, count_two_pairs_fin_four] at hc0 hc1 hc2 hc3
    omega

end TripleSums
