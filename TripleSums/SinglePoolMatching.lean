/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Balls
public import TripleSums.Matching

/-!
We prove short-sum matching for a single set of marks and count the exceptional letters for
sums of bounded length. (Section 3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Short-sum matching predicate at shift `h` and arity `n`: outside an exceptional set `X` of
bounded size, every short equation `h + y - s.sum ∈ ballOn P r` forces either `y` near an
element of `X`, `y` near an output letter `a ∈ s`, or `h` near a submultiset `w ≤ s` of size at
most `n - 2`. -/
def MatchesOn (V P Q : Finset G) (qMax r m n : ℕ) (h : G) : Prop :=
  ∃ X : Finset G, X.card ≤ (2 * m + 1) ^ n ∧
    ∀ y ∈ V, ∀ s : Multiset G, s.card = n → (∀ a ∈ s, a ∈ V) →
      h + y - s.sum ∈ ballOn P r →
      (∃ x ∈ X, y - x ∈ ballOn Q (2 * r + qMax + 1)) ∨
      (∃ a ∈ s, y - a ∈ ballOn Q (2 * r + qMax + 1)) ∨
      (∃ w ≤ s, w.card + 2 ≤ n ∧ h - w.sum ∈ ballOn Q (2 * r + qMax + 1))

/-- Short-sum matching for arbitrary maximum output length `qMax`. Given an alphabet `V`
containing `0` with `|V| ≤ c * d`, a shift family `H`, and an error ball `ballOn P r` with `|(H
- qMax • V)| * d ^ (qMax + 1) < 4 ^ q`, there exists a mark set `D` of size at most `(qMax + 1)
* q * (2 * c)` such that every shift `h ∈ H` and every arity `n ≤ qMax` satisfies `MatchesOn V
P (P ∪ D) qMax r ((qMax + 1) * d ^ (qMax + 1)) n h`. -/
theorem short_sum_matching (V H P : Finset G) (qMax r c d q : ℕ) (hV_mem : 0 ∈ V)
    (hc : V.card ≤ c * d) (pc : 0 < c) (pd : 0 < d)
    (hq : (H - qMax • V).card * d ^ (qMax + 1) < 4 ^ q) :
    ∃ D : Finset G, D.card ≤ (qMax + 1) * (q * (2 * c)) ∧
      ∀ h ∈ H, ∀ n ≤ qMax,
        MatchesOn V P (P ∪ D) qMax r ((qMax + 1) * d ^ (qMax + 1)) n h := by
  simpa only [MatchesOn, Matches, Cost2,
    nsmul_zero, zero_add] using matching qMax V H 0 P
      (mem_singleton_self 0) (by simp) hV_mem (r := r) hc pc pd hq

/-- For a separated set, each exceptional point covers at most one letter. -/
lemma card_near_exceptional_le {S Q X : Finset G} {R : ℕ}
    (hsep : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ - y₂ ∈ ballOn Q (2 * R) → y₁ = y₂) :
    (S.filter fun y => ∃ x ∈ X, y - x ∈ ballOn Q R).card ≤ X.card := by
  classical
  let E := S.filter fun y => ∃ x ∈ X, y - x ∈ ballOn Q R
  have hex : ∀ y : E, ∃ x ∈ X, y.val - x ∈ ballOn Q R :=
    fun y => (Finset.mem_filter.mp y.prop).2
  choose g hgX hgd using hex
  have hginj : Function.Injective g := by
    intro y₁ y₂ heq
    have hdiff : y₁.val - y₂.val ∈ ballOn Q (2 * R) := by
      have hgdSpec := hgd y₁
      have hgdSpec' := hgd y₂
      rw [← heq] at hgdSpec'
      have hsub := sub_mem_ballOn hgdSpec hgdSpec'
      rw [show y₁.val - g y₁ - (y₂.val - g y₁) = y₁.val - y₂.val by abel,
        ← two_mul] at hsub
      exact hsub
    exact Subtype.ext (hsep y₁.val (Finset.mem_filter.mp y₁.prop).1
      y₂.val (Finset.mem_filter.mp y₂.prop).1 hdiff)
  have himg : Finset.univ.image g ⊆ X := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact hgX y
  calc E.card = Fintype.card E := (Fintype.card_coe E).symm
    _ = (Finset.univ.image g).card := by rw [Finset.card_image_of_injective _ hginj]; simp
    _ ≤ X.card := Finset.card_le_card himg

end TripleSums
