/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Basic

/-!
We define closed boxes and identify the signed ball with a sumset of the symmetric alphabet.
(Section 3 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise

/-- An `h`-fold Cartesian box `∏ i, U i` is closed under `h`-fold sums if every tuple in the
box admits another distinct tuple in the box with the same sum. -/
def ClosedBox {G : Type*} [AddCommGroup G] {h : ℕ} (U : Fin h → Finset G) : Prop :=
  ∀ u : Fin h → G, (∀ i, u i ∈ U i) →
    ∃ v : Fin h → G, (∀ i, v i ∈ U i) ∧ v ≠ u ∧ ∑ i, v i = ∑ i, u i

/-- The signed ball as a function of its radius for a fixed alphabet. -/
abbrev ballOn {G : Type*} [AddCommGroup G] [DecidableEq G] (F : Finset G)
    (r : ℕ) : Finset G :=
  signedBall r F

/-- The signed ball is the iterated sumset of the symmetric alphabet containing zero. -/
lemma ballOn_eq_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G] (F : Finset G) (r : ℕ) :
    ballOn F r = r • ({0} ∪ F ∪ -F) := by
  simp [ballOn, signedBall]

end TripleSums
