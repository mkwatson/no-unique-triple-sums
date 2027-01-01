/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.MixedDigits
public import TripleSums.CoreAbsorption

/-!
We define the occupied neighbourhood of a letter and the rigidity condition used to count
diagonal pairs. (Section 7 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The neighbours of `v` in `X` whose pair sum is within `E` of a point of `A`. -/
def occupied (A E X : Finset G) (v : G) : Finset G :=
  X.filter fun w => (A ∩ ({v + w} + E)).Nonempty

/-- Two words of at most six letters with sums differing by an element of `Q` have equal counts
on `Z` whenever their counts differ by at most four on `L`. -/
def CountRigidity (Y L Z Q : Finset G) : Prop :=
  ∀ u v : Multiset G, u.card ≤ 6 → v.card ≤ 6 →
    (∀ x ∈ u, x ∈ Y) → (∀ x ∈ v, x ∈ Y) → u.sum - v.sum ∈ Q →
    (∀ a ∈ L, u.count a ≤ v.count a + 4 ∧ v.count a ≤ u.count a + 4) →
    ∀ a ∈ Z, u.count a = v.count a

end TripleSums
