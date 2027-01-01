/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval

/-!
Section 1 expresses uniformity in terms of multisets. Here we also fix the notation for signed
balls, occupied pairs and neighbourhoods used throughout the proof.
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

/-- Every sum of `h` elements of `A` has at least `k` multiset representations in `A`. -/
def Uniform {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (h k : ℕ) : Prop :=
  ∀ t ∈ h • A, ∃ W : Finset (Multiset G), k ≤ W.card ∧
    ∀ v ∈ W, v.card = h ∧ (∀ x ∈ v, x ∈ A) ∧ v.sum = t

/-- Sums of at most `r` terms from `F` and its negative, with repetitions allowed. -/
def signedBall {G : Type*} [AddCommGroup G] [DecidableEq G] (r : ℕ) (F : Finset G) : Finset G :=
  r • insert 0 (F ∪ -F)

/-- The least common multiple of the integers `1, 2, ..., D`. -/
def lcmUpTo (D : ℕ) : ℕ :=
  (Finset.Icc 1 D).lcm id

/-- The allowed label pairs on `Fin 3` modeling `(V_core × V_core) ∪ (W_tiny × V)`, with label
`0` for `W_tiny`, label `1` for `V_core`, and label `2` for `Q`: all pairs other than `(1, 2)`,
`(2, 1)`, and `(2, 2)`. -/
def splitCorePairs : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter fun p => p.1 = 0 ∨ p.2 = 0 ∨ (p.1 = 1 ∧ p.2 = 1)

/-- The neighborhood of `v` restricted to an ambient finite vertex set `W` under `adj`. -/
def nbhdIn {α : Type*} (W : Finset α) (adj : α → α → Prop)
    [DecidableRel adj] (v : α) : Finset α :=
  W.filter (adj v)

end TripleSums
