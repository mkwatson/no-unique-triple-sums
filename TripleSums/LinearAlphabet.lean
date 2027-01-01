/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.ExceptionalPairs

/-!
We define a linear cover with two error sets and give a lower bound for the number of centres
at a fixed radius. (Section 7 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- A cover by pair sums with at most `C * s` letters and two signed error sets. -/
def LinearCoverAt (A : Finset G) (C : ℝ) : Prop :=
  let s := Real.sqrt (A.card : ℝ)
  let z := (Real.log s) ^ ((3 : ℝ) / 5)
  let u := (Real.log s) ^ ((1 : ℝ) / 4)
  ∃ (X D S : Finset G) (R t : ℕ),
    A ⊆ X + X + signedBall R D + signedBall t S ∧
    (X.card : ℝ) ≤ C * s ∧
    (D.card : ℝ) ≤ s * Real.exp (-9 * z) ∧
    Real.log (2 + (R : ℝ)) ≤ Real.exp (4 * z) ∧
    (S.card : ℝ) ≤ s * Real.exp (-u / 4) ∧ Real.log (2 + (t : ℝ)) ≤ Real.exp (u / 8)

/-- If the linear bound fails then all small squares leave many centres, even after enlarging
the error by a polynomial and introducing marks. -/
lemma many_centres_at_radius [Finite G] {A F : Finset G} {r : ℕ} {s C : ℝ}
    (eb : LargeScaleBounds s) (hs : s = Real.sqrt (A.card : ℝ))
    (hlog : 1.6 * s < Real.log ((Nat.card G).minFac : ℝ)) (hU : Uniform A 3 2)
    (hF : (F.card : ℝ) ≤ s * Real.exp (-13 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hr : Real.log (2 + (r : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hbad : ¬ LinearCoverAt A C) :
    ∀ (X J D : Finset G), (0 : G) ∈ X → (X.card : ℝ) ≤ C * s →
      (D.card : ℝ) ≤ s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 2) →
      A ⊆ ((X + X) ∪ J) + cost2Ball (signedBall r F) D (200 * A.card + 100) →
      s ^ (1.02 : ℝ) < ((X ∪ J).card : ℝ) := by
  intro X J D hX hsize hD hc
  by_contra! hsmall
  subst s
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) A.card)
  have hL := (projection_budget (P := (∅ : Finset G)) eb hsq (by
    simp only [card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg eb.hs_pos.le _)).2
  obtain ⟨S, t, hc', rest⟩ := absorb_at_radius eb hlog hU hX hF hr hD (by omega) hL hsmall hc
  apply hbad
  refine ⟨X, F, S, t * r, t, hc', hsize, hF.trans ?_, rest⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [eb.hs0_15]))
    eb.hs_pos.le

end TripleSums
