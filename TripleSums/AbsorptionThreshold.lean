/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.AbsorptionPools
public import TripleSums.SquareCover

/-!
We show that a sufficiently large least prime factor puts the size of the set
in the range needed for absorption. (Section 7 of the paper.)
-/

public section

namespace TripleSums

open Finset
open scoped Pointwise

/-- A uniform set in the stated range is large on the scale needed for absorption. -/
lemma eventually_large_scale_bounds :
    ∃ P₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      P₀ ≤ (Nat.card G).minFac →
      ∀ A : Finset G, A.Nonempty → Uniform A 3 2 →
      (A.card : ℝ) ≤ (Real.log ((Nat.card G).minFac : ℝ) / Real.log 5) ^ 2 →
      let s := Real.sqrt (A.card : ℝ)
      LargeScaleBounds s ∧ 1.6 * s < Real.log ((Nat.card G).minFac : ℝ) := by
  let N := ⌈Real.exp ((10 : ℝ) ^ (25 : ℕ))⌉₊
  refine ⟨2 ^ (7 * N ^ 2 + 30) + 1, ?_⟩
  intro G _ _ _ hP A hA hU hT s
  have hupper := minFac_le_two_pow_of_uniform_three hA hU
  have hN : N ^ 2 < A.card := by
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.lt_of_succ_le (hP.trans hupper))
    omega
  have hNs : (N : ℝ) ≤ s := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast hN.le
  have eb := largeScaleBounds_of_exp_le ((Nat.le_ceil _).trans hNs)
  refine ⟨eb, ?_⟩
  have hlogP : 0 ≤ Real.log ((Nat.card G).minFac : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.minFac_pos (Nat.card G))
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hs : s ≤ Real.log ((Nat.card G).minFac : ℝ) / Real.log 5 :=
    (Real.sqrt_le_left (by positivity)).mpr hT
  rw [mul_comm]
  exact (mul_lt_mul_of_pos_left log5_gt_16' eb.hs_pos).trans_le ((le_div_iff₀ hlog5).mp hs)

end TripleSums
