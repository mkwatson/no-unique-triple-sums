/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.LinearAlphabet

/-!
We estimate the radius required to cover the set by translates of a thin rectangle. (Section 7
of the paper.)
-/

public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A F P J W H : Finset G} {s x : ℝ} {r : ℕ}

attribute [local irreducible] Cost2 cost2Ball

/-- The polynomial radius in the large-wing lemma fits the fine budget. -/
lemma reciprocal_radius_bound (eb : LargeScaleBounds s) {x : ℝ}
    (hlo : s ^ (-(1 : ℝ) / 100) < x) :
    Real.exp 80 * (4 / x) ^ (112 : ℕ) ≤ s ^ (4 : ℝ) := by
  have hs := eb.hs_pos
  have hleft := eb.hs_gt1.le
  have hx := lt_trans (Real.rpow_pos_of_pos hs _) hlo
  have hinv : 4 / x ≤ s ^ (0.02 : ℝ) := by
    apply (div_le_iff₀ hx).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo.le (by positivity))
    rw [← Real.rpow_add hs]
    exact le_trans (by norm_num) (eb.hconst_le_rpow.trans
      (Real.rpow_le_rpow_of_exponent_le hleft (by norm_num)))
  have hSizeLower : Real.exp 80 ≤ s := by
    calc
      _ ≤ Real.exp (Real.log s) := Real.exp_le_exp.mpr (by linarith only [eb.hlogs_25])
      _ = s := Real.exp_log hs
  apply le_trans (mul_le_mul hSizeLower (pow_le_pow_left₀ (by positivity) hinv 112)
    (by positivity) hs.le)
  rw [← Real.rpow_mul_natCast hs.le, mul_comm, ← Real.rpow_add_one hs.ne']
  exact Real.rpow_le_rpow_of_exponent_le hleft (by norm_num)

end TripleSums
