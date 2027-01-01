/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.WingAbsorption

/-!
We bound the size of the error sets needed to remove a rectangular part of a square cover.
(Section 7 of the paper.)
-/

public section

namespace TripleSums

open Finset
open scoped Pointwise

/-- The radii and number of marks after single-letter absorption meet the two-pool bounds. -/
lemma absorption_pool_bounds {s : ℝ} (eb : LargeScaleBounds s) {r t : ℕ} {p : ℝ}
    (hr : Real.log (2 + (r : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (ht : (t : ℝ) ≤ s ^ (181 : ℝ))
    (hp : p ≤ s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 2) + s ^ ((999 : ℝ) / 1000)) :
    Real.log (2 + ((t * r : ℕ) : ℝ)) ≤ Real.exp (4 * (Real.log s) ^ ((3 : ℝ) / 5)) ∧
    p ≤ s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 4) ∧
    Real.log (2 + (t : ℝ)) ≤ Real.exp (((Real.log s) ^ ((1 : ℝ) / 4)) / 8) := by
  let u := (Real.log s) ^ ((1 : ℝ) / 4)
  let z := (Real.log s) ^ ((3 : ℝ) / 5)
  obtain ⟨hu, _, huLog, huExp⟩ := u0_bounds eb
  have htLog : Real.log (2 + (t : ℝ)) ≤ 200 * Real.log s := by
    have hpow : 1 ≤ s ^ (181 : ℝ) := Real.one_le_rpow eb.hs_gt1.le (by norm_num)
    have h := Real.log_le_log (show 0 < 2 + (t : ℝ) by positivity)
      (show 2 + (t : ℝ) ≤ 3 * s ^ (181 : ℝ) by linarith only [ht, hpow])
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow eb.hs_pos] at h
    linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3), eb.hlogs_25]
  refine ⟨?_, ?_, htLog.trans huLog⟩
  · have hprod : 2 + ((t * r : ℕ) : ℝ) ≤ (2 + (t : ℝ)) * (2 + (r : ℝ)) := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) r]
    have h := Real.log_le_log (by positivity) hprod
    rw [Real.log_mul (by positivity) (by positivity)] at h
    have hm : Real.exp (3.5 * z) ≤ Real.exp (3.6 * z) :=
      Real.exp_le_exp.mpr (by unfold z; linarith only [eb.hs0_15])
    have hz : 2 ≤ Real.exp (0.4 * z) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      unfold z
      linarith only [eb.hs0_15]
    have hdouble := mul_le_mul_of_nonneg_right hz (Real.exp_pos (3.6 * z)).le
    rw [← Real.exp_add, show 0.4 * z + 3.6 * z = 4 * z by ring] at hdouble
    unfold z at hdouble hm
    linarith only [h, htLog, hr, hm, hdouble, eb.hlogs_le_exp35, eb.hlogs_25]
  · have hconst_le : 2 ≤ Real.exp (u / 4) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      unfold u
      linarith only [hu]
    have hd := mul_le_mul_of_nonneg_right hconst_le
      (mul_nonneg eb.hs_pos.le (Real.exp_pos (-u / 2)).le)
    rw [mul_left_comm (Real.exp _) s, ← Real.exp_add,
      show u / 4 + -u / 2 = -u / 4 by ring] at hd
    have ha := Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le
      (show (999 : ℝ) / 1000 ≤ 9995 / 10000 by norm_num)
    unfold u at hd
    linarith only [hp, ha, huExp, hd]

end TripleSums
