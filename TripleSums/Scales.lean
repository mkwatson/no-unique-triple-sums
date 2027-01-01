/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.CoreCompression
public import TripleSums.AbsorptionThreshold

/-!
We choose the two matching scales and verify the inequalities needed for absorption. (Section 7
of the paper.)
-/

public section

namespace TripleSums

open Finset
open scoped Pointwise

variable {s : ℝ}

/-- Common parameters for the two uses of short sums. -/
lemma choose_scales (eb : LargeScaleBounds s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb1 : b ≤ 0.5) (hab : a + b ≤ 1.02) {n : ℕ} (hn : (n : ℝ) ≤ s ^ (a + b)) :
    ∃ c d q f : ℕ, 0 < c ∧ 0 < d ∧ n ≤ c * d ∧ n ^ 11 * d ^ 7 < 4 ^ q ∧
      7 ^ f * n < 8 ^ f ∧ (1000 : ℝ) ^ f ≤ s ^ (150 : ℝ) ∧
      ((f * (26 * q * c) + 28 * (q * (2 * c)) : ℕ) : ℝ) ≤ s ^ (a + 0.00001) ∧
      (((2 * (7 * d ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ s ^ (42 * b + 0.00001) := by
  let c := ⌈s ^ a⌉₊
  let d := ⌈s ^ b⌉₊
  let q := ⌈40 * Real.log s⌉₊
  let f := ⌈12 * Real.log s⌉₊
  have hs := eb.hs_pos
  have hleft := eb.hs_gt1.le
  have hl : 1 ≤ Real.log s := by linarith only [eb.hlogs_25]
  have mono : ∀ {x y : ℝ}, x ≤ y → s ^ x ≤ s ^ y :=
    fun h => Real.rpow_le_rpow_of_exponent_le hleft h
  have ceil2 : ∀ {x : ℝ}, 0 ≤ x → (⌈s ^ x⌉₊ : ℝ) ≤ 2 * s ^ x := by
    intro x hx
    linarith only [Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hs x).le, Real.one_le_rpow hleft hx]
  have hc : 0 < c := Nat.ceil_pos.mpr (by positivity)
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have hd' : (d : ℝ) ≤ 2 * s ^ b := ceil2 hb
  have hn' := hn.trans (mono hab)
  have hq : 40 * Real.log s ≤ q := Nat.le_ceil _
  have hf : 12 * Real.log s ≤ f := Nat.le_ceil _
  have hf' : (f : ℝ) ≤ 13 * Real.log s := by
    have hh : (f : ℝ) < 12 * Real.log s + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  refine ⟨c, d, q, f, hc, hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.rpow_add hs] at hn
    exact_mod_cast hn.trans (mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity)
      (Nat.cast_nonneg _))
  · have hd1 : (d : ℝ) ≤ s := by
      calc
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ b := hd'.trans
          (mul_le_mul_of_nonneg_right (le_trans (by norm_num) eb.hconst_le_rpow) (by positivity))
        _ ≤ s ^ (1 : ℝ) := by rw [← Real.rpow_add hs]; exact mono (by linarith)
        _ = s := Real.rpow_one _
    have hbig : s ^ (29 : ℕ) < (4 : ℝ) ^ q := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      nlinarith only [hq, hl, Real.log_two_gt_d9]
    have hn2 : (n : ℝ) ≤ s ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact hn'.trans (mono (by norm_num))
    have hprod : (n : ℝ) ^ 11 * (d : ℝ) ^ 7 ≤ s ^ (29 : ℕ) := by
      calc
        _ ≤ (s ^ (2 : ℕ)) ^ 11 * s ^ 7 := by gcongr
        _ = _ := by rw [← pow_mul, ← pow_add]
    exact_mod_cast hprod.trans_lt hbig
  · have hLogRatio := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (8 / 7 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at hLogRatio
    have hdil : s ^ (1.02 : ℝ) < (8 / 7 : ℝ) ^ f := by
      rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_rpow hs, Real.log_pow]
      nlinarith only [hLogRatio, hf, hl]
    have hratio := hn'.trans_lt hdil
    rw [div_pow, lt_div_iff₀ (by positivity), mul_comm] at hratio
    exact_mod_cast hratio
  · have hLogBound : Real.log 1000 ≤ 10 := by
      have h := Real.log_le_log (by norm_num) (show (1000 : ℝ) ≤ 2 ^ 10 by norm_num)
      rw [Real.log_pow] at h
      push_cast at h
      linarith only [h, Real.log_two_lt_d9]
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_rpow hs]
    nlinarith only [hLogBound, hf', hl, Nat.cast_nonneg (α := ℝ) f]
  · have hq' : (q : ℝ) ≤ 41 * Real.log s := by
      have hh : (q : ℝ) < 40 * Real.log s + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hfq : (f : ℝ) * 26 + 56 ≤ 400 * Real.log s := by linarith only [hf', hl]
    have hc' : (c : ℝ) ≤ 2 * s ^ a := ceil2 ha
    have hL : 0 ≤ Real.log s := by linarith
    push_cast
    calc
      _ = ((f : ℝ) * 26 + 56) * q * c := by ring
      _ ≤ (400 * Real.log s) * (41 * Real.log s) * (2 * s ^ a) := by gcongr
      _ = 32800 * Real.log s * Real.log s * s ^ a := by ring
      _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((1 : ℝ) / 1000000) *
          s ^ ((1 : ℝ) / 1000000) * s ^ a := by
        have h := eb.hlogs_le_rpow
        gcongr
        exact le_trans (by norm_num) eb.hconst_le_rpow
      _ ≤ _ := by
        rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
        exact mono (by linarith)
  · have hd7 := one_le_pow₀ (show (1 : ℝ) ≤ d by exact_mod_cast hd) (n := 7)
    push_cast
    calc
      _ ≤ (15 * (d : ℝ) ^ 7) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hd7]) _
      _ = 15 ^ 6 * (d : ℝ) ^ 42 := by rw [mul_pow, ← pow_mul]
      _ ≤ 15 ^ 6 * (2 * s ^ b) ^ 42 := by gcongr
      _ = (15 ^ 6 * 2 ^ 42) * (s ^ b) ^ 42 := by rw [mul_pow, mul_assoc]
      _ ≤ s ^ ((1 : ℝ) / 1000000) * (s ^ b) ^ 42 :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) eb.hconst_le_rpow) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hs.le, ← Real.rpow_add hs]
        exact mono (by push_cast; linarith)

/-- The second scale allows a polynomial initial radius. -/
lemma absorption_scales (eb : LargeScaleBounds s) {n r : ℕ}
    (hn : (n : ℝ) ≤ s ^ (1.02 : ℝ)) (hr : (r : ℝ) ≤ s ^ (4 : ℝ)) :
    ∃ c d q f M : ℕ, 0 < c ∧ 0 < d ∧ n ≤ c * d ∧ n ^ 11 * d ^ 7 < 4 ^ q ∧
      7 ^ f * n < 8 ^ f ∧ ((1000 ^ f * r + 1 : ℕ) : ℝ) ≤ s ^ (181 : ℝ) ∧
      4 * (7 * (2 * (7 * d ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d ^ 6) + 1) ^ 5 + 1) ≤ M ∧
      ((f * (26 * q * c) + M : ℕ) : ℝ) ≤ s ^ (0.999 : ℝ) := by
  have hs := eb.hs_pos
  have hleft := eb.hs_gt1.le
  have mono : ∀ {x y : ℝ}, x ≤ y → s ^ x ≤ s ^ y :=
    fun h => Real.rpow_le_rpow_of_exponent_le hleft h
  obtain ⟨c, d, q, f, hc, hd, hcd, hq, hf, hrad, hcost, hm⟩ :=
    choose_scales eb (a := 0.998) (b := 0.022) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (hn.trans (mono (by norm_num)))
  let k := 2 * (7 * d ^ 7) + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  refine ⟨c, d, q, f, 60 * k ^ 6, hc, hd, hcd, hq, hf, ?_, ?_, ?_⟩
  · push_cast
    have hmul := mul_le_mul hrad hr (by positivity) (by positivity)
    rw [← Real.rpow_add hs] at hmul
    calc
      _ ≤ 2 * s ^ ((150 : ℝ) + 4) := by
        linarith only [hmul, Real.one_le_rpow hleft (show (0 : ℝ) ≤ 150 + 4 by norm_num)]
      _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((150 : ℝ) + 4) :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) eb.hconst_le_rpow) (by positivity)
      _ ≤ _ := by rw [← Real.rpow_add hs]; exact mono (by norm_num)
  · have ht : 2 * (6 * d ^ 6) + 1 ≤ k := by
      unfold k
      have h := Nat.pow_le_pow_right hd (by decide : 6 ≤ 7)
      omega
    have htrans_fifth := (Nat.pow_le_pow_left ht 5).trans (Nat.pow_le_pow_right hk (by decide :
      5 ≤ 6))
    have hsixth := Nat.one_le_pow 6 k hk
    change 4 * (7 * k ^ 6 + 6 * _ + 1) ≤ _
    omega
  · have hc' : ((f * (26 * q * c) : ℕ) : ℝ) ≤ s ^ (0.9981 : ℝ) :=
      ((Nat.cast_le.mpr (Nat.le_add_right _ _)).trans hcost).trans (mono (by norm_num))
    have hm' : ((k ^ 6 : ℕ) : ℝ) ≤ s ^ (0.9981 : ℝ) := hm.trans (mono (by norm_num))
    rw [Nat.cast_add, Nat.cast_mul 60, Nat.cast_ofNat]
    calc
      _ ≤ 61 * s ^ (0.9981 : ℝ) := by linarith only [hc', hm']
      _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ (0.9981 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_trans (by norm_num) eb.hconst_le_rpow) (by positivity)
      _ ≤ _ := by rw [← Real.rpow_add hs]; exact mono (by norm_num)

end TripleSums
