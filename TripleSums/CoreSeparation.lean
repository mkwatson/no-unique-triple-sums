/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Collisions
public import TripleSums.SplitAbsorption
public import TripleSums.Graph
public import TripleSums.SmallAlphabet

/-!
We separate the cores at a scale at which the resulting error sets contain no closed box of the
prescribed kind. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise

/-! ### Scale estimates for `10 ^ 25 ≤ Real.log s` -/

/-- Packaged asymptotic bounds holding whenever `exp (10 ^ 25) ≤ s`. -/
structure LargeScaleBounds (s : ℝ) : Prop where
  hs_pos : 0 < s
  hs_gt1 : 1 < s
  hlogs_25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s
  hs0_15 : (10 : ℝ) ^ (15 : ℕ) ≤ (Real.log s) ^ ((3 : ℝ) / 5)
  hs0_mul_le : (10 : ℝ) ^ (8 : ℕ) * (Real.log s) ^ ((3 : ℝ) / 5) ≤ Real.log s
  hexp4_le : Real.exp (4 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ ((1 : ℝ) / 1000000)
  hrpow_le_exp14 : s ^ ((999995 : ℝ) / 1000000) ≤
    s * Real.exp (-14 * (Real.log s) ^ ((3 : ℝ) / 5))
  hlogs_le_rpow : Real.log s ≤ s ^ ((1 : ℝ) / 1000000)
  hconst_le_rpow : (10 : ℝ) ^ (50 : ℕ) ≤ s ^ ((1 : ℝ) / 1000000)
  hlogs_le_exp35 : 300 * Real.log s ≤ Real.exp (3.5 * (Real.log s) ^ ((3 : ℝ) / 5))
  h2exp35_le_exp36 : 2 * Real.exp (3.5 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
    Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5))

/-- All the scale estimates hold once the logarithm of the scale reaches `10 ^ 25`. -/
lemma largeScaleBounds_of_exp_le {s : ℝ} (hs_exp : Real.exp ((10 : ℝ) ^ (25 : ℕ)) ≤ s) :
    LargeScaleBounds s := by
  have hs_pos : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs_exp
  have hlogs_25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs_exp; rwa [Real.log_exp] at this
  have hlogs_pos : 0 < Real.log s := by positivity
  have hs_gt1 : 1 < s := by
    have := Real.exp_lt_exp.mpr hlogs_pos; rwa [Real.exp_zero, Real.exp_log hs_pos] at this
  set s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  have hs0_15 : (10 : ℝ) ^ (15 : ℕ) ≤ s₀ := by
    have hpow_le'' : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) ≤ s₀ :=
      Real.rpow_le_rpow (by positivity) hlogs_25 (by norm_num)
    have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) = (10 : ℝ) ^ (15 : ℕ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (10 : ℝ) 15]
      norm_num
    linarith only [hpow_le'', hpow_eq]
  have hs0_mul_le : (10 : ℝ) ^ (8 : ℕ) * s₀ ≤ Real.log s := by
    have hLogPow : (10 : ℝ) ^ (10 : ℕ) ≤ (Real.log s) ^ ((2 : ℝ) / 5) := by
      have hpow_le'' : ((10 : ℝ) ^ (25 : ℕ)) ^ ((2 : ℝ) / 5) ≤
        (Real.log s) ^ ((2 : ℝ) / 5) :=
        Real.rpow_le_rpow (by positivity) hlogs_25 (by norm_num)
      have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((2 : ℝ) / 5) = (10 : ℝ) ^ (10 : ℕ) := by
        rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (10 : ℝ) 10]
        norm_num
      linarith only [hpow_le'', hpow_eq]
    have hpow_le : (10 : ℝ) ^ (8 : ℕ) ≤ (Real.log s) ^ ((2 : ℝ) / 5) := by
      have : (10 : ℝ) ^ (8 : ℕ) ≤ (10 : ℝ) ^ (10 : ℕ) := by norm_num
      linarith only [this, hLogPow]
    have hmul := mul_le_mul_of_nonneg_right hpow_le (by positivity : 0 ≤ s₀)
    dsimp only [s₀] at hmul ⊢
    rwa [← Real.rpow_add hlogs_pos, show (2 : ℝ) / 5 + 3 / 5 = 1 by norm_num,
      Real.rpow_one] at hmul
  have hs0_nn : 0 ≤ s₀ := by positivity
  have hs0_mul' : (100000000 : ℝ) * s₀ ≤ Real.log s := by
    simpa [show (10 : ℝ) ^ (8 : ℕ) = 100000000 by norm_num] using hs0_mul_le
  have hexp4_le : Real.exp (4 * s₀) ≤ s ^ ((1 : ℝ) / 1000000) := by
    rw [Real.rpow_def_of_pos hs_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hs0_mul', hs0_nn])
  have hrpow_le_exp14 : s ^ ((999995 : ℝ) / 1000000) ≤ s * Real.exp (-14 * s₀) := by
    have hexps₀_le : Real.exp (14 * s₀) ≤ s ^ ((5 : ℝ) / 1000000) := by
      rw [Real.rpow_def_of_pos hs_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hs0_mul', hs0_nn])
    have hs_le : s ^ ((999995 : ℝ) / 1000000) * Real.exp (14 * s₀) ≤ s := by
      calc s ^ ((999995 : ℝ) / 1000000) * Real.exp (14 * s₀)
          ≤ s ^ ((999995 : ℝ) / 1000000) * s ^ ((5 : ℝ) / 1000000) :=
            mul_le_mul_of_nonneg_left hexps₀_le (by positivity)
        _ = s ^ (((999995 : ℝ) / 1000000) + (5 : ℝ) / 1000000) :=
          (Real.rpow_add hs_pos _ _).symm
        _ = s := by norm_num
    have hexp := mul_le_mul_of_nonneg_right hs_le (Real.exp_pos (-14 * s₀)).le
    rw [mul_assoc, ← Real.exp_add, show 14 * s₀ + -14 * s₀ = 0 by ring,
      Real.exp_zero, mul_one]
      at hexp
    exact hexp
  have hconst_le_rpow : (10 : ℝ) ^ (50 : ℕ) ≤ s ^ ((1 : ℝ) / 1000000) := by
    rw [Real.rpow_def_of_pos hs_pos]
    have hlog10 : Real.log 10 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have hexp' := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hexp'; linarith only [hexp']
    have hlog_le : Real.log ((10 : ℝ) ^ (50 : ℕ)) ≤ Real.log s * ((1 : ℝ) / 1000000) := by
      rw [Real.log_pow]; push_cast; nlinarith only [hlog10, hlogs_25]
    have hexp' := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (by positivity)] at hexp'
  have hlogs_le_rpow : Real.log s ≤ s ^ ((1 : ℝ) / 1000000) := by
    have hlog := log_le_rpow_div (a := (1 : ℝ) / 2000000) (by norm_num) hs_gt1.le
    have hconst_le : (2000000 : ℝ) ≤ s ^ ((1 : ℝ) / 2000000) := by
      have hpow_leBound : (2000000 : ℝ) ^ (2 : ℕ) ≤ (s ^ ((1 :
        ℝ) / 2000000)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs_pos.le]
        have hpow_le' : (2000000 : ℝ) ^ (2 : ℕ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
        have hratio_eq : ((1 : ℝ) / 2000000) * (2 : ℕ) = (1 : ℝ) / 1000000 := by norm_num
        rw [hratio_eq]; exact hpow_le'.trans hconst_le_rpow
      nlinarith [sq_nonneg ((2000000 : ℝ) - s ^ ((1 : ℝ) / 2000000)),
        Real.rpow_nonneg hs_pos.le ((1 : ℝ) / 2000000)]
    have hexp : s ^ ((1 : ℝ) / 2000000) / ((1 : ℝ) / 2000000) =
        2000000 * s ^ ((1 : ℝ) / 2000000) := by ring
    rw [hexp] at hlog
    calc Real.log s ≤ 2000000 * s ^ ((1 : ℝ) / 2000000) := hlog
      _ ≤ s ^ ((1 : ℝ) / 2000000) * s ^ ((1 : ℝ) / 2000000) :=
          mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hs_pos.le _)
      _ = s ^ (((1 : ℝ) / 2000000) + (1 : ℝ) / 2000000) := (Real.rpow_add hs_pos _ _).symm
      _ = s ^ ((1 : ℝ) / 1000000) := by norm_num
  have hlogs_le_exp35 : 300 * Real.log s ≤ Real.exp (3.5 * s₀) := by
    have hsq : Real.log s ≤ s₀ ^ (2 : ℕ) := by
      have hlogs_le : (Real.log s) ^ (1 : ℝ) ≤ (Real.log s) ^ ((6 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogs_25]) (by norm_num)
      have hs₀_eq : s₀ ^ (2 : ℕ) = (Real.log s) ^ ((6 : ℝ) / 5) := by
        dsimp only [s₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlogs_pos.le]; norm_num
      calc Real.log s = (Real.log s) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (Real.log s) ^ ((6 : ℝ) / 5) := hlogs_le
        _ = s₀ ^ (2 : ℕ) := hs₀_eq.symm
    have hexp := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 3.5 * s₀) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one] at hexp
    have hcube : 300 * s₀ ^ (2 : ℕ) ≤ (3.5 * s₀) ^ (3 : ℕ) /
      6 := by nlinarith only [hs0_15]
    have hnn : 0 ≤ (3.5 * s₀) ^ (2 : ℕ) / 2 := by positivity
    nlinarith only [hsq, hexp, hcube, hnn, hs0_15]
  have h2exp35_le_exp36 : 2 * Real.exp (3.5 * s₀) ≤ Real.exp (3.6 * s₀) := by
    have hconst_le : (2 : ℝ) ≤ Real.exp (0.1 * s₀) := by
      have := Real.add_one_le_exp (0.1 * s₀); linarith only [this, hs0_15]
    have hexp' := mul_le_mul_of_nonneg_right hconst_le (Real.exp_pos (3.5 * s₀)).le
    rwa [← Real.exp_add, show 0.1 * s₀ + 3.5 * s₀ = 3.6 * s₀ by ring] at hexp'
  exact ⟨hs_pos, hs_gt1, hlogs_25, hs0_15, hs0_mul_le, hexp4_le, hrpow_le_exp14,
    hlogs_le_rpow, hconst_le_rpow, hlogs_le_exp35, h2exp35_le_exp36⟩

private lemma log5_gt_16 : (1.6 : ℝ) < Real.log 5 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hy : Real.exp ((1.6 : ℝ) / 16) ≤
      1 + (1.6 : ℝ) / 16 + ((1.6 : ℝ) / 16) ^ 2 / 2 + ((1.6 : ℝ) / 16) ^ 3 / 3 := by
    have hexp := Real.exp_bound' (x := (1.6 : ℝ) / 16) (n := 3)
      (by norm_num) (by norm_num) (by decide)
    simp [Finset.sum_range_succ, Nat.factorial] at hexp
    norm_num at hexp ⊢; linarith only [hexp]
  have hpow : Real.exp (1.6 : ℝ) = (Real.exp ((1.6 : ℝ) / 16)) ^ (16 : ℕ) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hpow]
  have hExpBound : (1 + (1.6 : ℝ) / 16 + ((1.6 : ℝ) / 16) ^ 2 / 2 +
      ((1.6 : ℝ) / 16) ^ 3 / 3) ^ (16 : ℕ) < 5 := by norm_num
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hy 16).trans_lt hExpBound

private lemma log_three_halves_gt : (0.4 : ℝ) < Real.log (3 / 2 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp := Real.exp_bound' (x := (0.4 : ℝ)) (n := 4) (by norm_num) (by norm_num) (by decide)
  simp [Finset.sum_range_succ, Nat.factorial] at hexp; norm_num at hexp ⊢; linarith only [hexp]

private lemma log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp := Real.exp_bound' (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num) (by decide)
  simp [Finset.sum_range_succ, Nat.factorial] at hexp; norm_num at hexp ⊢; linarith only [hexp]

private lemma log_1000_lt_7 : Real.log 1000 < 7 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7) 13
  simp [Finset.sum_range_succ, Nat.factorial] at hexp; norm_num at hexp ⊢; linarith only [hexp]

private lemma log_eight_sevenths_gt : (0.13 : ℝ) < Real.log (8 / 7 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp := Real.exp_bound' (x := (0.13 : ℝ)) (n := 4) (by norm_num) (by norm_num) (by decide)
  simp [Finset.sum_range_succ, Nat.factorial] at hexp; norm_num at hexp ⊢; linarith only [hexp]

private lemma pow4_gt_rpow {s : ℝ} {q : ℕ} (hs1 : 1 < s) (hq : 40 * Real.log s ≤ (q : ℝ)) :
    s ^ (40 : ℝ) < (4 : ℝ) ^ q := by
  have hs0 : 0 < s := by linarith only [hs1]
  have hlogs_pos : 0 < Real.log s := Real.log_pos hs1
  rw [Real.rpow_def_of_pos hs0, show (4 : ℝ) ^ q = Real.exp ((q : ℝ) * Real.log 4) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
  exact Real.exp_lt_exp.mpr (by nlinarith only [hq, hlogs_pos, log_four_gt_one])

/-! ### Excluding closed boxes in translates of the first error ball -/

private lemma no_closed_box_in_small_translates {G : Type} [AddCommGroup G] [Finite G]
    [DecidableEq G]
    {s : ℝ} (eb : LargeScaleBounds s)
    (hlogP_ge : (1.6 : ℝ) * s < Real.log ((Nat.card G).minFac : ℝ))
    {F' : Finset G} {r' : ℕ}
    (hF' : (F'.card : ℝ) ≤ s * Real.exp (-13 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hr' : Real.log (max 1 (r' : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5))) :
    ∀ (U : Fin 3 → Finset G) (x : Fin 3 → G),
      (∀ i, (U i).Nonempty) →
      (∀ i, U i ⊆ {x i} + ballOn F' r') →
      ¬ ClosedBox U := by
  set s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by positivity) eb.hs0_15
  let k : ℕ := Nat.ceil s
  have hk_lo : s ≤ (k : ℝ) := Nat.le_ceil s
  have hk_hi : (k : ℝ) ≤ 2 * s := by
    have hk_lt : (k : ℝ) < s + 1 := Nat.ceil_lt_add_one eb.hs_pos.le
    linarith only [hk_lt, eb.hs_gt1]
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := lt_of_lt_of_le eb.hs_gt1 hk_lo
    exact_mod_cast this.le
  set B : ℝ := s * Real.exp (-13 * s₀)
  have hB_pos : 0 < B := by have := eb.hs_pos; positivity
  have hr'_le_exp : (r' : ℝ) ≤ Real.exp (Real.exp (3.6 * s₀)) := by
    have hmax_le : max 1 (r' : ℝ) ≤ Real.exp (Real.exp (3.6 * s₀)) := by
      have hexp := Real.exp_le_exp.mpr hr'
      rwa [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 (r' : ℝ)))] at hexp
    exact (le_max_right 1 (r' : ℝ)).trans hmax_le
  have hlog_ball : ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      Real.log ((signedBall (m * k * r') F').card : ℝ) ≤ 0.01 * s := by
    intro m hm1 hm3
    rw [signedBall_eq_ballOn]
    set M : ℝ := 6 * s * Real.exp (Real.exp (3.6 * s₀))
    have hM_pos : 0 < M := by have := eb.hs_pos; positivity
    have hNM : ((m * k * r' : ℕ) : ℝ) ≤ M := by
      have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
      have hmk : (m : ℝ) * (k : ℝ) ≤ 6 * s := by nlinarith only [hm_le, hk_hi, eb.hs_pos]
      push_cast
      calc (m : ℝ) * (k : ℝ) * (r' : ℝ)
          ≤ (6 * s) * Real.exp (Real.exp (3.6 * s₀)) :=
            mul_le_mul hmk hr'_le_exp (Nat.cast_nonneg _) (by linarith only [eb.hs_pos])
        _ = M := rfl
    have hvol := log_card_signedBall_le_of_le hB_pos hM_pos hF' hNM
    have hdiv_eq : M / (2 * B) = 3 * Real.exp (13 * s₀ + Real.exp (3.6 * s₀)) := by
      dsimp only [M, B]
      have hne : s ≠ 0 := eb.hs_pos.ne'
      rw [show -13 * s₀ = -(13 * s₀) by ring, Real.exp_add, Real.exp_neg]
      field_simp [hne]; ring
    have hlog_term : 1 + Real.log (1 + M / (2 * B)) ≤ 3 * Real.exp (3.6 * s₀) := by
      rw [hdiv_eq]
      have h1_le : (1 : ℝ) ≤ Real.exp (13 * s₀ + Real.exp (3.6 * s₀)) :=
        Real.one_le_exp (by positivity)
      have harg : 1 + 3 * Real.exp (13 * s₀ + Real.exp (3.6 * s₀)) ≤
          4 * Real.exp (13 * s₀ + Real.exp (3.6 * s₀)) := by linarith only [h1_le]
      have hlog1 := Real.log_le_log (by positivity) harg
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog1
      have hlog4 : Real.log 4 ≤ 3 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have h13_le : 4 + 13 * s₀ ≤ Real.exp (3.6 * s₀) := by
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 3.6 * s₀) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one] at hsum
        nlinarith only [hsum, eb.hs0_15]
      linarith only [hlog1, hlog4, h13_le, (Real.exp_pos (3.6 * s₀)).le]
    have hexp_dec : 6 * Real.exp (-13 * s₀) * Real.exp (3.6 * s₀) ≤ 0.01 := by
      rw [mul_assoc, ← Real.exp_add, show -13 * s₀ + 3.6 * s₀ = -(9.4 * s₀) by ring,
        Real.exp_neg]
      rw [mul_inv_le_iff₀ (Real.exp_pos _)]
      have hadd := Real.add_one_le_exp (9.4 * s₀)
      nlinarith only [hadd, eb.hs0_15]
    have hB_le : 2 * B * (1 + Real.log (1 + M / (2 * B))) ≤
        6 * s * Real.exp (-13 * s₀) * Real.exp (3.6 * s₀) := by
      dsimp only [B]
      have h2B : 0 ≤ 2 * (s * Real.exp (-13 * s₀)) := by positivity
      have hm := mul_le_mul_of_nonneg_left hlog_term h2B
      linarith only [hm]
    have hexp : 6 * s * Real.exp (-13 * s₀) * Real.exp (3.6 * s₀) =
        s * (6 * Real.exp (-13 * s₀) * Real.exp (3.6 * s₀)) := by ring
    have hs_le : s * (6 * Real.exp (-13 * s₀) * Real.exp (3.6 * s₀)) ≤ 0.01 * s := by
      nlinarith only [hexp_dec, eb.hs_pos]
    linarith only [hvol, hB_le, hexp, hs_le]
  refine no_closed_box_of_signedBall F' r' k hk1 ?_ ?_
  · have hlog := hlog_ball 1 le_rfl (by decide)
    rw [one_mul] at hlog
    nlinarith only [hlog, hk_lo, log_three_halves_gt, eb.hs_pos]
  · have hlog := hlog_ball 3 (by decide) le_rfl
    linarith only [hlog, hlogP_ge, eb.hs_pos]

end TripleSums
