/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.RetainedPairs
import all TripleSums.CoreSeparation

/-!
We choose two pivots and carry the occupied edges through absorption, keeping bounds on the
degrees of the two parts. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise

private lemma absorb_increasing
    {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {A V_sp S₀ F F₀ : Finset G} {InC : G → G → Prop} [DecidableRel InC]
    {r r₀ P_add : ℕ}
    (eb : LargeScaleBounds (Real.sqrt (A.card : ℝ)))
    (hlogP_ge : (1.6 : ℝ) * Real.sqrt (A.card : ℝ) < Real.log ((Nat.card G).minFac : ℝ))
    (hcp : CorePairProp V_sp InC) (hU : Uniform A 3 2)
    (hr1 : 1 ≤ r) (hr0_pos : 0 < r₀)
    (hF_le : (F.card : ℝ) ≤ Real.sqrt (A.card : ℝ) *
      Real.exp (-14 * (Real.log (Real.sqrt (A.card : ℝ))) ^ ((3 : ℝ) / 5)))
    (hr_le : Real.log (r : ℝ) ≤
      Real.exp (3.5 * (Real.log (Real.sqrt (A.card : ℝ))) ^ ((3 : ℝ) / 5)))
    (hr0_hi : (r₀ : ℝ) ≤ 3 * (Real.sqrt (A.card : ℝ)) ^ ((2 : ℝ) / 10000) * (r : ℝ))
    (hF0_le : F₀.card ≤ F.card + P_add)
    (hPadd_hi : (P_add : ℝ) ≤ 2 * (Real.sqrt (A.card : ℝ)) ^ ((99999 : ℝ) / 100000))
    (hVspS0_hi : ((V_sp ∪ S₀).card : ℝ) ≤ (Real.sqrt (A.card :
      ℝ)) ^ ((1019 : ℝ) / 1000))
    (hcov₀ : A ⊆ (coreSumset V_sp InC ∪ S₀) + ballOn F₀ r₀) :
    let s : ℝ := Real.sqrt (A.card : ℝ)
    let s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
    ∃ (F_fin : Finset G) (r_fin : ℕ),
      1 ≤ r_fin ∧
      A ⊆ coreSumset V_sp InC + signedBall r_fin F_fin ∧
      (F_fin.card : ℝ) ≤ s * Real.exp (-13 * s₀) ∧
        (F_fin.card : ℝ) ≤ s * Real.exp (-9 * s₀) ∧
      Real.log (2 + (r_fin : ℝ)) ≤ Real.exp (3.6 * s₀) ∧
      Real.log (2 + (r_fin : ℝ)) ≤ Real.exp (4 * s₀) ∧
      F₀ ⊆ F_fin ∧ r₀ ≤ r_fin := by
  set s : ℝ := Real.sqrt (A.card : ℝ)
  set s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  have hs0 : 0 < s := eb.hs_pos
  have hs1 : 1 < s := eb.hs_gt1
  have hrpow_mono : ∀ {a b : ℝ}, a ≤ b → s ^ a ≤ s ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le hs1.le h
  have hconst_le : ∀ {K : ℝ}, K ≤ (10 : ℝ) ^ (50 : ℕ) →
    K ≤ s ^ ((1 : ℝ) / 1000000) := fun h =>
    h.trans eb.hconst_le_rpow
  have h1_le_rpow : ∀ {a : ℝ}, 0 ≤ a → (1 : ℝ) ≤ s ^ a :=
    fun h => Real.one_le_rpow hs1.le h
  have hr_posR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  let d_abs : ℕ := Nat.ceil (s ^ ((20 : ℝ) / 1000))
  let c_abs : ℕ := (V_sp ∪ S₀).card / d_abs + 1
  let q_abs : ℕ := Nat.ceil (40 * Real.log s) + 100
  let M_end : ℕ :=
    4 * (7 * (2 * (7 * d_abs ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d_abs ^ 6) + 1) ^ 5 + 1)
  let fuel : ℕ := Nat.ceil (20 * Real.log s) + 20
  have hd_abs_lo : s ^ ((20 : ℝ) / 1000) ≤ (d_abs : ℝ) := Nat.le_ceil _
  have hd_abs_pos : 0 < d_abs := by
    have : (0 : ℝ) < (d_abs : ℝ) := lt_of_lt_of_le (by positivity) hd_abs_lo
    exact_mod_cast this
  have hd_abs_hi : (d_abs : ℝ) ≤ 2 * s ^ ((20 : ℝ) / 1000) := by
    have hd_lt : (d_abs : ℝ) < s ^ ((20 : ℝ) / 1000) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hd_lt, h1_le_rpow (by norm_num : (0 : ℝ) ≤ (20 : ℝ) / 1000)]
  have hc_abs_pos : 0 < c_abs := Nat.succ_pos _
  have hVS_cd : (V_sp ∪ S₀).card ≤ c_abs * d_abs := by
    have hdiv := Nat.div_add_mod (V_sp ∪ S₀).card d_abs
    have hmod := Nat.mod_lt (V_sp ∪ S₀).card hd_abs_pos
    dsimp only [c_abs]; nlinarith only [hdiv, hmod]
  have hc_abs_hi : (c_abs : ℝ) ≤ 2 * s ^ ((999 : ℝ) / 1000) := by
    have hdiv : (((V_sp ∪ S₀).card / d_abs : ℕ) : ℝ) ≤ ((V_sp ∪
      S₀).card : ℝ) / (d_abs : ℝ) :=
      Nat.cast_div_le
    have hcardV_le : ((V_sp ∪ S₀).card : ℝ) / (d_abs : ℝ) ≤ s ^ ((999 : ℝ) / 1000) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hd_abs_pos)]
      calc ((V_sp ∪ S₀).card : ℝ) ≤ s ^ ((1019 : ℝ) / 1000) := hVspS0_hi
        _ = s ^ ((999 : ℝ) / 1000) * s ^ ((20 : ℝ) / 1000) := by
            rw [← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ ((999 : ℝ) / 1000) * (d_abs : ℝ) :=
            mul_le_mul_of_nonneg_left hd_abs_lo (by positivity)
    have hs_one : (1 : ℝ) ≤ s ^ ((999 : ℝ) / 1000) := h1_le_rpow (by norm_num)
    dsimp only [c_abs]; push_cast; linarith only [hdiv, hcardV_le, hs_one]
  have hq_lo : 40 * Real.log s ≤ (q_abs : ℝ) := by
    have := Nat.le_ceil (40 * Real.log s); dsimp only [q_abs]; push_cast; linarith
  have hq_hi : (q_abs : ℝ) ≤ 50 * Real.log s := by
    have hceil_lt : (Nat.ceil (40 * Real.log s) : ℝ) < 40 * Real.log s + 1 :=
      Nat.ceil_lt_add_one (by linarith only [eb.hlogs_25])
    dsimp only [q_abs]; push_cast; linarith only [hceil_lt, eb.hlogs_25]
  have hVS_q : (V_sp ∪ S₀).card ^ 11 * d_abs ^ 7 < 4 ^ q_abs := by
    have hda_s : (d_abs : ℝ) ≤ s := by
      have hconst_le'' : (2 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      calc (d_abs : ℝ) ≤ 2 * s ^ ((20 : ℝ) / 1000) := hd_abs_hi
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((20 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_right hconst_le'' (by positivity)
        _ = s ^ ((1 : ℝ) / 1000000 + (20 : ℝ) / 1000) := (Real.rpow_add hs0 _ _).symm
        _ ≤ s ^ (1 : ℝ) := hrpow_mono (by norm_num)
        _ = s := Real.rpow_one s
    have hV_s2 : ((V_sp ∪ S₀).card : ℝ) ≤ s ^ (2 : ℝ) :=
      hVspS0_hi.trans (hrpow_mono (by norm_num))
    have hprod : (((V_sp ∪ S₀).card ^ 11 * d_abs ^ 7 : ℕ) : ℝ) ≤ s ^ (40 : ℝ) := by
      push_cast
      calc ((V_sp ∪ S₀).card : ℝ) ^ (11 : ℕ) * (d_abs : ℝ) ^ (7 : ℕ)
          ≤ (s ^ (2 : ℝ)) ^ (11 : ℕ) * s ^ (7 : ℕ) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hV_s2 11)
              (pow_le_pow_left₀ (by positivity) hda_s 7) (by positivity) (by positivity)
        _ = s ^ (29 : ℝ) := by
            rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s 7,
              ← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ (40 : ℝ) := hrpow_mono (by norm_num)
    exact_mod_cast hprod.trans_lt (pow4_gt_rpow hs1 hq_lo)
  have hfuel_hi : (fuel : ℝ) ≤ 25 * Real.log s := by
    have hceil_lt : (Nat.ceil (20 * Real.log s) : ℝ) < 20 * Real.log s + 1 :=
      Nat.ceil_lt_add_one (by linarith only [eb.hlogs_25])
    dsimp only [fuel]; push_cast; linarith only [hceil_lt, eb.hlogs_25]
  have hMend_hi : (M_end : ℝ) ≤ s ^ ((900 : ℝ) / 1000) := by
    have hd1 : (1 : ℝ) ≤ (d_abs : ℝ) := by exact_mod_cast hd_abs_pos
    have hd_le : (2 * (7 * (d_abs : ℝ) ^ (7 : ℕ)) + 1) ≤ 15 * (d_abs : ℝ) ^ (7 : ℕ) := by
      have : (1 : ℝ) ≤ (d_abs : ℝ) ^ (7 : ℕ) := one_le_pow₀ hd1; linarith only [this]
    have hd_le' : (2 * (6 * (d_abs : ℝ) ^ (6 : ℕ)) + 1) ≤ 15 * (d_abs : ℝ) ^ (7 : ℕ) := by
      have hDegreePow : (d_abs : ℝ) ^ (6 : ℕ) ≤ (d_abs : ℝ) ^ (7 : ℕ) :=
        pow_le_pow_right₀ hd1 (by decide)
      have : (1 : ℝ) ≤ (d_abs : ℝ) ^ (7 : ℕ) :=
        one_le_pow₀ hd1; linarith only [this, hDegreePow]
    have hp6 : (2 * (7 * (d_abs : ℝ) ^ (7 : ℕ)) + 1) ^ (6 : ℕ) ≤
        (15 : ℝ) ^ (6 : ℕ) * (d_abs : ℝ) ^ (42 : ℕ) := by
      calc (2 * (7 * (d_abs : ℝ) ^ (7 : ℕ)) + 1) ^ (6 : ℕ)
          ≤ (15 * (d_abs : ℝ) ^ (7 : ℕ)) ^ (6 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hd_le 6
        _ = (15 : ℝ) ^ (6 : ℕ) * (d_abs : ℝ) ^ (42 : ℕ) := by rw [mul_pow, ← pow_mul]
    have hp5 : (2 * (6 * (d_abs : ℝ) ^ (6 : ℕ)) + 1) ^ (5 : ℕ) ≤
        (15 : ℝ) ^ (6 : ℕ) * (d_abs : ℝ) ^ (42 : ℕ) := by
      have hDegreeBound : (1 : ℝ) ≤ 15 * (d_abs : ℝ) ^ (7 : ℕ) := by
        have := one_le_pow₀ hd1 (n := 7); linarith only [this]
      calc (2 * (6 * (d_abs : ℝ) ^ (6 : ℕ)) + 1) ^ (5 : ℕ)
          ≤ (15 * (d_abs : ℝ) ^ (7 : ℕ)) ^ (5 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hd_le' 5
        _ ≤ (15 * (d_abs : ℝ) ^ (7 : ℕ)) ^ (6 : ℕ) :=
          pow_le_pow_right₀ hDegreeBound (by decide)
        _ = (15 : ℝ) ^ (6 : ℕ) * (d_abs : ℝ) ^ (42 : ℕ) := by rw [mul_pow, ← pow_mul]
    have hM_le : (M_end : ℝ) ≤ 100 * (15 : ℝ) ^ (6 : ℕ) * (d_abs : ℝ) ^ (42 : ℕ) := by
      dsimp only [M_end]; push_cast
      have hd_one : (1 : ℝ) ≤ (15 : ℝ) ^ (6 : ℕ) * (d_abs : ℝ) ^ (42 : ℕ) :=
        one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd1)
      linarith only [hp6, hp5, hd_one]
    have hK : (100 * (15 : ℝ) ^ (6 : ℕ) * (2 : ℝ) ^ (42 : ℕ) :
      ℝ) ≤ s ^ ((1 : ℝ) / 1000000) :=
      hconst_le (by norm_num)
    calc (M_end : ℝ)
        ≤ 100 * (15 : ℝ) ^ (6 : ℕ) * (2 * s ^ ((20 : ℝ) / 1000)) ^ (42 : ℕ) :=
          hM_le.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_abs_hi 42) (by positivity))
      _ = (100 * (15 : ℝ) ^ (6 : ℕ) * (2 : ℝ) ^ (42 : ℕ)) *
            (s ^ ((20 : ℝ) / 1000)) ^ (42 : ℕ) := by rw [mul_pow]; ring
      _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((840 : ℝ) / 1000) := by
          rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le]
          exact mul_le_mul hK (by norm_num) (by positivity) (by positivity)
      _ = s ^ ((1 : ℝ) / 1000000 + (840 : ℝ) / 1000) := (Real.rpow_add hs0 _ _).symm
      _ ≤ s ^ ((900 : ℝ) / 1000) := hrpow_mono (by norm_num)
  have hAdded_hi : ((P_add + fuel * (26 * q_abs * c_abs) + M_end : ℕ) : ℝ) ≤
      s ^ ((999995 : ℝ) / 1000000) := by
    have hFabs_term : ((fuel * (26 * q_abs * c_abs) : ℕ) : ℝ) ≤
      s ^ ((9999 : ℝ) / 10000) := by
      have hK : (70000 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      have hlogs_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
      have hfuel_le : ((fuel * (26 * q_abs * c_abs) : ℕ) : ℝ) ≤
          70000 * Real.log s * Real.log s * s ^ ((999 : ℝ) / 1000) := by
        push_cast
        have hm1 : (fuel : ℝ) * (26 * (q_abs : ℝ) * (c_abs : ℝ)) ≤
            (25 * Real.log s) * (26 * (50 * Real.log s) * (2 * s ^ ((999 : ℝ) / 1000))) :=
          mul_le_mul hfuel_hi
            (mul_le_mul (mul_le_mul_of_nonneg_left hq_hi (by norm_num)) hc_abs_hi
              (by positivity) (by positivity)) (by positivity) (by positivity)
        have hnn : 0 ≤ Real.log s * Real.log s * s ^ ((999 : ℝ) / 1000) := by positivity
        linarith only [hm1, hnn]
      calc ((fuel * (26 * q_abs * c_abs) : ℕ) : ℝ)
          ≤ 70000 * Real.log s * Real.log s * s ^ ((999 : ℝ) / 1000) := hfuel_le
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((1 : ℝ) / 1000000) * s ^ ((1 : ℝ) / 1000000) *
              s ^ ((999 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hK eb.hlogs_le_rpow hlogs_nn (by positivity))
                eb.hlogs_le_rpow hlogs_nn (by positivity)) (by positivity)
        _ = s ^ ((1 : ℝ) / 1000000 + (1 : ℝ) / 1000000 + (1 : ℝ) /
          1000000 + (999 : ℝ) / 1000) := by
            rw [← Real.rpow_add hs0, ← Real.rpow_add hs0, ← Real.rpow_add hs0]
        _ ≤ s ^ ((9999 : ℝ) / 10000) := hrpow_mono (by norm_num)
    have hconst_le' : (4 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
    have ht3 : ((fuel * (26 * q_abs * c_abs) : ℕ) : ℝ) ≤ s ^ ((99999 : ℝ) / 100000) :=
      hFabs_term.trans (hrpow_mono (by norm_num))
    have ht4 : (M_end : ℝ) ≤ s ^ ((99999 : ℝ) / 100000) :=
      hMend_hi.trans (hrpow_mono (by norm_num))
    push_cast at ht3 ⊢
    calc (P_add : ℝ) + (fuel : ℝ) * (26 * (q_abs : ℝ) * (c_abs : ℝ)) + (M_end : ℝ)
        ≤ 4 * s ^ ((99999 : ℝ) / 100000) := by linarith only [hPadd_hi, ht3, ht4]
      _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((99999 : ℝ) / 100000) :=
          mul_le_mul_of_nonneg_right hconst_le' (by positivity)
      _ = s ^ ((1 : ℝ) / 1000000 + (99999 : ℝ) / 100000) := (Real.rpow_add hs0 _ _).symm
      _ ≤ s ^ ((999995 : ℝ) / 1000000) := hrpow_mono (by norm_num)
  have hlog_r_fin_bound : Real.log (2 + ((1000 ^ fuel * r₀ + 1 : ℕ) : ℝ)) ≤
      Real.exp (3.6 * s₀) := by
    have hFuelBound : (1000 : ℝ) ^ fuel ≤ s ^ (175 : ℝ) := by
      rw [Real.rpow_def_of_pos hs0,
        show (1000 : ℝ) ^ fuel = Real.exp ((fuel : ℝ) * Real.log 1000) by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
      exact Real.exp_le_exp.mpr (by nlinarith only [hfuel_hi, log_1000_lt_7, eb.hlogs_25])
    have harg : 2 + ((1000 ^ fuel * r₀ + 1 : ℕ) : ℝ) ≤ s ^ (200 : ℝ) * (r : ℝ) := by
      have hScaleBound : (10 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      have hs_one' : (1 : ℝ) ≤ s ^ (175 : ℝ) * s ^ ((2 : ℝ) / 10000) * (r : ℝ) :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (h1_le_rpow (by norm_num)) (h1_le_rpow (by norm_num)))
          hr_posR
      have hprod : (1000 : ℝ) ^ fuel * (r₀ : ℝ) ≤
          3 * (s ^ (175 : ℝ) * s ^ ((2 : ℝ) / 10000) * (r : ℝ)) := by
        have hm := mul_le_mul hFuelBound hr0_hi (by positivity) (by positivity); linarith only [hm]
      push_cast
      calc 2 + ((1000 : ℝ) ^ fuel * (r₀ : ℝ) + 1)
          ≤ 10 * (s ^ (175 : ℝ) * s ^ ((2 : ℝ) / 10000) * (r :
            ℝ)) := by linarith only [hprod, hs_one']
        _ = (10 * s ^ (175 : ℝ) * s ^ ((2 : ℝ) / 10000)) * (r : ℝ) := by ring
        _ ≤ (s ^ ((1 : ℝ) / 1000000) * s ^ (175 : ℝ) * s ^ ((2 : ℝ) / 10000)) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScaleBound (by positivity))
                (by positivity)) (by positivity)
        _ = s ^ ((1 : ℝ) / 1000000 + 175 + (2 : ℝ) / 10000) * (r : ℝ) := by
            rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
        _ ≤ s ^ (200 : ℝ) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right (hrpow_mono (by norm_num)) (by positivity)
    have hlog := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hs0] at hlog
    linarith only [hlog, hr_le, eb.hlogs_le_exp35, eb.h2exp35_le_exp36, eb.hlogs_25]
  have h2exp14_le_exp13 : 2 * Real.exp (-14 * s₀) ≤ Real.exp (-13 * s₀) := by
    have hconst_le'' : (2 : ℝ) ≤ Real.exp s₀ := by
      have := Real.add_one_le_exp s₀; linarith only [this, eb.hs0_15]
    have hm := mul_le_mul_of_nonneg_right hconst_le'' (Real.exp_pos (-14 * s₀)).le
    rwa [← Real.exp_add, show s₀ + -14 * s₀ = -13 * s₀ by ring] at hm
  have hnoBox : ∀ (F' : Finset G) (r' : ℕ), F₀ ⊆ F' →
      F'.card ≤ F₀.card + fuel * (26 * q_abs * c_abs) → r' ≤ 1000 ^ fuel * r₀ →
      ∀ (U : Fin 3 → Finset G) (x : Fin 3 → G),
        (∀ i, (U i).Nonempty) → (∀ i, U i ⊆ {x i} + ballOn F' r') →
        ¬ ClosedBox U := by
    intro F' r' _ hF'c hr'c
    have hF'r : (F'.card : ℝ) ≤ s * Real.exp (-13 * s₀) := by
      have hnat : F'.card ≤ F.card + (P_add + fuel * (26 * q_abs * c_abs) + M_end) := by omega
      have hcast : (F'.card : ℝ) ≤ (F.card : ℝ) +
          ((P_add + fuel * (26 * q_abs * c_abs) + M_end : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcardF_le : (F'.card : ℝ) ≤ s * (2 * Real.exp (-14 * s₀)) := by
        linarith only [hcast, hF_le, hAdded_hi, eb.hrpow_le_exp14]
      exact hcardF_le.trans (mul_le_mul_of_nonneg_left h2exp14_le_exp13 hs0.le)
    have hr'r : Real.log (max 1 (r' : ℝ)) ≤ Real.exp (3.6 * s₀) := by
      have hle : max 1 (r' : ℝ) ≤ 2 + ((1000 ^ fuel * r₀ + 1 : ℕ) : ℝ) := by
        apply max_le
        · linarith only [Nat.cast_nonneg (α := ℝ) (1000 ^ fuel * r₀ + 1)]
        · have hr_le' : (r' : ℝ) ≤ ((1000 ^ fuel * r₀ : ℕ) : ℝ) := by exact_mod_cast hr'c
          push_cast at hr_le' ⊢; linarith only [hr_le']
      exact (Real.log_le_log (by positivity) hle).trans hlog_r_fin_bound
    exact no_closed_box_in_small_translates eb hlogP_ge hF'r hr'r
  obtain ⟨S_rem, F_abs, r_abs, _, hsub, hrad, hFabs_c, hrabs_le, hcov_abs, hterm⟩ :=
    split_core_single_letter_absorb hcp hU hc_abs_pos hd_abs_pos le_rfl S₀ F₀ r₀ hr0_pos
      hVS_cd hVS_q hcov₀ hnoBox
  have hSrem_le : S_rem.card ≤ M_end := by
    rcases hterm with h | hgeo
    · exact h
    · have hS0_le : (S₀.card : ℝ) ≤ s ^ ((1019 : ℝ) / 1000) :=
        (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)).trans hVspS0_hi
      have hpow_gt : s ^ ((1019 : ℝ) / 1000) < ((8 : ℝ) / 7) ^ fuel := by
        have hfl : 20 * Real.log s ≤ (fuel : ℝ) := by
          have := Nat.le_ceil (20 * Real.log s); dsimp only [fuel]; push_cast; linarith
        rw [Real.rpow_def_of_pos hs0, show ((8 : ℝ) / 7) ^ fuel =
            Real.exp ((fuel : ℝ) * Real.log (8 / 7)) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
        exact Real.exp_lt_exp.mpr (by nlinarith only [hfl, log_eight_sevenths_gt, eb.hlogs_25])
      have hRemSmall : (S_rem.card : ℝ) < 1 := by
        have hgeoR : (8 : ℝ) ^ fuel * (S_rem.card : ℝ) ≤ (7 :
          ℝ) ^ fuel * (S₀.card : ℝ) := by
          exact_mod_cast hgeo
        have hdiv : (S_rem.card : ℝ) ≤ (S₀.card : ℝ) / ((8 : ℝ) / 7) ^ fuel := by
          rw [le_div_iff₀ (by positivity), div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
          linarith only [hgeoR]
        linarith only [hdiv, (div_lt_one (by positivity)).mpr (hS0_le.trans_lt hpow_gt)]
      have : S_rem.card < 1 := by exact_mod_cast hRemSmall
      omega
  let F_fin : Finset G := F_abs ∪ S_rem
  let r_fin : ℕ := r_abs + 1
  have hcov_fin : A ⊆ coreSumset V_sp InC + signedBall r_fin F_fin := by
    intro a ha
    obtain ⟨r_el, hr_el, e, he, hsum⟩ := Finset.mem_add.mp (hcov_abs ha)
    rw [← signedBall_eq_ballOn] at he
    rcases Finset.mem_union.mp hr_el with hC | hS
    · exact Finset.mem_add.mpr ⟨r_el, hC, e,
        signedBall_mono (Nat.le_succ _) Finset.subset_union_left he, hsum⟩
    · have hrS : r_el ∈ signedBall 1 F_fin :=
        mem_radius_ball_one (Finset.mem_union_right _ hS)
      have he' : e ∈ signedBall r_abs F_fin :=
        signedBall_mono le_rfl Finset.subset_union_left he
      refine Finset.mem_add.mpr ⟨0, zero_mem_coreSumset hcp, e + r_el,
        add_mem_signedBall he' hrS, ?_⟩
      rw [zero_add, add_comm e r_el, hsum]
  have hFfin_13 : (F_fin.card : ℝ) ≤ s * Real.exp (-13 * s₀) := by
    have hnat : F_fin.card ≤ F.card + (P_add + fuel * (26 * q_abs * c_abs) + M_end) := by
      have hu : F_fin.card ≤ F_abs.card + S_rem.card := Finset.card_union_le F_abs S_rem
      omega
    have hcast : (F_fin.card : ℝ) ≤ (F.card : ℝ) +
        ((P_add + fuel * (26 * q_abs * c_abs) + M_end : ℕ) : ℝ) := by exact_mod_cast hnat
    have hcardF_le : (F_fin.card : ℝ) ≤ s * (2 * Real.exp (-14 * s₀)) := by
      linarith only [hcast, hF_le, hAdded_hi, eb.hrpow_le_exp14]
    exact hcardF_le.trans (mul_le_mul_of_nonneg_left h2exp14_le_exp13 hs0.le)
  have hFfin_9 : (F_fin.card : ℝ) ≤ s * Real.exp (-9 * s₀) :=
    hFfin_13.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [eb.hs0_15]))
      hs0.le)
  have hrfin_36 : Real.log (2 + (r_fin : ℝ)) ≤ Real.exp (3.6 * s₀) := by
    have hle : 2 + (r_fin : ℝ) ≤ 2 + ((1000 ^ fuel * r₀ + 1 : ℕ) : ℝ) := by
      have : r_fin ≤ 1000 ^ fuel * r₀ + 1 := Nat.add_le_add_right hrabs_le 1
      have hr_le' : (r_fin : ℝ) ≤ ((1000 ^ fuel * r₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith only [hr_le']
    exact (Real.log_le_log (by positivity) hle).trans hlog_r_fin_bound
  have hrfin_4 : Real.log (2 + (r_fin : ℝ)) ≤ Real.exp (4 * s₀) :=
    hrfin_36.trans (Real.exp_le_exp.mpr (by linarith only [eb.hs0_15]))
  exact ⟨F_fin, r_fin, Nat.succ_pos _, hcov_fin, hFfin_13, hFfin_9, hrfin_36, hrfin_4,
    hsub.trans subset_union_left, hrad.trans (Nat.le_succ _)⟩

private lemma lift_occupied
    {G : Type} [AddCommGroup G] [DecidableEq G] {s : ℝ}
    {A E D : Finset G} {Live K_core U₂ I₂ B_tot : Finset (Finset G)}
    {rep : Finset G → G} {E_live : Finset G → Finset G → Prop} [DecidableRel E_live]
    {d₁ d₂ Δ₂ η : ℕ} (eb : LargeScaleBounds s)
    (hΔ₂_hi : (Δ₂ : ℝ) ≤ s ^ ((17 : ℝ) / 1000))
    (hη_hi : (η : ℝ) ≤ 2 * s ^ ((25 : ℝ) / 1000))
    (hBtot_hi : (B_tot.card : ℝ) ≤ s ^ ((994 : ℝ) / 1000))
    (hKsub : K_core ⊆ Live) (hU₂K : U₂ ⊆ K_core) (hI₂K : I₂ ⊆ K_core)
    (hDE : D ⊆ E)
    (hinj : Set.InjOn rep ↑Live)
    (hhit : ∀ K₁ ∈ Live, ∀ K₂ ∈ Live, E_live K₁ K₂ →
      ∃ a ∈ A, a - (rep K₁ + rep K₂) ∈ D)
    (hjoint : Disjoint U₂ I₂ ∧
      (U₂ ∪ I₂).card * (d₂ - Δ₂) ≤ 2 * A.card ∧
      (let loss := d₁ + (B_tot.card + η + 25 * Δ₂)
       d₂ ≤ U₂.card + loss ∧
       (∀ v ∈ U₂ ∪ I₂, d₂ ≤ (nbhdIn (U₂ ∪
         I₂) E_live v).card + loss) ∧
       (∀ v ∈ I₂, d₂ ≤ (nbhdIn U₂ E_live v).card + loss))) :
    let U₂_G := U₂.image rep
    let I₂_G := I₂.image rep
    let loss := (d₁ : ℝ) + s ^ (0.999 : ℝ)
    (d₂ : ℝ) ≤ U₂_G.card + loss ∧
    (∀ v ∈ U₂_G ∪ I₂_G, (d₂ : ℝ) ≤ (occupied A E (U₂_G ∪
      I₂_G) v).card + loss) ∧
    ∀ v ∈ I₂_G, (d₂ : ℝ) ≤ (occupied A E U₂_G v).card + loss := by
  intro U₂_G I₂_G
  let hs0 := eb.hs_pos
  have hrpow_mono : ∀ {a b : ℝ}, a ≤ b → s ^ a ≤ s ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le eb.hs_gt1.le h
  have hconst_le : ∀ {K : ℝ}, K ≤ (10 : ℝ) ^ (50 : ℕ) →
    K ≤ s ^ ((1 : ℝ) / 1000000) := fun h =>
    h.trans eb.hconst_le_rpow
  let loss := d₁ + (B_tot.card + η + 25 * Δ₂)
  have hl : (loss : ℝ) ≤ (d₁ : ℝ) + s ^ (0.999 : ℝ) := by
    have ha : (28 : ℝ) * s ^ ((994 : ℝ) / 1000) ≤ s ^ (0.999 : ℝ) := by
      calc
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((994 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right (hconst_le (by norm_num)) (by positivity)
        _ ≤ _ := by rw [← Real.rpow_add hs0]; exact hrpow_mono (by norm_num)
    have hb := hΔ₂_hi.trans (hrpow_mono (show (17 : ℝ)/1000 ≤ 994/1000 by norm_num))
    have hc := hη_hi.trans (mul_le_mul_of_nonneg_left
      (hrpow_mono (show (25 : ℝ)/1000 ≤ 994/1000 by norm_num)) (by norm_num))
    dsimp only [loss]
    push_cast
    linarith only [ha, hb, hc, hBtot_hi]
  have liftDeg {T S : Finset (Finset G)} (ht : T ⊆ K_core) (hs : S ⊆ K_core)
      (h : ∀ u ∈ T, d₂ ≤ (nbhdIn S E_live u).card + loss) :
      ∀ v ∈ T.image rep, (d₂ : ℝ) ≤
        (occupied A E (S.image rep) v).card +
          ((d₁ : ℝ) + s ^ (0.999 : ℝ)) := by
    rintro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    let N := nbhdIn S E_live u
    have hN : N ⊆ S := filter_subset _ _
    have inj : Set.InjOn rep ↑N := fun _ hx _ hy =>
      hinj (hKsub (hs (hN hx))) (hKsub (hs (hN hy)))
    have hne : N.image rep ⊆
        occupied A E (S.image rep) (rep u) := by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      obtain ⟨a,ha,he⟩ := hhit u (hKsub (ht hu)) j (hKsub (hs (hN hj))) (mem_filter.mp hj).2
      have hit := hDE he
      exact mem_filter.mpr ⟨mem_image_of_mem _ (hN hj), a, mem_inter.mpr
        ⟨ha, mem_add.mpr ⟨_, mem_singleton_self _, _, hit, by abel⟩⟩⟩
    have hd : (d₂ : ℝ) ≤ N.card + (loss : ℝ) := by exact_mod_cast h u hu
    rw [← card_image_of_injOn inj] at hd
    exact hd.trans (add_le_add (Nat.cast_le.mpr (card_le_card hne)) hl)
  have hUin : Set.InjOn rep ↑U₂ := fun _ hx _ hy =>
    hinj (hKsub (hU₂K hx)) (hKsub (hU₂K hy))
  have hd : (d₂ : ℝ) ≤ U₂.card + (loss : ℝ) := by exact_mod_cast hjoint.2.2.1
  have sub := union_subset hU₂K hI₂K
  dsimp only [U₂_G, I₂_G]
  rw [← image_union, card_image_of_injOn hUin]
  exact ⟨hd.trans (add_le_add le_rfl hl), liftDeg sub sub hjoint.2.2.2.1,
    liftDeg hI₂K hU₂K hjoint.2.2.2.2⟩

private lemma absorb_retaining_edges
    {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {A V F S_spl S_id NonEdgeCenters : Finset G}
    {Live K_core W₁ U₂ I₁ I₂ B_tot B' : Finset (Finset G)}
    {Peeled MissEdges : Finset (Finset G × Finset G)}
    {rep : Finset G → G} {E_live : Finset G → Finset G → Prop}
    [DecidableRel E_live]
    {r r_cls Δ₂ η d₁ d₂ : ℕ}
    (eb : LargeScaleBounds (Real.sqrt (A.card : ℝ)))
    (hlogP_ge : (1.6 : ℝ) * Real.sqrt (A.card : ℝ) < Real.log ((Nat.card G).minFac : ℝ))
    (hU : Uniform A 3 2) (hr1 : 1 ≤ r) (hΔ₂_pos : 1 ≤ Δ₂)
    (hV_le : (V.card : ℝ) ≤ (Real.sqrt (A.card : ℝ)) ^ (1 + (1 : ℝ) / 50000))
    (hF_le : (F.card : ℝ) ≤ Real.sqrt (A.card : ℝ) *
      Real.exp (-14 * (Real.log (Real.sqrt (A.card : ℝ))) ^ ((3 : ℝ) / 5)))
    (hr_le : Real.log (r : ℝ) ≤
      Real.exp (3.5 * (Real.log (Real.sqrt (A.card : ℝ))) ^ ((3 : ℝ) / 5)))
    (hr_cls_hi : (r_cls : ℝ) ≤ (Real.sqrt (A.card : ℝ)) ^ ((2 : ℝ) / 10000))
    (hP_le : ((S_spl.card + S_id.card : ℕ) : ℝ) ≤ (Real.sqrt (A.card :
      ℝ)) ^ ((99999 : ℝ) / 100000))
    (hΔ₂_hi : (Δ₂ : ℝ) ≤ (Real.sqrt (A.card : ℝ)) ^ ((17 : ℝ) / 1000))
    (hη_lo : (Real.sqrt (A.card : ℝ)) ^ ((25 : ℝ) / 1000) ≤ (η : ℝ))
    (hη_hi : (η : ℝ) ≤ 2 * (Real.sqrt (A.card : ℝ)) ^ ((25 : ℝ) / 1000))
    (hLive_card : Live.card ≤ V.card)
    (hNEC_card : NonEdgeCenters.card ≤ 1 + Live.card + Live.card * Δ₂)
    (hKsub : K_core ⊆ Live) (hPeel_card : Peeled.card ≤ 10 * Δ₂ * Live.card)
    (hPeel_cov : ∀ u ∈ Live, ∀ v ∈ Live, E_live u v →
      (u ∈ K_core ∧ v ∈ K_core) ∨ (u, v) ∈ Peeled ∨ (v, u) ∈ Peeled)
    (hW₁K : W₁ ⊆ K_core) (hU₂K : U₂ ⊆ K_core) (hI₁K : I₁ ⊆
      K_core) (hI₂K : I₂ ⊆ K_core)
    (hd₁₂ : d₁ ≤ d₂) (hW₁_card : W₁.card = d₁) (hU₂_card : U₂.card ≤ d₂)
    (hI₁_0 : d₁ = 0 → I₁ = ∅) (hI₂_0 : d₂ = 0 → I₂ = ∅)
    (hWU_sq : (W₁ ∪ U₂).card ^ 2 ≤ 4 * A.card + 2 * Δ₂ * K_core.card)
    (hB'_eta : B'.card * η ≤ K_core.card * (24 * Δ₂)) (hBtot_le : B_tot.card ≤ B'.card + η)
    (hI₁_deg : I₁.card * (d₁ - Δ₂) ≤ 2 * A.card) (hI₂_deg :
      I₂.card * (d₂ - Δ₂) ≤ 2 * A.card)
    (hMiss_card : MissEdges.card ≤ 24 * Δ₂ * K_core.card)
    (hK_part : ∀ x ∈ K_core, x ∈ W₁ ∨ x ∈ U₂ ∨ x ∈ I₁ ∨
      x ∈ I₂ ∨ x ∈ B_tot)
    (hK_edges : ∀ u ∈ K_core, ∀ v ∈ K_core, E_live u v →
      IsSplitCorePair W₁ U₂ I₂ u v ∨ u ∈ B_tot ∨ v ∈ B_tot ∨
      (u, v) ∈ MissEdges ∨ (v, u) ∈ MissEdges)
    (hinj : Set.InjOn rep ↑Live)
    (hhit : ∀ K₁ ∈ Live, ∀ K₂ ∈ Live, E_live K₁ K₂ →
      ∃ a ∈ A, a - (rep K₁ + rep K₂) ∈ signedBall (r_cls * r) F +
        signedBall r_cls (S_spl ∪ S_id))
    (hjoint : Disjoint U₂ I₂ ∧
      (U₂ ∪ I₂).card * (d₂ - Δ₂) ≤ 2 * A.card ∧
      (let loss := d₁ + (B_tot.card + η + 25 * Δ₂)
       d₂ ≤ U₂.card + loss ∧
       (∀ v ∈ U₂ ∪ I₂, d₂ ≤ (nbhdIn (U₂ ∪
         I₂) E_live v).card + loss) ∧
       (∀ v ∈ I₂, d₂ ≤ (nbhdIn U₂ E_live v).card + loss)))
    (hcov_bridge : ∀ a ∈ A,
      (∃ ctr ∈ NonEdgeCenters, a - ctr ∈ signedBall (r_cls * r) F +
        signedBall r_cls (S_spl ∪ S_id)) ∨
      (∃ K₁ ∈ Live, ∃ K₂ ∈ Live, E_live K₁ K₂ ∧
        a - (rep K₁ + rep K₂) ∈ signedBall (r_cls * r) F +
          signedBall r_cls (S_spl ∪ S_id))) :
    let s : ℝ := Real.sqrt (A.card : ℝ)
    let s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
    ∃ (W₁_G U₂_G I₁_G I₂_G F_fin : Finset G) (r_fin d₁' d₂' Δ₂' : ℕ),
      let V_sp := W₁_G ∪ U₂_G ∪ I₁_G ∪ I₂_G
      let InC : G → G → Prop := fun u v => IsSplitCorePair W₁_G U₂_G I₂_G u v
      let _ : DecidableRel InC := Classical.decRel InC
      (0 : G) ∈ W₁_G ∧ 1 ≤ r_fin ∧ d₁' ≤ d₂' ∧
        W₁_G.card ≤ d₁' + 1 ∧ U₂_G.card ≤ d₂' ∧
      (d₁' = 0 → I₁_G = ∅) ∧ (d₂' = 0 → I₂_G = ∅) ∧
      (Δ₂' : ℝ) ≤ s ^ ((17 : ℝ) / 1000) ∧
      ((W₁_G ∪ U₂_G).card : ℝ) ≤ 2.001 * s ∧
      I₁_G.card * (d₁' - Δ₂') ≤ 2 * A.card ∧
        I₂_G.card * (d₂' - Δ₂') ≤ 2 * A.card ∧
      I₁_G.card ≤ V.card ∧ I₂_G.card ≤ V.card ∧
      A ⊆ coreSumset V_sp InC + signedBall r_fin F_fin ∧
      (F_fin.card : ℝ) ≤ s * Real.exp (-13 * s₀) ∧
        (F_fin.card : ℝ) ≤ s * Real.exp (-9 * s₀) ∧
      Real.log (2 + (r_fin : ℝ)) ≤ Real.exp (3.6 * s₀) ∧
      Real.log (2 + (r_fin : ℝ)) ≤ Real.exp (4 * s₀) ∧
      Disjoint U₂_G I₂_G ∧ V_sp.card ≤ V.card + 1 ∧ d₁' ≤ W₁_G.card ∧
      (U₂_G ∪ I₂_G).card * (d₂' - Δ₂') ≤ 2 * A.card ∧
      (let loss := (d₁' : ℝ) + s ^ (0.999 : ℝ)
       let E := signedBall r_fin F_fin
       (d₂' : ℝ) ≤ U₂_G.card + loss ∧
       (∀ v ∈ U₂_G ∪ I₂_G, (d₂' : ℝ) ≤ (occupied A E (U₂_G ∪
         I₂_G) v).card + loss) ∧
       ∀ v ∈ I₂_G, (d₂' : ℝ) ≤ (occupied A E U₂_G v).card + loss) := by
  set s : ℝ := Real.sqrt (A.card : ℝ)
  set s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  have hs_sq : s ^ 2 = (A.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs0 : 0 < s := eb.hs_pos
  have hs1 : 1 < s := eb.hs_gt1
  have hrpow_mono : ∀ {a b : ℝ}, a ≤ b → s ^ a ≤ s ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le hs1.le h
  have hconst_le : ∀ {K : ℝ}, K ≤ (10 : ℝ) ^ (50 : ℕ) →
    K ≤ s ^ ((1 : ℝ) / 1000000) := fun h =>
    h.trans eb.hconst_le_rpow
  have h1_le_rpow : ∀ {a : ℝ}, 0 ≤ a → (1 : ℝ) ≤ s ^ a :=
    fun h => Real.one_le_rpow hs1.le h
  have hr_posR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  let W₁_G : Finset G := insert 0 (W₁.image rep)
  let U₂_G : Finset G := U₂.image rep
  let I₁_G : Finset G := I₁.image rep
  let I₂_G : Finset G := I₂.image rep
  let V_sp : Finset G := W₁_G ∪ U₂_G ∪ I₁_G ∪ I₂_G
  let InC : G → G → Prop := fun u v => IsSplitCorePair W₁_G U₂_G I₂_G u v
  let _ : DecidableRel InC := Classical.decRel InC
  have h0W₁G : (0 : G) ∈ W₁_G := Finset.mem_insert_self 0 _
  have hcp : CorePairProp V_sp InC := corePairProp_four_parts W₁_G U₂_G I₁_G I₂_G h0W₁G
  let F₀ : Finset G := F ∪ S_spl ∪ S_id ∪ (B_tot.image rep)
  let r₀ : ℕ := r_cls * r + r_cls + 1
  let S₀ : Finset G := NonEdgeCenters ∪ (Live.image rep) ∪
    (Peeled.image fun p => rep p.1 + rep p.2) ∪
    (MissEdges.image fun p => rep p.1 + rep p.2)
  have hLive_le_rpow : (Live.card : ℝ) ≤ s ^ (1 + (1 : ℝ) / 50000) :=
    (Nat.cast_le.mpr hLive_card).trans hV_le
  have hK_le_rpow : (K_core.card : ℝ) ≤ s ^ (1 + (1 : ℝ) / 50000) :=
    (Nat.cast_le.mpr (Finset.card_le_card hKsub)).trans hLive_le_rpow
  have hWU_G_card : ((W₁_G ∪ U₂_G).card : ℝ) ≤ 2.001 * s := by
    have hWU_le : (W₁_G ∪ U₂_G).card ≤ (W₁ ∪ U₂).card + 1 := by
      have hW₁_eq : W₁_G ∪ U₂_G = insert 0 ((W₁ ∪ U₂).image rep) := by
        dsimp only [W₁_G, U₂_G]; rw [Finset.image_union, Finset.insert_union]
      rw [hW₁_eq]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
    have hsq_R : ((W₁ ∪ U₂).card : ℝ) ^ 2 ≤ (2.0005 * s) ^ 2 := by
      have hcardW₁_le : ((W₁ ∪ U₂).card : ℝ) ^ 2 ≤ 4 * s ^ 2 + 2 * (Δ₂ :
        ℝ) * (K_core.card : ℝ) := by
        rw [hs_sq]; exact_mod_cast hWU_sq
      have hcardΔ₂_le : 2 * (Δ₂ : ℝ) * (K_core.card : ℝ) ≤ 0.002 * s ^ 2 := by
        have hK2 : (1000 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
        have hprod : 1000 * ((Δ₂ : ℝ) * (K_core.card : ℝ)) ≤ s ^ (2 : ℝ) := by
          calc 1000 * ((Δ₂ : ℝ) * (K_core.card : ℝ))
              ≤ s ^ ((1 : ℝ) / 1000000) *
                  (s ^ ((17 : ℝ) / 1000) * s ^ (1 + (1 : ℝ) / 50000)) :=
                mul_le_mul hK2 (mul_le_mul hΔ₂_hi hK_le_rpow (by positivity) (by positivity))
                  (by positivity) (by positivity)
            _ = s ^ ((1 : ℝ) / 1000000 + ((17 : ℝ) / 1000 + (1 + (1 : ℝ) / 50000))) := by
                rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
            _ ≤ s ^ (2 : ℝ) := hrpow_mono (by norm_num)
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hprod
        linarith only [hprod]
      nlinarith only [hcardW₁_le, hcardΔ₂_le, hs_sq]
    have hWU_R : ((W₁ ∪ U₂).card : ℝ) ≤ 2.0005 * s := by
      nlinarith [sq_nonneg (((W₁ ∪ U₂).card : ℝ) - 2.0005 * s),
        Nat.cast_nonneg (α := ℝ) (W₁ ∪ U₂).card, hs0]
    have h1_le : (1 : ℝ) ≤ 0.0005 * s := by
      have hSizeLower : (2000 : ℝ) ≤ s :=
        (hconst_le (by norm_num : (2000 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ))).trans
          ((hrpow_mono (by norm_num : (1 : ℝ) / 1000000 ≤ 1)).trans_eq (Real.rpow_one s))
      linarith only [hSizeLower]
    have hcast : ((W₁_G ∪ U₂_G).card : ℝ) ≤ ((W₁ ∪ U₂).card :
      ℝ) + 1 := by exact_mod_cast hWU_le
    linarith only [hcast, hWU_R, h1_le]
  have hball_to_F0 : ∀ {z : G},
      z ∈ signedBall (r_cls * r) F + signedBall r_cls (S_spl ∪ S_id) →
      z ∈ signedBall (r_cls * r + r_cls) F₀ := by
    intro z hz
    obtain ⟨e1, he1, e2, he2, rfl⟩ := Finset.mem_add.mp hz
    have hFsub : F ⊆ F₀ :=
      Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    have hPsub : S_spl ∪ S_id ⊆ F₀ := by
      intro x hx
      rcases Finset.mem_union.mp hx with hW₁_eq | hcardΔ₂_le
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hW₁_eq))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hcardΔ₂_le)
    exact add_mem_signedBall (signedBall_mono le_rfl hFsub he1)
      (signedBall_mono le_rfl hPsub he2)
  have hcov₀ : A ⊆ (coreSumset V_sp InC ∪ S₀) + ballOn F₀ r₀ := by
    intro a ha
    rw [← signedBall_eq_ballOn]
    have hmem_Vsp_of_notB : ∀ {K : Finset G}, K ∈ K_core → K ∉ B_tot →
      rep K ∈ V_sp := by
      intro K hKc hnotB
      rcases hK_part K hKc with h | h | h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rep h))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem rep h)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem rep h))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem rep h)
      · exact (hnotB h).elim
    rcases hcov_bridge a ha with ⟨ctr, hctr, herr⟩ | ⟨K₁, hK₁, K₂, hK₂, hE12, herr⟩
    · refine Finset.mem_add.mpr ⟨ctr, Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hctr))),
        a - ctr, signedBall_mono (Nat.le_succ _) Subset.rfl (hball_to_F0 herr), by abel⟩
    · rcases hPeel_cov K₁ hK₁ K₂ hK₂ hE12 with ⟨hK₁c, hK₂c⟩ | hP1 | hP2
      · by_cases hB1 : K₁ ∈ B_tot
        · have hbF : rep K₁ ∈ F₀ :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem rep hB1)
          have ha_err : a - rep K₂ ∈ signedBall r₀ F₀ := by
            have hadd := add_mem_signedBall (hball_to_F0 herr) (mem_radius_ball_one hbF)
            rwa [show a - (rep K₁ + rep K₂) + rep K₁ = a - rep K₂ by abel] at hadd
          exact Finset.mem_add.mpr ⟨rep K₂, Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem rep hK₂)))), a - rep K₂, ha_err, by abel⟩
        by_cases hB2 : K₂ ∈ B_tot
        · have hbF : rep K₂ ∈ F₀ :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem rep hB2)
          have ha_err : a - rep K₁ ∈ signedBall r₀ F₀ := by
            have hadd := add_mem_signedBall (hball_to_F0 herr) (mem_radius_ball_one hbF)
            rwa [show a - (rep K₁ + rep K₂) + rep K₂ = a - rep K₁ by abel] at hadd
          exact Finset.mem_add.mpr ⟨rep K₁, Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem rep hK₁)))), a - rep K₁, ha_err, by abel⟩
        rcases hK_edges K₁ hK₁c K₂ hK₂c hE12 with
          hcore | hW₁_eq | hcardΔ₂_le | hM1 | hM2
        · have hinc : InC (rep K₁) (rep K₂) := by
            rcases hcore with hW₁_eq | hcardΔ₂_le | ⟨hU12, hW₁_eq, hcardΔ₂_le⟩
            · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rep hW₁_eq))
            · exact Or.inr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
                rep hcardΔ₂_le)))
            · exact Or.inr (Or.inr
                ⟨hU12.imp (Finset.mem_image_of_mem rep) (Finset.mem_image_of_mem rep),
                 hW₁_eq.imp (Finset.mem_image_of_mem rep) (Finset.mem_image_of_mem rep),
                 hcardΔ₂_le.imp (Finset.mem_image_of_mem rep) (Finset.mem_image_of_mem rep)⟩)
          have hpair_core : rep K₁ + rep K₂ ∈ coreSumset V_sp InC :=
            add_mem_coreSumset (hmem_Vsp_of_notB hK₁c hB1) (hmem_Vsp_of_notB hK₂c hB2) hinc
          exact Finset.mem_add.mpr ⟨rep K₁ + rep K₂, Finset.mem_union_left _ hpair_core,
            a - (rep K₁ + rep K₂), signedBall_mono (Nat.le_succ _) Subset.rfl
              (hball_to_F0 herr), by abel⟩
        · exact (hB1 hW₁_eq).elim
        · exact (hB2 hcardΔ₂_le).elim
        · exact Finset.mem_add.mpr ⟨rep K₁ + rep K₂, Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(K₁, K₂), hM1, rfl⟩)),
            a - (rep K₁ + rep K₂), signedBall_mono (Nat.le_succ _) Subset.rfl
              (hball_to_F0 herr), by abel⟩
        · exact Finset.mem_add.mpr ⟨rep K₂ + rep K₁, Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(K₂, K₁), hM2, rfl⟩)),
            a - (rep K₂ + rep K₁), by
              rw [add_comm (rep K₂) (rep K₁)]
              exact signedBall_mono (Nat.le_succ _) Subset.rfl (hball_to_F0 herr), by abel⟩
      · exact Finset.mem_add.mpr ⟨rep K₁ + rep K₂, Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(K₁, K₂), hP1, rfl⟩))),
          a - (rep K₁ + rep K₂), signedBall_mono (Nat.le_succ _) Subset.rfl
            (hball_to_F0 herr), by abel⟩
      · exact Finset.mem_add.mpr ⟨rep K₂ + rep K₁, Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(K₂, K₁), hP2, rfl⟩))),
          a - (rep K₂ + rep K₁), by
            rw [add_comm (rep K₂) (rep K₁)]
            exact signedBall_mono (Nat.le_succ _) Subset.rfl (hball_to_F0 herr), by abel⟩
  have hBtot_hi : (B_tot.card : ℝ) ≤ s ^ ((994 : ℝ) / 1000) := by
    have hB'_hi : (B'.card : ℝ) ≤ s ^ ((993 : ℝ) / 1000) := by
      have hcardB_le' : (B'.card : ℝ) * (η : ℝ) ≤ (K_core.card : ℝ) * (24 *
        (Δ₂ : ℝ)) := by
        exact_mod_cast hB'_eta
      have hK24 : (24 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      have hcardK_le : (K_core.card : ℝ) * (24 * (Δ₂ : ℝ)) ≤ s ^ ((1018 :
        ℝ) / 1000) := by
        calc (K_core.card : ℝ) * (24 * (Δ₂ : ℝ))
            ≤ s ^ (1 + (1 : ℝ) / 50000) * (s ^ ((1 : ℝ) / 1000000) *
              s ^ ((17 : ℝ) / 1000)) :=
              mul_le_mul hK_le_rpow (mul_le_mul hK24 hΔ₂_hi (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = s ^ (1 + (1 : ℝ) / 50000 + ((1 : ℝ) / 1000000 + (17 : ℝ) / 1000)) := by
              rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
          _ ≤ s ^ ((1018 : ℝ) / 1000) := hrpow_mono (by norm_num)
      have hcardB_le : (B'.card : ℝ) * s ^ ((25 : ℝ) / 1000) ≤ s ^ ((1018 : ℝ) / 1000) :=
        (mul_le_mul_of_nonneg_left hη_lo (Nat.cast_nonneg _)).trans (hcardB_le'.trans hcardK_le)
      have hs_eq : s ^ ((1018 : ℝ) / 1000) = s ^ ((993 : ℝ) / 1000) *
        s ^ ((25 : ℝ) / 1000) := by
        rw [← Real.rpow_add hs0]; norm_num
      rw [hs_eq] at hcardB_le
      exact le_of_mul_le_mul_right hcardB_le (by positivity)
    have hη_small : (η : ℝ) ≤ s ^ ((993 : ℝ) / 1000) := by
      have hconst_le' : (2 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      calc (η : ℝ) ≤ 2 * s ^ ((25 : ℝ) / 1000) := hη_hi
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((25 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_right hconst_le' (by positivity)
        _ = s ^ ((1 : ℝ) / 1000000 + (25 : ℝ) / 1000) := (Real.rpow_add hs0 _ _).symm
        _ ≤ s ^ ((993 : ℝ) / 1000) := hrpow_mono (by norm_num)
    have hcardB_le : (B_tot.card : ℝ) ≤ 2 * s ^ ((993 : ℝ) / 1000) := by
      have hcast : (B_tot.card : ℝ) ≤ (B'.card : ℝ) + (η : ℝ) := by exact_mod_cast hBtot_le
      linarith only [hcast, hB'_hi, hη_small]
    have hconst_le' : (2 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
    calc (B_tot.card : ℝ) ≤ 2 * s ^ ((993 : ℝ) / 1000) := hcardB_le
      _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((993 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right hconst_le' (by positivity)
      _ = s ^ ((1 : ℝ) / 1000000 + (993 : ℝ) / 1000) := (Real.rpow_add hs0 _ _).symm
      _ ≤ s ^ ((994 : ℝ) / 1000) := hrpow_mono (by norm_num)
  have hVsp_le : V_sp.card ≤ Live.card + 1 := by
    have hsub : V_sp ⊆ insert 0 (Live.image rep) := by
      intro x hx
      simp only [V_sp, W₁_G, U₂_G, I₁_G, I₂_G, Finset.mem_union, Finset.mem_insert,
        Finset.mem_image] at hx ⊢
      rcases hx with ((hW₁_eq | ⟨K, hK, rfl⟩) | ⟨K, hK, rfl⟩) | ⟨K, hK, rfl⟩
      · rcases hW₁_eq with rfl | ⟨K, hK, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨K, hKsub (hW₁K hK), rfl⟩
      · exact Or.inr ⟨K, hKsub (hU₂K hK), rfl⟩
      · exact Or.inr ⟨K, hKsub (hI₁K hK), rfl⟩
      · exact Or.inr ⟨K, hKsub (hI₂K hK), rfl⟩
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  have hVspS0_hi : ((V_sp ∪ S₀).card : ℝ) ≤ s ^ ((1019 : ℝ) / 1000) := by
    have hS0_le : S₀.card ≤ NonEdgeCenters.card + Live.card + Peeled.card + MissEdges.card := by
      have hcard := Finset.card_union_le
        (NonEdgeCenters ∪ Live.image rep ∪ Peeled.image fun p => rep p.1 + rep p.2)
        (MissEdges.image fun p => rep p.1 + rep p.2)
      have hcard' := Finset.card_union_le (NonEdgeCenters ∪ Live.image rep)
        (Peeled.image fun p => rep p.1 + rep p.2)
      have hcard'' := Finset.card_union_le NonEdgeCenters (Live.image rep)
      have hi1 : (Live.image rep).card ≤ Live.card := Finset.card_image_le
      have hi2 : (Peeled.image fun p => rep p.1 + rep p.2).card ≤ Peeled.card :=
        Finset.card_image_le
      have hi3 : (MissEdges.image fun p => rep p.1 + rep p.2).card ≤ MissEdges.card :=
        Finset.card_image_le
      dsimp only [S₀]; omega
    have htot_nat : (V_sp ∪ S₀).card ≤ 2 + 3 * Live.card + 35 * Δ₂ * Live.card := by
      have hu := Finset.card_union_le V_sp S₀
      have hK_le_L : K_core.card ≤ Live.card := Finset.card_le_card hKsub
      have hM_le : MissEdges.card ≤ 24 * Δ₂ * Live.card :=
        hMiss_card.trans (Nat.mul_le_mul_left _ hK_le_L)
      nlinarith only [hu, hVsp_le, hS0_le, hNEC_card, hPeel_card, hM_le]
    have htot_R : ((V_sp ∪ S₀).card : ℝ) ≤ 40 * (Δ₂ : ℝ) * (Live.card : ℝ) + 5 := by
      have hcast : ((V_sp ∪ S₀).card : ℝ) ≤
          2 + 3 * (Live.card : ℝ) + 35 * (Δ₂ : ℝ) * (Live.card :
            ℝ) := by exact_mod_cast htot_nat
      have hΔ1 : (1 : ℝ) ≤ (Δ₂ : ℝ) := by exact_mod_cast hΔ₂_pos
      nlinarith only [hcast, hΔ1, Nat.cast_nonneg (α := ℝ) Live.card]
    have hK45 : (45 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
    have hs_one : (1 : ℝ) ≤ s ^ ((17 : ℝ) / 1000) * s ^ (1 + (1 : ℝ) / 50000) :=
      one_le_mul_of_one_le_of_one_le (h1_le_rpow (by norm_num)) (h1_le_rpow (by norm_num))
    have hprod : (Δ₂ : ℝ) * (Live.card : ℝ) ≤ s ^ ((17 : ℝ) /
      1000) * s ^ (1 + (1 : ℝ) / 50000) :=
      mul_le_mul hΔ₂_hi hLive_le_rpow (by positivity) (by positivity)
    calc ((V_sp ∪ S₀).card : ℝ)
        ≤ 45 * (s ^ ((17 : ℝ) / 1000) * s ^ (1 + (1 : ℝ) / 50000)) := by
          nlinarith only [htot_R, hprod, hs_one]
      _ ≤ s ^ ((1 : ℝ) / 1000000) * (s ^ ((17 : ℝ) / 1000) * s ^ (1 + (1 : ℝ) / 50000)) :=
          mul_le_mul_of_nonneg_right hK45 (by positivity)
      _ = s ^ ((1 : ℝ) / 1000000 + ((17 : ℝ) / 1000 + (1 + (1 : ℝ) / 50000))) := by
          rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
      _ ≤ s ^ ((1019 : ℝ) / 1000) := hrpow_mono (by norm_num)
  have hr0_hi : (r₀ : ℝ) ≤ 3 * s ^ ((2 : ℝ) / 10000) * (r : ℝ) := by
    have hrc1 : (1 : ℝ) ≤ s ^ ((2 : ℝ) / 10000) := h1_le_rpow (by norm_num)
    dsimp only [r₀]; push_cast; nlinarith only [hr_cls_hi, hr_posR, hrc1]
  have hF0_le : F₀.card ≤ F.card + (S_spl.card + S_id.card + B_tot.card) := by
    have hcard := Finset.card_union_le (F ∪ S_spl ∪ S_id) (B_tot.image rep)
    have hcard' := Finset.card_union_le (F ∪ S_spl) S_id
    have hcard'' := Finset.card_union_le F S_spl
    have hi : (B_tot.image rep).card ≤ B_tot.card := Finset.card_image_le
    dsimp only [F₀]; omega
  have hPadd_hi : ((S_spl.card + S_id.card + B_tot.card : ℕ) : ℝ) ≤
      2 * s ^ ((99999 : ℝ) / 100000) := by
    have hB : (B_tot.card : ℝ) ≤ s ^ ((99999 : ℝ) / 100000) :=
      hBtot_hi.trans (hrpow_mono (by norm_num))
    push_cast at hP_le ⊢; linarith only [hP_le, hB]
  obtain ⟨F_fin, r_fin, hrfin_pos, hcov_fin, hFfin_13, hFfin_9, hrfin_36, hrfin_4,
      hsub, hrad⟩ :=
    absorb_increasing eb hlogP_ge hcp hU hr1 (Nat.succ_pos _) hF_le hr_le hr0_hi
      hF0_le hPadd_hi hVspS0_hi hcov₀
  refine ⟨W₁_G, U₂_G, I₁_G, I₂_G, F_fin, r_fin, d₁, d₂, Δ₂,
    h0W₁G, hrfin_pos, hd₁₂, ?_, ?_,
    fun h => by simp [I₁_G, hI₁_0 h], fun h => by simp [I₂_G, hI₂_0 h],
    hΔ₂_hi, hWU_G_card, ?_, ?_, ?_, ?_, hcov_fin, hFfin_13, hFfin_9, hrfin_36, hrfin_4,
    ?_, hVsp_le.trans (Nat.add_le_add_right hLive_card 1), ?_, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans hW₁_card.le) 1)
  · exact Finset.card_image_le.trans hU₂_card
  · exact (Nat.mul_le_mul_right _ Finset.card_image_le).trans hI₁_deg
  · exact (Nat.mul_le_mul_right _ Finset.card_image_le).trans hI₂_deg
  · exact Finset.card_image_le.trans ((Finset.card_le_card (hI₁K.trans hKsub)).trans hLive_card)
  · exact Finset.card_image_le.trans ((Finset.card_le_card (hI₂K.trans hKsub)).trans hLive_card)
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, e⟩ := mem_image.mp hy
    have he := hinj (hKsub (hI₂K hj)) (hKsub (hU₂K hi)) e
    exact disjoint_left.mp hjoint.1 hi (he ▸ hj)
  · have h : Set.InjOn rep ↑W₁ := fun _ hx _ hy =>
      hinj (hKsub (hW₁K hx)) (hKsub (hW₁K hy))
    rw [← hW₁_card, ← card_image_of_injOn h]
    exact card_le_card (subset_insert _ _)
  · dsimp only [U₂_G, I₂_G]
    rw [← image_union]
    exact (Nat.mul_le_mul_right _ card_image_le).trans hjoint.2.1
  · exact lift_occupied eb hΔ₂_hi hη_hi hBtot_hi hKsub hU₂K hI₂K
      (fun _ he => signedBall_mono ((Nat.le_succ _).trans hrad) hsub (hball_to_F0 he))
      hinj hhit hjoint

/-- The occupied degree estimates before excluding a small second core. -/
theorem split_with_degrees :
    ∃ P₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → P₀ ≤ (Nat.card G).minFac →
      let T := Real.log ((Nat.card G).minFac : ℝ) / Real.log 5
      ∀ (A V F : Finset G) (r : ℕ),
        A.Nonempty → Uniform A 3 2 →
        (A.card : ℝ) ≤ T ^ 2 →
        let s : ℝ := Real.sqrt (A.card : ℝ)
        let s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        1 ≤ r →
        (V.card : ℝ) ≤ s ^ (1 + (1 : ℝ) / 50000) →
        (F.card : ℝ) ≤ s * Real.exp (-14 * s₀) →
        Real.log (r : ℝ) ≤ Real.exp (3.5 * s₀) →
        A ⊆ V + V + signedBall r F →
        ∃ (W₁ U₂ I₁ I₂ F_fin : Finset G) (r_fin d₁ d₂ Δ₂ : ℕ),
          let V_sp := W₁ ∪ U₂ ∪ I₁ ∪ I₂
          let InC : G → G → Prop := fun u v => IsSplitCorePair W₁ U₂ I₂ u v
          let _ : DecidableRel InC := Classical.decRel InC
          (0 : G) ∈ W₁ ∧
          1 ≤ r_fin ∧
          d₁ ≤ d₂ ∧ W₁.card ≤ d₁ + 1 ∧ U₂.card ≤ d₂ ∧
          (d₁ = 0 → I₁ = ∅) ∧ (d₂ = 0 → I₂ = ∅) ∧
          (Δ₂ : ℝ) ≤ s ^ ((17 : ℝ) / 1000) ∧
          ((W₁ ∪ U₂).card : ℝ) ≤ 2.001 * s ∧
          I₁.card * (d₁ - Δ₂) ≤ 2 * A.card ∧
          I₂.card * (d₂ - Δ₂) ≤ 2 * A.card ∧
          I₁.card ≤ V.card ∧
          I₂.card ≤ V.card ∧
          A ⊆ coreSumset V_sp InC + signedBall r_fin F_fin ∧
          (F_fin.card : ℝ) ≤ s * Real.exp (-13 * s₀) ∧
          (F_fin.card : ℝ) ≤ s * Real.exp (-9 * s₀) ∧
          Real.log (2 + (r_fin : ℝ)) ≤ Real.exp (3.6 * s₀) ∧
          Real.log (2 + (r_fin : ℝ)) ≤ Real.exp (4 * s₀) ∧
          Disjoint U₂ I₂ ∧ V_sp.card ≤ V.card + 1 ∧ d₁ ≤ W₁.card ∧
          (U₂ ∪ I₂).card * (d₂ - Δ₂) ≤ 2 * A.card ∧
          (let loss := (d₁ : ℝ) + s ^ (0.999 : ℝ)
           let E := signedBall r_fin F_fin
           (d₂ : ℝ) ≤ U₂.card + loss ∧
           (∀ v ∈ U₂ ∪ I₂, (d₂ : ℝ) ≤ (occupied A E (U₂ ∪
             I₂) v).card + loss) ∧
           ∀ v ∈ I₂, (d₂ : ℝ) ≤ (occupied A E U₂ v).card + loss) := by
  classical
  let S_min : ℕ := Nat.ceil (Real.exp ((10 : ℝ) ^ (25 : ℕ))) + 2
  let P₀ : ℕ := 2 ^ (7 * S_min ^ 2 + 30) + 1
  refine ⟨P₀, fun G _ _ _ _ hP A V F r hAne hU hA_T2 hr1 hV_le hF_le hr_le hcov => ?_⟩
  set s : ℝ := Real.sqrt (A.card : ℝ)
  set s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  have hs_sq : s ^ 2 = (A.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs_exp : Real.exp ((10 : ℝ) ^ (25 : ℕ)) ≤ s := by
    have hP_le := minFac_le_two_pow_of_uniform_three hAne hU
    have hlt_exp : 7 * S_min ^ 2 + 30 < 7 * A.card + 30 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have hexp_le : Real.exp ((10 : ℝ) ^ (25 : ℕ)) ≤ (S_min : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [S_min]; push_cast; linarith)
    have hS_le : (S_min : ℝ) ≤ s := by
      dsimp only [s]; rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (show S_min ^ 2 ≤ A.card by omega)
    exact hexp_le.trans hS_le
  have eb := largeScaleBounds_of_exp_le hs_exp
  have hs0 : 0 < s := eb.hs_pos
  have hs1 : 1 < s := eb.hs_gt1
  have hlogP_ge : (1.6 : ℝ) * s < Real.log ((Nat.card G).minFac : ℝ) := by
    have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hlogP_nn : 0 ≤ Real.log ((Nat.card G).minFac : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.minFac_pos (Nat.card G))
    have hs_le_T : s ≤ Real.log ((Nat.card G).minFac : ℝ) / Real.log 5 := by
      dsimp only [s]; rw [Real.sqrt_le_left (by positivity)]; exact hA_T2
    have hs_le' : s * Real.log 5 ≤ Real.log ((Nat.card G).minFac : ℝ) :=
      (le_div_iff₀ hlog5_pos).mp hs_le_T
    nlinarith only [hs_le', log5_gt_16, hs0]
  have hrpow_mono : ∀ {a b : ℝ}, a ≤ b → s ^ a ≤ s ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le hs1.le h
  have hconst_le : ∀ {K : ℝ}, K ≤ (10 : ℝ) ^ (50 : ℕ) →
    K ≤ s ^ ((1 : ℝ) / 1000000) := fun h =>
    h.trans eb.hconst_le_rpow
  have h1_le_rpow : ∀ {a : ℝ}, 0 ≤ a → (1 : ℝ) ≤ s ^ a :=
    fun h => Real.one_le_rpow hs1.le h
  have hr_posR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  -- Relation-splitting parameters `(c, d, q, q_id)`.
  let d : ℕ := Nat.ceil (s ^ ((4 : ℝ) / 100000))
  let q_id : ℕ := d
  let c : ℕ := V.card / d + 1
  let q : ℕ := Nat.ceil (40 * Real.log s) + 100
  have hd_lo : s ^ ((4 : ℝ) / 100000) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_pos : 0 < d := by
    have : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by positivity) hd_lo
    exact_mod_cast this
  have hd_hi : (d : ℝ) ≤ 2 * s ^ ((4 : ℝ) / 100000) := by
    have hd_lt : (d : ℝ) < s ^ ((4 : ℝ) / 100000) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hs_one : (1 : ℝ) ≤ s ^ ((4 : ℝ) / 100000) := h1_le_rpow (by norm_num)
    linarith only [hd_lt, hs_one]
  have hc_pos : 0 < c := Nat.succ_pos _
  have hV_cd : V.card ≤ c * d := by
    have := Nat.div_add_mod V.card d; have := Nat.mod_lt V.card hd_pos
    dsimp only [c]; nlinarith
  have hc_hi : (c : ℝ) ≤ 2 * s ^ ((99998 : ℝ) / 100000) := by
    have hdiv : ((V.card / d : ℕ) : ℝ) ≤ (V.card : ℝ) / (d : ℝ) := Nat.cast_div_le
    have hcardV_le' : (V.card : ℝ) / (d : ℝ) ≤ s ^ ((99998 : ℝ) / 100000) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hd_pos)]
      calc (V.card : ℝ) ≤ s ^ (1 + (1 : ℝ) / 50000) := hV_le
        _ = s ^ ((99998 : ℝ) / 100000) * s ^ ((4 : ℝ) / 100000) := by
            rw [← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ ((99998 : ℝ) / 100000) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hd_lo (by positivity)
    have hs_one : (1 : ℝ) ≤ s ^ ((99998 : ℝ) / 100000) := h1_le_rpow (by norm_num)
    dsimp only [c]; push_cast; linarith only [hdiv, hcardV_le', hs_one]
  have hq_lo : 40 * Real.log s ≤ (q : ℝ) := by
    have := Nat.le_ceil (40 * Real.log s); dsimp only [q]; push_cast; linarith
  have hq_hi : (q : ℝ) ≤ 50 * Real.log s := by
    have hceil_lt : (Nat.ceil (40 * Real.log s) : ℝ) < 40 * Real.log s + 1 :=
      Nat.ceil_lt_add_one (by linarith only [eb.hlogs_25])
    dsimp only [q]; push_cast; linarith only [hceil_lt, eb.hlogs_25]
  have hV_q : (2 * V.card + 1) ^ 12 * d ^ 12 < 4 ^ q := by
    have h2V : 2 * (V.card : ℝ) + 1 ≤ s ^ (2 : ℝ) := by
      have hconst_le' : (3 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      have hs_one : (1 : ℝ) ≤ s ^ (1 + (1 : ℝ) / 50000) := h1_le_rpow (by norm_num)
      calc 2 * (V.card : ℝ) + 1 ≤ 3 * s ^ (1 + (1 : ℝ) /
        50000) := by linarith only [hV_le, hs_one]
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ (1 + (1 : ℝ) / 50000) :=
            mul_le_mul_of_nonneg_right hconst_le' (by positivity)
        _ = s ^ ((1 : ℝ) / 1000000 + (1 + (1 : ℝ) / 50000)) := (Real.rpow_add hs0 _ _).symm
        _ ≤ s ^ (2 : ℝ) := hrpow_mono (by norm_num)
    have hd_s : (d : ℝ) ≤ s := by
      have hconst_le' : (2 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      calc (d : ℝ) ≤ 2 * s ^ ((4 : ℝ) / 100000) := hd_hi
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((4 : ℝ) / 100000) :=
            mul_le_mul_of_nonneg_right hconst_le' (by positivity)
        _ = s ^ ((1 : ℝ) / 1000000 + (4 : ℝ) / 100000) := (Real.rpow_add hs0 _ _).symm
        _ ≤ s ^ (1 : ℝ) := hrpow_mono (by norm_num)
        _ = s := Real.rpow_one s
    have hprod : (((2 * V.card + 1) ^ 12 * d ^ 12 : ℕ) : ℝ) ≤ s ^ (40 : ℝ) := by
      push_cast
      calc (2 * (V.card : ℝ) + 1) ^ (12 : ℕ) * (d : ℝ) ^ (12 : ℕ)
          ≤ (s ^ (2 : ℝ)) ^ (12 : ℕ) * s ^ (12 : ℕ) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h2V 12)
              (pow_le_pow_left₀ (by positivity) hd_s 12) (by positivity) (by positivity)
        _ = s ^ (36 : ℝ) := by
            rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s 12,
              ← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ (40 : ℝ) := hrpow_mono (by norm_num)
    exact_mod_cast hprod.trans_lt (pow4_gt_rpow hs1 hq_lo)
  let r_spl := splitRad 12 6 11
  let r_fine := (2 * q_id + 1) * r_spl + 1
  let r_cls := 2 * r_fine + 2
  let P_cap := 11 * 12 * (q * (2 * c)) + V.card / (q_id + 1)
  have hr_cls_hi : (r_cls : ℝ) ≤ s ^ ((2 : ℝ) / 10000) := by
    have hr_spl_le : r_spl ≤ 36864 :=
      Nat.le_trans (Nat.le_add_right _ 12) ((splitRad_le_pow 12 6 11).trans (by norm_num))
    have hr_le' : (r_cls : ℝ) ≤ 400000 * (d : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      have hr : (r_spl : ℝ) ≤ 36864 := by exact_mod_cast hr_spl_le
      dsimp only [r_cls, r_fine, q_id]; push_cast; nlinarith only [hd1, hr]
    have hK : (800000 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
    calc (r_cls : ℝ) ≤ 800000 * s ^ ((4 : ℝ) / 100000) := by nlinarith only [hr_le', hd_hi]
      _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((4 : ℝ) / 100000) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ = s ^ ((1 : ℝ) / 1000000 + (4 : ℝ) / 100000) := (Real.rpow_add hs0 _ _).symm
      _ ≤ s ^ ((2 : ℝ) / 10000) := hrpow_mono (by norm_num)
  have hP_cap_hi : (P_cap : ℝ) ≤ s ^ ((99999 : ℝ) / 100000) := by
    have hdiv_qid : ((V.card / (q_id + 1) : ℕ) : ℝ) ≤ s ^ ((99998 : ℝ) / 100000) := by
      have hcardV_le' : ((V.card / (q_id + 1) : ℕ) : ℝ) ≤ (V.card :
        ℝ) / ((q_id + 1 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have hcardV_le'' : (V.card : ℝ) / ((q_id + 1 : ℕ) : ℝ) ≤ (V.card : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hd_pos)
          (by dsimp only [q_id]; push_cast; linarith)
      have hcardV_le : (V.card : ℝ) / (d : ℝ) ≤ s ^ ((99998 : ℝ) / 100000) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hd_pos)]
        calc (V.card : ℝ) ≤ s ^ (1 + (1 : ℝ) / 50000) := hV_le
          _ = s ^ ((99998 : ℝ) / 100000) * s ^ ((4 : ℝ) / 100000) := by
              rw [← Real.rpow_add hs0]; norm_num
          _ ≤ s ^ ((99998 : ℝ) / 100000) * (d : ℝ) :=
              mul_le_mul_of_nonneg_left hd_lo (by positivity)
      exact hcardV_le'.trans (hcardV_le''.trans hcardV_le)
    have hK : (30000 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
    have hP_le' : (P_cap : ℝ) ≤ 30000 * Real.log s * s ^ ((99998 : ℝ) / 100000) := by
      dsimp only [P_cap]; push_cast
      have hlog1 : (1 : ℝ) ≤ Real.log s := by linarith only [eb.hlogs_25]
      have hterm1 : 11 * 12 * ((q : ℝ) * (2 * (c : ℝ))) ≤
          26400 * Real.log s * s ^ ((99998 : ℝ) / 100000) := by
        have hm := mul_le_mul hq_hi (mul_le_mul_of_nonneg_left hc_hi (by norm_num :
          (0 : ℝ) ≤ 2))
          (by positivity) (by positivity)
        nlinarith only [hm]
      nlinarith only [hterm1, hdiv_qid, hlog1, Real.rpow_nonneg hs0.le ((99998 : ℝ) / 100000)]
    calc (P_cap : ℝ) ≤ 30000 * Real.log s * s ^ ((99998 : ℝ) / 100000) := hP_le'
      _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((1 : ℝ) / 1000000) * s ^ ((99998 : ℝ) / 100000) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hK eb.hlogs_le_rpow (Real.log_nonneg hs1.le) (by positivity))
            (by positivity)
      _ = s ^ ((1 : ℝ) / 1000000 + (1 : ℝ) / 1000000 + (99998 : ℝ) / 100000) := by
          rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
      _ ≤ s ^ ((99999 : ℝ) / 100000) := hrpow_mono (by norm_num)
  have hno_orb :
      let M_tot := F.card + P_cap
      (F.card : ℝ) * Real.log (2 * ((3 * (r_cls * r) * M_tot : ℕ) : ℝ) + 1) +
        (P_cap : ℝ) * Real.log (2 * ((3 * r_cls * M_tot : ℕ) : ℝ) + 1) <
        Real.log ((Nat.card G).minFac : ℝ) := by
    dsimp only
    have hF_le_s : (F.card : ℝ) ≤ s :=
      hF_le.trans (mul_le_of_le_one_right hs0.le
        (Real.exp_le_one_iff.mpr (by linarith only [eb.hs0_15])))
    have hPcap_le_s : (P_cap : ℝ) ≤ s :=
      hP_cap_hi.trans ((hrpow_mono (by norm_num : (99999 : ℝ) / 100000 ≤ 1)).trans_eq
        (Real.rpow_one s))
    have hM_le : ((F.card + P_cap : ℕ) : ℝ) ≤ 2 * s := by
      push_cast; linarith only [hF_le_s, hPcap_le_s]
    have hlog2 : Real.log (2 * ((3 * r_cls * (F.card + P_cap) : ℕ) :
      ℝ) + 1) ≤ 3 * Real.log s := by
      have harg : 2 * ((3 * r_cls * (F.card + P_cap) : ℕ) : ℝ) + 1 ≤ s ^ (3 : ℕ) := by
        have hScaleLower : (13 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
        push_cast
        have hcardr_le : 2 * (3 * (r_cls : ℝ) * ((F.card : ℝ) + (P_cap : ℝ))) + 1 ≤
            13 * s ^ ((2 : ℝ) / 10000) * s := by
          have hrc1 : (1 : ℝ) ≤ s ^ ((2 : ℝ) / 10000) := h1_le_rpow (by norm_num)
          have hcardr_le' : (r_cls : ℝ) * ((F.card : ℝ) + (P_cap : ℝ)) ≤
            s ^ ((2 : ℝ) / 10000) * (2 * s) :=
            mul_le_mul hr_cls_hi (by push_cast at hM_le; exact hM_le) (by positivity)
              (by positivity)
          nlinarith only [hcardr_le', hrc1, hs1]
        calc 2 * (3 * (r_cls : ℝ) * ((F.card : ℝ) + (P_cap : ℝ))) + 1
            ≤ 13 * s ^ ((2 : ℝ) / 10000) * s := hcardr_le
          _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((2 : ℝ) / 10000) * s ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hScaleLower (by positivity)) hs0.le
          _ = s ^ ((1 : ℝ) / 1000000 + (2 : ℝ) / 10000 + 1) := by
              rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
          _ ≤ s ^ (3 : ℝ) := hrpow_mono (by norm_num)
          _ = s ^ (3 : ℕ) := Real.rpow_natCast s 3
      exact (Real.log_le_log (by positivity) harg).trans_eq (by rw [Real.log_pow]; norm_num)
    have hlog1 : Real.log (2 * ((3 * (r_cls * r) * (F.card + P_cap) : ℕ) : ℝ) + 1) ≤
        2 * Real.exp (3.5 * s₀) := by
      have harg : 2 * ((3 * (r_cls * r) * (F.card + P_cap) : ℕ) : ℝ) + 1 ≤
          (r : ℝ) * (2 * ((3 * r_cls * (F.card + P_cap) : ℕ) : ℝ) + 1) := by
        push_cast; nlinarith only [hr_posR, Nat.cast_nonneg (α := ℝ) (r_cls * (F.card + P_cap))]
      have hlog := Real.log_le_log (by positivity) harg
      rw [Real.log_mul (by positivity) (by positivity)] at hlog
      linarith only [hlog, hr_le, hlog2, eb.hlogs_le_exp35, eb.hlogs_25]
    have ht1 : (F.card : ℝ) *
        Real.log (2 * ((3 * (r_cls * r) * (F.card + P_cap) : ℕ) : ℝ) + 1) ≤ 0.1 * s := by
      have hm := mul_le_mul hF_le hlog1
        (Real.log_nonneg (by
          have : (0 : ℝ) ≤ ((3 * (r_cls * r) * (F.card + P_cap) : ℕ) : ℝ) :=
            Nat.cast_nonneg _
          linarith only [this]))
        (by positivity)
      have hdec : 2 * Real.exp (-14 * s₀) * Real.exp (3.5 * s₀) ≤ 0.1 := by
        rw [mul_assoc, ← Real.exp_add, show -14 * s₀ + 3.5 * s₀ = -(10.5 * s₀) by ring,
          Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
        have := Real.add_one_le_exp (10.5 * s₀); nlinarith only [this, eb.hs0_15]
      have hS_le : s * Real.exp (-14 * s₀) * (2 * Real.exp (3.5 * s₀)) =
          s * (2 * Real.exp (-14 * s₀) * Real.exp (3.5 * s₀)) := by ring
      linarith only [hm, hS_le, mul_le_mul_of_nonneg_left hdec hs0.le]
    have ht2 : (P_cap : ℝ) *
        Real.log (2 * ((3 * r_cls * (F.card + P_cap) : ℕ) : ℝ) + 1) ≤ 0.1 * s := by
      have hm := mul_le_mul hP_cap_hi hlog2
        (Real.log_nonneg (by
          have : (0 : ℝ) ≤ ((3 * r_cls * (F.card + P_cap) : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith only [this]))
        (by positivity)
      have hlogs_le : 3 * Real.log s ≤ 0.1 * s ^ ((1 : ℝ) / 100000) := by
        have hK : (30 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
        have hprod : 30 * Real.log s ≤ s ^ ((1 : ℝ) / 100000) := by
          calc 30 * Real.log s ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((1 : ℝ) / 1000000) :=
                mul_le_mul hK eb.hlogs_le_rpow (Real.log_nonneg hs1.le) (by positivity)
            _ = s ^ ((1 : ℝ) / 1000000 + (1 : ℝ) / 1000000) := (Real.rpow_add hs0 _ _).symm
            _ ≤ s ^ ((1 : ℝ) / 100000) := hrpow_mono (by norm_num)
        linarith only [hprod]
      have hs_le : s ^ ((99999 : ℝ) / 100000) * (3 * Real.log s) ≤ 0.1 * s := by
        calc s ^ ((99999 : ℝ) / 100000) * (3 * Real.log s)
            ≤ s ^ ((99999 : ℝ) / 100000) * (0.1 * s ^ ((1 : ℝ) / 100000)) :=
              mul_le_mul_of_nonneg_left hlogs_le (by positivity)
          _ = 0.1 * (s ^ ((99999 : ℝ) / 100000) * s ^ ((1 : ℝ) / 100000)) := by ring
          _ = 0.1 * s := by rw [← Real.rpow_add hs0]; norm_num
      linarith only [hm, hs_le]
    linarith only [ht1, ht2, hlogP_ge, hs0]
  -- Run exact pair-collision + triple-exit live-class graph extraction.
  obtain ⟨S_spl, S_id, NonEdgeCenters, Live, rep, E_live, C_live,
      hSspl_c, hSid_c, hLive_card, hNEC_card, hrep_V, hEsym, hCsym, hCrefl, hCdeg,
      hEsum, hmatch, hcov_bridge, hinj, hhit⟩ :=
    witnessed_graph A V F r c d q q_id hU hcov hV_cd hc_pos hd_pos hV_q hno_orb
  let Δ_piece := 1 + 11 * (24 * (24 * d ^ 12 + 1) ^ 11)
  let Δ_Γ := q_id * Δ_piece
  let Δ₂ := 1 + Δ_Γ + Δ_Γ ^ 2
  have hΔ₂_hi : (Δ₂ : ℝ) ≤ s ^ ((17 : ℝ) / 1000) := by
    have hd12 : ((24 * d ^ 12 + 1 : ℕ) : ℝ) ≤ s ^ ((6 : ℝ) / 10000) := by
      have hK : (25 * (2 : ℝ) ^ (12 : ℕ) : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) :=
        hconst_le (by norm_num)
      have hd_one : (1 : ℝ) ≤ (d : ℝ) ^ (12 : ℕ) := one_le_pow₀ (by exact_mod_cast hd_pos)
      push_cast
      calc
        24 * (d : ℝ) ^ (12 : ℕ) + 1 ≤ 25 * (d : ℝ) ^ (12 : ℕ) := by
          linarith only [hd_one]
        _ ≤ 25 * (2 * s ^ ((4 : ℝ) / 100000)) ^ (12 : ℕ) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_hi 12)
              (by norm_num)
        _ = (25 * (2 : ℝ) ^ (12 : ℕ)) * (s ^ ((4 : ℝ) / 100000)) ^ (12 :
          ℕ) := by rw [mul_pow]; ring
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((48 : ℝ) / 100000) := by
            rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le]
            exact mul_le_mul hK (by norm_num) (by positivity) (by positivity)
        _ = s ^ ((1 : ℝ) / 1000000 + (48 : ℝ) / 100000) := (Real.rpow_add hs0 _ _).symm
        _ ≤ s ^ ((6 : ℝ) / 10000) := hrpow_mono (by norm_num)
    have hΔp : (Δ_piece : ℝ) ≤ s ^ ((7 : ℝ) / 1000) := by
      have hK : (300 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      have hd_one : (1 : ℝ) ≤ ((24 * d ^ 12 + 1 : ℕ) : ℝ) ^ (11 : ℕ) :=
        one_le_pow₀ (by exact_mod_cast Nat.succ_pos (24 * d ^ 12))
      have hΔ_le : (Δ_piece : ℝ) ≤ 300 * ((24 * d ^ 12 + 1 : ℕ) : ℝ) ^ (11 : ℕ) := by
        dsimp only [Δ_piece]; push_cast at hd_one ⊢; linarith only [hd_one]
      calc (Δ_piece : ℝ) ≤ 300 * (s ^ ((6 : ℝ) / 10000)) ^ (11 : ℕ) :=
            hΔ_le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd12 11)
              (by norm_num))
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((66 : ℝ) / 10000) := by
            rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le]
            exact mul_le_mul hK (by norm_num) (by positivity) (by positivity)
        _ = s ^ ((1 : ℝ) / 1000000 + (66 : ℝ) / 10000) := (Real.rpow_add hs0 _ _).symm
        _ ≤ s ^ ((7 : ℝ) / 1000) := hrpow_mono (by norm_num)
    have hΔG : (Δ_Γ : ℝ) ≤ s ^ ((8 : ℝ) / 1000) := by
      have hK : (2 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      dsimp only [Δ_Γ, q_id]; push_cast
      calc (d : ℝ) * (Δ_piece : ℝ)
          ≤ (2 * s ^ ((4 : ℝ) / 100000)) * s ^ ((7 : ℝ) / 1000) :=
            mul_le_mul hd_hi hΔp (by positivity) (by positivity)
        _ ≤ (s ^ ((1 : ℝ) / 1000000) * s ^ ((4 : ℝ) / 100000)) * s ^ ((7 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK (by positivity)) (by positivity)
        _ = s ^ ((1 : ℝ) / 1000000 + (4 : ℝ) / 100000 + (7 : ℝ) / 1000) := by
            rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
        _ ≤ s ^ ((8 : ℝ) / 1000) := hrpow_mono (by norm_num)
    have hconst_le' : (3 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
    have hs_one : (1 : ℝ) ≤ s ^ ((8 : ℝ) / 1000) := h1_le_rpow (by norm_num)
    have hΔ₂_le : (Δ₂ : ℝ) ≤ 3 * (s ^ ((8 : ℝ) / 1000)) ^ (2 : ℕ) := by
      dsimp only [Δ₂]; push_cast
      nlinarith only [hΔG, hs_one, Nat.cast_nonneg (α := ℝ) Δ_Γ]
    calc (Δ₂ : ℝ) ≤ 3 * (s ^ ((8 : ℝ) / 1000)) ^ (2 : ℕ) := hΔ₂_le
      _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((16 : ℝ) / 1000) := by
          rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le]
          exact mul_le_mul hconst_le' (by norm_num) (by positivity) (by positivity)
      _ = s ^ ((1 : ℝ) / 1000000 + (16 : ℝ) / 1000) := (Real.rpow_add hs0 _ _).symm
      _ ≤ s ^ ((17 : ℝ) / 1000) := hrpow_mono (by norm_num)
  -- Core peeling (`10 * Δ₂`) + four-part split decomposition on `K_core`.
  obtain ⟨K_core, Peeled, hKsub, hPeel_card, hKmin, hPeel_cov⟩ :=
    peel_to_min_deg_core Live E_live hEsym (10 * Δ₂)
  let η : ℕ := Nat.ceil (s ^ ((25 : ℝ) / 1000))
  have hη_lo : s ^ ((25 : ℝ) / 1000) ≤ (η : ℝ) := Nat.le_ceil _
  have hη_hi : (η : ℝ) ≤ 2 * s ^ ((25 : ℝ) / 1000) := by
    have hη_lt : (η : ℝ) < s ^ ((25 : ℝ) / 1000) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hη_lt, h1_le_rpow (by norm_num : (0 : ℝ) ≤ (25 : ℝ) / 1000)]
  have hK_Esum : ∑ u ∈ K_core, (nbhdIn K_core E_live u).card ≤ 2 * A.card := by
    calc ∑ u ∈ K_core, (nbhdIn K_core E_live u).card
        ≤ ∑ u ∈ K_core, (nbhdIn Live E_live u).card :=
          Finset.sum_le_sum fun u _ =>
            Finset.card_le_card (Finset.filter_subset_filter _ hKsub)
      _ ≤ ∑ u ∈ Live, (nbhdIn Live E_live u).card :=
        Finset.sum_le_sum_of_subset hKsub
      _ ≤ 2 * A.card := hEsum
  obtain ⟨W₁, U₂, I₁, I₂, B_tot, MissEdges, d₁, d₂,
      hW₁K, hU₂K, hI₁K, hI₂K, _, _, hd₁₂, hW₁_card, hU₂_card, hI₁_0, hI₂_0,
      hWU_sq, ⟨B', hB'_eta, hBtot_le⟩, hI₁_deg, hI₂_deg, disj, budget, degrees,
      hMiss_card, hK_part, hK_edges⟩ :=
    joint_decomposition K_core E_live C_live
      (fun u hu v hv => hEsym u (hKsub hu) v (hKsub hv))
      (fun u hu v hv => hCsym u (hKsub hu) v (hKsub hv))
      (fun u hu => hCrefl u (hKsub hu))
      Δ₂ A.card η
      (fun u hu => (Finset.card_le_card (Finset.filter_subset_filter _ hKsub)).trans
        (hCdeg u (hKsub hu)))
      hKmin hK_Esum
      (fun a ha b hb c' hc' y₁ hy₁ y₂ hy₂ y₃ hy₃ =>
        hmatch a (hKsub ha) b (hKsub hb) c' (hKsub hc') y₁ (hKsub hy₁) y₂ (hKsub hy₂)
          y₃ (hKsub hy₃))
  have hP_le : ((S_spl.card + S_id.card : ℕ) : ℝ) ≤ s ^ ((99999 : ℝ) / 100000) := by
    have hSid_div : S_id.card ≤ V.card / (q_id + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos q_id)).mpr hSid_c
    exact (Nat.cast_le.mpr (Nat.add_le_add hSspl_c hSid_div)).trans hP_cap_hi
  exact absorb_retaining_edges eb hlogP_ge hU hr1
    (Nat.le_add_right 1 _ |>.trans (Nat.le_add_right _ _))
    hV_le hF_le hr_le hr_cls_hi hP_le hΔ₂_hi hη_lo hη_hi hLive_card hNEC_card hKsub hPeel_card
    hPeel_cov hW₁K hU₂K hI₁K hI₂K hd₁₂ hW₁_card hU₂_card
      hI₁_0 hI₂_0 hWU_sq hB'_eta hBtot_le
    hI₁_deg hI₂_deg hMiss_card hK_part hK_edges hinj hhit
    ⟨disj, budget, degrees⟩ hcov_bridge

end TripleSums
