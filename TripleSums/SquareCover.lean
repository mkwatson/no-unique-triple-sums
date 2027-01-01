/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.RepresentationTests
public import TripleSums.Construction
public import TripleSums.EndpointMatching
public import TripleSums.RankOne
public import TripleSums.SingleLetters
import all TripleSums.RemainderIteration

/-!
Iterating the contraction lemma and absorbing the remaining single letters gives the initial
square cover. For every fixed positive γ the alphabet has size at most `s^(1 + γ)`. (Section
5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Filter Finset Real
open scoped Pointwise BigOperators

section

private lemma log_card_signedBall_zero {H : Type*} [AddCommGroup H] [DecidableEq H] (m : ℕ) :
    Real.log ((ballOn ({0} : Finset H) m).card : ℝ) = 0 := by
  have hball : ballOn ({0} : Finset H) m = {0} := by
    rw [ballOn_eq_nsmul]
    have hset : ({0} ∪ ({0} : Finset H) ∪ -({0} : Finset H)) = ({0} : Finset H) := by simp
    rw [hset, nsmul_singleton, smul_zero]
  rw [hball, Finset.card_singleton]; simp

private lemma log_card_signedBall_bound {H : Type*} [AddCommGroup H] [DecidableEq H]
    (Q : Finset H) (rad : ℕ) (hrad : 1 ≤ rad) :
    Real.log ((ballOn Q rad).card : ℝ) ≤ 2 * (Q.card : ℝ) * (2 + Real.log (rad : ℝ)) :=
      by
  by_cases hQ0 : Q.card = 0
  · have hQe : Q = ∅ := Finset.card_eq_zero.mp hQ0
    have hball : ballOn (∅ : Finset H) rad = {0} := by
      rw [ballOn_eq_nsmul]
      have hset : ({0} ∪ (∅ : Finset H) ∪ -(∅ : Finset H)) = ({0} : Finset H) := by simp
      rw [hset, nsmul_singleton, smul_zero]
    rw [hQe, hball, Finset.card_singleton]; simp
  have hQpos : 1 ≤ Q.card := by omega
  have hb := log_card_signedBall_le Q rad hQpos hrad
  have hrad_pos : (0 : ℝ) < (rad : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQposR : (1 : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hQpos
  have hdiv : (rad : ℝ) / (2 * (Q.card : ℝ)) ≤ (rad : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hcardrad_le : 1 + (rad : ℝ) / (2 * (Q.card : ℝ)) ≤ 2 * (rad : ℝ) := by
    have : (1 : ℝ) ≤ (rad : ℝ) := by exact_mod_cast hrad
    linarith
  have hlog := Real.log_le_log (by positivity) hcardrad_le
  rw [Real.log_mul (by norm_num) hrad_pos.ne'] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  exact hb.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- Lower bound `|R| ≥ s^2 / (log s)^7` for any representative set `R` covering a `(3,
2)`-uniform set `A` (`|A| ≤ (log P)^2`) modulo a cheap signed ball `(F₀, r₀)`, proved via
`Compress`. -/
private lemma rep_card_lower_of_cover :
    ∃ S₀ : ℝ, 4 ≤ S₀ ∧
      ∀ (H : Type) [AddCommGroup H] [Finite H] [DecidableEq H],
        ∀ (A R F₀ : Finset H) (r₀ : ℕ),
          A.Nonempty → Uniform A 3 2 → 1 ≤ r₀ →
          let s : ℝ := Real.sqrt (A.card : ℝ)
          let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
          S₀ ≤ s →
          s ≤ Real.log ((Nat.card H).minFac : ℝ) →
          A ⊆ R + ballOn F₀ r₀ →
          (F₀.card : ℝ) ≤ s * Real.exp (-15 * s0) →
          Real.log (r₀ : ℝ) ≤ Real.exp (3.2 * s0) →
          s ^ 2 / (Real.log s) ^ 7 ≤ (R.card : ℝ) := by
  let G3 : ℝ := (gain3 : ℝ)
  have hG3_pos : 0 < G3 := Nat.cast_pos.mpr gain3_pos
  have hG3_ge1 : (1 : ℝ) ≤ G3 := Nat.one_le_cast.mpr gain3_pos
  let L_thr : ℝ := max ((10 : ℝ) ^ (25 : ℕ)) ((10 ^ 8 * G3 ^ 2 + 10 ^ 6) ^ 2)
  refine ⟨Real.exp L_thr, by
    have hconst_le'' : (4 : ℝ) ≤ L_thr :=
        (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ)).trans (le_max_left _ _)
    have := Real.add_one_le_exp L_thr; linarith, ?_⟩
  intro H _ _ _ A R F₀ r₀ hA hunif hr₀ s s0 hs hs_logP hcov hF₀ hlr₀
  classical
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs
  have hlogs : L_thr ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s := (le_max_left _ _).trans hlogs
  have hlogsG : (10 ^ 8 * G3 ^ 2 + 10 ^ 6) ^ 2 ≤ Real.log s := (le_max_right _ _).trans hlogs
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hs1 : 1 < s := by
    have := Real.exp_lt_exp.mpr hlogs_pos; rwa [Real.exp_zero, Real.exp_log hs0] at this
  have hs0_ge : (10 ^ 15 : ℝ) ≤ s0 := by
    have hpow_le : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) ≤ s0 :=
      Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
    have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) = (10 ^ 15 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [hpow_le, hpow_eq]
  by_contra hlt
  push Not at hlt
  -- Run `j = ⌈4 * gain3 * log s⌉` relative compression steps with `W = {0}`, `E = F₀`, `rE =
  -- r₀`.
  let j : ℕ := Nat.ceil (4 * G3 * Real.log s)
  have hj_ge : 4 * G3 * Real.log s ≤ (j : ℝ) := Nat.le_ceil _
  have hj_le : (j : ℝ) ≤ 5 * G3 * Real.log s := by
    have hadd := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * G3 * Real.log s)
    have hG3_one : (1 : ℝ) ≤ G3 * Real.log s := by nlinarith [hG3_ge1, hlogs25]
    dsimp only [j]; linarith only [hadd, hG3_one]
  have hfact : ∀ a ∈ A, ∃ w ∈ ({0} : Finset H), ∃ t ∈ R, a - (w + t) ∈
      ballOn F₀ r₀ := by
    intro a ha
    obtain ⟨t, htR, e, he, hsum⟩ := Finset.mem_add.mp (hcov ha)
    exact ⟨0, Finset.mem_singleton_self 0, t, htR,
      by rwa [zero_add, show a - t = e by rw [← hsum]; abel]⟩
  obtain ⟨D, Rj, U, x, hDcard, hRj_shrink, hUne, hUclosed, hUsub⟩ :=
    compress_closedBox_of_factored_cover hA hunif hfact j
  -- `Rj` is empty since `((2 * gain3 - 1) / (2 * gain3))^j * |R| < 1`.
  have hcardRj_eq : Rj.card = 0 := by
    by_contra hne
    have hRj1 : (1 : ℝ) ≤ (Rj.card : ℝ) := by exact_mod_cast (show 1 ≤ Rj.card by omega)
    have hshR : (2 * G3) ^ j * (Rj.card : ℝ) ≤ (2 * G3 - 1) ^ j * (R.card : ℝ) := by
      have hcardgain3_le : (((2 * gain3) ^ j * Rj.card : ℕ) : ℝ) ≤
          (((2 * gain3 - 1) ^ j * R.card : ℕ) : ℝ) := Nat.cast_le.mpr hRj_shrink
      have hgain3_eq : ((2 * gain3 - 1 : ℕ) : ℝ) = 2 * G3 - 1 := by
        have hpos : 1 ≤ 2 * gain3 := by have := gain3_pos; omega
        rw [Nat.cast_sub hpos, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hgain3_eq] using hcardgain3_le
    have hrat_le : ((2 * G3 - 1) / (2 * G3)) ^ j ≤ Real.exp (-(2 * Real.log s)) := by
      have hG3_le : (2 * G3 - 1) / (2 * G3) ≤ Real.exp (-(1 / (2 * G3))) := by
        have he := Real.add_one_le_exp (-(1 / (2 * G3)))
        have hEq : (2 * G3 - 1) / (2 * G3) = 1 - 1 / (2 * G3) := by field_simp [hG3_pos.ne']
        linarith only [he, hEq]
      calc ((2 * G3 - 1) / (2 * G3)) ^ j ≤ (Real.exp (-(1 / (2 * G3)))) ^ j :=
            pow_le_pow_left₀
              (div_nonneg (by linarith only [hG3_ge1]) (by linarith only [hG3_pos]))
              hG3_le j
        _ = Real.exp (-((j : ℝ) / (2 * G3))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(2 * Real.log s)) := Real.exp_le_exp.mpr (by
            have hmul : 2 * Real.log s * (2 * G3) = 4 * G3 * Real.log s := by ring
            have hdiv : 2 * Real.log s ≤ (j : ℝ) / (2 * G3) :=
              (le_div_iff₀ (by positivity : 0 < 2 * G3)).mpr
                (by linarith only [hj_ge, hmul])
            linarith only [hdiv])
    have hexp_s2 : Real.exp (-(2 * Real.log s)) = (s ^ 2)⁻¹ := by
      rw [Real.exp_neg, show 2 * Real.log s =
        Real.log (s ^ 2) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_log (pow_pos hs0 2)]
    have hdiv_le : (Rj.card : ℝ) ≤ ((2 * G3 - 1) / (2 * G3)) ^ j * (R.card : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (by positivity) j), mul_comm]
      exact hshR
    have hlt1 : (Rj.card : ℝ) < 1 := by
      calc (Rj.card : ℝ) ≤ (s ^ 2)⁻¹ * (R.card : ℝ) := by
            rw [← hexp_s2]
            exact hdiv_le.trans (mul_le_mul_of_nonneg_right hrat_le (Nat.cast_nonneg _))
        _ < (s ^ 2)⁻¹ * (s ^ 2 / (Real.log s) ^ 7) :=
            mul_lt_mul_of_pos_left hlt (inv_pos.mpr (pow_pos hs0 2))
        _ = ((Real.log s) ^ 7)⁻¹ := by field_simp [hs0.ne']
        _ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num at hlogs25; linarith))
    linarith only [hRj1, hlt1]
  -- Bound `|D ∪ Rj| = |D| ≤ 120 * G3 * s / (log s)^2.5`.
  have hDR_card : ((D ∪ Rj).card : ℝ) ≤ 120 * G3 * s / (Real.log s) ^ ((5 : ℝ) / 2) := by
    have hRje : Rj = ∅ := Finset.card_eq_zero.mp hcardRj_eq
    rw [hRje, Finset.union_empty]
    have hsqrt_le : (Nat.sqrt R.card : ℝ) ≤ s / (Real.log s) ^ ((7 : ℝ) / 2) := by
      have hsq1 : (Nat.sqrt R.card : ℝ) ^ 2 ≤ (R.card : ℝ) := by
        have hnat : Nat.sqrt R.card * Nat.sqrt R.card ≤ R.card := Nat.sqrt_le R.card
        rw [sq]; exact_mod_cast hnat
      have hsq2 : (s / (Real.log s) ^ ((7 : ℝ) / 2)) ^ 2 = s ^ 2 / (Real.log s) ^ 7 := by
        rw [div_pow, ← Real.rpow_natCast ((Real.log s) ^ _), ← Real.rpow_mul hlogs_pos.le]
        norm_num
      have hlt_sq : (Nat.sqrt R.card : ℝ) ^ 2 ≤ (s / (Real.log s) ^ ((7 : ℝ) / 2)) ^ 2 := by
        rw [hsq2]; exact hsq1.trans hlt.le
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt R.card),
        show 0 ≤ s / (Real.log s) ^ ((7 : ℝ) / 2) by positivity]
    have hD_R : (D.card : ℝ) ≤ 24 * (j : ℝ) * (Nat.sqrt R.card : ℝ) := by
        exact_mod_cast hDcard
    calc (D.card : ℝ) ≤ 24 * (5 * G3 * Real.log s) * (s / (Real.log s) ^ ((7 : ℝ) / 2)) :=
          hD_R.trans (mul_le_mul (mul_le_mul_of_nonneg_left hj_le (by norm_num)) hsqrt_le
            (Nat.cast_nonneg _) (by positivity))
      _ = 120 * G3 * s * (Real.log s / (Real.log s) ^ ((7 : ℝ) / 2)) := by ring
      _ = 120 * G3 * s / (Real.log s) ^ ((5 : ℝ) / 2) := by
          rw [mul_div_assoc, show (Real.log s) ^ ((7 : ℝ) / 2) =
            Real.log s * (Real.log s) ^ ((5 : ℝ) / 2) by
              conv_lhs => rw [show ((7 : ℝ) / 2) = 1 + (5 : ℝ) / 2 by norm_num]
              rw [Real.rpow_add hlogs_pos, Real.rpow_one]]
          field_simp [hlogs_pos.ne']
  -- Trigger `contradiction_of_compressed_box` at `k = ⌈20 * s⌉`.
  let k : ℕ := Nat.ceil (20 * s)
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have hk_le : (k : ℝ) ≤ 21 * s := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 20 * s by positivity); linarith
  have hlog49 : Real.log 49 ≤ 5 := by
    have hconst_le : (49 : ℝ) ≤ Real.exp 5 := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have := Real.log_le_log (by norm_num) hconst_le; rwa [Real.log_exp] at this
  have hlog63 : Real.log 63 ≤ 5 := by
    have hconst_le' : (63 : ℝ) ≤ Real.exp 5 := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have := Real.log_le_log (by norm_num) hconst_le'; rwa [Real.log_exp] at this
  have hlog_3k49 : Real.log ((3 * k * 49 ^ j : ℕ) : ℝ) ≤ (25 * G3 + 10) * Real.log s := by
    have hprod : ((3 * k * 49 ^ j : ℕ) : ℝ) ≤ 63 * s * (49 : ℝ) ^ j := by
      push_cast; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 49) j]
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) hk1)
      (Nat.one_le_pow j 49 (by decide)))) hprod
    rw [Real.log_mul (by positivity) (pow_pos (by norm_num) j).ne',
      Real.log_mul (by norm_num) hs0.ne', Real.log_pow] at hlog
    have hj49 : (j : ℝ) * Real.log 49 ≤ 25 * G3 * Real.log s := by
      calc (j : ℝ) * Real.log 49 ≤ (5 * G3 * Real.log s) * 5 :=
            mul_le_mul hj_le hlog49 (Real.log_nonneg (by norm_num)) (by positivity)
        _ = 25 * G3 * Real.log s := by ring
    linarith only [hlog, hlog63, hj49, hlogs25]
  -- Bound the `F₀` signed ball at `3 * k * (49^j * r₀)`.
  have hball_F0 : ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      Real.log ((ballOn F₀ (m * k * (49 ^ j * r₀))).card : ℝ) ≤ s / 100 := by
    intro m hm1 hm3
    have hrad1 : 1 ≤ m * k * (49 ^ j * r₀) :=
      Nat.mul_pos (Nat.mul_pos hm1 hk1) (Nat.mul_pos (Nat.one_le_pow j 49 (by decide)) hr₀)
    have hle3 : m * k * (49 ^ j * r₀) ≤ (3 * k * 49 ^ j) * r₀ := by
      have : m * k * (49 ^ j * r₀) = (m * k * 49 ^ j) * r₀ := by ring
      rw [this]
      exact Nat.mul_le_mul_right r₀ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k hm3))
    have hlog_rad : Real.log ((m * k * (49 ^ j * r₀) : ℕ) : ℝ) ≤
        2 * Real.exp (3.2 * s0) := by
      have hlog := Real.log_le_log (Nat.cast_pos.mpr hrad1) (by exact_mod_cast hle3 :
        ((m * k * (49 ^ j * r₀) : ℕ) : ℝ) ≤ ((3 * k * 49 ^ j : ℕ) : ℝ) * (r₀ : ℝ))
      rw [Real.log_mul (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) hk1)
        (Nat.one_le_pow j 49 (by decide)))).ne' (Nat.cast_pos.mpr hr₀).ne'] at hlog
      have hlin_exp : (25 * G3 + 10) * Real.log s ≤ Real.exp (3.2 * s0) := by
        have hsqrtG : 25 * G3 + 10 ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow]
          exact (Real.le_sqrt (by positivity) hlogs_pos.le).mpr (by
            have hG3_le : 25 * G3 + 10 ≤ 10 ^ 8 * G3 ^ 2 + 10 ^ 6 := by nlinarith [hG3_ge1]
            exact (pow_le_pow_left₀ (by positivity) hG3_le 2).trans hlogsG)
        have hprod : (25 * G3 + 10) * Real.log s ≤ (Real.log s) ^ ((3 : ℝ) / 2) := by
          calc _ ≤ (Real.log s) ^ ((1 : ℝ) / 2) * Real.log s :=
                mul_le_mul_of_nonneg_right hsqrtG hlogs_pos.le
            _ = (Real.log s) ^ ((3 : ℝ) / 2) := by
                conv_lhs => rhs; rw [← Real.rpow_one (Real.log s)]
                rw [← Real.rpow_add hlogs_pos]; norm_num
        have h32_s0 : (Real.log s) ^ ((3 : ℝ) / 2) ≤ s0 ^ 3 := by
          have hlogs_le : (Real.log s) ^ ((3 : ℝ) / 2) ≤ (Real.log s) ^ ((9 : ℝ) / 5) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num at hlogs25; linarith) (by norm_num)
          have hlogs_eq : (Real.log s) ^ ((9 : ℝ) / 5) = s0 ^ 3 := by
            dsimp only [s0]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlogs_pos.le]; norm_num
          linarith only [hlogs_le, hlogs_eq]
        have hfac := Real.sum_le_exp_of_nonneg (show 0 ≤ 3.2 * s0 by positivity) 5
        have hs0_le : (3.2 * s0) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (3.2 * s0) := by
          have := Finset.single_le_sum (f := fun i => (3.2 * s0) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) (by decide : 4 ∈ Finset.range 5)
          exact this.trans hfac
        have hc : s0 ^ 3 ≤ (3.2 * s0) ^ 4 / (Nat.factorial 4 : ℝ) := by
          have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
          rw [hfac4]
          have : (3.2 * s0) ^ 4 / 24 = ((3.2 : ℝ) ^ 4 / 24 * s0) * s0 ^ 3 := by ring
          rw [this]
          have hcoef : (1 : ℝ) ≤ (3.2 : ℝ) ^ 4 / 24 * s0 := by linarith only [hs0_ge]
          have hs03_nn : 0 ≤ s0 ^ 3 := pow_nonneg (by linarith only [hs0_ge]) 3
          nlinarith only [hcoef, hs03_nn]
        exact (hprod.trans (h32_s0.trans hc)).trans hs0_le
      linarith only [hlog, hlog_3k49, hlr₀, hlin_exp]
    have h2le : (2 : ℝ) ≤ Real.exp (3.2 * s0) := by
      have := Real.add_one_le_exp (3.2 * s0); linarith only [this, hs0_ge]
    have hexp_neg : 6 * Real.exp (-11.8 * s0) ≤ 1 / 100 := by
      have hconst_le'' : (600 : ℝ) ≤ Real.exp (11.8 * s0) := by
        have := Real.add_one_le_exp (11.8 * s0); linarith only [this, hs0_ge]
      rw [show (-11.8 : ℝ) * s0 = -(11.8 * s0) by ring, Real.exp_neg,
        mul_inv_le_iff₀ (Real.exp_pos _)]
      linarith only [hconst_le'']
    have hrad_nn : 0 ≤ 2 + Real.log ((m * k * (49 ^ j * r₀) : ℕ) : ℝ) :=
      add_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr hrad1))
    have hF_nn : 0 ≤ 2 * (s * Real.exp (-15 * s0)) :=
      mul_nonneg (by norm_num) (mul_nonneg hs0.le (Real.exp_pos _).le)
    calc Real.log ((ballOn F₀ (m * k * (49 ^ j * r₀))).card : ℝ)
        ≤ 2 * (F₀.card : ℝ) * (2 + Real.log ((m * k * (49 ^ j * r₀) : ℕ) : ℝ)) :=
          log_card_signedBall_bound F₀ _ hrad1
      _ ≤ (2 * (s * Real.exp (-15 * s0))) * (3 * Real.exp (3.2 * s0)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF₀ (by norm_num))
            (by linarith only [hlog_rad, h2le]) hrad_nn hF_nn
      _ = s * (6 * Real.exp (-11.8 * s0)) := by
          rw [show 2 * (s * Real.exp (-15 * s0)) * (3 * Real.exp (3.2 * s0)) =
            s * (6 * (Real.exp (-15 * s0) * Real.exp (3.2 * s0))) by ring, ← Real.exp_add]
          congr 2; congr 1; ring
      _ ≤ s * (1 / 100) := mul_le_mul_of_nonneg_left hexp_neg hs0.le
      _ = s / 100 := by ring
  -- Bound the `D ∪ Rj` signed ball at `m * k * 49^j`.
  have hlogs1 : (1 : ℝ) ≤ Real.log s :=
    (by norm_num : (1 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ)).trans hlogs25
  have hball_DR : ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      Real.log ((ballOn (D ∪ Rj) (m * k * 49 ^ j)).card : ℝ) ≤ s / 100 := by
    intro m hm1 hm3
    have hrad1 : 1 ≤ m * k * 49 ^ j :=
      Nat.mul_pos (Nat.mul_pos hm1 hk1) (Nat.one_le_pow j 49 (by decide))
    have hlog_rad : Real.log ((m * k * 49 ^ j : ℕ) : ℝ) ≤ (25 * G3 + 10) * Real.log s := by
      have hle : m * k * 49 ^ j ≤ 3 * k * 49 ^ j :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right k hm3)
      exact (Real.log_le_log (Nat.cast_pos.mpr hrad1) (by exact_mod_cast hle)).trans hlog_3k49
    have hcoef_le : 240 * G3 * (25 * G3 + 12) ≤ (Real.log s) ^ ((3 : ℝ) / 2) / 100 := by
      have hsq : 10 ^ 8 * G3 ^ 2 + 10 ^ 6 ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        have hnn : 0 ≤ 10 ^ 8 * G3 ^ 2 + 10 ^ 6 :=
          add_nonneg (mul_nonneg (by norm_num) (sq_nonneg G3)) (by norm_num)
        exact (Real.le_sqrt hnn hlogs_pos.le).mpr hlogsG
      have hG3_le : 100 * (240 * G3 * (25 * G3 + 12)) ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
        have hpol : 100 * (240 * G3 * (25 * G3 + 12)) ≤ 10 ^ 8 * G3 ^ 2 + 10 ^ 6 := by
          nlinarith only [hG3_ge1]
        linarith only [hpol, hsq]
      have hle32 : (Real.log s) ^ ((1 : ℝ) / 2) ≤ (Real.log s) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hlogs1 (by norm_num)
      linarith only [hG3_le, hle32]
    have hrad_nn : 0 ≤ 2 + Real.log ((m * k * 49 ^ j : ℕ) : ℝ) :=
      add_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr hrad1))
    have hDR_nn : 0 ≤ 2 * (120 * G3 * s / (Real.log s) ^ ((5 : ℝ) / 2)) :=
      mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG3_pos.le) hs0.le)
        (Real.rpow_nonneg hlogs_pos.le _))
    calc Real.log ((ballOn (D ∪ Rj) (m * k * 49 ^ j)).card : ℝ)
        ≤ 2 * ((D ∪ Rj).card : ℝ) * (2 + Real.log ((m * k * 49 ^ j : ℕ) : ℝ)) :=
          log_card_signedBall_bound (D ∪ Rj) _ hrad1
      _ ≤ (2 * (120 * G3 * s / (Real.log s) ^ ((5 : ℝ) / 2))) *
            ((25 * G3 + 12) * Real.log s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hDR_card (by norm_num))
            (by linarith only [hlog_rad, hlogs1]) hrad_nn hDR_nn
      _ = s * ((240 * G3 * (25 * G3 + 12)) / (Real.log s) ^ ((3 : ℝ) / 2)) := by
          rw [show (Real.log s) ^ ((5 : ℝ) / 2) = Real.log s * (Real.log s) ^ ((3 : ℝ) / 2) by
            conv_lhs => rw [show ((5 : ℝ) / 2) = 1 + (3 : ℝ) / 2 by norm_num]
            rw [Real.rpow_add hlogs_pos, Real.rpow_one]]
          field_simp [hlogs_pos.ne']; ring
      _ ≤ s * (1 / 100) := by
          refine mul_le_mul_of_nonneg_left ?_ hs0.le
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hlogs_pos _)]; linarith only [hcoef_le]
      _ = s / 100 := by ring
  have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at this; exact this
  have hdom : 2 * (Real.log ((ballOn ({0} : Finset H) (k * 49 ^ j)).card : ℝ) +
      Real.log ((ballOn F₀ (k * (49 ^ j * r₀))).card : ℝ) +
      Real.log ((ballOn (D ∪ Rj) (k * 49 ^ j)).card : ℝ)) <
        (k : ℝ) * Real.log (3 / 2 : ℝ) := by
    have hzero := log_card_signedBall_zero (H := H) (k * 49 ^ j)
    have hconst_le'' := hball_F0 1 le_rfl (by decide)
    have hpow_eq := hball_DR 1 le_rfl (by decide)
    simp only [one_mul] at hconst_le'' hpow_eq
    have hk_ge : 20 * s ≤ (k : ℝ) := Nat.le_ceil _
    nlinarith only [hzero, hconst_le'', hpow_eq, hlog32, hk_ge, hs0]
  have hP : Real.log ((ballOn ({0} : Finset H) (3 * k * 49 ^ j)).card : ℝ) +
      Real.log ((ballOn F₀ (3 * k * (49 ^ j * r₀))).card : ℝ) +
      Real.log ((ballOn (D ∪ Rj) (3 * k * 49 ^ j)).card : ℝ) <
      Real.log ((Nat.card H).minFac : ℝ) := by
    have hzero := log_card_signedBall_zero (H := H) (3 * k * 49 ^ j)
    have hconst_le'' := hball_F0 3 (by decide) le_rfl
    have hpow_eq := hball_DR 3 (by decide) le_rfl
    linarith only [hzero, hconst_le'', hpow_eq, hs_logP, hs0]
  exact contradiction_of_compressed_box hk1 hUne hUclosed hUsub hdom hP

/-- Generic iteration of `contract_rank_one` starting from `(A, {0}, ∅, 1)` for `tMax` steps
(with `tMax ≤ exp(0.1 * s0)`). -/
private lemma iterate_contraction
    {H : Type} [AddCommGroup H] [DecidableEq H]
    {A : Finset H} {s s0 : ℝ} (hs : 1 ≤ s) (hs0 : (10 ^ 6 : ℝ) ≤ s0) (hlogs : 1 ≤
      Real.log s)
    (hs_sq : (A.card : ℝ) = s ^ 2)
    (hstep : ∀ (R V F : Finset H) (r : ℕ),
      1 ≤ r → 0 ∈ V → A ⊆ R + ballOn F r →
      (V.card : ℝ) ≤ s * Real.exp (25 * s0) →
      (F.card : ℝ) ≤ s * Real.exp (-15 * s0) →
      Real.log (r : ℝ) ≤ Real.exp (3.5 * s0) →
      s ^ (1.0005 : ℝ) < ((R \ (V + V + ballOn F r)).card : ℝ) →
      ∃ (R' V_add F' : Finset H) (r' : ℕ),
        1 ≤ r' ∧ F ⊆ F' ∧ r ≤ r' ∧ R'.card ≤ A.card ∧
          A ⊆ R' + ballOn F' r' ∧
        (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
        ((F' \ F).card : ℝ) ≤ s * Real.exp (-17 * s0) ∧
        Real.log (r' : ℝ) ≤ Real.log (r : ℝ) + Real.exp (3 * s0) ∧
        ((R' \ ((V ∪ V_add) + (V ∪ V_add) + ballOn F' r')).card : ℝ) ≤
          (1 - 1 / (10 ^ 7 * (Real.log s) ^ 4)) *
            ((R \ (V + V + ballOn F r)).card : ℝ))
    (tMax : ℕ) (ht_le : (tMax : ℝ) ≤ Real.exp (0.05 * s0)) :
    ∃ (R V F : Finset H) (r : ℕ),
      1 ≤ r ∧ 0 ∈ V ∧ R.card ≤ A.card ∧ A ⊆ R + ballOn F r ∧
      (V.card : ℝ) ≤ s * Real.exp (21 * s0) ∧
      (F.card : ℝ) ≤ s * Real.exp (-16.5 * s0) ∧
      Real.log (r : ℝ) ≤ Real.exp (3.1 * s0) ∧
      (((R \ (V + V + ballOn F r)).card : ℝ) ≤ s ^ (1.0005 : ℝ) ∨
        ((R \ (V + V + ballOn F r)).card : ℝ) ≤
          (1 - 1 / (10 ^ 7 * (Real.log s) ^ 4)) ^ tMax * s ^ 2) := by
  let q : ℝ := 1 - 1 / (10 ^ 7 * (Real.log s) ^ 4)
  have hq_nn : 0 ≤ q := by
    dsimp only [q]
    have hden : (1 : ℝ) ≤ 10 ^ 7 * (Real.log s) ^ 4 := by
      have := one_le_pow₀ hlogs (n := 4); linarith
    have hdiv := div_le_one_of_le₀ hden (by positivity)
    linarith
  have hloop : ∀ n : ℕ, n ≤ tMax →
      ∃ (R V F : Finset H) (r : ℕ),
        1 ≤ r ∧ 0 ∈ V ∧ R.card ≤ A.card ∧ A ⊆ R + ballOn F r ∧
        (V.card : ℝ) ≤ 1 + (n : ℝ) * (s * Real.exp (20.5 * s0)) ∧
        (F.card : ℝ) ≤ (n : ℝ) * (s * Real.exp (-17 * s0)) ∧
        Real.log (r : ℝ) ≤ (n : ℝ) * Real.exp (3 * s0) ∧
        (((R \ (V + V + ballOn F r)).card : ℝ) ≤ s ^ (1.0005 : ℝ) ∨
          ((R \ (V + V + ballOn F r)).card : ℝ) ≤ q ^ n * s ^ 2) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨A, {0}, ∅, 1, le_rfl, Finset.mem_singleton_self 0, le_rfl, ?_, by simp, by simp,
        by simp, Or.inr ?_⟩
      · intro a ha; exact Finset.mem_add.mpr ⟨a, ha, 0, zero_mem_ballOn _ _, by simp⟩
      · simp only [pow_zero, one_mul]
        have hcardA_le : (A \ ({0} + {0} + ballOn ∅ 1)).card ≤ A.card :=
          Finset.card_le_card Finset.sdiff_subset
        exact (by exact_mod_cast hcardA_le : (_ : ℝ) ≤ (A.card : ℝ)).trans_eq hs_sq
    | succ k ih =>
      intro hk_le
      obtain ⟨R, V, F, r, hr, h0V, hRA, hcov, hVc, hFc, hlr, hrem⟩ :=
          ih (Nat.le_of_succ_le hk_le)
      have hkR : (k : ℝ) ≤ Real.exp (0.05 * s0) :=
        (by exact_mod_cast Nat.le_of_succ_le hk_le : (k : ℝ) ≤ (tMax : ℝ)).trans ht_le
      by_cases hdone : ((R \ (V + V + ballOn F r)).card : ℝ) ≤ s ^ (1.0005 : ℝ)
      · refine ⟨R, V, F, r, hr, h0V, hRA, hcov, ?_, ?_, ?_, Or.inl hdone⟩
        · push_cast; nlinarith [hVc, hs, Real.exp_pos (20.5 * s0)]
        · push_cast; nlinarith [hFc, hs, Real.exp_pos (-17 * s0)]
        · push_cast; linarith [hlr, Real.exp_pos (3 * s0)]
      · push Not at hdone
        have hrem_q : ((R \ (V + V + ballOn F r)).card : ℝ) ≤ q ^ k * s ^ 2 :=
          hrem.resolve_left (not_le.mpr hdone)
        have hV25 : (V.card : ℝ) ≤ s * Real.exp (25 * s0) := by
          have hs_one : (1 : ℝ) ≤ s * Real.exp (20.55 * s0) :=
            le_mul_of_one_le_left (by positivity) hs |>.trans (mul_le_mul_of_nonneg_left
              (Real.one_le_exp (by positivity)) (by linarith))
          have hk_le' : (k : ℝ) * Real.exp (20.5 * s0) ≤ Real.exp (20.55 * s0) := by
            calc _ ≤ Real.exp (0.05 * s0) * Real.exp (20.5 * s0) :=
                  mul_le_mul_of_nonneg_right hkR (Real.exp_pos _).le
              _ = Real.exp (20.55 * s0) := by rw [← Real.exp_add]; ring_nf
          have h2e : 2 * Real.exp (20.55 * s0) ≤ Real.exp (25 * s0) := by
            have hhden_right' : (2 : ℝ) ≤ Real.exp (4.45 * s0) := by
              have := Real.add_one_le_exp (4.45 * s0); linarith
            calc 2 * Real.exp (20.55 * s0) ≤ Real.exp (4.45 * s0) * Real.exp (20.55 * s0) :=
                  mul_le_mul_of_nonneg_right hhden_right' (Real.exp_pos _).le
              _ = Real.exp (25 * s0) := by rw [← Real.exp_add]; congr 1; ring
          calc (V.card : ℝ) ≤ 1 + s * ((k : ℝ) * Real.exp (20.5 * s0)) := by
                linarith only [hVc]
            _ ≤ s * Real.exp (20.55 * s0) + s * Real.exp (20.55 * s0) :=
                add_le_add hs_one (mul_le_mul_of_nonneg_left hk_le' (by linarith))
            _ = s * (2 * Real.exp (20.55 * s0)) := by ring
            _ ≤ s * Real.exp (25 * s0) := mul_le_mul_of_nonneg_left h2e (by linarith)
        have hF15 : (F.card : ℝ) ≤ s * Real.exp (-15 * s0) := by
          have hk_le' : (k : ℝ) * Real.exp (-17 * s0) ≤ Real.exp (-15 * s0) := by
            calc _ ≤ Real.exp (0.05 * s0) * Real.exp (-17 * s0) :=
                  mul_le_mul_of_nonneg_right hkR (Real.exp_pos _).le
              _ = Real.exp (-16.95 * s0) := by rw [← Real.exp_add]; ring_nf
              _ ≤ Real.exp (-15 * s0) := Real.exp_le_exp.mpr (by linarith)
          calc (F.card : ℝ) ≤ s * ((k : ℝ) * Real.exp (-17 * s0)) := by linarith only [hFc]
            _ ≤ s * Real.exp (-15 * s0) := mul_le_mul_of_nonneg_left hk_le' (by linarith)
        have hlr35 : Real.log (r : ℝ) ≤ Real.exp (3.5 * s0) := by
          calc Real.log (r : ℝ) ≤ Real.exp (0.05 * s0) * Real.exp (3 * s0) :=
                hlr.trans (mul_le_mul_of_nonneg_right hkR (Real.exp_pos _).le)
            _ = Real.exp (3.05 * s0) := by rw [← Real.exp_add]; ring_nf
            _ ≤ Real.exp (3.5 * s0) := Real.exp_le_exp.mpr (by linarith)
        obtain ⟨R', V_add, F', r', hr', _, _, hR'A, hcov', hVadd, hFdiff, hlr', hrem'⟩ :=
          hstep R V F r hr h0V hcov hV25 hF15 hlr35 hdone
        refine ⟨R', V ∪ V_add, F', r', hr', Finset.mem_union_left _ h0V, hR'A, hcov', ?_, ?_,
          ?_,
          Or.inr ?_⟩
        · have hu : ((V ∪ V_add).card : ℝ) ≤ (V.card : ℝ) + (V_add.card : ℝ) := by
            exact_mod_cast Finset.card_union_le V V_add
          push_cast; linarith only [hu, hVc, hVadd]
        · have hfu : (F'.card : ℝ) ≤ (F.card : ℝ) + ((F' \ F).card : ℝ) := by
            have hF_sub : F' ⊆ F ∪ (F' \ F) := fun x hx => by
              by_cases hxF : x ∈ F
              · exact Finset.mem_union_left _ hxF
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxF⟩)
            exact_mod_cast (Finset.card_le_card hF_sub).trans (Finset.card_union_le F (F' \ F))
          push_cast; linarith only [hfu, hFc, hFdiff]
        · push_cast; linarith only [hlr', hlr]
        · calc ((R' \ ((V ∪ V_add) + (V ∪ V_add) + ballOn F' r')).card : ℝ)
              ≤ q * ((R \ (V + V + ballOn F r)).card : ℝ) := hrem'
            _ ≤ q * (q ^ k * s ^ 2) := mul_le_mul_of_nonneg_left hrem_q hq_nn
            _ = q ^ (k + 1) * s ^ 2 := by rw [pow_succ']; ring
  obtain ⟨R, V, F, r, hr, h0V, hRA, hcov, hVc, hFc, hlr, hrem⟩ := hloop tMax le_rfl
  refine ⟨R, V, F, r, hr, h0V, hRA, hcov, ?_, ?_, ?_, hrem⟩
  · have hs_one : (1 : ℝ) ≤ s * Real.exp (20.55 * s0) :=
      le_mul_of_one_le_left (by positivity) hs |>.trans (mul_le_mul_of_nonneg_left
        (Real.one_le_exp (by positivity)) (by linarith))
    have htMax_le : (tMax : ℝ) * Real.exp (20.5 * s0) ≤ Real.exp (20.55 * s0) := by
      calc _ ≤ Real.exp (0.05 * s0) * Real.exp (20.5 * s0) :=
            mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
        _ = Real.exp (20.55 * s0) := by rw [← Real.exp_add]; ring_nf
    have h2e : 2 * Real.exp (20.55 * s0) ≤ Real.exp (21 * s0) := by
      have hhden_right' : (2 : ℝ) ≤ Real.exp (0.45 * s0) := by
        have := Real.add_one_le_exp (0.45 * s0); linarith
      calc 2 * Real.exp (20.55 * s0) ≤ Real.exp (0.45 * s0) * Real.exp (20.55 * s0) :=
            mul_le_mul_of_nonneg_right hhden_right' (Real.exp_pos _).le
        _ = Real.exp (21 * s0) := by rw [← Real.exp_add]; ring_nf
    calc (V.card : ℝ) ≤ 1 + s * ((tMax : ℝ) * Real.exp (20.5 * s0)) := by linarith only [hVc]
      _ ≤ s * Real.exp (20.55 * s0) + s * Real.exp (20.55 * s0) :=
          add_le_add hs_one (mul_le_mul_of_nonneg_left htMax_le (by linarith))
      _ = s * (2 * Real.exp (20.55 * s0)) := by ring
      _ ≤ s * Real.exp (21 * s0) := mul_le_mul_of_nonneg_left h2e (by linarith)
  · have htMax_le : (tMax : ℝ) * Real.exp (-17 * s0) ≤ Real.exp (-16.5 * s0) := by
      calc _ ≤ Real.exp (0.05 * s0) * Real.exp (-17 * s0) :=
            mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
        _ = Real.exp (-16.95 * s0) := by rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-16.5 * s0) := Real.exp_le_exp.mpr (by linarith)
    calc (F.card : ℝ) ≤ s * ((tMax : ℝ) * Real.exp (-17 * s0)) := by linarith only [hFc]
      _ ≤ s * Real.exp (-16.5 * s0) := mul_le_mul_of_nonneg_left htMax_le (by linarith)
  · calc Real.log (r : ℝ) ≤ Real.exp (0.05 * s0) * Real.exp (3 * s0) :=
          hlr.trans (mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le)
      _ = Real.exp (3.05 * s0) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (3.1 * s0) := Real.exp_le_exp.mpr (by linarith)

/-- The bound `2 * 10^7 * (log s)^5 + 1 ≤ exp(0.05 * s0)` for `log s ≥ 10^25`. -/
private lemma log5_le_exp005 {s : ℝ} (hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s) :
    2 * (10 : ℝ) ^ 7 * (Real.log s) ^ 5 + 1 ≤
      Real.exp (0.05 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
  let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hs0_ge : (10 ^ 15 : ℝ) ≤ s0 := by
    have hpow_le : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) ≤ s0 :=
      Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
    have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) = (10 ^ 15 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [hpow_le, hpow_eq]
  have hpow9 : (Real.log s) ^ 5 ≤ s0 ^ 9 := by
    have hlogs_le : (Real.log s) ^ (5 : ℝ) ≤ (Real.log s) ^ ((27 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num at hlogs25; linarith) (by norm_num)
    have hlogs_eq' : (Real.log s) ^ ((27 : ℝ) / 5) = s0 ^ 9 := by
      dsimp only [s0]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlogs_pos.le]; norm_num
    have hlogs_eq : (Real.log s) ^ (5 : ℝ) = (Real.log s) ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← hlogs_eq, ← hlogs_eq']; exact hlogs_le
  have hfac := Real.sum_le_exp_of_nonneg (show 0 ≤ 0.05 * s0 by positivity) 13
  have hs0_le : (0.05 * s0) ^ 12 / (Nat.factorial 12 : ℝ) ≤ Real.exp (0.05 * s0) := by
    have := Finset.single_le_sum (f := fun i => (0.05 * s0) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (by decide : 12 ∈ Finset.range 13)
    exact this.trans hfac
  have hc : (3 * (10 : ℝ) ^ 7) * s0 ^ 9 ≤ (0.05 * s0) ^ 12 / (Nat.factorial 12 : ℝ) := by
    have hpow : (0.05 * s0) ^ 12 / (Nat.factorial 12 : ℝ) =
        ((0.05 : ℝ) ^ 12 / (Nat.factorial 12 : ℝ) * s0 ^ 3) * s0 ^ 9 := by ring
    rw [hpow]
    have hs03 : (10 : ℝ) ^ 45 ≤ s0 ^ 3 := by
      calc (10 : ℝ) ^ 45 = ((10 ^ 15 : ℝ)) ^ 3 := by norm_num
        _ ≤ s0 ^ 3 := pow_le_pow_left₀ (by norm_num) hs0_ge 3
    have hcoef : (3 * (10 : ℝ) ^ 7) ≤ (0.05 : ℝ) ^ 12 / (Nat.factorial 12 : ℝ) * s0 ^ 3 :=
        by
      have hfac12 : (Nat.factorial 12 : ℝ) = 479001600 := by norm_num [Nat.factorial]
      rw [hfac12]; linarith only [hs03]
    exact mul_le_mul_of_nonneg_right hcoef (pow_nonneg (by linarith) 9)
  have hs09_ge1 : (1 : ℝ) ≤ s0 ^ 9 := one_le_pow₀ (by linarith)
  have hlogs_le : 2 * (10 : ℝ) ^ 7 * (Real.log s) ^ 5 + 1 ≤ (3 * (10 : ℝ) ^ 7) * s0 ^ 9 := by
    nlinarith [hpow9, hs09_ge1]
  exact (hlogs_le.trans hc).trans hs0_le

end

section MainTheorems

/-- Strong almost-all compressed cover (`almost_cover_with_remainder`): works up to `|A| ≤ (log
P)^2`, with `|R| ≥ s^2 / (log s)^7` and exception fraction at most `exp(-(1/9) √(log s))`. -/
theorem almost_cover_with_remainder :
    ∀ᶠ P : ℕ in atTop, ∀ (H : Type) [AddCommGroup H] [Finite H] [DecidableEq H],
      1 < Nat.card H → P = (Nat.card H).minFac →
      ∀ A : Finset H, A.Nonempty → Uniform A 3 2 →
        (A.card : ℝ) ≤ (Real.log P) ^ 2 →
        let s : ℝ := Real.sqrt A.card
        let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        ∃ (R V₀ F₀ : Finset H) (r₀ : ℕ),
          1 ≤ r₀ ∧
          0 ∈ V₀ ∧
          R.card ≤ A.card ∧
          s ^ 2 / (Real.log s) ^ 7 ≤ (R.card : ℝ) ∧
          A ⊆ R + ballOn F₀ r₀ ∧
          (V₀.card : ℝ) ≤ s * Real.exp (21 * s0) ∧
          (F₀.card : ℝ) ≤ s * Real.exp (-16.5 * s0) ∧
          Real.log (r₀ : ℝ) ≤ Real.exp (3.1 * s0) ∧
          ((R \ (V₀ + V₀ + ballOn F₀ r₀)).card : ℝ) ≤
            Real.exp (-(1 / 9 : ℝ) * Real.sqrt (Real.log s)) * (R.card : ℝ) := by
  obtain ⟨S₁, hS₁_4, hstep⟩ := contract_rank_one
  obtain ⟨S₂, hS₂_4, hrep_lb⟩ := rep_card_lower_of_cover
  let S₀ : ℝ := max (Real.exp ((10 : ℝ) ^ (25 : ℕ))) (max S₁ S₂)
  let S_min : ℕ := Nat.ceil S₀ + 10
  have hcard_ev := card_atTop_of_uniform_three (S_min ^ 2 + 1)
  filter_upwards [hcard_ev, Filter.eventually_ge_atTop 100] with P hPcard hP100
  intro H _ _ _ hH1 hP A hA hunif hA_le
  dsimp only
  let s : ℝ := Real.sqrt A.card
  let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  have hA_big : S_min ^ 2 + 1 ≤ A.card := hPcard H hH1 hP A hA hunif
  have hs_ge : S₀ ≤ s := by
    have hS₀_le : S₀ ≤ (S_min : ℝ) := by
      have := Nat.le_ceil S₀; dsimp only [S_min]; push_cast; linarith
    have hS_le : (S_min : ℝ) ≤ s := by
      dsimp only [s]; rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (show S_min ^ 2 ≤ A.card by omega)
    exact hS₀_le.trans hS_le
  have hs_exp25 : Real.exp ((10 : ℝ) ^ (25 : ℕ)) ≤ s := (le_max_left _ _).trans hs_ge
  have hs_1 : S₁ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs_ge
  have hs_2 : S₂ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs_ge
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs_exp25
  have hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs_exp25; rwa [Real.log_exp] at this
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hs1 : 1 < s := by
    have := Real.exp_lt_exp.mpr hlogs_pos; rwa [Real.exp_zero, Real.exp_log hs0] at this
  have hs0_ge : (10 ^ 15 : ℝ) ≤ s0 := by
    have hpow_le : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) ≤ s0 :=
      Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
    have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) = (10 ^ 15 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [hpow_le, hpow_eq]
  have hs_sq : (A.card : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hs_logP : s ≤ Real.log ((Nat.card H).minFac : ℝ) := by
    rw [← hP]
    have hlogP_nn : 0 ≤ Real.log (P : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
    dsimp only [s]; rw [Real.sqrt_le_left hlogP_nn]; exact hA_le
  -- Iterate `contract_rank_one` for `t₁ = ⌈2 * 10^7 * (log s)^4.5⌉` steps.
  let t₁ : ℕ := Nat.ceil (2 * (10 : ℝ) ^ 7 * (Real.log s) ^ (4.5 : ℝ))
  have ht₁_le : (t₁ : ℝ) ≤ Real.exp (0.05 * s0) := by
    have ht₁_lt : (t₁ : ℝ) < 2 * (10 : ℝ) ^ 7 * (Real.log s) ^ (4.5 : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hlogs_le : (Real.log s) ^ (4.5 : ℝ) ≤ (Real.log s) ^ 5 := by
      calc (Real.log s) ^ (4.5 : ℝ) ≤ (Real.log s) ^ (5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num at hlogs25; linarith) (by norm_num)
        _ = (Real.log s) ^ 5 := by
            rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h45m : 2 * (10 : ℝ) ^ 7 * (Real.log s) ^ (4.5 : ℝ) ≤
        2 * (10 : ℝ) ^ 7 * (Real.log s) ^ 5 :=
      mul_le_mul_of_nonneg_left hlogs_le (by norm_num)
    have hfifth := log5_le_exp005 hlogs25
    dsimp only [s0]
    linarith only [ht₁_lt, h45m, hfifth]
  obtain ⟨R, V₀, F₀, r₀, hr₀, h0V₀, hRA, hcov, hV₀, hF₀, hlr₀, hrem⟩ :=
    iterate_contraction hs1.le (by linarith) (by norm_num at hlogs25; linarith) hs_sq
      (hstep H hH1 A hA hunif hs_1 hs_logP) t₁ ht₁_le
  have hF15 : (F₀.card : ℝ) ≤ s * Real.exp (-15 * s0) :=
    hF₀.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hs0.le)
  have hlr32 : Real.log (r₀ : ℝ) ≤ Real.exp (3.2 * s0) :=
    hlr₀.trans (Real.exp_le_exp.mpr (by linarith))
  have hR_lb : s ^ 2 / (Real.log s) ^ 7 ≤ (R.card : ℝ) :=
    hrep_lb H A R F₀ r₀ hA hunif hr₀ hs_2 hs_logP hcov hF15 hlr32
  refine ⟨R, V₀, F₀, r₀, hr₀, h0V₀, hRA, hR_lb, hcov, hV₀, hF₀, hlr₀, ?_⟩
  have hlog7_exp : (Real.log s) ^ 7 ≤ Real.exp (Real.sqrt (Real.log s)) := by
    have hll : Real.log (Real.log s) ≤ 4 * (Real.log s) ^ ((1 : ℝ) / 4) := by
      have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogs_pos ((1 : ℝ) / 4))
      rw [Real.log_rpow hlogs_pos] at hlog
      linarith only [hlog]
    have hloglog_le : 7 * Real.log (Real.log s) ≤ Real.sqrt (Real.log s) := by
      rw [Real.sqrt_eq_rpow]
      have h28r : (28 : ℝ) ≤ (Real.log s) ^ ((1 : ℝ) / 4) := by
        have ha : ((10 : ℝ) ^ (25 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (Real.log s) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
        have hb : (28 : ℝ) ≤ ((10 : ℝ) ^ (25 : ℕ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]
          calc (28 : ℝ) ≤ (10 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (10 : ℝ) ^ (((25 : ℕ) : ℝ) * ((1 : ℝ) / 4)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        exact hb.trans ha
      calc 7 * Real.log (Real.log s)
          ≤ 28 * (Real.log s) ^ ((1 : ℝ) / 4) := by linarith only [hll]
        _ ≤ (Real.log s) ^ ((1 : ℝ) / 4) * (Real.log s) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right h28r (Real.rpow_nonneg hlogs_pos.le _)
        _ = (Real.log s) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hlogs_pos]; norm_num
    rw [← Real.exp_log (pow_pos hlogs_pos 7), Real.log_pow]
    exact Real.exp_le_exp.mpr (by push_cast; exact hloglog_le)
  rcases hrem with hsmall | hdecay
  · -- Early-exit case: `s^1.0005 ≤ exp(-(1/9) √(log s)) * (s^2 / (log s)^7)`.
    have hsqrt_le : Real.sqrt (Real.log s) ≤ 0.1 * Real.log s := by
      rw [Real.sqrt_eq_rpow]
      have hconst_le : (10 : ℝ) ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.le_sqrt (by norm_num) hlogs_pos.le).mpr (by norm_num at hlogs25; linarith)
      have hprod : 10 * (Real.log s) ^ ((1 : ℝ) / 2) ≤ Real.log s := by
        calc 10 * (Real.log s) ^ ((1 : ℝ) / 2)
            ≤ (Real.log s) ^ ((1 : ℝ) / 2) * (Real.log s) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hconst_le (by positivity)
          _ = Real.log s := by rw [← Real.rpow_add hlogs_pos]; norm_num
      linarith only [hprod]
    have hstep1 : s ^ (1.0005 : ℝ) * (Real.log s) ^ 7 ≤
        Real.exp (-(1 / 9 : ℝ) * Real.sqrt (Real.log s)) * s ^ 2 := by
      calc s ^ (1.0005 : ℝ) * (Real.log s) ^ 7
          ≤ Real.exp (1.0005 * Real.log s) * Real.exp (Real.sqrt (Real.log s)) := by
            rw [Real.rpow_def_of_pos hs0, mul_comm (Real.log s)]
            exact mul_le_mul_of_nonneg_left hlog7_exp (Real.exp_pos _).le
        _ = Real.exp (1.0005 * Real.log s + Real.sqrt (Real.log s)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-(1 / 9 : ℝ) * Real.sqrt (Real.log s) + 2 * Real.log s) :=
            Real.exp_le_exp.mpr (by linarith only [hsqrt_le, hlogs_pos])
        _ = Real.exp (-(1 / 9 : ℝ) * Real.sqrt (Real.log s)) * s ^ 2 := by
            rw [Real.exp_add, show 2 * Real.log s = Real.log (s ^ 2) by
              rw [Real.log_pow]; push_cast; ring, Real.exp_log (pow_pos hs0 2)]
    have hstep2 : s ^ (1.0005 : ℝ) ≤
        Real.exp (-(1 / 9 : ℝ) * Real.sqrt (Real.log s)) * (s ^ 2 / (Real.log s) ^ 7) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hlogs_pos 7)]; exact hstep1
    exact hsmall.trans (hstep2.trans (mul_le_mul_of_nonneg_left hR_lb (Real.exp_pos _).le))
  · -- Full-iteration case: `(1 - 1/(10^7 (log s)^4))^t₁ * s^2 ≤ exp(-2 √(log s)) * s^2`.
    have hq_exp : 1 - 1 / (10 ^ 7 * (Real.log s) ^ 4) ≤
        Real.exp (-(1 / (10 ^ 7 * (Real.log s) ^ 4))) := by
      have := Real.add_one_le_exp (-(1 / (10 ^ 7 * (Real.log s) ^ 4))); linarith
    have hq_nn : 0 ≤ 1 - 1 / (10 ^ 7 * (Real.log s) ^ 4) := by
      have hden : (1 : ℝ) ≤ 10 ^ 7 * (Real.log s) ^ 4 := by
        have hlogs_one : (1 : ℝ) ≤ (Real.log s) ^ 4 :=
          one_le_pow₀ (by norm_num at hlogs25; linarith)
        linarith only [hlogs_one]
      linarith [div_le_one_of_le₀ hden (by positivity)]
    have ht₁_ge : 2 * (10 : ℝ) ^ 7 * (Real.log s) ^ (4.5 : ℝ) ≤ (t₁ : ℝ) :=
        Nat.le_ceil _
    have hexp_2 : (1 - 1 / (10 ^ 7 * (Real.log s) ^ 4)) ^ t₁ ≤
        Real.exp (-2 * Real.sqrt (Real.log s)) := by
      calc _ ≤ (Real.exp (-(1 / (10 ^ 7 * (Real.log s) ^ 4)))) ^ t₁ :=
            pow_le_pow_left₀ hq_nn hq_exp t₁
        _ = Real.exp (-((t₁ : ℝ) / (10 ^ 7 * (Real.log s) ^ 4))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-2 * Real.sqrt (Real.log s)) := by
            refine Real.exp_le_exp.mpr ?_
            have hdiv : 2 * Real.sqrt (Real.log s) ≤ (t₁ : ℝ) / (10 ^ 7 * (Real.log s) ^ 4) :=
                by
              rw [le_div_iff₀ (by positivity), Real.sqrt_eq_rpow]
              have hlogs_le : (Real.log s) ^ ((1 : ℝ) / 2) * (Real.log s) ^ 4 =
                  (Real.log s) ^ (4.5 : ℝ) := by
                rw [show (Real.log s) ^ 4 = (Real.log s) ^ (4 : ℝ) by
                  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
                  ← Real.rpow_add hlogs_pos]; norm_num
              linarith only [ht₁_ge,
                show 2 * (Real.log s) ^ ((1 : ℝ) / 2) * (10 ^ 7 * (Real.log s) ^ 4) =
                  2 * 10 ^ 7 * ((Real.log s) ^ ((1 : ℝ) / 2) *
                    (Real.log s) ^ 4) by ring, hlogs_le]
            linarith only [hdiv]
    have hstep1 : Real.exp (-2 * Real.sqrt (Real.log s)) * (Real.log s) ^ 7 ≤
        Real.exp (-(1 / 9 : ℝ) * Real.sqrt (Real.log s)) := by
      calc _ ≤ Real.exp (-2 * Real.sqrt (Real.log s)) * Real.exp (Real.sqrt (Real.log s)) :=
            mul_le_mul_of_nonneg_left hlog7_exp (Real.exp_pos _).le
        _ = Real.exp (-Real.sqrt (Real.log s)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(1 / 9 : ℝ) * Real.sqrt (Real.log s)) :=
            Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg (Real.log s)])
    have hstep2 : Real.exp (-2 * Real.sqrt (Real.log s)) * s ^ 2 ≤
        Real.exp (-(1 / 9 : ℝ) * Real.sqrt (Real.log s)) * (s ^ 2 / (Real.log s) ^ 7) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hlogs_pos 7)]
      have := mul_le_mul_of_nonneg_right hstep1 (pow_nonneg hs0.le 2)
      linarith only [this,
        show Real.exp (-2 * Real.sqrt (Real.log s)) * s ^ 2 * (Real.log s) ^ 7 =
          Real.exp (-2 * Real.sqrt (Real.log s)) * (Real.log s) ^ 7 * s ^ 2 by ring]
    exact (hdecay.trans (mul_le_mul_of_nonneg_right hexp_2 (pow_nonneg hs0.le 2))).trans
      (hstep2.trans (mul_le_mul_of_nonneg_left hR_lb (Real.exp_pos _).le))

/-- A square cover of all but a small fraction of the points. -/
theorem almost_all_compressed_cover :
    ∀ᶠ P : ℕ in atTop, ∀ (H : Type) [AddCommGroup H] [Finite H] [DecidableEq H],
      1 < Nat.card H → P = (Nat.card H).minFac →
      ∀ A : Finset H, A.Nonempty → Uniform A 3 2 →
        (A.card : ℝ) ≤ (Real.log P / Real.log 5) ^ 2 →
        let s : ℝ := Real.sqrt A.card
        let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        ∃ (R V₀ F₀ : Finset H) (r₀ : ℕ),
          1 ≤ r₀ ∧
          0 ∈ V₀ ∧
          R.card ≤ A.card ∧
          A ⊆ R + ballOn F₀ r₀ ∧
          (V₀.card : ℝ) ≤ s * Real.exp (21 * s0) ∧
          (F₀.card : ℝ) ≤ s * Real.exp (-16.5 * s0) ∧
          Real.log (r₀ : ℝ) ≤ Real.exp (3.1 * s0) := by
  filter_upwards [almost_cover_with_remainder, Filter.eventually_ge_atTop 2] with P hP hP2
  intro H _ _ _ hH1 hPeq A hA hunif hA_le
  have hlog5 : (1 : ℝ) ≤ Real.log 5 := by
    have hright := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have hlog_eq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; rfl
    have hlog := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ 5 by norm_num)
    norm_num at hright; linarith
  have hlogP_nn : 0 ≤ Real.log (P : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
  have hA_logP : (A.card : ℝ) ≤ (Real.log (P : ℝ)) ^ 2 :=
    hA_le.trans (pow_le_pow_left₀ (by positivity) (div_le_self hlogP_nn hlog5) 2)
  obtain ⟨R, V₀, F₀, r₀, hr₀, h0V₀, hRA, _, hcov, hV₀, hF₀, hlr₀, _⟩ :=
    hP H hH1 hPeq A hA hunif hA_logP
  exact ⟨R, V₀, F₀, r₀, hr₀, h0V₀, hRA, hcov, hV₀, hF₀, hlr₀⟩

/-- A cover by pair sums with a signed error and at most `s ^ (1 + γ)` letters. -/
theorem triple_square_cover (γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ P : ℕ in atTop, ∀ (H : Type) [AddCommGroup H] [Finite H] [DecidableEq H],
      1 < Nat.card H → P = (Nat.card H).minFac →
      ∀ A : Finset H, A.Nonempty → Uniform A 3 2 →
        (A.card : ℝ) ≤ (Real.log P / Real.log 5) ^ 2 →
        let s : ℝ := Real.sqrt A.card
        let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        ∃ (V F : Finset H) (r : ℕ),
          1 ≤ r ∧
          (V.card : ℝ) ≤ s ^ (1 + γ) ∧
          (F.card : ℝ) ≤ s * Real.exp (-14 * s0) ∧
          Real.log (r : ℝ) ≤ Real.exp (3.5 * s0) ∧
          A ⊆ V + V + ballOn F r := by
  let U₀ : ℝ := max (10 ^ 12 : ℝ) (50 / γ + 1000)
  have hU₀_big : (10 ^ 12 : ℝ) ≤ U₀ := le_max_left _ _
  have hU₀_γ : 50 / γ + 1000 ≤ U₀ := le_max_right _ _
  let S_min : ℕ := Nat.ceil (Real.exp (U₀ ^ 5)) + 10
  have hcard_ev := card_atTop_of_uniform_three (S_min ^ 2 + 1)
  filter_upwards [almost_all_compressed_cover, rank_one_contraction, single_letter_absorption,
    hcard_ev] with P hP1 hP2 hP3 hPcard
  intro H _ _ _ hH1 hP A hA hunif hA_le
  dsimp only
  let s : ℝ := Real.sqrt A.card
  let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  have hA_big : S_min ^ 2 + 1 ≤ A.card := hPcard H hH1 hP A hA hunif
  have hs_ge_Smin : (S_min : ℝ) ≤ s := by
    dsimp only [s]
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : S_min ^ 2 ≤ A.card := by omega
    exact_mod_cast this
  have hs_exp : Real.exp (U₀ ^ 5) ≤ s := by
    have hleft : Real.exp (U₀ ^ 5) ≤ (S_min : ℝ) := by
      have hc := Nat.le_ceil (Real.exp (U₀ ^ 5))
      dsimp only [S_min]; push_cast; linarith
    exact hleft.trans hs_ge_Smin
  have hs_pos : 0 < s := (Real.exp_pos _).trans_le hs_exp
  have hs_ge1 : 1 ≤ s := by
    have : 1 ≤ Real.exp (U₀ ^ 5) := Real.one_le_exp (by positivity)
    exact this.trans hs_exp
  have hlogs_ge : U₀ ^ 5 ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs_exp
    rwa [Real.log_exp] at this
  have hlogs_1 : 1 ≤ Real.log s := by
    have hleft : (1 : ℝ) ≤ U₀ := by linarith
    exact (one_le_pow₀ hleft).trans hlogs_ge
  obtain ⟨hu_1, hu5, hu3⟩ := rpow_fifth_identities hlogs_1
  let u : ℝ := (Real.log s) ^ ((1 : ℝ) / 5)
  have hu_ge : U₀ ≤ u := by
    have hpow : U₀ ^ 5 ≤ u ^ 5 := by rw [hu5]; exact hlogs_ge
    exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by linarith) hpow
  have hu_big : (10 ^ 12 : ℝ) ≤ u := hU₀_big.trans hu_ge
  have hs0_eq : s0 = u ^ 3 := hu3.symm
  have hs0_ge1 : 1 ≤ s0 := by rw [hs0_eq]; exact one_le_pow₀ hu_1
  have hu25_exp : 2 * (10 : ℝ) ^ 7 * (Real.log s) ^ 5 + 1 ≤ Real.exp (0.1 * s0) := by
    have hfac := pow_div_fac_le_exp (show 0 ≤ 0.1 * s0 by positivity) 9
    have hfactorial_eq : ((Nat.factorial 9 : ℕ) : ℝ) = 362880 := by norm_num [Nat.factorial]
    rw [hfactorial_eq] at hfac
    rw [hs0_eq] at hfac ⊢
    rw [← hu5]
    have hpow : (0.1 * u ^ 3) ^ 9 / 362880 = ((0.1 : ℝ) ^ 9 / 362880) * u ^ 2 * u ^ 25 := by ring
    rw [hpow] at hfac
    have hu2 : (10 : ℝ) ^ 24 ≤ u ^ 2 := by nlinarith only [hu_big]
    have hu25 : (1 : ℝ) ≤ u ^ 25 := one_le_pow₀ hu_1
    have hcoef : 2 * (10 : ℝ) ^ 7 + 1 ≤ ((0.1 : ℝ) ^ 9 / 362880) *
      (10 : ℝ) ^ 24 := by norm_num
    have hleft : (u ^ 5) ^ 5 = u ^ 25 := by ring
    rw [hleft]
    have hdom : 2 * (10 : ℝ) ^ 7 * u ^ 25 + 1 ≤
        ((0.1 : ℝ) ^ 9 / 362880) * u ^ 2 * u ^ 25 := by
      have hright : (2 * (10 : ℝ) ^ 7 + 1) * u ^ 25 ≤
          ((0.1 : ℝ) ^ 9 / 362880) * (10 : ℝ) ^ 24 * u ^ 25 :=
        mul_le_mul_of_nonneg_right hcoef (by linarith only [hu25])
      have hu_le : ((0.1 : ℝ) ^ 9 / 362880) * (10 : ℝ) ^ 24 * u ^ 25 ≤
          ((0.1 : ℝ) ^ 9 / 362880) * u ^ 2 * u ^ 25 := by
        have hpos : (0 : ℝ) ≤ (0.1 : ℝ) ^ 9 / 362880 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hpos)
          (by linarith only [hu25])
      linarith only [hright, hu_le, hu25]
    exact hdom.trans hfac
  have h2_le_01 : (2 : ℝ) ≤ Real.exp (0.1 * s0) := by
    have hleft : (1 : ℝ) ≤ (Real.log s) ^ 5 := one_le_pow₀ hlogs_1
    linarith only [hu25_exp, hleft]
  -- Start with a cover of the representatives.
  obtain ⟨R₀, V₀, F₀, r₀, hr₀, h0V₀, hR₀A, hcov₀, hV₀, hF₀, hlr₀⟩ :=
    hP1 H hH1 hP A hA hunif hA_le
  -- Iterate `rank_one_contraction` until `|R_S| ≤ s ^ 1.0005`.
  have hs_sq : (A.card : ℝ) = s ^ 2 := by
    dsimp only [s]; exact (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  obtain ⟨R, V, F, r, hr, h0V, hcovR, hV_le, hF_le, hlr_le, hRS_le⟩ :=
    iterate_rank_one_contraction hs_ge1 hs0_ge1 hlogs_1 hu25_exp
      (hP2 H hH1 hP A hA hunif hA_le) hr₀ h0V₀ hR₀A hs_sq hcov₀ hV₀ hF₀ hlr₀
  -- Set `U = R \ (V + V + ballOn F r)` and prepare `single_letter_absorption`.
  let U : Finset H := R \ (V + V + ballOn F r)
  have hcov_VU : A ⊆ ((V + V) ∪ U) + ballOn F (2 * r) := by
    intro a ha
    obtain ⟨x, hxR, e₁, he₁, hax⟩ := Finset.mem_add.mp (hcovR ha)
    by_cases hxU : x ∈ V + V + ballOn F r
    · obtain ⟨w, hwVV, e₂, he₂, hxw⟩ := Finset.mem_add.mp hxU
      refine Finset.mem_add.mpr ⟨w, Finset.mem_union_left _ hwVV, e₂ + e₁, ?_, ?_⟩
      · have hsum := add_mem_ballOn he₂ he₁
        rwa [show r + r = 2 * r by omega] at hsum
      · rw [← add_assoc, hxw, hax]
    · refine Finset.mem_add.mpr ⟨x,
        Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxR, hxU⟩),
        e₁, ballOn_mono Subset.rfl (by omega) he₁, hax⟩
  have hVU_card : (V.card : ℝ) + (U.card : ℝ) ≤ s ^ (1.0006 : ℝ) := by
    have hexp_s : Real.exp (24 * s0) ≤ s ^ (0.0005 : ℝ) := by
      rw [Real.rpow_def_of_pos hs_pos]
      apply Real.exp_le_exp.mpr
      rw [hs0_eq, ← hu5]
      have hu2 : (10 : ℝ) ^ 24 ≤ u ^ 2 := by nlinarith only [hu_big]
      have hu3_pos : 0 < u ^ 3 := by positivity
      have hleft : 24 * u ^ 3 ≤ u ^ 5 * 0.0005 := by
        have hright : (24 : ℝ) ≤ (10 : ℝ) ^ 24 * 0.0005 := by norm_num
        have hconst_le : (24 : ℝ) ≤ u ^ 2 * 0.0005 := by linarith only [hright, hu2]
        calc 24 * u ^ 3 ≤ (u ^ 2 * 0.0005) * u ^ 3 :=
              mul_le_mul_of_nonneg_right hconst_le hu3_pos.le
          _ = u ^ 5 * 0.0005 := by ring
      exact hleft
    have hV_rpow : (V.card : ℝ) ≤ s ^ (1.0005 : ℝ) := by
      calc (V.card : ℝ) ≤ s * Real.exp (24 * s0) := hV_le
        _ ≤ s * s ^ (0.0005 : ℝ) := mul_le_mul_of_nonneg_left hexp_s hs_pos.le
        _ = s ^ ((1 : ℝ) + 0.0005) := by
            rw [Real.rpow_add hs_pos, Real.rpow_one]
        _ = s ^ (1.0005 : ℝ) := by norm_num
    have h2_rpow : (2 : ℝ) ≤ s ^ (0.0001 : ℝ) := by
      rw [Real.rpow_def_of_pos hs_pos]
      have hleft : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
      refine hleft.trans (Real.exp_le_exp.mpr ?_)
      have hpow_le : (10 : ℝ) ^ 60 ≤ Real.log s := by
        have : (10 : ℝ) ^ 60 ≤ U₀ ^ 5 := by
          have hleft : ((10 : ℝ) ^ 12) ^ 5 ≤ U₀ ^ 5 :=
            pow_le_pow_left₀ (by positivity) hU₀_big 5
          norm_num at hleft ⊢; exact hleft
        exact this.trans hlogs_ge
      linarith only [hpow_le]
    calc (V.card : ℝ) + (U.card : ℝ)
        ≤ s ^ (1.0005 : ℝ) + s ^ (1.0005 : ℝ) := add_le_add hV_rpow hRS_le
      _ = 2 * s ^ (1.0005 : ℝ) := by ring
      _ ≤ s ^ (0.0001 : ℝ) * s ^ (1.0005 : ℝ) :=
          mul_le_mul_of_nonneg_right h2_rpow (Real.rpow_nonneg hs_pos.le _)
      _ = s ^ ((0.0001 : ℝ) + 1.0005) := (Real.rpow_add hs_pos _ _).symm
      _ = s ^ (1.0006 : ℝ) := by norm_num
  have hF15 : (F.card : ℝ) ≤ s * Real.exp (-15 * s0) :=
    hF_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs0_ge1]))
      hs_pos.le)
  have hlr33 : Real.log ((2 * r : ℕ) : ℝ) ≤ Real.exp (3.3 * s0) := by
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    have hlog2 : Real.log 2 ≤ Real.exp (3.2 * s0) := by
      have hleft : Real.log 2 ≤ 2 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      exact hleft.trans (h2_le_01.trans (Real.exp_le_exp.mpr (by linarith only [hs0_ge1])))
    have h2e : 2 * Real.exp (3.2 * s0) ≤ Real.exp (3.3 * s0) := by
      calc 2 * Real.exp (3.2 * s0)
          ≤ Real.exp (0.1 * s0) * Real.exp (3.2 * s0) :=
            mul_le_mul_of_nonneg_right h2_le_01 (Real.exp_pos _).le
        _ = Real.exp (3.3 * s0) := by rw [← Real.exp_add]; ring_nf
    push_cast
    rw [Real.log_mul (by norm_num) hr_pos.ne']
    linarith only [hlr_le, hlog2, h2e]
  obtain ⟨V_add, F', r', hr', _, _, hcov_fin, hVadd, hFdiff, hlr_fin⟩ :=
    hP3 H hH1 hP A hA hunif hA_le V U F (2 * r) (by omega) h0V hcov_VU hVU_card hF15 hlr33
  refine ⟨V ∪ V_add, F', r', hr', ?_, ?_, ?_, hcov_fin⟩
  · -- `|(V ∪ V_add)| ≤ s ^ (1 + γ)`
    have hu_card : ((V ∪ V_add).card : ℝ) ≤ (V.card : ℝ) + (V_add.card : ℝ) := by
      exact_mod_cast Finset.card_union_le V V_add
    have hVadd_le : (V_add.card : ℝ) ≤ s * Real.exp (24 * s0) := by
      have hleft : s ^ (0.9 : ℝ) ≤ s := by
        calc s ^ (0.9 : ℝ) ≤ s ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
          _ = s := Real.rpow_one s
      have hright : (1 : ℝ) ≤ Real.exp (24 * s0) := Real.one_le_exp (by positivity)
      have hs_le : s ≤ s * Real.exp (24 * s0) := le_mul_of_one_le_right hs_pos.le hright
      linarith only [hVadd, hleft, hs_le]
    have h2e : 2 * Real.exp (24 * s0) ≤ Real.exp (25 * s0) := by
      calc 2 * Real.exp (24 * s0)
          ≤ Real.exp (1 * s0) * Real.exp (24 * s0) :=
            mul_le_mul_of_nonneg_right
              (h2_le_01.trans (Real.exp_le_exp.mpr (by linarith only [hs0_ge1])))
              (Real.exp_pos _).le
        _ = Real.exp (25 * s0) := by rw [← Real.exp_add]; ring_nf
    have h25_γ : Real.exp (25 * s0) ≤ s ^ γ := by
      rw [Real.rpow_def_of_pos hs_pos]
      apply Real.exp_le_exp.mpr
      rw [hs0_eq, ← hu5]
      have hγu : 50 ≤ u * γ := by
        have hleft : 50 / γ ≤ u :=
          (by linarith only : 50 / γ ≤ 50 / γ + 1000).trans (hU₀_γ.trans hu_ge)
        exact (div_le_iff₀ hγ).mp hleft
      have hright : 25 * u ^ 3 ≤ γ * u ^ 5 := by
        have hu3_nn : 0 ≤ u ^ 3 := by positivity
        calc 25 * u ^ 3 ≤ 50 * u ^ 3 := by linarith only [hu3_nn]
          _ ≤ (u * γ) * u ^ 3 := mul_le_mul_of_nonneg_right hγu hu3_nn
          _ = γ * u ^ 4 := by ring
          _ ≤ γ * (u ^ 4 * u) := by
              have : u ^ 4 ≤ u ^ 4 * u := le_mul_of_one_le_right (by positivity) hu_1
              exact mul_le_mul_of_nonneg_left this hγ.le
          _ = γ * u ^ 5 := by ring
      linarith only [hright]
    calc ((V ∪ V_add).card : ℝ) ≤ (V.card : ℝ) + (V_add.card : ℝ) := hu_card
      _ ≤ s * Real.exp (24 * s0) + s * Real.exp (24 * s0) := add_le_add hV_le hVadd_le
      _ = s * (2 * Real.exp (24 * s0)) := by ring
      _ ≤ s * Real.exp (25 * s0) := mul_le_mul_of_nonneg_left h2e hs_pos.le
      _ ≤ s * s ^ γ := mul_le_mul_of_nonneg_left h25_γ hs_pos.le
      _ = s ^ (1 + γ) := by rw [Real.rpow_add hs_pos, Real.rpow_one]
  · -- `|F'| ≤ s * exp (-14 * s0)`
    have hfu : (F'.card : ℝ) ≤ (F.card : ℝ) + ((F' \ F).card : ℝ) := by
      have hleft : F' ⊆ F ∪ (F' \ F) := fun x hx => by
        by_cases hxF : x ∈ F
        · exact Finset.mem_union_left _ hxF
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxF⟩)
      exact_mod_cast (Finset.card_le_card hleft).trans (Finset.card_union_le F (F' \ F))
    have hFdiff_le : ((F' \ F).card : ℝ) ≤ s * Real.exp (-16 * s0) := by
      have hleft : s ^ (0.9995 : ℝ) = s * Real.exp (- (0.0005 * Real.log s)) := by
        calc s ^ (0.9995 : ℝ) = Real.exp (Real.log s * 0.9995) := Real.rpow_def_of_pos hs_pos _
          _ = Real.exp (Real.log s) * Real.exp (- (0.0005 * Real.log s)) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = s * Real.exp (- (0.0005 * Real.log s)) := by rw [Real.exp_log hs_pos]
      have hright : Real.exp (- (0.0005 * Real.log s)) ≤ Real.exp (-16 * s0) := by
        apply Real.exp_le_exp.mpr
        rw [hs0_eq, ← hu5]
        have hu2 : (10 : ℝ) ^ 24 ≤ u ^ 2 := by nlinarith only [hu_big]
        have hu3_pos : 0 < u ^ 3 := by positivity
        have hScaleLower : (16 : ℝ) ≤ 0.0005 * u ^ 2 := by
          have : (16 : ℝ) ≤ 0.0005 * (10 : ℝ) ^ 24 := by norm_num
          linarith only [this, hu2]
        have hmul : 16 * u ^ 3 ≤ (0.0005 * u ^ 2) * u ^ 3 :=
          mul_le_mul_of_nonneg_right hScaleLower hu3_pos.le
        have hr : (0.0005 * u ^ 2) * u ^ 3 = 0.0005 * u ^ 5 := by ring
        linarith only [hmul, hr]
      calc ((F' \ F).card : ℝ) ≤ s ^ (0.9995 : ℝ) := hFdiff
        _ = s * Real.exp (- (0.0005 * Real.log s)) := hleft
        _ ≤ s * Real.exp (-16 * s0) := mul_le_mul_of_nonneg_left hright hs_pos.le
    have h2e : 2 * Real.exp (-16 * s0) ≤ Real.exp (-14 * s0) := by
      calc 2 * Real.exp (-16 * s0)
          ≤ Real.exp (2 * s0) * Real.exp (-16 * s0) :=
            mul_le_mul_of_nonneg_right
              (h2_le_01.trans (Real.exp_le_exp.mpr (by linarith only [hs0_ge1])))
              (Real.exp_pos _).le
        _ = Real.exp (-14 * s0) := by rw [← Real.exp_add]; ring_nf
    calc (F'.card : ℝ) ≤ (F.card : ℝ) + ((F' \ F).card : ℝ) := hfu
      _ ≤ s * Real.exp (-16 * s0) + s * Real.exp (-16 * s0) := add_le_add hF_le hFdiff_le
      _ = s * (2 * Real.exp (-16 * s0)) := by ring
      _ ≤ s * Real.exp (-14 * s0) := mul_le_mul_of_nonneg_left h2e hs_pos.le
  · -- `log r' ≤ exp (3.5 * s0)`
    have hlog3 : (Real.log s) ^ 3 ≤ Real.exp (3.3 * s0) := by
      have hleft : (Real.log s) ^ 3 ≤ 2 * (10 : ℝ) ^ 7 * (Real.log s) ^ 5 + 1 := by
        have hle : (Real.log s) ^ 3 ≤ (Real.log s) ^ 5 :=
          pow_le_pow_right₀ hlogs_1 (by decide)
        have hpos : (0 : ℝ) ≤ (Real.log s) ^ 5 := by positivity
        linarith only [hle, hpos]
      exact hleft.trans (hu25_exp.trans (Real.exp_le_exp.mpr (by linarith only [hs0_ge1])))
    have h2e : 2 * Real.exp (3.3 * s0) ≤ Real.exp (3.5 * s0) := by
      calc 2 * Real.exp (3.3 * s0)
          ≤ Real.exp (0.2 * s0) * Real.exp (3.3 * s0) :=
            mul_le_mul_of_nonneg_right
              (h2_le_01.trans (Real.exp_le_exp.mpr (by linarith only [hs0_ge1])))
              (Real.exp_pos _).le
        _ = Real.exp (3.5 * s0) := by rw [← Real.exp_add]; ring_nf
    linarith only [hlr_fin, hlr33, hlog3, h2e]

end MainTheorems

end TripleSums
