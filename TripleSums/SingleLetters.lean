/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Balls
public import TripleSums.PointProjection

/-!
We iterate absorption of single letters into the square cover, controlling the number of
additional marks. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Filter Finset Real
open scoped Pointwise BigOperators

private lemma pow_div_fac_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  exact (Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ))
    (fun i _ => by positivity) hmem).trans hsum

private lemma rpow_fifth_id {L : ℝ} (hL : 1 ≤ L) :
    let u := L ^ ((1 : ℝ) / 5)
    1 ≤ u ∧ u ^ 5 = L ∧ u ^ 3 = L ^ ((3 : ℝ) / 5) := by
  dsimp only
  have hL0 : 0 ≤ L := by linarith
  refine ⟨Real.one_le_rpow hL (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num

private lemma one_le_log_four : (1 : ℝ) ≤ Real.log 4 := by
  have hratio_le : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this; exact this
  have hlog_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast; rfl
  linarith

private lemma log_card_ball_cheap
    {H : Type*} [AddCommGroup H] [DecidableEq H]
    {Q : Finset H} {rad : ℕ} (hrad : 1 ≤ rad) {s s0 : ℝ}
    (hs1 : 1 ≤ s) (hs0 : 10 ^ 6 ≤ s0)
    (hQ : (Q.card : ℝ) ≤ 2 * s * Real.exp (-15 * s0))
    (hlr : Real.log (rad : ℝ) ≤ 2 * Real.exp (3.4 * s0)) :
    Real.log ((ballOn Q rad).card : ℝ) ≤ s / 100 := by
  by_cases hQ0 : Q.card = 0
  · have hQe : Q = ∅ := Finset.card_eq_zero.mp hQ0
    have hball1 : (ballOn (∅ : Finset H) rad).card = 1 := by
      rw [ballOn_eq_nsmul]
      have hset : ({0} ∪ (∅ : Finset H) ∪ -(∅ : Finset H)) = ({0} : Finset H) := by simp
      rw [hset, nsmul_singleton, smul_zero, Finset.card_singleton]
    rw [hQe, hball1]; simp only [Nat.cast_one, Real.log_one]; linarith
  have hQpos : 1 ≤ Q.card := by omega
  have hbound := log_card_signedBall_le Q rad hQpos hrad
  have hlog_step : Real.log (1 + (rad : ℝ) / (2 * (Q.card : ℝ))) ≤ 1 + Real.log (rad : ℝ) :=
      by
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
    linarith
  have hQnn : (0 : ℝ) ≤ 2 * (Q.card : ℝ) := by positivity
  have hstep1 : Real.log ((ballOn Q rad).card : ℝ) ≤
      2 * (Q.card : ℝ) * (2 + Real.log (rad : ℝ)) := by
    calc Real.log ((ballOn Q rad).card : ℝ)
        ≤ 2 * (Q.card : ℝ) * (1 + Real.log (1 + (rad : ℝ) / (2 * (Q.card : ℝ)))) := hbound
      _ ≤ 2 * (Q.card : ℝ) * (2 + Real.log (rad : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hQnn
  have h2le : (2 : ℝ) ≤ Real.exp (3.4 * s0) := by
    have := Real.add_one_le_exp (3.4 * s0); linarith
  have hbrack : 2 + Real.log (rad : ℝ) ≤ 3 * Real.exp (3.4 * s0) := by linarith
  have hexp_neg : 12 * Real.exp (-11.6 * s0) ≤ 1 / 100 := by
    have hconst_le : (1200 : ℝ) ≤ Real.exp (11.6 * s0) := by
      have := Real.add_one_le_exp (11.6 * s0); linarith
    have hexps0_eq : Real.exp (-11.6 * s0) = (Real.exp (11.6 * s0))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hexps0_eq, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  have hexp_mul : Real.exp (-15 * s0) * Real.exp (3.4 * s0) = Real.exp (-11.6 * s0) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.log ((ballOn Q rad).card : ℝ)
      ≤ 2 * (Q.card : ℝ) * (2 + Real.log (rad : ℝ)) := hstep1
    _ ≤ (4 * s * Real.exp (-15 * s0)) * (3 * Real.exp (3.4 * s0)) :=
        mul_le_mul (by linarith) hbrack (by positivity) (by positivity)
    _ = s * (12 * (Real.exp (-15 * s0) * Real.exp (3.4 * s0))) := by ring
    _ = s * (12 * Real.exp (-11.6 * s0)) := by rw [hexp_mul]
    _ ≤ s * (1 / 100) := mul_le_mul_of_nonneg_left hexp_neg (by linarith)
    _ = s / 100 := by ring

private lemma log_le_rpow_of_big {s : ℝ} (hs_pos : 0 < s) (hls_big : (10 : ℝ) ^ 60 ≤
    Real.log s)
    {α : ℝ} (hα : (0.0001 : ℝ) ≤ α) :
    (10 ^ 6 : ℝ) * (Real.log s) ^ 2 ≤ s ^ α := by
  rw [Real.rpow_def_of_pos hs_pos]
  have hfac := pow_div_fac_le_exp (show 0 ≤ Real.log s * α by positivity) 3
  have hfactorial_eq : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfactorial_eq] at hfac
  have hα3 : (1 / (10 : ℝ) ^ 12) ≤ α ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hα 3
    norm_num at this ⊢; exact this
  have hcoef : (10 : ℝ) ^ 6 ≤ (Real.log s * α ^ 3) / 6 := by
    have hmul : (10 : ℝ) ^ 60 * (1 / (10 : ℝ) ^ 12) ≤ Real.log s * α ^ 3 :=
      mul_le_mul hls_big hα3 (by positivity) (by positivity)
    norm_num at hmul ⊢; linarith
  have hlogs_le : (10 : ℝ) ^ 6 * (Real.log s) ^ 2 ≤ (Real.log s * α) ^ 3 / 6 := by
    calc (10 : ℝ) ^ 6 * (Real.log s) ^ 2
        ≤ ((Real.log s * α ^ 3) / 6) * (Real.log s) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (Real.log s * α) ^ 3 / 6 := by ring
  exact hlogs_le.trans hfac

/-- No closed box remains after one absorption. -/
private lemma single_absorb_noBox
    {H : Type*} [AddCommGroup H] [Finite H] [DecidableEq H]
    {A Qk : Finset H} {rk r : ℕ} {s s0 : ℝ}
    (hA : A.Nonempty) (hrk1 : 1 ≤ rk)
    (hs_ge1 : 1 ≤ s) (hs_sq : (A.card : ℝ) = s ^ 2)
    (hu_1 : 1 ≤ (Real.log s) ^ ((1 : ℝ) / 5))
    (hu5 : ((Real.log s) ^ ((1 : ℝ) / 5)) ^ 5 = Real.log s)
    (hs0_eq : s0 = ((Real.log s) ^ ((1 : ℝ) / 5)) ^ 3)
    (hs0_big : (10 : ℝ) ^ 36 ≤ s0)
    (hs_le_logP : s ≤ Real.log ((Nat.card H).minFac : ℝ))
    (hQk_card : (Qk.card : ℝ) ≤ 2 * s * Real.exp (-15 * s0))
    (hlr : Real.log (r : ℝ) ≤ Real.exp (3.3 * s0))
    (hlog_rk : Real.log (rk : ℝ) ≤ Real.log (r : ℝ) + (Real.log s) ^ 3)
    (U' : Fin 3 → Finset H) (c' : Fin 3 → H)
    (hne' : ∀ i, (U' i).Nonempty)
    (hsub' : ∀ i, U' i ⊆ {c' i} + ballOn Qk (4 * A.card * rk)) :
    ¬ ClosedBox U' := by
  have hs_pos : 0 < s := by linarith
  let u : ℝ := (Real.log s) ^ ((1 : ℝ) / 5)
  let k_dom : ℕ := Nat.ceil (20 * s)
  have hk_dom1 : 1 ≤ k_dom := Nat.ceil_pos.mpr (by positivity)
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr hA
  have hrad1 : 1 ≤ k_dom * (4 * A.card * rk) :=
    Nat.mul_pos hk_dom1 (Nat.mul_pos (Nat.mul_pos (by decide) hApos) hrk1)
  have hrad3 : 1 ≤ 3 * k_dom * (4 * A.card * rk) :=
    Nat.mul_pos (Nat.mul_pos (by decide) hk_dom1)
      (Nat.mul_pos (Nat.mul_pos (by decide) hApos) hrk1)
  have hlog3 : Real.log ((3 * k_dom * (4 * A.card * rk) : ℕ) : ℝ) ≤
      2 * Real.exp (3.4 * s0) := by
    have hk_le : (k_dom : ℝ) ≤ 21 * s := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 20 * s by positivity); linarith
    have hprod_le : ((3 * k_dom * (4 * A.card * rk) : ℕ) : ℝ) ≤ 300 * s ^ 3 * (rk : ℝ) := by
      push_cast; rw [hs_sq]
      have hk_le' : (12 : ℝ) * (k_dom : ℝ) ≤ 300 * s := by linarith
      have hsrk : 0 ≤ s ^ 2 * (rk : ℝ) := mul_nonneg (sq_nonneg s) (Nat.cast_nonneg _)
      have heq : 3 * (k_dom : ℝ) * (4 * s ^ 2 * (rk : ℝ)) =
          (12 * (k_dom : ℝ)) * (s ^ 2 * (rk : ℝ)) := by ring
      have heq2 : 300 * s ^ 3 * (rk : ℝ) = (300 * s) * (s ^ 2 * (rk : ℝ)) := by ring
      rw [heq, heq2]; exact mul_le_mul_of_nonneg_right hk_le' hsrk
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hrad3) hprod_le
    rw [Real.log_mul (by positivity) (Nat.cast_pos.mpr hrk1).ne',
      Real.log_mul (by norm_num) (pow_ne_zero 3 hs_pos.ne'), Real.log_pow] at hlog
    have hlog300 : Real.log 300 ≤ 10 := by
      have : (300 : ℝ) ≤ Real.exp 10 := by
        have := pow_div_fac_le_exp (show (0 : ℝ) ≤ 10 by norm_num) 4
        norm_num [Nat.factorial] at this; linarith
      have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
    have hls3_exp : 10 + 3 * Real.log s + (Real.log s) ^ 3 ≤ Real.exp (3.3 * s0) := by
      have hfac := pow_div_fac_le_exp (show 0 ≤ 3.3 * s0 by positivity) 6
      have hfactorial_eq : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [hfactorial_eq] at hfac
      have hfac' : (3.3 * u ^ 3) ^ 6 / 720 ≤ Real.exp (3.3 * s0) := by
        simpa only [hs0_eq] using hfac
      rw [← hu5]
      have hu3_big : (10 : ℝ) ^ 36 ≤ u ^ 3 := by rwa [← hs0_eq]
      have hu15 : (1 : ℝ) ≤ u ^ 15 := one_le_pow₀ hu_1
      have hu_le : u ^ 5 ≤ u ^ 15 := pow_le_pow_right₀ hu_1 (by decide)
      have hcast_pos_left' : 10 + 3 * u ^ 5 + (u ^ 5) ^ 3 ≤ 14 * u ^ 15 := by nlinarith
      have hle_right' : (14 : ℝ) * u ^ 15 ≤ (3.3 * u ^ 3) ^ 6 / 720 := by
        have hpow : (3.3 * u ^ 3) ^ 6 / 720 = ((3.3 : ℝ) ^ 6 / 720) * u ^ 3 * u ^ 15 := by ring
        rw [hpow]
        have hc : (14 : ℝ) ≤ ((3.3 : ℝ) ^ 6 / 720) * (10 : ℝ) ^ 36 := by norm_num
        nlinarith
      exact (hcast_pos_left'.trans hle_right').trans hfac'
    have hexp33 : Real.exp (3.3 * s0) ≤ Real.exp (3.4 * s0) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Nat.cast_ofNat] at hlog
    linarith [hlog, hlog300, hlog_rk, hlr, hls3_exp, hexp33]
  have hlog1 : Real.log ((k_dom * (4 * A.card * rk) : ℕ) : ℝ) ≤ 2 * Real.exp (3.4 * s0) := by
    have hle : k_dom * (4 * A.card * rk) ≤ 3 * k_dom * (4 * A.card * rk) :=
      Nat.mul_le_mul_right _ (by omega)
    exact (Real.log_le_log (Nat.cast_pos.mpr hrad1) (by exact_mod_cast hle)).trans hlog3
  have hb1 := log_card_ball_cheap hrad1 hs_ge1 (by linarith) hQk_card hlog1
  have hb3 := log_card_ball_cheap hrad3 hs_ge1 (by linarith) hQk_card hlog3
  have hlog32 : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    norm_num at this; exact this
  have hdom : 2 * Real.log ((ballOn Qk (k_dom * (4 * A.card * rk))).card : ℝ) <
      (k_dom : ℝ) * Real.log (3 / 2 : ℝ) := by
    have hk_ge : 20 * s ≤ (k_dom : ℝ) := Nat.le_ceil _
    nlinarith [hb1, hlog32, hk_ge, hs_pos]
  have hP_lt : Real.log ((ballOn Qk (3 * k_dom * (4 * A.card * rk))).card : ℝ) <
      Real.log ((Nat.card H).minFac : ℝ) := by linarith [hb3, hs_le_logP, hs_pos]
  exact no_closedBox_of_signedBall_bound hk_dom1 U' c' hne' hsub' hdom hP_lt

/-- Arithmetic bound for the combined dictionary size of the two short-sum calls. -/
private lemma short_sum_dict_le_Mmark
    {s : ℝ} {d_par c_par q_pow M_mark d1 d2 vs_card : ℕ}
    (hs_ge1 : 1 ≤ s) (hls_big : (10 : ℝ) ^ 60 ≤ Real.log s)
    (hd_def : d_par = Nat.floor (s ^ (0.002 : ℝ)))
    (hc_def : c_par = vs_card / d_par + 1)
    (hq_def : q_pow = Nat.ceil (9 * Real.log s / Real.log 4) + 10)
    (hMmark : M_mark = Nat.floor (s ^ (0.9988 : ℝ)))
    (hVS_card_r : (vs_card : ℝ) ≤ s ^ (1.0006 : ℝ))
    (hd1 : d1 ≤ 7 * (q_pow * (2 * c_par)))
    (hd2 : d2 ≤ 6 * (q_pow * (2 * c_par))) :
    d1 + d2 ≤ M_mark := by
  have hs_pos : 0 < s := by linarith
  have hd_pos : 0 < d_par := by
    rw [hd_def]; exact Nat.floor_pos.mpr (Real.one_le_rpow hs_ge1 (by norm_num))
  have hqR : (q_pow : ℝ) ≤ 20 * Real.log s := by
    have hdiv : 9 * Real.log s / Real.log 4 ≤ 9 * Real.log s :=
      div_le_self (by positivity) one_le_log_four
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 9 * Real.log s / Real.log 4 by positivity)
    rw [hq_def]; push_cast; linarith
  have hd_ge : s ^ (0.002 : ℝ) / 2 ≤ (d_par : ℝ) := by
    have hlt := Nat.lt_floor_add_one (s ^ (0.002 : ℝ))
    have hconst_le : (2 : ℝ) ≤ s ^ (0.002 : ℝ) := by
      have := log_le_rpow_of_big hs_pos hls_big (α := 0.002) (by norm_num); nlinarith
    rw [hd_def]; linarith
  have hc_le : (c_par : ℝ) ≤ 3 * s ^ (0.9986 : ℝ) := by
    have hdiv : ((vs_card / d_par : ℕ) : ℝ) ≤ (vs_card : ℝ) / (d_par : ℝ) :=
        Nat.cast_div_le
    have hcardvs_le : (vs_card : ℝ) / (d_par : ℝ) ≤ 2 * s ^ (0.9986 : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hd_pos)]
      calc (vs_card : ℝ) ≤ s ^ (1.0006 : ℝ) := hVS_card_r
        _ = 2 * s ^ (0.9986 : ℝ) * (s ^ (0.002 : ℝ) / 2) := by
            rw [show 2 * s ^ (0.9986 : ℝ) * (s ^ (0.002 : ℝ) / 2) =
              s ^ (0.9986 : ℝ) * s ^ (0.002 : ℝ) by ring, ← Real.rpow_add hs_pos]; norm_num
        _ ≤ 2 * s ^ (0.9986 : ℝ) * (d_par : ℝ) :=
            mul_le_mul_of_nonneg_left hd_ge (by positivity)
    have hs_one' : (1 : ℝ) ≤ s ^ (0.9986 : ℝ) := Real.one_le_rpow hs_ge1 (by norm_num)
    rw [hc_def]; push_cast; linarith
  have htot_R : ((d1 + d2 : ℕ) : ℝ) ≤ s ^ (0.9988 : ℝ) - 1 := by
    have hnat : d1 + d2 ≤ 26 * q_pow * c_par := by
      calc d1 + d2 ≤ 7 * (q_pow * (2 * c_par)) + 6 * (q_pow * (2 * c_par)) :=
            Nat.add_le_add hd1 hd2
        _ = 26 * q_pow * c_par := by ring
    have hd1_le : ((d1 + d2 : ℕ) : ℝ) ≤ 26 * (q_pow : ℝ) * (c_par : ℝ) := by
        exact_mod_cast hnat
    have hlog_rp := log_le_rpow_of_big hs_pos hls_big (α := 0.0002) (by norm_num)
    have hq_le : 26 * (q_pow : ℝ) * (c_par : ℝ) ≤ 1560 * Real.log s * s ^ (0.9986 : ℝ) := by
      calc 26 * (q_pow : ℝ) * (c_par : ℝ)
          ≤ 26 * (20 * Real.log s) * (3 * s ^ (0.9986 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hqR (by norm_num)) hc_le
              (by positivity) (by positivity)
        _ = 1560 * Real.log s * s ^ (0.9986 : ℝ) := by ring
    have hlogs_le' : 1560 * Real.log s + 1 ≤ s ^ (0.0002 : ℝ) := by nlinarith
    have hlogs_le : (1560 * Real.log s + 1) * s ^ (0.9986 : ℝ) ≤ s ^ (0.9988 : ℝ) := by
      calc (1560 * Real.log s + 1) * s ^ (0.9986 : ℝ)
          ≤ s ^ (0.0002 : ℝ) * s ^ (0.9986 : ℝ) :=
            mul_le_mul_of_nonneg_right hlogs_le' (by positivity)
        _ = s ^ ((0.0002 : ℝ) + 0.9986) := (Real.rpow_add hs_pos _ _).symm
        _ = s ^ (0.9988 : ℝ) := by norm_num
    have hs_one : (1 : ℝ) ≤ s ^ (0.9986 : ℝ) := Real.one_le_rpow hs_ge1 (by norm_num)
    linarith
  have hfloor : s ^ (0.9988 : ℝ) - 1 < (M_mark : ℝ) := by
    rw [hMmark]; have := Nat.lt_floor_add_one (s ^ (0.9988 : ℝ)); linarith
  exact_mod_cast (htot_R.trans_lt hfloor).le

/-- Arithmetic bound for the unabsorbed residue count. -/
private lemma unabsorbed_rhs_le_quarter
    {s : ℝ} {d_par z_card sk_card : ℕ}
    (hs_ge1 : 1 ≤ s) (hls_big : (10 : ℝ) ^ 60 ≤ Real.log s)
    (hd_def : d_par = Nat.floor (s ^ (0.002 : ℝ)))
    (hSk_big : s ^ (0.9 : ℝ) < (sk_card : ℝ))
    (hZ_le : z_card ≤ 7 * (2 * (7 * d_par ^ 7) + 1) ^ 6 +
      6 * (2 * (6 * d_par ^ 6) + 1) ^ 5 + 1) :
    (z_card : ℝ) ≤ (1 / 4 : ℝ) * (sk_card : ℝ) := by
  have hs_pos : 0 < s := by linarith
  have hd_le : (d_par : ℝ) ≤ s ^ (0.002 : ℝ) := by
    rw [hd_def]; exact Nat.floor_le (by positivity)
  have h1d : (1 : ℝ) ≤ s ^ (0.002 : ℝ) := Real.one_le_rpow hs_ge1 (by norm_num)
  have hm1 : (2 * ((7 * d_par ^ 7 : ℕ) : ℝ) + 1) ^ 6 ≤ 15 ^ 6 * s ^ (0.084 : ℝ) := by
    have hd_le' : (2 * ((7 * d_par ^ 7 : ℕ) : ℝ) + 1) ≤ 15 * (s ^ (0.002 : ℝ)) ^ 7 := by
      push_cast
      have hd7 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le 7
      have hs_one' : (1 : ℝ) ≤ (s ^ (0.002 : ℝ)) ^ 7 := one_le_pow₀ h1d
      linarith
    calc (2 * ((7 * d_par ^ 7 : ℕ) : ℝ) + 1) ^ 6
        ≤ (15 * (s ^ (0.002 : ℝ)) ^ 7) ^ 6 := pow_le_pow_left₀ (by positivity) hd_le' 6
      _ = 15 ^ 6 * s ^ (0.084 : ℝ) := by
          rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (s ^ (0.002 : ℝ)),
            ← Real.rpow_mul hs_pos.le]
          congr 2; norm_num
  have hm2 : (2 * ((6 * d_par ^ 6 : ℕ) : ℝ) + 1) ^ 5 ≤ 15 ^ 6 * s ^ (0.084 : ℝ) := by
    have hd_le' : (2 * ((6 * d_par ^ 6 : ℕ) : ℝ) + 1) ≤ 15 * (s ^ (0.002 : ℝ)) ^ 6 := by
      push_cast
      have hd6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le 6
      have hs_one : (1 : ℝ) ≤ (s ^ (0.002 : ℝ)) ^ 6 := one_le_pow₀ h1d
      linarith
    have hs_eq : (15 * (s ^ (0.002 : ℝ)) ^ 6) ^ 5 = 15 ^ 5 * s ^ (0.06 : ℝ) := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (s ^ (0.002 : ℝ)),
        ← Real.rpow_mul hs_pos.le]
      congr 2; norm_num
    have hs_le : s ^ (0.06 : ℝ) ≤ s ^ (0.084 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
    calc (2 * ((6 * d_par ^ 6 : ℕ) : ℝ) + 1) ^ 5
        ≤ (15 * (s ^ (0.002 : ℝ)) ^ 6) ^ 5 := pow_le_pow_left₀ (by positivity) hd_le' 5
      _ = 15 ^ 5 * s ^ (0.06 : ℝ) := hs_eq
      _ ≤ 15 ^ 6 * s ^ (0.084 : ℝ) :=
          mul_le_mul (by norm_num) hs_le (by positivity) (by positivity)
  have hbig : 14 * (15 : ℝ) ^ 6 ≤ (1 / 4 : ℝ) * s ^ (0.816 : ℝ) := by
    have hlog := log_le_rpow_of_big hs_pos hls_big (α := 0.816) (by norm_num)
    have : (10 : ℝ) ^ 120 ≤ (Real.log s) ^ 2 := by nlinarith
    norm_num at hlog ⊢; linarith
  have hZ_R : (z_card : ℝ) ≤
      7 * (2 * ((7 * d_par ^ 7 : ℕ) : ℝ) + 1) ^ 6 +
      6 * (2 * ((6 * d_par ^ 6 : ℕ) : ℝ) + 1) ^ 5 + 1 := by exact_mod_cast hZ_le
  have hs084 : (1 : ℝ) ≤ s ^ (0.084 : ℝ) := Real.one_le_rpow hs_ge1 (by norm_num)
  have hcomb : (z_card : ℝ) ≤ (1 / 4 : ℝ) * s ^ (0.9 : ℝ) := by
    calc (z_card : ℝ)
        ≤ 14 * (15 : ℝ) ^ 6 * s ^ (0.084 : ℝ) := by nlinarith [hZ_R, hm1, hm2, hs084]
      _ ≤ ((1 / 4 : ℝ) * s ^ (0.816 : ℝ)) * s ^ (0.084 : ℝ) :=
          mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = (1 / 4 : ℝ) * s ^ (0.9 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hs_pos]; norm_num
  linarith [hcomb, hSk_big]

/-- Successful isolation shrinks `|Sk|` by `7 / 8` using
`proj_point_pair`, two calls to `short_sum_matching`, and `unabsorbed_card_le_of_matches`. -/
private lemma absorb_isolated
    {H : Type*} [AddCommGroup H] [DecidableEq H]
    {A V Sk Qk : Finset H} {rk M_rad M_mark : ℕ} {s : ℝ}
    (h0V : 0 ∈ V) (hSkA : Sk ⊆ A) (hrk1 : 1 ≤ rk)
    (hunif : Uniform A 3 2)
    (hcovk : A ⊆ ((V + V) ∪ Sk) + ballOn Qk rk)
    (hs_ge1 : 1 ≤ s) (hls_big : (10 : ℝ) ^ 60 ≤ Real.log s)
    (hMrad : M_rad = 10 ^ 4 * (A.card + 1))
    (hMmark : M_mark = Nat.floor (s ^ (0.9988 : ℝ)))
    (hVS_card_r : ((V ∪ Sk).card : ℝ) ≤ s ^ (1.0006 : ℝ))
    (hSk_big : s ^ (0.9 : ℝ) < (Sk.card : ℝ))
    (hnoBox : ∀ (U' : Fin 3 → Finset H) (c' : Fin 3 → H),
      (∀ i, (U' i).Nonempty) →
      (∀ i, U' i ⊆ {c' i} + ballOn Qk (4 * A.card * rk)) → ¬ ClosedBox U')
    (hiso_fail : ∀ Q_new : Finset H, Q_new.card ≤ M_mark →
      ((Sk.filter fun x => ∃ y ∈ Sk, y ≠ x ∧
        x - y ∈ ballOn (Qk ∪ Q_new) (M_rad * rk)).card : ℝ) ≤
        (1 / 4 : ℝ) * (Sk.card : ℝ)) :
    ∃ (Sk' Q_new : Finset H) (r_next : ℕ),
      Sk' ⊆ Sk ∧ Q_new.card ≤ M_mark ∧ rk ≤ r_next ∧ r_next ≤ (2 * M_rad + 1) * rk ∧
      A ⊆ ((V + V) ∪ Sk') + ballOn (Qk ∪ Q_new) r_next ∧
      (Sk'.card : ℝ) ≤ (7 / 8 : ℝ) * (Sk.card : ℝ) := by
  classical
  have hs_pos : 0 < s := by linarith
  obtain ⟨r₁, hr₁_def⟩ : ∃ r₁ : ℕ, r₁ = (4 * A.card + 5) * rk := ⟨_, rfl⟩
  let d_par : ℕ := Nat.floor (s ^ (0.002 : ℝ))
  have hd_pos : 0 < d_par := Nat.floor_pos.mpr (Real.one_le_rpow hs_ge1 (by norm_num))
  let c_par : ℕ := (V ∪ Sk).card / d_par + 1
  have hc_pos : 0 < c_par := Nat.succ_pos _
  have hVS_le : (V ∪ Sk).card ≤ c_par * d_par := by
    dsimp only [c_par]
    have := Nat.lt_div_mul_add (a := (V ∪ Sk).card) hd_pos
    rw [add_mul, one_mul]; omega
  let q_pow : ℕ := Nat.ceil (9 * Real.log s / Real.log 4) + 10
  have hcard_nsmul_pow : ∀ (S : Finset H) (q : ℕ), (q • S).card ≤ S.card ^ q := by
    intro S q
    induction q with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul', pow_succ']
      exact Finset.card_add_le.trans (Nat.mul_le_mul_left _ ih)
  have hq_bound : ∀ (H_sh : Finset H) (qMax : ℕ),
      qMax ≤ 6 → (H_sh.card : ℝ) ≤ (s ^ (1.0006 : ℝ)) ^ 2 →
      (H_sh - qMax • (V ∪ Sk)).card * d_par ^ (qMax + 1) < 4 ^ q_pow := by
    intro H_sh qMax hqM hH_card
    have hnsmul : ((qMax • (V ∪ Sk)).card : ℝ) ≤ ((V ∪ Sk).card : ℝ) ^ qMax := by
      exact_mod_cast hcard_nsmul_pow (V ∪ Sk) qMax
    have hsub_le : ((H_sh - qMax • (V ∪ Sk)).card : ℝ) ≤
        (H_sh.card : ℝ) * ((V ∪ Sk).card : ℝ) ^ qMax := by
      have hcardsh_le : (H_sh - qMax • (V ∪ Sk)).card ≤ H_sh.card *
        (qMax • (V ∪ Sk)).card :=
        Finset.card_sub_le
      have h1R : ((H_sh - qMax • (V ∪ Sk)).card : ℝ) ≤
          (H_sh.card : ℝ) * ((qMax • (V ∪ Sk)).card : ℝ) := by exact_mod_cast hcardsh_le
      exact h1R.trans (mul_le_mul_of_nonneg_left hnsmul (Nat.cast_nonneg _))
    have hVS_pow : ((V ∪ Sk).card : ℝ) ^ qMax ≤ (s ^ (1.0006 : ℝ)) ^ 6 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hVS_card_r qMax).trans
        (pow_le_pow_right₀ (Real.one_le_rpow hs_ge1 (by norm_num)) hqM)
    have hd_pow : ((d_par : ℝ)) ^ (qMax + 1) ≤ (s ^ (0.002 : ℝ)) ^ 7 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _).trans
        (pow_le_pow_right₀ (Real.one_le_rpow hs_ge1 (by norm_num)) (by omega))
    have hlhs_s9 : ((H_sh - qMax • (V ∪ Sk)).card : ℝ) * (d_par : ℝ) ^ (qMax + 1) ≤
        s ^ (9 : ℝ) := by
      have hcardsh_le : (s ^ (1.0006 : ℝ)) ^ 2 * (s ^ (1.0006 : ℝ)) ^ 6 *
        (s ^ (0.002 : ℝ)) ^ 7 =
          s ^ (8.0188 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le,
          ← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le,
          ← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]
        congr 1; norm_num
      have hs_le : s ^ (8.0188 : ℝ) ≤ s ^ (9 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs_ge1 (by norm_num)
      have hcardsh_le' : ((H_sh - qMax • (V ∪ Sk)).card : ℝ) ≤
          (s ^ (1.0006 : ℝ)) ^ 2 * (s ^ (1.0006 : ℝ)) ^ 6 :=
        hsub_le.trans (mul_le_mul hH_card hVS_pow (by positivity) (by positivity))
      calc ((H_sh - qMax • (V ∪ Sk)).card : ℝ) * (d_par : ℝ) ^ (qMax + 1)
          ≤ ((s ^ (1.0006 : ℝ)) ^ 2 * (s ^ (1.0006 : ℝ)) ^ 6) * (s ^ (0.002 : ℝ)) ^ 7 :=
            mul_le_mul hcardsh_le' hd_pow (by positivity) (by positivity)
        _ = s ^ (8.0188 : ℝ) := hcardsh_le
        _ ≤ s ^ (9 : ℝ) := hs_le
    have hs9_lt : s ^ (9 : ℝ) < (4 : ℝ) ^ q_pow := by
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      have hq_ge : 9 * Real.log s / Real.log 4 + 1 ≤ (q_pow : ℝ) := by
        have := Nat.le_ceil (9 * Real.log s / Real.log 4)
        dsimp only [q_pow]; push_cast; linarith
      have hlog_lt : Real.log (s ^ (9 : ℝ)) < Real.log ((4 : ℝ) ^ q_pow) := by
        rw [Real.log_rpow hs_pos, Real.log_pow]
        have hmul := mul_le_mul_of_nonneg_right hq_ge hlog4_pos.le
        rw [add_mul, div_mul_cancel₀ _ hlog4_pos.ne'] at hmul
        linarith
      exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
    exact_mod_cast hlhs_s9.trans_lt hs9_lt
  have hSk_le : (Sk.card : ℝ) ≤ s ^ (1.0006 : ℝ) :=
    (by exact_mod_cast Finset.card_le_card Finset.subset_union_right :
      (Sk.card : ℝ) ≤ ((V ∪ Sk).card : ℝ)).trans hVS_card_r
  have hSS_card : ((Sk + Sk).card : ℝ) ≤ (s ^ (1.0006 : ℝ)) ^ 2 := by
    have hcardSk_le : ((Sk + Sk).card : ℝ) ≤ (Sk.card : ℝ) * (Sk.card : ℝ) := by
      exact_mod_cast Finset.card_add_le
    calc ((Sk + Sk).card : ℝ) ≤ (Sk.card : ℝ) * (Sk.card : ℝ) := hcardSk_le
      _ ≤ s ^ (1.0006 : ℝ) * s ^ (1.0006 : ℝ) :=
          mul_le_mul hSk_le hSk_le (by positivity) (by positivity)
      _ = (s ^ (1.0006 : ℝ)) ^ 2 := (sq _).symm
  have hS_card2 : (Sk.card : ℝ) ≤ (s ^ (1.0006 : ℝ)) ^ 2 := by
    have hs_one : (1 : ℝ) ≤ s ^ (1.0006 : ℝ) := Real.one_le_rpow hs_ge1 (by norm_num)
    nlinarith
  obtain ⟨D₁, hD₁card, hM1_all⟩ := short_sum_matching
    (V ∪ Sk) (Sk + Sk) Qk 6 r₁ c_par d_par q_pow (Finset.mem_union_left _ h0V)
    hVS_le hc_pos hd_pos (hq_bound (Sk + Sk) 6 le_rfl hSS_card)
  obtain ⟨Q₁, hQ₁_def⟩ : ∃ Q₁ : Finset H, Q₁ = Qk ∪ D₁ := ⟨_, rfl⟩
  obtain ⟨r'₁, hr'₁_def⟩ : ∃ r'₁ : ℕ, r'₁ = 2 * r₁ + 7 := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂card, hM2_all⟩ := short_sum_matching
    (V ∪ Sk) Sk Q₁ 5 r'₁ c_par d_par q_pow (Finset.mem_union_left _ h0V)
    hVS_le hc_pos hd_pos (hq_bound Sk 5 (by decide) hS_card2)
  obtain ⟨Q₂, hQ₂_def⟩ : ∃ Q₂ : Finset H, Q₂ = Q₁ ∪ D₂ := ⟨_, rfl⟩
  obtain ⟨r'₂, hr'₂_def⟩ : ∃ r'₂ : ℕ, r'₂ = 2 * r'₁ + 6 := ⟨_, rfl⟩
  obtain ⟨r10, hr10_def⟩ : ∃ r10 : ℕ, r10 = 10 * r'₂ := ⟨_, rfl⟩
  obtain ⟨B10, hB10_def⟩ : ∃ B10 : Finset H, B10 = ballOn Q₂ r10 := ⟨_, rfl⟩
  have hD12_le : (D₁ ∪ D₂).card ≤ M_mark :=
    (Finset.card_union_le D₁ D₂).trans
      (short_sum_dict_le_Mmark hs_ge1 hls_big rfl rfl rfl hMmark hVS_card_r hD₁card hD₂card)
  have hr10_le : r10 ≤ M_rad * rk := by
    rw [hr10_def, hMrad, hr'₂_def, hr'₁_def, hr₁_def]; nlinarith
  have hQ₂_eq : Q₂ = Qk ∪ (D₁ ∪ D₂) := by rw [hQ₂_def, hQ₁_def, Finset.union_assoc]
  obtain ⟨S', hS'_def⟩ :
      ∃ S' : Finset H, S' = Sk.filter fun x => ∀ y ∈ Sk, x - y ∈ B10 → x = y :=
        ⟨_, rfl⟩
  have hS'_sub_Sk : S' ⊆ Sk := by rw [hS'_def]; exact Finset.filter_subset _ _
  have hbad_sub : Sk \ S' ⊆ Sk.filter fun x =>
      ∃ y ∈ Sk, y ≠ x ∧ x - y ∈ ballOn (Qk ∪ (D₁ ∪ D₂)) (M_rad * rk) := by
    intro x hx
    obtain ⟨hxSk, hnxS'⟩ := Finset.mem_sdiff.mp hx
    have hnot : ¬ ∀ y ∈ Sk, x - y ∈ B10 → x = y := fun h =>
      hnxS' (hS'_def ▸ Finset.mem_filter.mpr ⟨hxSk, h⟩)
    push Not at hnot
    obtain ⟨y, hySk, hxy, hne⟩ := hnot
    rw [hB10_def, hQ₂_eq] at hxy
    have hxy' : x - y ∈ ballOn (Qk ∪ (D₁ ∪ D₂)) (M_rad * rk) :=
      ballOn_mono (Subset.refl (Qk ∪ (D₁ ∪ D₂))) hr10_le hxy
    exact Finset.mem_filter.mpr ⟨hxSk, y, hySk, hne.symm, hxy'⟩
  have hS'_diff : ((Sk \ S').card : ℝ) ≤ (1 / 4 : ℝ) * (Sk.card : ℝ) :=
    (by exact_mod_cast Finset.card_le_card hbad_sub :
      ((Sk \ S').card : ℝ) ≤ _).trans (hiso_fail (D₁ ∪ D₂) hD12_le)
  have hZ_le_raw := unabsorbed_card_le_of_matches (V := V) (S := Sk) (S' := S')
    (Q := Qk) (Q₁ := Q₁) (Q₂ := Q₂) (r₁ := r₁) (r'₁ := r'₁) (r'₂ := r'₂)
    (m₁ := 7 * d_par ^ 7) (m₂ := 6 * d_par ^ 6)
    h0V hS'_sub_Sk (by rw [hQ₁_def]; exact Finset.subset_union_left)
    (by rw [hQ₂_def]; exact Finset.subset_union_left)
    (by omega) (by omega) (by omega)
    (fun x hx y hy h => by
      rw [hS'_def] at hx
      exact (Finset.mem_filter.mp hx).2 y hy (by rw [hB10_def, hr10_def]; exact h))
    (fun x hx y₁ hy₁ y₂ hy₂ => by
      rw [hr₁_def]
      exact proj_point_pair hunif hcovk hnoBox
        (hSkA (hS'_sub_Sk hx)) (hSkA (hS'_sub_Sk hy₁)) (hSkA (hS'_sub_Sk hy₂)))
    (fun x hx y₁ hy₁ n hn => by
      have h := hM1_all (x + y₁) (Finset.add_mem_add (hS'_sub_Sk hx) (hS'_sub_Sk hy₁)) n hn
      rwa [← hQ₁_def] at h)
    (fun x hx n hn => by
      have h := hM2_all x (hS'_sub_Sk hx) n hn
      rwa [← hQ₂_def] at h)
  have hZ_le : (S' \ (V + V + B10)).card ≤
      7 * (2 * (7 * d_par ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d_par ^ 6) + 1) ^ 5 + 1 := by
    simpa [hB10_def, hr10_def] using hZ_le_raw
  have hZ_small : ((S' \ (V + V + B10)).card : ℝ) ≤ (1 / 4 : ℝ) * (Sk.card : ℝ) :=
    unabsorbed_rhs_le_quarter hs_ge1 hls_big rfl hSk_big hZ_le
  obtain ⟨Sk', hSk'_def⟩ : ∃ Sk' : Finset H, Sk' = Sk \ (V + V + B10) := ⟨_, rfl⟩
  obtain ⟨r_next, hr_next⟩ : ∃ r_next : ℕ, r_next = r10 + rk := ⟨_, rfl⟩
  have hSk'_sub_Sk : Sk' ⊆ Sk := by rw [hSk'_def]; exact Finset.sdiff_subset
  have hSk'_sub : Sk' ⊆ (Sk \ S') ∪ (S' \ (V + V + B10)) := by
    rw [hSk'_def]
    intro x hx
    obtain ⟨hxSk, hxNot⟩ := Finset.mem_sdiff.mp hx
    by_cases hxS' : x ∈ S'
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxS', hxNot⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxSk, hxS'⟩)
  have hSk'_card : (Sk'.card : ℝ) ≤ (7 / 8 : ℝ) * (Sk.card : ℝ) := by
    have hcardSk_le : (Sk'.card : ℝ) ≤ ((Sk \ S').card : ℝ) + ((S' \ (V +
      V + B10)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hSk'_sub).trans (Finset.card_union_le _ _)
    linarith [hcardSk_le, hS'_diff, hZ_small]
  have hr_ge : rk ≤ r_next := by omega
  have hr_next_le : r_next ≤ (2 * M_rad + 1) * rk := by
    rw [hr_next]; nlinarith [hr10_le]
  have hcov_final : A ⊆ ((V + V) ∪ Sk') + ballOn (Qk ∪ (D₁ ∪ D₂)) r_next := by
    rw [← hQ₂_eq]
    intro a ha
    obtain ⟨t, htVS, e, he, hta⟩ := Finset.mem_add.mp (hcovk ha)
    have hQk_sub_Q₂ : Qk ⊆ Q₂ := by
      rw [hQ₂_eq]; exact Finset.subset_union_left
    have he' : e ∈ ballOn Q₂ rk := ballOn_mono hQk_sub_Q₂ le_rfl he
    rcases Finset.mem_union.mp htVS with htVV | htSk
    · exact Finset.mem_add.mpr ⟨t, Finset.mem_union_left _ htVV, e,
        ballOn_mono Subset.rfl hr_ge he', hta⟩
    · by_cases ht_abs : t ∈ V + V + B10
      · obtain ⟨w, hwVV, e', he'', hwt⟩ := Finset.mem_add.mp ht_abs
        rw [hB10_def] at he''
        have hsum_e : e' + e ∈ ballOn Q₂ r_next := by
          rw [hr_next]; exact add_mem_ballOn he'' he'
        refine Finset.mem_add.mpr ⟨w, Finset.mem_union_left _ hwVV, e' + e, hsum_e, ?_⟩
        rw [← add_assoc, hwt, hta]
      · exact Finset.mem_add.mpr
          ⟨t, Finset.mem_union_right _ (hSk'_def ▸ Finset.mem_sdiff.mpr ⟨htSk, ht_abs⟩),
            e, ballOn_mono Subset.rfl hr_ge he', hta⟩
  exact ⟨Sk', D₁ ∪ D₂, r_next, hSk'_sub_Sk, hD12_le, hr_ge, hr_next_le, hcov_final,
    hSk'_card⟩

/-- Induction for `single_letter_absorption_logP`, keeping `s` and `s0` as
opaque parameters so `isDefEq` never unfolds `Real.sqrt` or `Nat.ceil`. -/
private lemma single_absorb_loop
    {H : Type*} [AddCommGroup H] [Finite H] [DecidableEq H]
    {A V U F S₀ : Finset H} {r M_rad M_mark T_max : ℕ} {s s0 : ℝ}
    (hA : A.Nonempty) (hunif : Uniform A 3 2) (hr : 1 ≤ r) (h0V : 0 ∈ V)
    (hS₀A : S₀ ⊆ A) (hS₀_card : S₀.card ≤ U.card)
    (hcov₀ : A ⊆ ((V + V) ∪ S₀) + ballOn F (2 * r))
    (hVU : (V.card : ℝ) + (U.card : ℝ) ≤ s ^ (1.0006 : ℝ))
    (hF : (F.card : ℝ) ≤ s * Real.exp (-15 * s0))
    (hlr : Real.log (r : ℝ) ≤ Real.exp (3.3 * s0))
    (hs_ge1 : 1 ≤ s) (hs_sq : (A.card : ℝ) = s ^ 2)
    (hls_big : (10 : ℝ) ^ 60 ≤ Real.log s)
    (hu_1 : 1 ≤ (Real.log s) ^ ((1 : ℝ) / 5))
    (hu5 : ((Real.log s) ^ ((1 : ℝ) / 5)) ^ 5 = Real.log s)
    (hs0_eq : s0 = ((Real.log s) ^ ((1 : ℝ) / 5)) ^ 3)
    (hs0_big : (10 : ℝ) ^ 36 ≤ s0)
    (hs_le_logP : s ≤ Real.log ((Nat.card H).minFac : ℝ))
    (hMrad : M_rad = 10 ^ 4 * (A.card + 1))
    (hMmark : M_mark = Nat.floor (s ^ (0.9988 : ℝ)))
    (hs_small_exp : s ^ (0.9995 : ℝ) ≤ s * Real.exp (-15 * s0))
    (hTM_le : (T_max : ℝ) * (M_mark : ℝ) ≤ s ^ (0.9995 : ℝ))
    (hTlog_le : Real.log 2 + (T_max : ℝ) * Real.log ((2 * M_rad + 1 : ℕ) : ℝ) ≤
      (Real.log s) ^ 3) :
    ∀ k : ℕ, k ≤ T_max →
      ∃ (Sk Qk : Finset H) (rk : ℕ),
        Sk ⊆ A ∧ F ⊆ Qk ∧ 2 * r ≤ rk ∧
        A ⊆ ((V + V) ∪ Sk) + ballOn Qk rk ∧
        Sk.card ≤ U.card ∧
        (Qk \ F).card ≤ k * M_mark ∧
        rk ≤ (2 * M_rad + 1) ^ k * (2 * r) ∧
        ((Sk.card : ℝ) ≤ s ^ (0.9 : ℝ) ∨
          (Sk.card : ℝ) ≤ (7 / 8 : ℝ) ^ k * (S₀.card : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨S₀, F, 2 * r, hS₀A, Subset.rfl, le_rfl, hcov₀, hS₀_card, by simp, by simp,
      Or.inr (by simp)⟩
  | succ k ih =>
    intro hk
    obtain ⟨Sk, Qk, rk, hSkA, hFQk, h2rrk, hcovk, hSkU, hQkdiff, hrkle, hSsize⟩ :=
      ih (Nat.le_of_succ_le hk)
    by_cases hdone : (Sk.card : ℝ) ≤ s ^ (0.9 : ℝ)
    · exact ⟨Sk, Qk, rk, hSkA, hFQk, h2rrk, hcovk, hSkU,
        hQkdiff.trans (Nat.mul_le_mul_right M_mark (Nat.le_succ k)),
        hrkle.trans (Nat.mul_le_mul_right (2 * r)
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))),
        Or.inl hdone⟩
    push Not at hdone
    have hSk_decay : (Sk.card : ℝ) ≤ (7 / 8 : ℝ) ^ k * (S₀.card : ℝ) :=
      hSsize.resolve_left (not_le.mpr hdone)
    by_cases hiso_fail : ∃ Q_new : Finset H, Q_new.card ≤ M_mark ∧
        (1 / 4 : ℝ) * (Sk.card : ℝ) <
          ((Sk.filter fun x => ∃ y ∈ Sk, y ≠ x ∧
            x - y ∈ ballOn (Qk ∪ Q_new) (M_rad * rk)).card : ℝ)
    · obtain ⟨Q_new, hQnew_card, hpair⟩ := hiso_fail
      obtain ⟨Sk', hSk'Sk, _, hSkcov, hSk'card⟩ :=
        shrink_separated_cover Sk (Qk ∪ Q_new) (M_rad * rk) (1 / 4) hpair
      refine ⟨Sk', Qk ∪ Q_new, (2 * M_rad + 1) * rk, hSk'Sk.trans hSkA,
        hFQk.trans Finset.subset_union_left,
        h2rrk.trans (Nat.le_mul_of_pos_left rk (by omega)), ?_,
        (Finset.card_le_card hSk'Sk).trans hSkU, ?_, ?_, Or.inr ?_⟩
      · intro a ha
        obtain ⟨t, htVS, e, he, hta⟩ := Finset.mem_add.mp (hcovk ha)
        rcases Finset.mem_union.mp htVS with htVV | htSk
        · exact Finset.mem_add.mpr ⟨t, Finset.mem_union_left _ htVV, e,
            ballOn_mono Finset.subset_union_left
              (Nat.le_mul_of_pos_left rk (by omega)) he, hta⟩
        · obtain ⟨t', ht'Sk', htt'⟩ := hSkcov t htSk
          have hballOn_mem : e ∈ ballOn (Qk ∪ Q_new) rk :=
            ballOn_mono Finset.subset_union_left le_rfl he
          have hadd := add_mem_ballOn htt' hballOn_mem
          rw [show 2 * (M_rad * rk) + rk = (2 * M_rad + 1) * rk by ring] at hadd
          exact Finset.mem_add.mpr ⟨t', Finset.mem_union_right _ ht'Sk', (t - t') + e, hadd,
            by rw [← hta]; abel⟩
      · have hsub : (Qk ∪ Q_new) \ F ⊆ (Qk \ F) ∪ Q_new := fun x hx => by
          obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
          rcases Finset.mem_union.mp hx1 with hballOn_mem | hadd
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hballOn_mem, hx2⟩)
          · exact Finset.mem_union_right _ hadd
        calc ((Qk ∪ Q_new) \ F).card ≤ ((Qk \ F) ∪ Q_new).card := Finset.card_le_card hsub
          _ ≤ (Qk \ F).card + Q_new.card := Finset.card_union_le _ _
          _ ≤ k * M_mark + M_mark := Nat.add_le_add hQkdiff hQnew_card
          _ = (k + 1) * M_mark := by ring
      · rw [pow_succ', mul_assoc]; exact Nat.mul_le_mul_left _ hrkle
      · have hratio_eq : (1 - (1 / 4 : ℝ) / 2) = 7 / 8 := by norm_num
        rw [hratio_eq] at hSk'card
        calc (Sk'.card : ℝ) ≤ (7 / 8 : ℝ) * (Sk.card : ℝ) := hSk'card
          _ ≤ (7 / 8 : ℝ) * ((7 / 8 : ℝ) ^ k * (S₀.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hSk_decay (by norm_num)
          _ = (7 / 8 : ℝ) ^ (k + 1) * (S₀.card : ℝ) := by rw [pow_succ']; ring
    · push Not at hiso_fail
      have hQk_card : (Qk.card : ℝ) ≤ 2 * s * Real.exp (-15 * s0) := by
        have hsub : Qk ⊆ F ∪ (Qk \ F) := fun x hx => by
          by_cases hxF : x ∈ F
          · exact Finset.mem_union_left _ hxF
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxF⟩)
        have hu : (Qk.card : ℝ) ≤ (F.card : ℝ) + ((Qk \ F).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hkM : ((Qk \ F).card : ℝ) ≤ (T_max : ℝ) * (M_mark : ℝ) := by
          exact_mod_cast hQkdiff.trans (Nat.mul_le_mul_right M_mark (Nat.le_of_succ_le hk))
        linarith only [hu, hF, hkM, hTM_le, hs_small_exp]
      have hlog_rk : Real.log (rk : ℝ) ≤ Real.log (r : ℝ) + (Real.log s) ^ 3 := by
        have hrk_le' : (rk : ℝ) ≤ ((2 * M_rad + 1 : ℕ) : ℝ) ^ k * (2 * (r : ℝ)) := by
          exact_mod_cast hrkle
        have hpm : (0 : ℝ) < ((2 * M_rad + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        have hpr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog' := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hrk_le'
        rw [Real.log_mul (pow_pos hpm k).ne' (mul_pos (by norm_num) hpr).ne', Real.log_pow,
          Real.log_mul (by norm_num) hpr.ne'] at hlog'
        have hkT : (k : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast Nat.le_of_succ_le hk
        have h1m : (1 : ℝ) ≤ ((2 * M_rad + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ 2 * M_rad + 1 by omega)
        have hlog := mul_le_mul_of_nonneg_right hkT (Real.log_nonneg h1m)
        linarith only [hlog', hlog, hTlog_le]
      have hVS_card_r : ((V ∪ Sk).card : ℝ) ≤ s ^ (1.0006 : ℝ) := by
        have hcardV_le : (V ∪ Sk).card ≤ V.card + U.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left hSkU _)
        exact (by exact_mod_cast hcardV_le : ((V ∪ Sk).card : ℝ) ≤
          (V.card : ℝ) + (U.card : ℝ)).trans
          hVU
      obtain ⟨Sk', Q_new, r_next, hSk'Sk, hQnew, hrk_le, hr_step, hcov_next, hSk'_card⟩ :=
        absorb_isolated h0V hSkA (by omega) hunif hcovk hs_ge1 hls_big hMrad hMmark
          hVS_card_r hdone
          (single_absorb_noBox hA (by omega) hs_ge1 hs_sq hu_1 hu5 hs0_eq hs0_big hs_le_logP
            hQk_card hlr hlog_rk)
          hiso_fail
      refine ⟨Sk', Qk ∪ Q_new, r_next, hSk'Sk.trans hSkA,
        hFQk.trans Finset.subset_union_left, h2rrk.trans hrk_le, hcov_next,
        (Finset.card_le_card hSk'Sk).trans hSkU, ?_, ?_, Or.inr ?_⟩
      · have hsub : (Qk ∪ Q_new) \ F ⊆ (Qk \ F) ∪ Q_new := fun x hx => by
          obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
          rcases Finset.mem_union.mp hx1 with hballOn_mem | hadd
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hballOn_mem, hx2⟩)
          · exact Finset.mem_union_right _ hadd
        calc ((Qk ∪ Q_new) \ F).card ≤ ((Qk \ F) ∪ Q_new).card := Finset.card_le_card hsub
          _ ≤ (Qk \ F).card + Q_new.card := Finset.card_union_le _ _
          _ ≤ k * M_mark + M_mark := Nat.add_le_add hQkdiff hQnew
          _ = (k + 1) * M_mark := by ring
      · rw [pow_succ', mul_assoc]
        exact hr_step.trans (Nat.mul_le_mul_left _ hrkle)
      · calc (Sk'.card : ℝ) ≤ (7 / 8 : ℝ) * (Sk.card : ℝ) := hSk'_card
          _ ≤ (7 / 8 : ℝ) * ((7 / 8 : ℝ) ^ k * (S₀.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hSk_decay (by norm_num)
          _ = (7 / 8 : ℝ) ^ (k + 1) * (S₀.card : ℝ) := by rw [pow_succ']; ring

/-- Proposition 3.1 (`single_letter_absorption_logP`): finitary single-letter absorption under
the weaker size hypothesis `|A| ≤ (log P) ^ 2`. -/
theorem single_letter_absorption_logP :
    ∀ᶠ P : ℕ in atTop, ∀ (H : Type) [AddCommGroup H] [Finite H] [DecidableEq H],
      1 < Nat.card H → P = (Nat.card H).minFac →
      ∀ A : Finset H, A.Nonempty → Uniform A 3 2 →
        (A.card : ℝ) ≤ (Real.log P) ^ 2 →
        let s : ℝ := Real.sqrt A.card
        let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        ∀ (V U F : Finset H) (r : ℕ),
          1 ≤ r →
          0 ∈ V →
          A ⊆ ((V + V) ∪ U) + ballOn F r →
          (V.card : ℝ) + (U.card : ℝ) ≤ s ^ (1.0006 : ℝ) →
          (F.card : ℝ) ≤ s * Real.exp (-15 * s0) →
          Real.log (r : ℝ) ≤ Real.exp (3.3 * s0) →
          ∃ (V_add F' : Finset H) (r' : ℕ),
            1 ≤ r' ∧
            F ⊆ F' ∧
            r ≤ r' ∧
            A ⊆ (V ∪ V_add) + (V ∪ V_add) + ballOn F' r' ∧
            (V_add.card : ℝ) ≤ s ^ (0.9 : ℝ) ∧
            ((F' \ F).card : ℝ) ≤ s ^ (0.9995 : ℝ) ∧
            Real.log (r' : ℝ) ≤ Real.log (r : ℝ) + (Real.log s) ^ 3 := by
  let U₀ : ℝ := 10 ^ 12
  let S_min : ℕ := Nat.ceil (Real.exp (U₀ ^ 5)) + 10
  have hcard_ev := card_atTop_of_uniform_three (S_min ^ 2 + 1)
  filter_upwards [hcard_ev, Filter.eventually_ge_atTop 100] with P hPcard hP100
  intro H _ _ _ hH1 hP A hA hunif hA_le
  classical
  dsimp only
  let s : ℝ := Real.sqrt A.card
  let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  intro V U F r hr h0V hcov hVU hF hlr
  have hA_big : S_min ^ 2 + 1 ≤ A.card := hPcard H hH1 hP A hA hunif
  have hs_exp : Real.exp (U₀ ^ 5) ≤ s := by
    have hexpU₀_le : Real.exp (U₀ ^ 5) ≤ (S_min : ℝ) := by
      have hc := Nat.le_ceil (Real.exp (U₀ ^ 5)); dsimp only [S_min]; push_cast; linarith
    have hS_le : (S_min : ℝ) ≤ s := by
      dsimp only [s]; rw [Real.le_sqrt (by positivity) (by positivity)]
      exact_mod_cast (show S_min ^ 2 ≤ A.card by omega)
    exact hexpU₀_le.trans hS_le
  have hs_pos : 0 < s := (Real.exp_pos _).trans_le hs_exp
  have hs_ge1 : 1 ≤ s := (Real.one_le_exp (by positivity)).trans hs_exp
  have hlogs_ge : U₀ ^ 5 ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs_exp; rwa [Real.log_exp] at this
  have hls_big : (10 : ℝ) ^ 60 ≤ Real.log s := by
    have : U₀ ^ 5 = (10 : ℝ) ^ 60 := by dsimp only [U₀]; norm_num
    linarith
  have hlogs_1 : 1 ≤ Real.log s := by linarith
  obtain ⟨hu_1, hu5, hu3⟩ := rpow_fifth_id hlogs_1
  let u : ℝ := (Real.log s) ^ ((1 : ℝ) / 5)
  have hu_ge : U₀ ≤ u := by
    have hpow : U₀ ^ 5 ≤ u ^ 5 := by rw [hu5]; exact hlogs_ge
    exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by linarith) hpow
  have hs0_eq : s0 = u ^ 3 := hu3.symm
  have hs0_big : (10 : ℝ) ^ 36 ≤ s0 := by
    rw [hs0_eq]
    have hU₀_le : U₀ ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hu_ge 3
    have hpow_eq : (10 : ℝ) ^ 36 = U₀ ^ 3 := by dsimp only [U₀]; norm_num
    linarith
  have hs_sq : (A.card : ℝ) = s ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  have hs_le_logP : s ≤ Real.log ((Nat.card H).minFac : ℝ) := by
    rw [← hP]
    have hlogP_nn : 0 ≤ Real.log (P : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
    dsimp only [s]; rw [Real.sqrt_le_left hlogP_nn]; exact hA_le
  -- Replace occupied elements of `U` by actual points `S₀ ⊆ A`, doubling the radius.
  let U_occ := U.filter fun u_el => ∃ a ∈ A, a - u_el ∈ ballOn F r
  have hU_ex : ∀ u_el : ↥U_occ, ∃ a ∈ A, a - u_el.val ∈ ballOn F r :=
    fun u_el => (Finset.mem_filter.mp u_el.prop).2
  choose act hactA hactB using hU_ex
  let S₀ : Finset H := Finset.univ.image act
  have hS₀A : S₀ ⊆ A := fun a ha => by
    obtain ⟨u_el, _, rfl⟩ := Finset.mem_image.mp ha; exact hactA u_el
  have hS₀_card : S₀.card ≤ U.card := by
    calc S₀.card ≤ (Finset.univ : Finset ↥U_occ).card := Finset.card_image_le
      _ = U_occ.card := by simp
      _ ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hcov₀ : A ⊆ ((V + V) ∪ S₀) + ballOn F (2 * r) := by
    intro a ha
    obtain ⟨t, htVU, e, he, hte⟩ := Finset.mem_add.mp (hcov ha)
    rcases Finset.mem_union.mp htVU with htVV | htU
    · exact Finset.mem_add.mpr ⟨t, Finset.mem_union_left _ htVV, e,
        ballOn_mono Subset.rfl (by omega) he, hte⟩
    · have ht_occ : t ∈ U_occ :=
        Finset.mem_filter.mpr ⟨htU, a, ha, by rw [← hte, add_sub_cancel_left]; exact he⟩
      let pt := act ⟨t, ht_occ⟩
      have hptS₀ : pt ∈ S₀ := Finset.mem_image_of_mem act (Finset.mem_univ _)
      have hdiff : a - pt ∈ ballOn F (2 * r) := by
        have hballOn_mem : a - t ∈ ballOn F r := by rw [← hte, add_sub_cancel_left]; exact he
        have hsub := sub_mem_ballOn hballOn_mem (hactB ⟨t, ht_occ⟩)
        rw [show a - t - (pt - t) = a - pt by abel, ← two_mul] at hsub
        exact hsub
      exact Finset.mem_add.mpr ⟨pt, Finset.mem_union_right _ hptS₀, a - pt, hdiff, by abel⟩
  -- Loop parameters.
  let M_rad : ℕ := 10 ^ 4 * (A.card + 1)
  let M_mark : ℕ := Nat.floor (s ^ (0.9988 : ℝ))
  let T_max : ℕ := Nat.ceil (20 * Real.log s)
  have hT_le : (T_max : ℝ) ≤ 21 * Real.log s := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 20 * Real.log s by positivity); linarith
  have hs_small_exp : s ^ (0.9995 : ℝ) ≤ s * Real.exp (-15 * s0) := by
    rw [show s ^ (0.9995 : ℝ) = s * Real.exp (-(0.0005 * Real.log s)) by
      rw [Real.rpow_def_of_pos hs_pos, show Real.log s * 0.9995 =
        Real.log s + -(0.0005 * Real.log s) by ring, Real.exp_add, Real.exp_log hs_pos]]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hs_pos.le
    rw [hs0_eq, ← hu5]
    have hu2 : (10 : ℝ) ^ 24 ≤ u ^ 2 := by
      have hexpU₀_le := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ U₀) hu_ge 2
      have hpow_eq : (10 : ℝ) ^ 24 = U₀ ^ 2 := by dsimp only [U₀]; norm_num
      linarith
    have hu3_nn : 0 ≤ u ^ 3 := pow_nonneg (by linarith) 3
    nlinarith
  have hTM_le : (T_max : ℝ) * (M_mark : ℝ) ≤ s ^ (0.9995 : ℝ) := by
    have hMle : (M_mark : ℝ) ≤ s ^ (0.9988 : ℝ) :=
      Nat.floor_le (Real.rpow_pos_of_pos hs_pos _).le
    have hT_rpow : (T_max : ℝ) ≤ s ^ (0.0007 : ℝ) := by
      have hlog := log_le_rpow_of_big hs_pos hls_big (α := 0.0007) (by norm_num)
      have hls_le_sq : Real.log s ≤ (Real.log s) ^ 2 := by nlinarith [hlogs_1]
      linarith
    calc (T_max : ℝ) * (M_mark : ℝ)
        ≤ s ^ (0.0007 : ℝ) * s ^ (0.9988 : ℝ) :=
          mul_le_mul hT_rpow hMle (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hs_pos _).le
      _ = s ^ ((0.0007 : ℝ) + 0.9988) := (Real.rpow_add hs_pos _ _).symm
      _ = s ^ (0.9995 : ℝ) := by norm_num
  have hMrad_log : Real.log ((2 * M_rad + 1 : ℕ) : ℝ) ≤ 4 * Real.log s := by
    have hM_le : ((2 * M_rad + 1 : ℕ) : ℝ) ≤ s ^ 4 := by
      have hlogs_le : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
      have hs_big : (10 : ℝ) ^ 6 ≤ s := by
        have : (10 : ℝ) ^ 6 ≤ (10 : ℝ) ^ 60 := by norm_num
        linarith
      have hs2_big : (10 : ℝ) ^ 12 ≤ s ^ 2 := by nlinarith [hs_big]
      have hM_eq : ((2 * M_rad + 1 : ℕ) : ℝ) = 20000 * s ^ 2 + 20001 := by
        dsimp only [M_rad]; push_cast; rw [hs_sq]; ring
      rw [hM_eq]
      nlinarith [hs2_big]
    have hpos_m : (0 : ℝ) < ((2 * M_rad + 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.succ_pos _)
    have hlog := Real.log_le_log hpos_m hM_le
    rw [Real.log_pow] at hlog; exact hlog
  have hTlog_le : Real.log 2 + (T_max : ℝ) * Real.log ((2 * M_rad + 1 : ℕ) : ℝ) ≤
      (Real.log s) ^ 3 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hMlog_nn : 0 ≤ Real.log ((2 * M_rad + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M_rad + 1 by omega))
    have hmul : (T_max : ℝ) * Real.log ((2 * M_rad + 1 : ℕ) : ℝ) ≤ 84 * (Real.log s) ^ 2 :=
        by
      calc (T_max : ℝ) * Real.log ((2 * M_rad + 1 : ℕ) : ℝ)
          ≤ (21 * Real.log s) * (4 * Real.log s) :=
            mul_le_mul hT_le hMrad_log hMlog_nn (by linarith)
        _ = 84 * (Real.log s) ^ 2 := by ring
    have hconst_le : (100 : ℝ) ≤ Real.log s := by
      have : (100 : ℝ) ≤ (10 : ℝ) ^ 60 := by norm_num
      linarith
    nlinarith [hlog2, hmul, hconst_le, sq_nonneg (Real.log s)]
  -- Run the extracted induction loop to `k = T_max`.
  obtain ⟨S_fin, Q_fin, r_fin, _, hFQ, h2rr, hcov_fin, _, hQdiff, hr_fin, hS_fin⟩ :=
    single_absorb_loop hA hunif hr h0V hS₀A hS₀_card hcov₀ hVU hF hlr hs_ge1 hs_sq hls_big
      hu_1 hu5 hs0_eq hs0_big hs_le_logP rfl rfl hs_small_exp hTM_le hTlog_le T_max le_rfl
  have hS_card : (S_fin.card : ℝ) ≤ s ^ (0.9 : ℝ) := by
    rcases hS_fin with hexpU₀_le | hS_le
    · exact hexpU₀_le
    · have h78_exp : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 8 : ℝ)); linarith only [this]
      have hTge : 20 * Real.log s ≤ (T_max : ℝ) := Nat.le_ceil _
      have hpow_le : (7 / 8 : ℝ) ^ T_max ≤ Real.exp (-(2.5 * Real.log s)) := by
        calc (7 / 8 : ℝ) ^ T_max
            ≤ (Real.exp (-(1 / 8 : ℝ))) ^ T_max :=
              pow_le_pow_left₀ (by norm_num) h78_exp T_max
          _ = Real.exp (-((T_max : ℝ) / 8)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(2.5 * Real.log s)) := Real.exp_le_exp.mpr (by linarith only [hTge])
      have hS₀_le : (S₀.card : ℝ) ≤ s ^ (1.0006 : ℝ) := by
        have hcardS₀_le : (S₀.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hS₀_card
        have hVnn : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
        linarith only [hcardS₀_le, hVU, hVnn]
      have hexp_s : Real.exp (-(2.5 * Real.log s)) * s ^ (1.0006 : ℝ) ≤ 1 := by
        rw [Real.rpow_def_of_pos hs_pos, ← Real.exp_add]
        have hls_nn : 0 ≤ Real.log s := Real.log_nonneg hs_ge1
        have hneg : -(2.5 * Real.log s) + Real.log s * 1.0006 ≤ 0 := by linarith only [hls_nn]
        exact (Real.exp_le_exp.mpr hneg).trans_eq Real.exp_zero
      have h1_le : (1 : ℝ) ≤ s ^ (0.9 : ℝ) := Real.one_le_rpow hs_ge1 (by norm_num)
      calc (S_fin.card : ℝ) ≤ (7 / 8 : ℝ) ^ T_max * (S₀.card : ℝ) := hS_le
        _ ≤ Real.exp (-(2.5 * Real.log s)) * s ^ (1.0006 : ℝ) :=
            mul_le_mul hpow_le hS₀_le (Nat.cast_nonneg _) (Real.exp_pos _).le
        _ ≤ 1 := hexp_s
        _ ≤ s ^ (0.9 : ℝ) := h1_le
  refine ⟨S_fin, Q_fin, r_fin, by omega, hFQ, by omega, ?_, hS_card, ?_, ?_⟩
  · intro a ha
    obtain ⟨t, htVS, e, he, hta⟩ := Finset.mem_add.mp (hcov_fin ha)
    refine Finset.mem_add.mpr ⟨t, ?_, e, he, hta⟩
    rcases Finset.mem_union.mp htVS with htVV | htS
    · exact Finset.add_subset_add Finset.subset_union_left Finset.subset_union_left htVV
    · exact Finset.mem_add.mpr ⟨0, Finset.mem_union_left _ h0V, t,
        Finset.mem_union_right _ htS, by simp⟩
  · exact (by exact_mod_cast hQdiff : ((Q_fin \ F).card : ℝ) ≤
      (T_max : ℝ) * (M_mark : ℝ)).trans hTM_le
  · have hr_le : (r_fin : ℝ) ≤ ((2 * M_rad + 1 : ℕ) : ℝ) ^ T_max * (2 * (r : ℝ)) := by
      exact_mod_cast hr_fin
    have hpm : (0 : ℝ) < ((2 * M_rad + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hpr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hr_le
    rw [Real.log_mul (pow_pos hpm T_max).ne' (mul_pos (by norm_num) hpr).ne', Real.log_pow,
      Real.log_mul (by norm_num) hpr.ne'] at hlog
    linarith only [hlog, hTlog_le]

/-- Single-letter absorption for all sufficiently large scales. -/
theorem single_letter_absorption :
    ∀ᶠ P : ℕ in atTop, ∀ (H : Type) [AddCommGroup H] [Finite H] [DecidableEq H],
      1 < Nat.card H → P = (Nat.card H).minFac →
      ∀ A : Finset H, A.Nonempty → Uniform A 3 2 →
        (A.card : ℝ) ≤ (Real.log P / Real.log 5) ^ 2 →
        let s : ℝ := Real.sqrt A.card
        let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        ∀ (V U F : Finset H) (r : ℕ),
          1 ≤ r →
          0 ∈ V →
          A ⊆ ((V + V) ∪ U) + ballOn F r →
          (V.card : ℝ) + (U.card : ℝ) ≤ s ^ (1.0006 : ℝ) →
          (F.card : ℝ) ≤ s * Real.exp (-15 * s0) →
          Real.log (r : ℝ) ≤ Real.exp (3.3 * s0) →
          ∃ (V_add F' : Finset H) (r' : ℕ),
            1 ≤ r' ∧
            F ⊆ F' ∧
            r ≤ r' ∧
            A ⊆ (V ∪ V_add) + (V ∪ V_add) + ballOn F' r' ∧
            (V_add.card : ℝ) ≤ s ^ (0.9 : ℝ) ∧
            ((F' \ F).card : ℝ) ≤ s ^ (0.9995 : ℝ) ∧
            Real.log (r' : ℝ) ≤ Real.log (r : ℝ) + (Real.log s) ^ 3 := by
  filter_upwards [single_letter_absorption_logP, Filter.eventually_ge_atTop 2] with P hP hP2
  intro H _ _ _ hH1 hPeq A hA hunif hA_le
  have hlog5 : (1 : ℝ) ≤ Real.log 5 :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) (by norm_num))
  have hlogP_nn : 0 ≤ Real.log (P : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
  have hA_logP : (A.card : ℝ) ≤ (Real.log (P : ℝ)) ^ 2 := by
    have hdiv : Real.log (P : ℝ) / Real.log 5 ≤ Real.log (P : ℝ) := div_le_self hlogP_nn hlog5
    exact hA_le.trans (pow_le_pow_left₀ (by positivity) hdiv 2)
  exact hP H hH1 hPeq A hA hunif hA_logP

end TripleSums
