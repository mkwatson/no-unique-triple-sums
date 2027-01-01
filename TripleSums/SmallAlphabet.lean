/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.ErrorParameters

/-!
We prove the lower bound for the smaller linear alphabets and reduce the remaining range to
separated covers. (Section 8 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

noncomputable section

/-- Convert a `Cost2` bound on `cleanE st` and `st.suite.P₃` into a two-pool
signed-ball membership on `(st.D₀, st.S₁ ∪ st.suite.P₃)`. -/
private lemma cost2_cleanE_subset {G : Type} [AddCommGroup G] [DecidableEq G] [Finite G]
    {A : Finset G} {d V_max d_ss tau_pair tau_weak L : ℕ}
    (st : CleanState G A d V_max d_ss tau_pair tau_weak) {z : G}
    (hz : Cost2 (cleanE st) st.suite.P₃ L z) :
    z ∈ signedBall (L * st.R₀) st.D₀ +
      signedBall (L * (st.R₁ + 1)) (st.S₁ ∪ st.suite.P₃) := by
  obtain ⟨e, he, p, hp, rfl⟩ := mem_add.mp hz
  rw [nsmul_twoPoolBall] at he
  obtain ⟨e₀, he₀, e₁, he₁, rfl⟩ := mem_add.mp he
  rw [show e₀ + e₁ + p = e₀ + (e₁ + p) by abel]
  refine add_mem_add he₀ ?_
  have he₁' : e₁ ∈ signedBall (L * st.R₁) (st.S₁ ∪ st.suite.P₃) :=
    signedBall_subset_signedBall subset_union_left he₁
  have hp' : p ∈ signedBall L (st.S₁ ∪ st.suite.P₃) :=
    signedBall_subset_signedBall subset_union_right hp
  have hs := signedBall_add_mem he₁' hp'
  rwa [show L * st.R₁ + L = L * (st.R₁ + 1) by ring] at hs

/-- The separated cover forces the alphabet constant above `√2 log 5 / log 3`. -/
private lemma alphabet_bound_of_stabilized_exits {C ε γ_out : ℝ}
    (hC : 0 < C) (hγout : 0 < γ_out)
    (p : TwoPoolParameters C ε γ_out)
    {G : Type} [AddCommGroup G] [DecidableEq G] [Finite G]
    {A D₀ S₁ : Finset G} {R₀ R₁ V_max d_ss tau_pair tau_weak U_stop : ℕ}
    (st : CleanState G A p.d V_max d_ss tau_pair tau_weak)
    (ex : StabilizedExits st)
    (hAne : A.Nonempty) (hU32 : Uniform A 3 2) (hP_den : 6 ^ p.d < (Nat.card G).minFac)
    {s : ℝ} (hs_eq : s = Real.sqrt (A.card : ℝ)) (hs_sq : s ^ 2 = (A.card : ℝ))
    (hs_ge : p.sMaster ≤ s)
    (hP_lb : (Real.sqrt 2 * Real.log 5 + 2 * p.ηGap) * s < Real.log ((Nat.card G).minFac : ℝ))
    (hD₀_init : (D₀.card : ℝ) ≤ 2 * s * Real.exp (-9 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hR₀_init : Real.log (2 + (R₀ : ℝ)) ≤ 2 * Real.exp (4 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hS₁_init : (S₁.card : ℝ) ≤ 2 * s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 4))
    (hR₁_init : Real.log (2 + (R₁ : ℝ)) ≤ 2 * Real.exp (((Real.log s) ^ ((1 :
      ℝ) / 4)) / 8))
    (hVmax_r : (V_max : ℝ) ≤ (C + 2) * s)
    (hV_fl : (V_max : ℝ) ≤ C * s + 2)
    (h2m_le : ((2 * (7 * d_ss ^ 7) + 1 : ℕ) : ℝ) ≤ 2000 * s ^ (7 / 500 : ℝ))
    (hMexc_le : (((2 * (7 * d_ss ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ p.kExc * s ^ (21 / 250 : ℝ))
    (hDmiss_le : ((34 * (2 * (7 * d_ss ^ 7) + 1) ^ 6 + 7 : ℕ) : ℝ) ≤
      p.kDmiss * s ^ (21 / 250 : ℝ))
    (htau_pair_le : (tau_pair : ℝ) ≤ s / (p.d : ℝ))
    (htau_lt : (2 * (7 * d_ss ^ 7) + 1) ^ 6 < tau_weak)
    (hUstop_ge : (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) ≤ (U_stop : ℝ))
    (hUstop_le : (U_stop : ℝ) ≤ s ^ (1 / 2 : ℝ))
    (hd₀_r : (st.D₀.card : ℝ) ≤ p.K₀ * (D₀.card : ℝ))
    (hd₁_r : ((st.S₁ ∪ st.suite.P₃).card : ℝ) ≤
      p.K₀ * (S₁.card : ℝ) + p.K₁ * s ^ (999 / 1000 : ℝ))
    (hR0_st : (st.R₀ : ℝ) ≤ (R₀ : ℝ) * s ^ ((p.rMax : ℝ) * p.lossInc))
    (hR1_st : ((st.R₁ + 1 : ℕ) : ℝ) ≤ 2 * ((R₁ : ℝ) + 5) *
      s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) :
    HasSeparatedCover G C γ_out (6 ^ p.d) (2 * 42 ^ p.d) A ∧
      Real.sqrt 2 * Real.log 5 / Real.log 3 < C := by
  classical
  have hs4 : 4 ≤ s := p.hSmaster_ge4.trans hs_ge
  have hs0 : 0 < s := by linarith only [hs4]
  have hs1 : 1 ≤ s := by linarith only [hs4]
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hc1_bound :
      100 * (C + 3) + 4 * Real.log 3 / p.ηGap + 20 * (p.d : ℝ) + 4 * p.kDmiss ≤ s := by
    have h := p.hSc1_le s hs_ge
    rwa [Real.rpow_zero, Real.rpow_one, mul_one, one_mul] at h
  have hmul_bound : p.kMul * s ≤ s ^ 2 := by
    have h := p.hSmul_le s hs_ge
    rwa [Real.rpow_one, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_mul] at h
  let D₁ := st.S₁ ∪ st.suite.P₃
  let m_ss := 7 * d_ss ^ 7
  let M_exc := (2 * m_ss + 1) ^ 6
  let D_miss := 34 * M_exc + 7
  let hm_h : ℕ := Nat.ceil (3 * s)
  have hm_ge : 3 * s ≤ (hm_h : ℝ) := Nat.le_ceil (3 * s)
  have hm_pos : 0 < hm_h := by
    have : (0 : ℝ) < (hm_h : ℝ) := by linarith only [hm_ge, hs0]
    exact_mod_cast this
  have hm_le : (hm_h : ℝ) ≤ 3 * s + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hlog_mh : Real.log ((2 * hm_h + 1 : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * s := by
    have hhm_le : ((2 * hm_h + 1 : ℕ) : ℝ) ≤ 10 * s := by
      push_cast; linarith only [hm_le, hs4]
    have hlogs_le : Real.log (10 * s) ≤ 20 * s ^ (1 / 2 : ℝ) := by
      have h := log_le_rpow_div (a := 1 / 2) (by norm_num)
        (by linarith only [hs4] : (1 : ℝ) ≤ 10 * s)
      have hSqrtScale : (10 * s) ^ (1 / 2 : ℝ) ≤ 10 * s ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hs0.le]
        have hSqrtScale' : (10 : ℝ) ^ (1 / 2 : ℝ) ≤ 10 := by
          rw [← Real.sqrt_eq_rpow]
          exact (Real.sqrt_le_sqrt (by norm_num : (10 : ℝ) ≤ 100)).trans_eq
            (by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
        exact mul_le_mul_of_nonneg_right hSqrtScale' (Real.rpow_nonneg hs0.le _)
      linarith only [h, hSqrtScale]
    have hSlogmSpec := p.hSlogm_le s hs_ge
    rw [Real.rpow_one] at hSlogmSpec
    exact (Real.log_le_log (by positivity) hhm_le).trans (hlogs_le.trans hSlogmSpec)
  have ht_le : ((4 * (3 * hm_h) + 6 * st.V.card : ℕ) : ℝ) ≤ p.kT * s := by
    have hV_r : (st.V.card : ℝ) ≤ (C + 2) * s := (Nat.cast_le.mpr st.hV_le).trans hVmax_r
    rw [p.hKt_eq]; push_cast; nlinarith only [hm_le, hV_r, hs4]
  have herr_bound : ∀ n : ℕ, n ≤ 3 * hm_h →
      let t := 4 * n + 6 * st.V.card
      (st.D₀.card : ℝ) * (Real.log (2 * ((t * 7 ^ p.d * (2 * r3 6) *
        st.R₀ : ℕ) : ℝ) + 1) +
        Real.log (2 * ((n * st.R₀ : ℕ) : ℝ) + 1)) +
      (D₁.card : ℝ) *
        (Real.log (2 * ((t * 7 ^ p.d * (2 * r3 6) * (st.R₁ + 1) : ℕ) : ℝ) + 1) +
          Real.log (2 * ((n * st.R₁ : ℕ) : ℝ) + 1)) ≤ p.ηGap / 4 * s := by
    intro n hn t
    have ht_n : (t : ℝ) ≤ p.kT * s :=
      (Nat.cast_le.mpr (by dsimp only [t]; omega : t ≤ 4 * (3 * hm_h) +
        6 * st.V.card)).trans ht_le
    have hfacA : ((t * 7 ^ p.d * (2 * r3 6) : ℕ) : ℝ) ≤ s ^ (2 : ℝ) := by
      have hr3 : r3 6 = 171 := (r_chain_mono 6).2.2.2.2.2.2
      have ht_le' : ((t * 7 ^ p.d * (2 * r3 6) : ℕ) : ℝ) ≤ (500 * p.kT *
        (7 : ℝ) ^ p.d) * s := by
        rw [hr3]; push_cast
        have hp_nn : (0 : ℝ) ≤ (7 : ℝ) ^ p.d := by positivity
        nlinarith only [ht_n, hp_nn]
      have hp_le : 500 * p.kT * (7 : ℝ) ^ p.d ≤ p.kMul := by
        rw [p.hKmul_eq]
        have hposC : 0 ≤ 2000 * (C + 3) := by positivity
        exact (by linarith only [hposC] :
          500 * p.kT * (7 : ℝ) ^ p.d ≤ 500 * p.kT * (7 : ℝ) ^ p.d + 2000 * (C + 3)).trans
          (le_max_left _ _)
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      nlinarith only [ht_le', hp_le, hmul_bound, hs0]
    have hn_le : (n : ℝ) ≤ s ^ (2 : ℝ) := by
      have hn_le' : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by dsimp only [t]; omega :
        n ≤ t)
      have ht_le' : (t : ℝ) ≤ ((t * 7 ^ p.d * (2 * r3 6) : ℕ) : ℝ) := by
        have hr3 : r3 6 = 171 := (r_chain_mono 6).2.2.2.2.2.2
        have hp_one : 1 ≤ 7 ^ p.d := Nat.one_le_pow p.d 7 (by decide)
        exact_mod_cast (by rw [hr3]; nlinarith only [hp_one] : t ≤ t * 7 ^ p.d * (2 * r3 6))
      exact hn_le'.trans (ht_le'.trans hfacA)
    have h2s : (2 : ℝ) ≤ s ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith only [hs4]
    have hexp0 : (p.rMax : ℝ) * p.lossInc + 2 ≤ p.E₀ := by
      rw [p.hE₀_eq]; linarith only [p.hEstep_ge1]
    have hexp1 : (p.rMax : ℝ) * (p.lossInc + 1) + 4 ≤ p.E₁ := by
      rw [p.hE₁_eq, add_mul, one_mul]; linarith only [p.hEstep_ge1]
    have hR0_le : (R₀ : ℝ) ≤ (R₀ : ℝ) + 2 := by linarith only []
    have hA_l0 : ((t * 7 ^ p.d * (2 * r3 6) * st.R₀ : ℕ) : ℝ) ≤
      ((R₀ : ℝ) + 2) * s ^ p.E₀ := by
      rw [Nat.cast_mul]
      calc ((t * 7 ^ p.d * (2 * r3 6) : ℕ) : ℝ) * (st.R₀ : ℝ)
          ≤ s ^ (2 : ℝ) * ((R₀ : ℝ) * s ^ ((p.rMax : ℝ) * p.lossInc)) :=
            mul_le_mul hfacA hR0_st (Nat.cast_nonneg _) (by positivity)
        _ = (R₀ : ℝ) * s ^ ((p.rMax : ℝ) * p.lossInc + 2) := by
            rw [mul_left_comm, ← Real.rpow_add hs0]; ring_nf
        _ ≤ ((R₀ : ℝ) + 2) * s ^ p.E₀ :=
            mul_le_mul hR0_le (Real.rpow_le_rpow_of_exponent_le hs1 hexp0)
              (by positivity) (by positivity)
    have hA_l1 : ((t * 7 ^ p.d * (2 * r3 6) * (st.R₁ + 1) : ℕ) : ℝ) ≤
        ((R₁ : ℝ) + 5) * s ^ p.E₁ := by
      rw [Nat.cast_mul]
      calc ((t * 7 ^ p.d * (2 * r3 6) : ℕ) : ℝ) * ((st.R₁ + 1 : ℕ) : ℝ)
          ≤ s ^ (2 : ℝ) * (2 * ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) :=
            mul_le_mul hfacA hR1_st (Nat.cast_nonneg _) (by positivity)
        _ ≤ s ^ (2 : ℝ) * (s ^ (2 : ℝ) * ((R₁ : ℝ) + 5) *
          s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h2s (by positivity)) (by positivity))
              (by positivity)
        _ = ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1) + 4) := by
            have : s ^ (2 : ℝ) * (s ^ (2 : ℝ) * ((R₁ : ℝ) + 5) *
                s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) =
                ((R₁ : ℝ) + 5) * (s ^ (2 : ℝ) * s ^ (2 : ℝ) *
                  s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) := by ring
            rw [this, ← Real.rpow_add hs0, ← Real.rpow_add hs0]; ring_nf
        _ ≤ ((R₁ : ℝ) + 5) * s ^ p.E₁ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs1 hexp1) (by positivity)
    have hB_l0 : ((n * st.R₀ : ℕ) : ℝ) ≤ ((R₀ : ℝ) + 2) * s ^ p.E₀ := by
      rw [Nat.cast_mul]
      calc (n : ℝ) * (st.R₀ : ℝ)
          ≤ s ^ (2 : ℝ) * ((R₀ : ℝ) * s ^ ((p.rMax : ℝ) * p.lossInc)) :=
            mul_le_mul hn_le hR0_st (Nat.cast_nonneg _) (by positivity)
        _ = (R₀ : ℝ) * s ^ ((p.rMax : ℝ) * p.lossInc + 2) := by
            rw [mul_left_comm, ← Real.rpow_add hs0]; ring_nf
        _ ≤ ((R₀ : ℝ) + 2) * s ^ p.E₀ :=
            mul_le_mul hR0_le (Real.rpow_le_rpow_of_exponent_le hs1 hexp0)
              (by positivity) (by positivity)
    have hB_l1 : ((n * st.R₁ : ℕ) : ℝ) ≤ ((R₁ : ℝ) + 5) * s ^ p.E₁ := by
      have hn_le' : ((n * st.R₁ : ℕ) : ℝ) ≤ ((n * (st.R₁ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left n (Nat.le_succ st.R₁)
      refine hn_le'.trans ?_
      rw [Nat.cast_mul]
      calc (n : ℝ) * ((st.R₁ + 1 : ℕ) : ℝ)
          ≤ s ^ (2 : ℝ) * (2 * ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) :=
            mul_le_mul hn_le hR1_st (Nat.cast_nonneg _) (by positivity)
        _ ≤ s ^ (2 : ℝ) * (s ^ (2 : ℝ) * ((R₁ : ℝ) + 5) *
          s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h2s (by positivity)) (by positivity))
              (by positivity)
        _ = ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1) + 4) := by
            have : s ^ (2 : ℝ) * (s ^ (2 : ℝ) * ((R₁ : ℝ) + 5) *
                s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) =
                ((R₁ : ℝ) + 5) * (s ^ (2 : ℝ) * s ^ (2 : ℝ) *
                  s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) := by ring
            rw [this, ← Real.rpow_add hs0, ← Real.rpow_add hs0]; ring_nf
        _ ≤ ((R₁ : ℝ) + 5) * s ^ p.E₁ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs1 hexp1) (by positivity)
    have hbudA := (p.hbud s hs_ge D₀.card S₁.card R₀ R₁ st.D₀.card D₁.card _ _
      hD₀_init hR₀_init hS₁_init hR₁_init hd₀_r hd₁_r hA_l0 hA_l1).1
    have hbudB := (p.hbud s hs_ge D₀.card S₁.card R₀ R₁ st.D₀.card D₁.card _ _
      hD₀_init hR₀_init hS₁_init hR₁_init hd₀_r hd₁_r hB_l0 hB_l1).1
    linarith only [hbudA, hbudB]
  have hrt_bd : (10 + p.kDmiss * (1 + 1 / p.ηDeg)) * s ^ (1 / 2 : ℝ) ≤ s / (p.d : ℝ) := by
    have h := p.hSrt_le s hs_ge
    rwa [Real.rpow_one, one_div_mul_eq_div] at h
  have hBU_le : ((st.pairSet ∪ st.weakSet).card : ℝ) ≤ 2 * (s / (p.d : ℝ)) + 1 := by
    have hcardst_le : (st.pairSet ∪ st.weakSet).card ≤ (tau_pair + 1) + tau_pair :=
      (card_union_le _ _).trans (Nat.add_le_add st.hB_card st.hU_card)
    have h1r : ((st.pairSet ∪ st.weakSet).card : ℝ) ≤ 2 * (tau_pair : ℝ) + 1 := by
      exact_mod_cast (by omega : (st.pairSet ∪ st.weakSet).card ≤ 2 * tau_pair + 1)
    linarith only [h1r, htau_pair_le]
  have hV_d : 2 * (st.V.card : ℝ) / (p.d : ℝ) ≤ 2 * (C + 2) * (s / (p.d : ℝ)) := by
    have hV_r : (st.V.card : ℝ) ≤ (C + 2) * s := (Nat.cast_le.mpr st.hV_le).trans hVmax_r
    have hd_pos_r : (0 : ℝ) < (p.d : ℝ) := Nat.cast_pos.mpr p.hd_pos
    rw [show 2 * (C + 2) * (s / (p.d : ℝ)) = 2 * ((C + 2) * s) / (p.d : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by linarith only [hV_r]) hd_pos_r.le
  have hdiv_d : (4 * C + 16) * (s / (p.d : ℝ)) ≤ p.γ * s := by
    have hdiv := (div_le_iff₀ p.hγ0).mp p.hd_ge
    have hd_pos_r : (0 : ℝ) < (p.d : ℝ) := Nat.cast_pos.mpr p.hd_pos
    rw [show (4 * C + 16) * (s / (p.d : ℝ)) = ((4 * C + 16) * s) / (p.d : ℝ) by ring,
      div_le_iff₀ hd_pos_r]
    nlinarith only [hdiv, hs0]
  have hKD_nn : 0 ≤ p.kDmiss := by rw [p.hKDmiss_eq, p.hKexc_eq]; positivity
  by_cases hfew : ex.B₄.card ≤ U_stop
  · -- separated (`|B₄| ≤ U_stop`): close immediately if `|st.V| * log 3 ≤ (√2 log 5 +
    -- η/2) s`,
    -- otherwise extract `HasSeparatedCover G C γ_out A ∧ √2 log 5 / log 3 < C`.
    let R_B : Finset G := st.pairSet ∪ st.weakSet ∪ ex.B₄
    have h0RB : (0 : G) ∈ R_B := mem_union_left _ (mem_union_left _ st.h0B)
    have hRB_sub : R_B ⊆ st.V := by
      have hU_V : st.weakSet ⊆ st.V :=
        st.hU_sub.trans (by rw [st.hY_eq]; exact sdiff_subset)
      have hB4_V : ex.B₄ ⊆ st.V := by
        rw [ex.hB4_def]
        exact (filter_subset _ _).trans
          (by rw [st.hY'_eq, st.hY_eq]; exact sdiff_subset.trans sdiff_subset)
      exact union_subset (union_subset st.hB_sub hU_V) hB4_V
    have hVRB_Y : st.V \ R_B ⊆ st.Y := fun x hx => by
      obtain ⟨hxV, hxR⟩ := mem_sdiff.mp hx
      rw [st.hY_eq]
      exact mem_sdiff.mpr ⟨hxV, fun hB => hxR (mem_union_left _ (mem_union_left _ hB))⟩
    have hRB_le : (R_B.card : ℝ) + 2 ≤ 3 * (s / (p.d : ℝ)) := by
      have hcardR_le : (R_B.card : ℝ) ≤ ((st.pairSet ∪ st.weakSet).card :
        ℝ) + (U_stop : ℝ) := by
        exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left hfew _)
      have hU_le : (U_stop : ℝ) + 3 ≤ (10 + p.kDmiss * (1 + 1 / p.ηDeg)) *
        s ^ (1 / 2 : ℝ) := by
        have hs12 : (1 : ℝ) ≤ s ^ (1 / 2 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
        have hnn : 0 ≤ p.kDmiss * (1 + 1 / p.ηDeg) := by have := p.hηdeg0; positivity
        nlinarith only [hUstop_le, hs12, hnn]
      linarith only [hcardR_le, hBU_le, hU_le, hrt_bd]
    by_cases hsubcrit : (st.V.card : ℝ) * Real.log 3 ≤
        (Real.sqrt 2 * Real.log 5 + p.ηGap / 2) * s
    · exfalso
      have hmoveB : ∀ x ∈ st.V \ R_B, ∃ y, y ≠ x ∧
          Links (fun _ => 3) st.V (cleanE st) st.suite.P₃ (2 * r3 6) x y := by
        intro x hx
        obtain ⟨hxV, hxR⟩ := mem_sdiff.mp hx
        have hxY' : x ∈ st.Y' := by
          rw [st.hY'_eq, st.hY_eq]
          exact mem_sdiff.mpr
            ⟨mem_sdiff.mpr ⟨hxV, fun h => hxR (mem_union_left _ (mem_union_left _ h))⟩,
             fun h => hxR (mem_union_left _ (mem_union_right _ h))⟩
        have hnotB4 : x ∉ ex.B₄ := fun h => hxR (mem_union_right _ h)
        have hnot3 : ¬ HasNo3Tuple st.V (cleanE st) st.suite.P₃ (2 * r3 6) x := fun h =>
          hnotB4 (by rw [ex.hB4_def]; exact mem_filter.mpr ⟨hxY', h⟩)
        exact links3_of_not_hasNo3Tuple (k := fun _ => 3) rfl hnot3
      have hsumB : ∑ _a ∈ st.V, Real.log ((3 : ℕ) : ℝ) ≤
          (Real.sqrt 2 * Real.log 5 + p.ηGap / 2) * s := by
        rw [sum_const, nsmul_eq_mul]; simpa using hsubcrit
      have hb_capB : 2 * (2 * (st.V.card : ℝ) / (p.d : ℝ) + ((R_B.card :
        ℝ) + 2)) ≤ p.γ * s := by
        have hsd_nn : 0 ≤ s / (p.d : ℝ) := by positivity
        linarith only [hRB_le, hV_d, hdiv_d, hsd_nn]
      exact clean_contradiction_from_radix_sum st hAne hU32 p.hd_pos hP_den h0RB hVRB_Y
        (fun _ => by decide) (fun _ => by decide) hmoveB hs4 p.hη0 p.hη_le p.hγ0
        hP_lb hsumB hb_capB p.hγ_ent hm_h hm_pos hm_ge hlog_mh ht_le herr_bound
    · push Not at hsubcrit
      have hV_le_Cs2 : (st.V.card : ℝ) ≤ C * s + 2 := (Nat.cast_le.mpr st.hV_le).trans hV_fl
      have hC_gt : Real.sqrt 2 * Real.log 5 / Real.log 3 < C := by
        have h2log3 : 2 * Real.log 3 ≤ (p.ηGap / 2) * s := by
          have hK_nn : 0 ≤ 100 * (C + 3) + 20 * (p.d : ℝ) + 4 * p.kDmiss := by positivity
          have hlogp_le : 4 * Real.log 3 / p.ηGap ≤ s := by linarith only [hc1_bound, hK_nn]
          have hdiv := (div_le_iff₀ p.hη0).mp hlogp_le
          linarith only [hdiv]
        have hmul_lt : Real.sqrt 2 * Real.log 5 * s < C * Real.log 3 * s := by
          nlinarith only [hsubcrit, hV_le_Cs2, h2log3, hlog3_pos]
        have hlt_Clog3 : Real.sqrt 2 * Real.log 5 < C * Real.log 3 := by
          nlinarith only [hmul_lt, hs0]
        rwa [div_lt_iff₀ hlog3_pos]
      refine ⟨?_, hC_gt⟩
      -- Produce `HasSeparatedCover G C γ_out (6 ^ p.d) (2 * 42 ^ p.d) A`.
      dsimp only [HasSeparatedCover]
      rw [← hs_eq]
      let L_r := 2 * r3 6
      have hr3_6 : r3 6 = 171 := (r_chain_mono 6).2.2.2.2.2.2
      have hL_ge1 : 1 ≤ L_r := by dsimp only [L_r]; omega
      have hL0_le : ((L_r * st.R₀ : ℕ) : ℝ) ≤ ((R₀ : ℝ) + 2) * s ^ p.E₀ := by
        have hRadiusBound : (L_r : ℝ) ≤ s ^ (2 : ℝ) := by
          have hL_le : (L_r : ℝ) ≤ 100 * (C + 3) * 4 := by
            dsimp only [L_r]; rw [hr3_6]; push_cast; linarith only [hC]
          have hK_nn : 0 ≤ 4 * Real.log 3 / p.ηGap + 20 * (p.d : ℝ) + 4 * p.kDmiss := by
            have := p.hη0; positivity
          have hs300 : (300 : ℝ) ≤ s := by linarith only [hc1_bound, hK_nn, hC]
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          dsimp only [L_r]; rw [hr3_6]; push_cast; nlinarith only [hs300]
        have hexp0 : (p.rMax : ℝ) * p.lossInc + 2 ≤ p.E₀ := by
          rw [p.hE₀_eq]; linarith only [p.hEstep_ge1]
        rw [Nat.cast_mul]
        calc (L_r : ℝ) * (st.R₀ : ℝ)
            ≤ s ^ (2 : ℝ) * ((R₀ : ℝ) * s ^ ((p.rMax : ℝ) * p.lossInc)) :=
              mul_le_mul hRadiusBound hR0_st (Nat.cast_nonneg _) (by positivity)
          _ = (R₀ : ℝ) * s ^ ((p.rMax : ℝ) * p.lossInc + 2) := by
              rw [mul_left_comm, ← Real.rpow_add hs0]; ring_nf
          _ ≤ ((R₀ : ℝ) + 2) * s ^ p.E₀ :=
              mul_le_mul (by linarith only []) (Real.rpow_le_rpow_of_exponent_le hs1 hexp0)
                (by positivity) (by positivity)
      have hL1_le : ((L_r * (st.R₁ + 1) : ℕ) : ℝ) ≤ ((R₁ : ℝ) + 5) * s ^ p.E₁ := by
        have hRadiusBound : (L_r : ℝ) ≤ s ^ (2 : ℝ) := by
          have hK_nn : 0 ≤ 4 * Real.log 3 / p.ηGap + 20 * (p.d : ℝ) + 4 * p.kDmiss := by
            have := p.hη0; positivity
          have hs300 : (300 : ℝ) ≤ s := by linarith only [hc1_bound, hK_nn, hC]
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          dsimp only [L_r]; rw [hr3_6]; push_cast; nlinarith only [hs300]
        have h2s : (2 : ℝ) ≤ s ^ (2 : ℝ) := by
          rw [Real.rpow_two]; nlinarith only [hs4]
        have hexp1 : (p.rMax : ℝ) * (p.lossInc + 1) + 4 ≤ p.E₁ := by
          rw [p.hE₁_eq, add_mul, one_mul]; linarith only [p.hEstep_ge1]
        rw [Nat.cast_mul]
        calc (L_r : ℝ) * ((st.R₁ + 1 : ℕ) : ℝ)
            ≤ s ^ (2 : ℝ) * (2 * ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) :=
              mul_le_mul hRadiusBound hR1_st (Nat.cast_nonneg _) (by positivity)
          _ ≤ s ^ (2 : ℝ) * (s ^ (2 : ℝ) * ((R₁ : ℝ) + 5) *
            s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h2s (by positivity)) (by positivity))
                (by positivity)
          _ = ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1) + 4) := by
              have : s ^ (2 : ℝ) * (s ^ (2 : ℝ) * ((R₁ : ℝ) + 5) *
                  s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) =
                  ((R₁ : ℝ) + 5) * (s ^ (2 : ℝ) * s ^ (2 : ℝ) *
                    s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) := by ring
              rw [this, ← Real.rpow_add hs0, ← Real.rpow_add hs0]; ring_nf
          _ ≤ ((R₁ : ℝ) + 5) * s ^ p.E₁ :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs1 hexp1) (by positivity)
      have hbud_out := p.hbud s hs_ge D₀.card S₁.card R₀ R₁ st.D₀.card D₁.card
        (L_r * st.R₀) (L_r * (st.R₁ + 1))
        hD₀_init hR₀_init hS₁_init hR₁_init hd₀_r hd₁_r hL0_le hL1_le
      have hV_gt_crit : (Real.sqrt 2 * Real.log 5 / Real.log 3) * s < (st.V.card : ℝ) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hlog3_pos]
        nlinarith only [hsubcrit, p.hη0, hs0]
      refine ⟨st.V, R_B, st.D₀, D₁, L_r * st.R₀, L_r * (st.R₁ + 1),
        st.h0V, hRB_sub, h0RB, ?_, hV_gt_crit, hV_le_Cs2, ?_, hbud_out.2.1, hbud_out.2.2.1,
        hbud_out.2.2.2.1, hbud_out.2.2.2.2, ?_, ?_⟩
      · intro a ha
        have hmem := st.hcov ha
        rw [← add_assoc] at hmem
        have h0_sub : signedBall st.R₀ st.D₀ ⊆
          signedBall (L_r * st.R₀) st.D₀ :=
          signedBall_mono_radius (Nat.le_mul_of_pos_left st.R₀ hL_ge1) st.D₀
        have h1_sub : signedBall st.R₁ st.S₁ ⊆
            signedBall (L_r * (st.R₁ + 1)) D₁ :=
          (signedBall_subset_signedBall subset_union_left).trans
            (signedBall_mono_radius (by nlinarith only [hL_ge1]) D₁)
        exact add_subset_add (add_subset_add Subset.rfl h0_sub) h1_sub hmem
      · have hs_le : 3 * (s / (p.d : ℝ)) ≤ γ_out * s := by
          have hd_pos_r : (0 : ℝ) < (p.d : ℝ) := Nat.cast_pos.mpr p.hd_pos
          have hdiv := (div_le_iff₀ hγout).mp p.hd_out
          rw [show 3 * (s / (p.d : ℝ)) = (3 * s) / (p.d : ℝ) by ring, div_le_iff₀ hd_pos_r]
          nlinarith only [hdiv, hs0]
        linarith only [hRB_le, hs_le]
      · intro y hy v hv hne j hj hmem
        have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
        have hj6 : j ≤ 6 ^ p.d := (mem_Icc.mp hj).2
        have hj0 : 0 < j := by omega
        have hjp : j < (Nat.card G).minFac := lt_of_le_of_lt hj6 hP_den
        obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp hmem
        have hy_eq : y - v = invNat G j • a + invNat G j • b := by
          have hcongr := congrArg (fun z : G => invNat G j • z) hab.symm
          rw [invNat_smul_cancel hj0 hjp, smul_add] at hcongr
          exact hcongr
        have ha_div : invNat G j • a ∈
            signedBall (max (684 * 42 ^ p.d) (4 * (V_max + 1) * 171) * st.R₀)
              (groupFractions st.D₀ (6 ^ p.d)) := by
          have hja : j • (invNat G j • a) ∈
              signedBall (2 * 42 ^ p.d * (L_r * st.R₀)) st.D₀ := by
            have heq : j • (invNat G j • a) = a := by
              rw [← mul_nsmul, mul_comm, mul_nsmul, invNat_smul_cancel hj0 hjp]
            rwa [heq]
          refine signedBall_mono_radius ?_ _ (mem_signedBall_groupFractions hj1 hj6 hP_den hja)
          have hLr : 2 * 42 ^ p.d * L_r = 684 * 42 ^ p.d := by dsimp only [L_r]; rw [hr3_6]; ring
          rw [← mul_assoc, hLr]
          exact Nat.mul_le_mul_right st.R₀ (le_max_left _ _)
        have hb_div : invNat G j • b ∈
            signedBall (max (684 * 42 ^ p.d) (4 * (V_max + 1) * 171) * (st.R₁ + 1))
              (groupFractions D₁ (6 ^ p.d)) := by
          have hjb : j • (invNat G j • b) ∈
              signedBall (2 * 42 ^ p.d * (L_r * (st.R₁ + 1))) D₁ := by
            have heq : j • (invNat G j • b) = b := by
              rw [← mul_nsmul, mul_comm, mul_nsmul, invNat_smul_cancel hj0 hjp]
            rwa [heq]
          refine signedBall_mono_radius ?_ _ (mem_signedBall_groupFractions hj1 hj6 hP_den hjb)
          have hLr : 2 * 42 ^ p.d * L_r = 684 * 42 ^ p.d := by dsimp only [L_r]; rw [hr3_6]; ring
          rw [← mul_assoc, hLr]
          exact Nat.mul_le_mul_right (st.R₁ + 1) (le_max_left _ _)
        exact st.hiso y (hVRB_Y hy) v hv hne (hy_eq ▸ add_mem_add ha_div hb_div)
      · intro y hy
        obtain ⟨hyV, hyR⟩ := mem_sdiff.mp hy
        have hyY' : y ∈ st.Y' := by
          rw [st.hY'_eq, st.hY_eq]
          exact mem_sdiff.mpr
            ⟨mem_sdiff.mpr ⟨hyV, fun h => hyR (mem_union_left _ (mem_union_left _ h))⟩,
             fun h => hyR (mem_union_left _ (mem_union_right _ h))⟩
        have hnotB4 : y ∉ ex.B₄ := fun h => hyR (mem_union_right _ h)
        have hnot3 : ¬ HasNo3Tuple st.V (cleanE st) st.suite.P₃ L_r y := fun h =>
          hnotB4 (by rw [ex.hB4_def]; exact mem_filter.mpr ⟨hyY', h⟩)
        unfold HasNo3Tuple at hnot3
        push Not at hnot3
        obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, hcost, hne⟩ := hnot3
        exact ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, fun ⟨hhm_le, hlogs_le,
          hSlogmSpec⟩ => hne
          hhm_le hlogs_le hSlogmSpec,
          cost2_cleanE_subset st hcost⟩
  · -- unconditionally eliminated for ALL `C > 0`.
    exfalso
    push Not at hfew
    have hB4_big : 2 * M_exc + 1 < ex.B₄.card := by
      have hhm_le := p.hSexc2_le s hs_ge
      have hs21 : (1 : ℝ) ≤ s ^ (21 / 250 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
      have hU : (U_stop : ℝ) < (ex.B₄.card : ℝ) := by exact_mod_cast hfew
      have hlt_r : ((2 * M_exc + 1 : ℕ) : ℝ) < (ex.B₄.card : ℝ) := by
        push_cast; nlinarith only [hMexc_le, hhm_le, hs21, hUstop_ge, hU]
      exact_mod_cast hlt_r
    obtain ⟨N', hB4_subN', hN'_subY', hYN'_card, hcs_N'⟩ :=
      weighted_radix_bound st ex p.hd_pos hP_den htau_lt hB4_big p.hηdeg0
        (by linarith only [p.hηdeg1])
    let R_A : Finset G := st.pairSet ∪ st.weakSet ∪ (st.Y' \ N')
    let k_A (x : G) : ℕ := if x ∈ N' then (if x ∈ ex.B₄ then 5 else 3) else 1
    have h0RA : (0 : G) ∈ R_A := mem_union_left _ (mem_union_left _ st.h0B)
    have hVRA_Y : st.V \ R_A ⊆ st.Y := fun x hx => by
      obtain ⟨hxV, hxR⟩ := mem_sdiff.mp hx
      rw [st.hY_eq]
      exact mem_sdiff.mpr ⟨hxV, fun hB => hxR (mem_union_left _ (mem_union_left _ hB))⟩
    have hmoveA : ∀ x ∈ st.V \ R_A, ∃ y, y ≠ x ∧
        Links k_A st.V (cleanE st) st.suite.P₃ (2 * r3 6) x y := by
      intro x hx
      obtain ⟨hxV, hxR⟩ := mem_sdiff.mp hx
      have hxY' : x ∈ st.Y' := by
        rw [st.hY'_eq, st.hY_eq]
        exact mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨hxV, fun h => hxR (mem_union_left _ (mem_union_left _ h))⟩,
           fun h => hxR (mem_union_left _ (mem_union_right _ h))⟩
      have hxN' : x ∈ N' := by
        by_contra hnot; exact hxR (mem_union_right _ (mem_sdiff.mpr ⟨hxY', hnot⟩))
      by_cases hxB4 : x ∈ ex.B₄
      · have hk5 : k_A x = 5 := by simp only [k_A, hxN', hxB4, ↓reduceIte]
        exact links5_of_5tuple hk5 (ex.hB4_5tuple x hxB4)
      · have hk3 : k_A x = 3 := by simp only [k_A, hxN', hxB4, ↓reduceIte]
        have hnot3 : ¬ HasNo3Tuple st.V (cleanE st) st.suite.P₃ (2 * r3 6) x := fun h =>
          hxB4 (by rw [ex.hB4_def]; exact mem_filter.mpr ⟨hxY', h⟩)
        exact links3_of_not_hasNo3Tuple hk3 hnot3
    have hN'_subV : N' ⊆ st.V :=
      hN'_subY'.trans (by rw [st.hY'_eq, st.hY_eq]; exact sdiff_subset.trans sdiff_subset)
    have hsumA_eq : ∑ a ∈ st.V, Real.log (k_A a : ℝ) =
        ∑ a ∈ N', Real.log ((if a ∈ ex.B₄ then 5 else 3 : ℕ) : ℝ) := by
      rw [← sum_subset hN'_subV (fun a _ haN' => by
        simp only [k_A, haN', ↓reduceIte, Nat.cast_one, Real.log_one])]
      exact sum_congr rfl fun a haN' => by simp only [k_A, haN', ↓reduceIte]
    have hsumA : ∑ a ∈ st.V, Real.log (k_A a : ℝ) ≤
        (Real.sqrt 2 * Real.log 5 + p.ηGap / 2) * s := by
      rw [hsumA_eq]
      by_cases hN_small : (N'.card : ℝ) ≤ s / 2
      · have hN_mem : ∑ a ∈ N', Real.log ((if a ∈ ex.B₄ then 5 else 3 : ℕ) : ℝ) ≤
            ∑ _a ∈ N', Real.log 5 :=
          sum_le_sum fun a _ => by
            split_ifs
            · exact le_rfl
            · exact Real.log_le_log (by norm_num) (by norm_num)
        rw [sum_const, nsmul_eq_mul] at hN_mem
        have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt 2 := by
          have : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]
            norm_num
          linarith only [this]
        have hcardN_le : (N'.card : ℝ) * Real.log 5 ≤ (s / 2) * Real.log 5 :=
          mul_le_mul_of_nonneg_right hN_small hlog5_pos.le
        have hlogs_le' : (1 / 2 : ℝ) * (Real.log 5 * s) ≤ Real.sqrt 2 * (Real.log 5 * s) :=
          mul_le_mul_of_nonneg_right hsqrt (mul_pos hlog5_pos hs0).le
        have hηs : 0 < p.ηGap * s := mul_pos p.hη0 hs0
        linarith only [hN_mem, hcardN_le, hlogs_le', hηs]
      · push Not at hN_small
        have hDmiss_small : 4 * (D_miss : ℝ) * (Real.log 5) ^ 2 ≤
            (p.ηGap * Real.log 5 / 16) * s := by
          have hhm_le := p.hSca1_le s hs_ge
          rw [Real.rpow_one] at hhm_le
          have hmul := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hDmiss_le (by norm_num : (0 : ℝ) ≤ 4))
            (sq_nonneg (Real.log 5))
          linarith only [hhm_le, hmul]
        have h2D_lt_N : 2 * D_miss < N'.card := by
          have hlog5_gt1 : 1 < Real.log 5 := by
            have he5 : Real.exp 1 < 5 := by linarith only [Real.exp_one_lt_d9]
            have h := Real.log_lt_log (Real.exp_pos 1) he5
            rwa [Real.log_exp] at h
          have hlog5_lt2 : Real.log 5 < 2 := by
            rw [Real.log_lt_iff_lt_exp (by norm_num)]
            have he := Real.exp_one_gt_d9
            have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            nlinarith only [he, hsq, Real.exp_pos 1]
          have hηl : p.ηGap * Real.log 5 ≤ 1 / 2 := by
            nlinarith only [p.hη_le, hlog5_lt2, hlog5_pos, p.hη0]
          have hl5sq : 1 ≤ (Real.log 5) ^ 2 := by nlinarith only [hlog5_gt1]
          have h4D : 4 * (D_miss : ℝ) ≤ (1 / 32 : ℝ) * s := by
            have hA : 4 * (D_miss : ℝ) ≤ 4 * (D_miss : ℝ) * (Real.log 5) ^ 2 := by
              nlinarith only [hl5sq, Nat.cast_nonneg (α := ℝ) D_miss]
            have hB : (p.ηGap * Real.log 5 / 16) * s ≤ (1 / 32 : ℝ) * s := by
              nlinarith only [hηl, hs0]
            linarith only [hA, hDmiss_small, hB]
          have hlt_r : ((2 * D_miss : ℕ) : ℝ) < (N'.card : ℝ) := by
            push_cast; linarith only [h4D, hN_small, hs0]
          exact_mod_cast hlt_r
        have hD_lt_N : D_miss < N'.card := by omega
        have hB4_pos : 0 < ex.B₄.card := by omega
        have hdeg_err : (st.Y'.card : ℝ) * ((2 * m_ss + 1 : ℕ) :
          ℝ) ^ 2 ≤ p.ηGap / 10 * s ^ 2 := by
          have hY'_le : (st.Y'.card : ℝ) ≤ (C + 2) * s := by
            have hsub : st.Y' ⊆ st.V := by
              rw [st.hY'_eq, st.hY_eq]; exact sdiff_subset.trans sdiff_subset
            exact (Nat.cast_le.mpr ((card_le_card hsub).trans st.hV_le)).trans hVmax_r
          have hhm_le := p.hSdeg_le s hs_ge
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hhm_le
          calc (st.Y'.card : ℝ) * ((2 * m_ss + 1 : ℕ) : ℝ) ^ 2
              ≤ ((C + 2) * s) * (2000 * s ^ (7 / 500 : ℝ)) ^ 2 :=
                mul_le_mul hY'_le (pow_le_pow_left₀ (Nat.cast_nonneg _) h2m_le 2)
                  (by positivity) (by positivity)
            _ = (C + 2) * (2000 : ℝ) ^ 2 * (s ^ (1 : ℝ) * (s ^ (7 /
              500 : ℝ)) ^ (2 : ℕ)) := by
                rw [Real.rpow_one]; ring
            _ = (C + 2) * (2000 : ℝ) ^ 2 * s ^ (1 + 14 / 500 : ℝ) := by
                rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
                norm_num
            _ ≤ p.ηGap / 10 * s ^ 2 := hhm_le
        have hmiss_err : 2 * (D_miss : ℝ) / (N'.card : ℝ) * (Real.log 5) ^ 2 +
            ((3 * M_exc + 2 : ℕ) : ℝ) / ((1 - p.ηDeg) * (ex.B₄.card :
              ℝ)) * (Real.log 3) ^ 2 ≤
            p.ηGap * Real.log 5 / 8 := by
          have hterm1 : 2 * (D_miss : ℝ) / (N'.card : ℝ) * (Real.log 5) ^ 2 ≤
              p.ηGap * Real.log 5 / 16 := by
            have hcardD_le : 2 * (D_miss : ℝ) / (N'.card : ℝ) ≤ 4 * (D_miss : ℝ) / s := by
              rw [div_le_div_iff₀ (by linarith only [hN_small, hs0]) hs0]
              nlinarith only [hN_small, Nat.cast_nonneg (α := ℝ) D_miss]
            calc 2 * (D_miss : ℝ) / (N'.card : ℝ) * (Real.log 5) ^ 2
                ≤ (4 * (D_miss : ℝ) / s) * (Real.log 5) ^ 2 :=
                  mul_le_mul_of_nonneg_right hcardD_le (sq_nonneg _)
              _ = (4 * (D_miss : ℝ) * (Real.log 5) ^ 2) / s := by ring
              _ ≤ p.ηGap * Real.log 5 / 16 := (div_le_iff₀ hs0).mpr hDmiss_small
          have hterm2 :
              ((3 * M_exc + 2 : ℕ) : ℝ) / ((1 - p.ηDeg) * (ex.B₄.card :
                ℝ)) * (Real.log 3) ^ 2 ≤
                p.ηGap * Real.log 5 / 16 := by
            have hden : s ^ (1 / 2 : ℝ) / 4 ≤ (1 - p.ηDeg) * (ex.B₄.card : ℝ) := by
              have h1m : 1 / 2 ≤ 1 - p.ηDeg := by linarith only [p.hηdeg1]
              have hB : (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) ≤ (ex.B₄.card : ℝ) :=
                hUstop_ge.trans (by exact_mod_cast hfew.le)
              nlinarith only [h1m, hB, Real.rpow_pos_of_pos hs0 (1 / 2 : ℝ)]
            have hnum : 4 * ((3 * M_exc + 2 : ℕ) : ℝ) ≤
                (12 * p.kExc + 16) * s ^ (21 / 250 : ℝ) := by
              have hs21 : (1 : ℝ) ≤ s ^ (21 / 250 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
              push_cast; nlinarith only [hMexc_le, hs21]
            have hca2 := p.hSca2_le s hs_ge
            have hsp : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs0 _
            calc ((3 * M_exc + 2 : ℕ) : ℝ) / ((1 - p.ηDeg) *
              (ex.B₄.card : ℝ)) * (Real.log 3) ^ 2
                ≤ (((3 * M_exc + 2 : ℕ) : ℝ) / (s ^ (1 / 2 : ℝ) / 4)) * (Real.log 3) ^ 2 :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden)
                    (sq_nonneg _)
              _ = (4 * ((3 * M_exc + 2 : ℕ) : ℝ) * (Real.log 3) ^ 2) / s ^ (1 / 2 : ℝ) := by
                  field_simp [hsp.ne']
              _ ≤ ((12 * p.kExc + 16) * (Real.log 3) ^ 2 * s ^ (21 / 250 : ℝ)) /
                    s ^ (1 / 2 : ℝ) := by
                  apply div_le_div_of_nonneg_right _ hsp.le
                  have := mul_le_mul_of_nonneg_right hnum (sq_nonneg (Real.log 3))
                  linarith only [this]
              _ ≤ p.ηGap * Real.log 5 / 16 := (div_le_iff₀ hsp).mpr hca2
          linarith only [hterm1, hterm2]
        exact radix_sum_le p.hη0 hs4 p.hηdeg0 p.hηdeg1
          p.hηdeg_small (card_le_card hB4_subN') h2D_lt_N hB4_pos (hcs_N' hD_lt_N) hdeg_err
          hs_sq.symm hmiss_err
    have hb_capA : 2 * (2 * (st.V.card : ℝ) / (p.d : ℝ) + ((R_A.card :
      ℝ) + 2)) ≤ p.γ * s := by
      have hRA_le : (R_A.card : ℝ) + 2 ≤ 3 * (s / (p.d : ℝ)) := by
        have hcardR_le : (R_A.card : ℝ) ≤
            ((st.pairSet ∪ st.weakSet).card : ℝ) + ((st.Y' \ N').card : ℝ) := by
          exact_mod_cast card_union_le (st.pairSet ∪ st.weakSet) (st.Y' \ N')
        have hcardst_le : ((st.Y' \ N').card : ℝ) + 3 ≤
            (10 + p.kDmiss * (1 + 1 / p.ηDeg)) * s ^ (1 / 2 : ℝ) := by
          have hs12 : (1 : ℝ) ≤ s ^ (1 / 2 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
          have hs21_12 : s ^ (21 / 250 : ℝ) ≤ s ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
          have hD_le' : (D_miss : ℝ) ≤ p.kDmiss * s ^ (1 / 2 : ℝ) :=
            hDmiss_le.trans (mul_le_mul_of_nonneg_left hs21_12 hKD_nn)
          have hcardst_le' : ((st.Y' \ N').card : ℝ) ≤
              (p.kDmiss * (1 + 1 / p.ηDeg)) * s ^ (1 / 2 : ℝ) := by
            have hη0 := p.hηdeg0
            have := hYN'_card.trans (mul_le_mul_of_nonneg_right hD_le' (by positivity))
            linarith only [this]
          linarith only [hcardst_le', hs12]
        linarith only [hcardR_le, hBU_le, hcardst_le, hrt_bd]
      have hsd_nn : 0 ≤ s / (p.d : ℝ) := by positivity
      linarith only [hRA_le, hV_d, hdiv_d, hsd_nn]
    exact clean_contradiction_from_radix_sum st hAne hU32 p.hd_pos hP_den h0RA hVRA_Y
      (fun x => by dsimp only [k_A]; split_ifs <;> decide)
      (fun x => by dsimp only [k_A]; split_ifs <;> decide)
      hmoveA hs4 p.hη0 p.hη_le p.hγ0
      hP_lb hsumA hb_capA p.hγ_ent hm_h hm_pos hm_ge hlog_mh ht_le herr_bound

/-- The two enlarged error pools cannot contain the orbit of a nonzero element. -/
private lemma no_cyclic_orbit_in_two_pools {C ε γ_out : ℝ} (p : TwoPoolParameters C ε γ_out)
    {G : Type} [AddCommGroup G] [DecidableEq G] [Finite G]
    {D₀ S₁ D₀' S₁' : Finset G} {R₀ R₁ R₀' R₁' R_mult : ℕ} {s markCost : ℝ}
    (hs_ge : p.sMaster ≤ s)
    (hP_lb : (Real.sqrt 2 * Real.log 5 + 2 * p.ηGap) * s < Real.log ((Nat.card G).minFac : ℝ))
    (hD₀_init : (D₀.card : ℝ) ≤ 2 * s * Real.exp (-9 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hR₀_init : Real.log (2 + (R₀ : ℝ)) ≤ 2 * Real.exp (4 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hS₁_init : (S₁.card : ℝ) ≤ 2 * s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 4))
    (hR₁_init : Real.log (2 + (R₁ : ℝ)) ≤ 2 * Real.exp (((Real.log s) ^ ((1 :
      ℝ) / 4)) / 8))
    (hD₀_le_s : (D₀.card : ℝ) ≤ s) (hS₁_le_s : (S₁.card : ℝ) ≤ s)
    (hmul_bound : p.kMul * s ≤ s ^ 2)
    (hMarks_le : markCost ≤ s ^ (999 / 1000 : ℝ))
    (hRmult_le : (R_mult : ℝ) ≤ s ^ p.lossInc)
    (h2Rmult_le : ((2 * R_mult : ℕ) : ℝ) ≤ s ^ (p.lossInc + 1))
    (hD₀' : D₀'.card ≤ (6 ^ p.d) ^ p.rMax * D₀.card)
    (hS₁' : (S₁'.card : ℝ) ≤
      ((6 ^ p.d : ℕ) : ℝ) ^ p.rMax * ((S₁.card : ℝ) + (p.rMax : ℝ) * markCost))
    (hR₀' : R₀' ≤ R_mult ^ p.rMax * R₀)
    (hR₁' : R₁' ≤ (2 * R_mult) ^ p.rMax * (R₁ + 5))
    {x : G} (hx0 : x ≠ 0)
    (horb : ∀ k : ℤ, k • x ∈ signedBall (6 * R₀' *
      (D₀'.card + S₁'.card)) D₀' +
      signedBall (6 * R₁' * (D₀'.card + S₁'.card)) S₁') :
    False := by
  have hs4 : 4 ≤ s := p.hSmaster_ge4.trans hs_ge
  have hs0 : 0 < s := by linarith only [hs4]
  have hs1 : 1 ≤ s := by linarith only [hs4]
  have hlogP_le := log_minFac_le_of_cyclic_orbit hx0 horb
  have hd₀_r : (D₀'.card : ℝ) ≤ p.K₀ * (D₀.card : ℝ) := by
    rw [p.hK₀_eq]; exact_mod_cast hD₀'
  have hs₁_r : (S₁'.card : ℝ) ≤ p.K₀ * (S₁.card : ℝ) + p.K₁ *
    s ^ (999 / 1000 : ℝ) := by
    have hK_ge : p.K₀ * (p.rMax : ℝ) ≤ p.K₁ := by
      rw [p.hK₁_eq]; nlinarith only [p.hK₀_ge1, Nat.cast_nonneg (α := ℝ) p.rMax]
    have hS₁'' : (S₁'.card : ℝ) ≤ p.K₀ * ((S₁.card : ℝ) +
      (p.rMax : ℝ) * markCost) := by
      rw [p.hK₀_eq]; exact hS₁'
    have hterm : p.K₀ * ((p.rMax : ℝ) * markCost) ≤ p.K₁ * s ^ (999 / 1000 : ℝ) := by
      calc p.K₀ * ((p.rMax : ℝ) * markCost)
          ≤ p.K₀ * ((p.rMax : ℝ) * s ^ (999 / 1000 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMarks_le (Nat.cast_nonneg _))
              (by linarith only [p.hK₀_ge1])
        _ = (p.K₀ * (p.rMax : ℝ)) * s ^ (999 / 1000 : ℝ) := by ring
        _ ≤ p.K₁ * s ^ (999 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hs0.le _)
    linarith only [hS₁'', hterm]
  have hsum6 : 6 * ((D₀'.card : ℝ) + (S₁'.card : ℝ)) ≤ s ^ (2 : ℝ) := by
    have hs999 : s ^ (999 / 1000 : ℝ) ≤ s := by
      calc s ^ (999 / 1000 : ℝ) ≤ s ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
        _ = s := Real.rpow_one s
    have hcardD₀_le : 6 * ((D₀'.card : ℝ) + (S₁'.card : ℝ)) ≤ 6 * (2 *
      p.K₀ + p.K₁) * s := by
      nlinarith only [hd₀_r, hs₁_r, hD₀_le_s, hS₁_le_s, hs999, p.hK₀_ge1, p.hK₁_nn]
    have hp_le : 6 * (2 * p.K₀ + p.K₁) ≤ p.kMul := by
      rw [p.hKmul_eq]
      exact (by linarith only [p.hK₀_ge1, p.hK₁_nn] :
        6 * (2 * p.K₀ + p.K₁) ≤ 12 * (p.K₁ + 2 * p.K₀ + 4) + 100).trans (le_max_right _ _)
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    nlinarith only [hcardD₀_le, hp_le, hmul_bound, hs0]
  have hl₀_r : ((6 * R₀' * (D₀'.card + S₁'.card) : ℕ) : ℝ) ≤
    ((R₀ : ℝ) + 2) * s ^ p.E₀ := by
    have hR0_r : (R₀' : ℝ) ≤ (R₀ : ℝ) * s ^ ((p.rMax : ℝ) * p.lossInc) := by
      have hR₀_le : (R₀' : ℝ) ≤ (R_mult : ℝ) ^ p.rMax * (R₀ : ℝ) := by
        exact_mod_cast hR₀'
      have hR_le : (R_mult : ℝ) ^ p.rMax ≤ s ^ ((p.rMax : ℝ) * p.lossInc) := by
        calc (R_mult : ℝ) ^ p.rMax ≤ (s ^ p.lossInc) ^ p.rMax :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hRmult_le p.rMax
          _ = s ^ (p.lossInc * (p.rMax : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
          _ = s ^ ((p.rMax : ℝ) * p.lossInc) := by ring_nf
      nlinarith only [hR₀_le, hR_le, Nat.cast_nonneg (α := ℝ) R₀]
    have hexp : (p.rMax : ℝ) * p.lossInc + 2 ≤ p.E₀ := by
      rw [p.hE₀_eq]; linarith only [p.hEstep_ge1]
    push_cast
    calc (6 : ℝ) * (R₀' : ℝ) * ((D₀'.card : ℝ) + (S₁'.card : ℝ))
        = (R₀' : ℝ) * (6 * ((D₀'.card : ℝ) + (S₁'.card : ℝ))) := by ring
      _ ≤ ((R₀ : ℝ) * s ^ ((p.rMax : ℝ) * p.lossInc)) * s ^ (2 : ℝ) :=
          mul_le_mul hR0_r hsum6 (by positivity) (by positivity)
      _ = (R₀ : ℝ) * s ^ ((p.rMax : ℝ) * p.lossInc + 2) := by
        rw [mul_assoc, ← Real.rpow_add hs0]
      _ ≤ ((R₀ : ℝ) + 2) * s ^ p.E₀ :=
          mul_le_mul (by linarith only []) (Real.rpow_le_rpow_of_exponent_le hs1 hexp)
            (by positivity) (by positivity)
  have hl₁_r : ((6 * R₁' * (D₀'.card + S₁'.card) : ℕ) : ℝ) ≤
    ((R₁ : ℝ) + 5) * s ^ p.E₁ := by
    have hR1_r : (R₁' : ℝ) ≤ ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1)) := by
      have hR₁_le : (R₁' : ℝ) ≤ ((2 * R_mult : ℕ) : ℝ) ^ p.rMax * ((R₁ :
        ℝ) + 5) := by
        exact_mod_cast hR₁'
      have hR_le : ((2 * R_mult : ℕ) : ℝ) ^ p.rMax ≤ s ^ ((p.rMax : ℝ) *
        (p.lossInc + 1)) := by
        calc ((2 * R_mult : ℕ) : ℝ) ^ p.rMax ≤ (s ^ (p.lossInc + 1)) ^ p.rMax :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) h2Rmult_le p.rMax
          _ = s ^ ((p.lossInc + 1) * (p.rMax : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
          _ = s ^ ((p.rMax : ℝ) * (p.lossInc + 1)) := by ring_nf
      nlinarith only [hR₁_le, hR_le, Nat.cast_nonneg (α := ℝ) R₁]
    have hexp : (p.rMax : ℝ) * (p.lossInc + 1) + 2 ≤ p.E₁ := by
      rw [p.hE₁_eq]; linarith only [p.hEstep_ge1]
    push_cast
    calc (6 : ℝ) * (R₁' : ℝ) * ((D₀'.card : ℝ) + (S₁'.card : ℝ))
        = (R₁' : ℝ) * (6 * ((D₀'.card : ℝ) + (S₁'.card : ℝ))) := by ring
      _ ≤ (((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) * s ^ (2 : ℝ) :=
          mul_le_mul hR1_r hsum6 (by positivity) (by positivity)
      _ = ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1) + 2) := by
          rw [mul_assoc, ← Real.rpow_add hs0]
      _ ≤ ((R₁ : ℝ) + 5) * s ^ p.E₁ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs1 hexp) (by positivity)
  have hbud_orb := (p.hbud s hs_ge D₀.card S₁.card R₀ R₁ D₀'.card S₁'.card
    (6 * R₀' * (D₀'.card + S₁'.card)) (6 * R₁' * (D₀'.card + S₁'.card))
    hD₀_init hR₀_init hS₁_init hR₁_init hd₀_r hs₁_r hl₀_r hl₁_r).1
  have hsqrt_pos : 0 ≤ Real.sqrt 2 * Real.log 5 := by positivity
  nlinarith only [hlogP_le, hbud_orb, hP_lb, hsqrt_pos, p.hη0, hs0]

/-- Once cleaning stops, the stabilized exits give a separated cover and a lower bound
on the alphabet constant. -/
private lemma separated_cover_of_clean_state {C ε γ_out : ℝ} (hC : 0 < C) (hγout : 0 < γ_out)
    (p : TwoPoolParameters C ε γ_out)
    {G : Type} [AddCommGroup G] [DecidableEq G] [Finite G]
    {A D₀ S₁ : Finset G} {R₀ R₁ V_max d_ss tau_pair tau_weak U_stop R_mult :
      ℕ} {s markCost : ℝ}
    (st : CleanState G A p.d V_max d_ss tau_pair tau_weak)
    (hAne : A.Nonempty) (hU32 : Uniform A 3 2) (hP_den : 6 ^ p.d < (Nat.card G).minFac)
    (hVmax_ge2 : 2 ≤ V_max) (hs_eq : s = Real.sqrt (A.card : ℝ)) (hs_sq :
      s ^ 2 = (A.card : ℝ))
    (hs_ge : p.sMaster ≤ s)
    (hP_lb : (Real.sqrt 2 * Real.log 5 + 2 * p.ηGap) * s < Real.log ((Nat.card G).minFac : ℝ))
    (hD₀_init : (D₀.card : ℝ) ≤ 2 * s * Real.exp (-9 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hR₀_init : Real.log (2 + (R₀ : ℝ)) ≤ 2 * Real.exp (4 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hS₁_init : (S₁.card : ℝ) ≤ 2 * s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 4))
    (hR₁_init : Real.log (2 + (R₁ : ℝ)) ≤ 2 * Real.exp (((Real.log s) ^ ((1 :
      ℝ) / 4)) / 8))
    (hD₀_le_s : (D₀.card : ℝ) ≤ s) (hS₁_le_s : (S₁.card : ℝ) ≤ s)
    (hmul_bound : p.kMul * s ≤ s ^ 2)
    (hVmax_r : (V_max : ℝ) ≤ (C + 2) * s) (hV_fl : (V_max : ℝ) ≤ C * s + 2)
    (h2m_le : ((2 * (7 * d_ss ^ 7) + 1 : ℕ) : ℝ) ≤ 2000 * s ^ (7 / 500 : ℝ))
    (hMexc_le : (((2 * (7 * d_ss ^ 7) + 1) ^ 6 : ℕ) : ℝ) ≤ p.kExc * s ^ (21 / 250 : ℝ))
    (hDmiss_le : ((34 * (2 * (7 * d_ss ^ 7) + 1) ^ 6 + 7 : ℕ) : ℝ) ≤
      p.kDmiss * s ^ (21 / 250 : ℝ))
    (htau_pair_le : (tau_pair : ℝ) ≤ s / (p.d : ℝ))
    (htau_big : 3 * (2 * (7 * d_ss ^ 7) + 1) ^ 6 + 4 < tau_weak)
    (hUstop_ge : (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) ≤ (U_stop : ℝ))
    (hUstop_le : (U_stop : ℝ) ≤ s ^ (1 / 2 : ℝ))
    (hMarks_nn : 0 ≤ markCost) (hMarks_le : markCost ≤ s ^ (999 / 1000 : ℝ))
    (hRmult_le : (R_mult : ℝ) ≤ s ^ p.lossInc)
    (h2Rmult_le : ((2 * R_mult : ℕ) : ℝ) ≤ s ^ (p.lossInc + 1))
    (hD₀' : st.D₀.card ≤ (6 ^ p.d) ^ p.rMax * D₀.card)
    (hS₁' : (st.S₁.card : ℝ) ≤
      ((6 ^ p.d : ℕ) : ℝ) ^ p.rMax * ((S₁.card : ℝ) + (p.rMax : ℝ) * markCost))
    (hR₀' : st.R₀ ≤ R_mult ^ p.rMax * R₀)
    (hR₁' : st.R₁ ≤ (2 * R_mult) ^ p.rMax * (R₁ + 5))
    (hP3_r : (st.suite.P₃.card : ℝ) ≤ markCost) :
    HasSeparatedCover G C γ_out (6 ^ p.d) (2 * 42 ^ p.d) A ∧
      Real.sqrt 2 * Real.log 5 / Real.log 3 < C := by
  classical
  have hs4 : 4 ≤ s := p.hSmaster_ge4.trans hs_ge
  have hs0 : 0 < s := by linarith only [hs4]
  have hs1 : 1 ≤ s := by linarith only [hs4]
  let D₁ := st.S₁ ∪ st.suite.P₃
  have hd₀_r : (st.D₀.card : ℝ) ≤ p.K₀ * (D₀.card : ℝ) := by
    rw [p.hK₀_eq]; exact_mod_cast hD₀'
  have hd₁_r : (D₁.card : ℝ) ≤ p.K₀ * (S₁.card : ℝ) + p.K₁ *
    s ^ (999 / 1000 : ℝ) := by
    have hunion : (D₁.card : ℝ) ≤ (st.S₁.card : ℝ) + (st.suite.P₃.card : ℝ) := by
      exact_mod_cast card_union_le st.S₁ st.suite.P₃
    have hK_ge : p.K₀ * (p.rMax : ℝ) + 1 ≤ p.K₁ := by
      rw [p.hK₁_eq]; nlinarith only [p.hK₀_ge1, Nat.cast_nonneg (α := ℝ) p.rMax]
    have hS₁'' : (st.S₁.card : ℝ) ≤ p.K₀ * ((S₁.card : ℝ) +
      (p.rMax : ℝ) * markCost) := by
      rw [p.hK₀_eq]; exact hS₁'
    have hterm : (p.K₀ * (p.rMax : ℝ) + 1) * markCost ≤ p.K₁ * s ^ (999 / 1000 : ℝ) :=
      mul_le_mul hK_ge hMarks_le hMarks_nn p.hK₁_nn
    linarith only [hunion, hS₁'', hP3_r, hterm]
  have hR0_st : (st.R₀ : ℝ) ≤ (R₀ : ℝ) * s ^ ((p.rMax : ℝ) * p.lossInc) := by
    have hst_le : (st.R₀ : ℝ) ≤ (R_mult : ℝ) ^ p.rMax * (R₀ : ℝ) := by
      exact_mod_cast hR₀'
    have hR_le : (R_mult : ℝ) ^ p.rMax ≤ s ^ ((p.rMax : ℝ) * p.lossInc) := by
      calc (R_mult : ℝ) ^ p.rMax ≤ (s ^ p.lossInc) ^ p.rMax :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hRmult_le p.rMax
        _ = s ^ (p.lossInc * (p.rMax : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
        _ = s ^ ((p.rMax : ℝ) * p.lossInc) := by ring_nf
    nlinarith only [hst_le, hR_le, Nat.cast_nonneg (α := ℝ) R₀]
  have hR1_st : ((st.R₁ + 1 : ℕ) : ℝ) ≤
      2 * ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1)) := by
    have hst_le : (st.R₁ : ℝ) ≤ ((2 * R_mult : ℕ) : ℝ) ^ p.rMax * ((R₁ : ℝ) + 5) := by
      exact_mod_cast hR₁'
    have hR_le : ((2 * R_mult : ℕ) : ℝ) ^ p.rMax ≤ s ^ ((p.rMax : ℝ) *
      (p.lossInc + 1)) := by
      calc ((2 * R_mult : ℕ) : ℝ) ^ p.rMax ≤ (s ^ (p.lossInc + 1)) ^ p.rMax :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h2Rmult_le p.rMax
        _ = s ^ ((p.lossInc + 1) * (p.rMax : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
        _ = s ^ ((p.rMax : ℝ) * (p.lossInc + 1)) := by ring_nf
    have hge1 : (1 : ℝ) ≤ ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1)) := by
      have hsE : (1 : ℝ) ≤ s ^ ((p.rMax : ℝ) * (p.lossInc + 1)) :=
        Real.one_le_rpow hs1 (by have := p.hEstep_ge1; positivity)
      nlinarith only [hsE, Nat.cast_nonneg (α := ℝ) R₁]
    push_cast; nlinarith only [hst_le, hR_le, hge1, Nat.cast_nonneg (α := ℝ) R₁]
  rcases setup_stabilized_exits st p.hd_pos hP_den hVmax_ge2 hU32 htau_big with
    ⟨x, _, hx0, horb2⟩ | ⟨ex⟩
  · exfalso
    have hlogP_le := log_minFac_le_of_cyclic_orbit hx0 horb2
    have hfac1 : ((3 * ((2 * V_max + 2) * r3 6) : ℕ) : ℝ) ≤ s ^ (2 : ℝ) := by
      have hr3 : r3 6 = 171 := (r_chain_mono 6).2.2.2.2.2.2
      have hV_le : ((3 * ((2 * V_max + 2) * r3 6) : ℕ) : ℝ) ≤ (2000 * (C + 3)) * s := by
        rw [hr3]; push_cast; nlinarith only [hVmax_r, hs1]
      have hC_le : 2000 * (C + 3) ≤ p.kMul := by
        rw [p.hKmul_eq]
        have hpos : 0 ≤ 500 * p.kT * (7 : ℝ) ^ p.d := by rw [p.hKt_eq]; positivity
        exact (by linarith only [hpos] :
          2000 * (C + 3) ≤ 500 * p.kT * (7 : ℝ) ^ p.d + 2000 * (C + 3)).trans (le_max_left _ _)
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      nlinarith only [hV_le, hC_le, hmul_bound, hs0]
    have hfac2 : ((st.D₀.card + D₁.card : ℕ) : ℝ) ≤ s ^ (2 : ℝ) := by
      have hs999 : s ^ (999 / 1000 : ℝ) ≤ s := by
        calc s ^ (999 / 1000 : ℝ) ≤ s ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
          _ = s := Real.rpow_one s
      have hcardst_le : (st.D₀.card : ℝ) + (D₁.card : ℝ) ≤ (2 * p.K₀ + p.K₁) * s := by
        nlinarith only [hd₀_r, hd₁_r, hD₀_le_s, hS₁_le_s, hs999, p.hK₀_ge1, p.hK₁_nn]
      have hp_le : 2 * p.K₀ + p.K₁ ≤ p.kMul := by
        rw [p.hKmul_eq]
        exact (by linarith only [p.hK₀_ge1, p.hK₁_nn] :
          2 * p.K₀ + p.K₁ ≤ 12 * (p.K₁ + 2 * p.K₀ + 4) + 100).trans (le_max_right _ _)
      push_cast; rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      nlinarith only [hcardst_le, hp_le, hmul_bound, hs0]
    have hl₀_r : ((3 * ((2 * V_max + 2) * r3 6 * st.R₀) * (st.D₀.card +
      D₁.card) : ℕ) : ℝ) ≤
        ((R₀ : ℝ) + 2) * s ^ p.E₀ := by
      have hexp : (p.rMax : ℝ) * p.lossInc + 4 ≤ p.E₀ := by
        rw [p.hE₀_eq]; linarith only [p.hEstep_ge1]
      have heq : ((3 * ((2 * V_max + 2) * r3 6 * st.R₀) * (st.D₀.card +
        D₁.card) : ℕ) : ℝ) =
          (st.R₀ : ℝ) * (((3 * ((2 * V_max + 2) * r3 6) : ℕ) : ℝ) *
            ((st.D₀.card + D₁.card : ℕ) : ℝ)) := by
        push_cast; ring
      rw [heq]
      calc (st.R₀ : ℝ) * _
          ≤ ((R₀ : ℝ) * s ^ ((p.rMax : ℝ) * p.lossInc)) * (s ^ (2 : ℝ) * s ^ (2 : ℝ)) :=
            mul_le_mul hR0_st (mul_le_mul hfac1 hfac2 (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (R₀ : ℝ) * s ^ ((p.rMax : ℝ) * p.lossInc + 4) := by
            rw [← Real.rpow_add hs0, mul_assoc, ← Real.rpow_add hs0]; ring_nf
        _ ≤ ((R₀ : ℝ) + 2) * s ^ p.E₀ :=
            mul_le_mul (by linarith only []) (Real.rpow_le_rpow_of_exponent_le hs1 hexp)
              (by positivity) (by positivity)
    have hl₁_r :
        ((3 * ((2 * V_max + 2) * r3 6 * (st.R₁ + 1)) * (st.D₀.card +
          D₁.card) : ℕ) : ℝ) ≤
          ((R₁ : ℝ) + 5) * s ^ p.E₁ := by
      have hexp : (p.rMax : ℝ) * (p.lossInc + 1) + 6 ≤ p.E₁ := by
        rw [p.hE₁_eq, add_mul, one_mul]; linarith only [p.hEstep_ge1]
      have h2s : (2 : ℝ) ≤ s ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith only [hs4]
      have heq :
          ((3 * ((2 * V_max + 2) * r3 6 * (st.R₁ + 1)) * (st.D₀.card +
            D₁.card) : ℕ) : ℝ) =
          ((st.R₁ + 1 : ℕ) : ℝ) * (((3 * ((2 * V_max + 2) * r3 6) : ℕ) : ℝ) *
            ((st.D₀.card + D₁.card : ℕ) : ℝ)) := by
        push_cast; ring
      rw [heq]
      calc ((st.R₁ + 1 : ℕ) : ℝ) * _
          ≤ (2 * ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) *
              (s ^ (2 : ℝ) * s ^ (2 : ℝ)) :=
            mul_le_mul hR1_st (mul_le_mul hfac1 hfac2 (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ ≤ (s ^ (2 : ℝ) * ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) *
              (s ^ (2 : ℝ) * s ^ (2 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h2s (by positivity)) (by positivity))
              (by positivity)
        _ = ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1) + 6) := by
            have : (s ^ (2 : ℝ) * ((R₁ : ℝ) + 5) * s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) *
                (s ^ (2 : ℝ) * s ^ (2 : ℝ)) =
                ((R₁ : ℝ) + 5) * (s ^ (2 : ℝ) * s ^ (2 : ℝ) * s ^ (2 : ℝ) *
                  s ^ ((p.rMax : ℝ) * (p.lossInc + 1))) := by ring
            rw [this, ← Real.rpow_add hs0, ← Real.rpow_add hs0, ← Real.rpow_add hs0]; ring_nf
        _ ≤ ((R₁ : ℝ) + 5) * s ^ p.E₁ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs1 hexp) (by positivity)
    have hbud2 := (p.hbud s hs_ge D₀.card S₁.card R₀ R₁ st.D₀.card D₁.card _ _
      hD₀_init hR₀_init hS₁_init hR₁_init hd₀_r hd₁_r hl₀_r hl₁_r).1
    have hsqrt_pos : 0 ≤ Real.sqrt 2 * Real.log 5 := by positivity
    nlinarith only [hlogP_le, hbud2, hP_lb, hsqrt_pos, p.hη0, hs0]
  · obtain ⟨ex'⟩ := ex
    exact alphabet_bound_of_stabilized_exits hC hγout p st ex' hAne hU32 hP_den
      hs_eq hs_sq hs_ge hP_lb
      hD₀_init hR₀_init hS₁_init hR₁_init hVmax_r hV_fl h2m_le
        hMexc_le hDmiss_le htau_pair_le
      (by omega) hUstop_ge hUstop_le hd₀_r hd₁_r hR0_st hR1_st

/-! ### Main unconditional theorems -/

/-- A linear cover gives the lower bound or a separated cover with `C > √2 log 5 / log 3`. -/
private lemma lower_bound_or_separated_cover {C ε γ_eff : ℝ} (hC : 0 < C)
    (hγeff : 0 < γ_eff) (htriv : 0 < 1 / 2 - ε) (p : TwoPoolParameters C ε γ_eff)
    (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G]
    (hP0 : p.P₀ ≤ (Nat.card G).minFac)
    (A V D₀ S₁ : Finset G) (R₀ R₁ : ℕ)
    (hAne : A.Nonempty) (hU32 : Uniform A 3 2)
    (hcov : A ⊆ V + V + signedBall R₀ D₀ + signedBall R₁ S₁)
    (hV_le : (V.card : ℝ) ≤ C * Real.sqrt (A.card : ℝ))
    (hD₀_le : (D₀.card : ℝ) ≤
      2 * Real.sqrt (A.card : ℝ) *
        Real.exp (-9 * (Real.log (Real.sqrt (A.card : ℝ))) ^ ((3 : ℝ) / 5)))
    (hR₀_le : Real.log (2 + (R₀ : ℝ)) ≤
      2 * Real.exp (4 * (Real.log (Real.sqrt (A.card : ℝ))) ^ ((3 : ℝ) / 5)))
    (hS₁_le : (S₁.card : ℝ) ≤
      2 * Real.sqrt (A.card : ℝ) *
        Real.exp (-((Real.log (Real.sqrt (A.card : ℝ))) ^ ((1 : ℝ) / 4)) / 4))
    (hR₁_le : Real.log (2 + (R₁ : ℝ)) ≤
      2 * Real.exp (((Real.log (Real.sqrt (A.card : ℝ))) ^ ((1 : ℝ) / 4)) / 8)) :
    (1 / 2 - ε) * (Real.log ((Nat.card G).minFac : ℝ) / Real.log 5) ^ 2 ≤ (A.card : ℝ) ∨
      (HasSeparatedCover G C γ_eff (6 ^ p.d) (2 * 42 ^ p.d) A ∧
        Real.sqrt 2 * Real.log 5 / Real.log 3 < C) := by
  by_cases hgood :
      (1 / 2 - ε) * (Real.log ((Nat.card G).minFac : ℝ) / Real.log 5) ^ 2 ≤ (A.card : ℝ)
  · exact Or.inl hgood
  right; push Not at hgood
  let s : ℝ := Real.sqrt (A.card : ℝ)
  have hs_sq : s ^ 2 = (A.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hU32' : Uniform A 3 2 := hU32
  have hs_ge : p.sMaster ≤ s := by
    have hP_le_2pow := minFac_le_two_pow_of_uniform_three hAne hU32'
    have hP_ge := p.hP₀_pow.trans hP0
    have hlt_exp : 7 * (Nat.ceil p.sMaster + 1) ^ 2 + 30 < 7 * A.card + 30 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have hp_le : p.sMaster ≤ (Nat.ceil p.sMaster + 1 : ℕ) :=
      (Nat.le_ceil p.sMaster).trans (by push_cast; linarith only [])
    have hceil_le : ((Nat.ceil p.sMaster + 1 : ℕ) : ℝ) ≤ s := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact_mod_cast (show (Nat.ceil p.sMaster + 1) ^ 2 ≤ A.card by omega)
    exact hp_le.trans hceil_le
  have hP_den : 6 ^ p.d < (Nat.card G).minFac := by have := p.hP₀_den.trans hP0; omega
  have hP_lb := p.price_floor htriv hs_sq hs_nn (Nat.minFac_pos (Nat.card G)) hgood
  have hs4 : 4 ≤ s := p.hSmaster_ge4.trans hs_ge
  have hs0 : 0 < s := by linarith only [hs4]
  have hs1 : 1 ≤ s := by linarith only [hs4]
  have hlog_s_pos : 0 < Real.log s := Real.log_pos (by linarith only [hs4])
  have hlog_s_ge1 : 1 ≤ Real.log s := by
    have hexp_le' : Real.exp 1 ≤ s := by linarith only [Real.exp_one_lt_d9, hs4]
    have h := Real.log_le_log (Real.exp_pos 1) hexp_le'
    rwa [Real.log_exp] at h
  obtain ⟨hD₀_le_s, hS₁_le_s⟩ := p.initial_sizes hs_ge hs0 hlog_s_pos
    hD₀_le hR₀_le hS₁_le hR₁_le
  let V₀ : Finset G := insert 0 V
  let V_max : ℕ := Nat.floor (C * s) + 2
  have h0V₀ : (0 : G) ∈ V₀ := mem_insert_self 0 V
  have hV₀_le : V₀.card ≤ V_max := by
    have hcardV_le : V.card ≤ Nat.floor (C * s) := Nat.le_floor hV_le
    exact (card_insert_le 0 V).trans (by dsimp only [V_max]; omega)
  have hVmax_ge2 : 2 ≤ V_max := by dsimp only [V_max]; omega
  have hV_fl : (V_max : ℝ) ≤ C * s + 2 := by
    have hfloor_le : (Nat.floor (C * s) : ℝ) ≤ C * s := Nat.floor_le (by positivity)
    dsimp only [V_max]; push_cast; linarith only [hfloor_le]
  have hVmax_r : (V_max : ℝ) ≤ (C + 2) * s := by nlinarith only [hV_fl, hs4]
  have hcov₀ : A ⊆ (V₀ + V₀) + (signedBall R₀ D₀ +
    signedBall R₁ S₁) := by
    rw [← add_assoc]
    exact hcov.trans (add_subset_add_right (add_subset_add_right
      (add_subset_add (subset_insert 0 V) (subset_insert 0 V))))
  have hc1_bound :
      100 * (C + 3) + 4 * Real.log 3 / p.ηGap + 20 * (p.d : ℝ) + 4 * p.kDmiss ≤ s := by
    have h := p.hSc1_le s hs_ge
    rwa [Real.rpow_zero, Real.rpow_one, mul_one, one_mul] at h
  have hmul_bound : p.kMul * s ≤ s ^ 2 := by
    have h := p.hSmul_le s hs_ge
    rwa [Real.rpow_one, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_mul] at h
  let d_ss : ℕ := Nat.floor (s ^ (1 / 500 : ℝ)) + 1
  have hd_ss_pos : 0 < d_ss := Nat.succ_pos _
  have hd_ss_ge : s ^ (1 / 500 : ℝ) ≤ (d_ss : ℝ) := by
    have := Nat.lt_floor_add_one (s ^ (1 / 500 : ℝ))
    dsimp only [d_ss]; push_cast; linarith only [this]
  have hd_ss_le : (d_ss : ℝ) ≤ 2 * s ^ (1 / 500 : ℝ) := by
    have hpow' := Nat.floor_le (Real.rpow_nonneg hs0.le (1 / 500 : ℝ))
    have hs_one : (1 : ℝ) ≤ s ^ (1 / 500 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
    dsimp only [d_ss]; push_cast; linarith only [hpow', hs_one]
  let m_ss : ℕ := 7 * d_ss ^ 7
  let M_exc : ℕ := (2 * m_ss + 1) ^ 6
  let D_miss : ℕ := 34 * M_exc + 7
  have h2m_le : ((2 * m_ss + 1 : ℕ) : ℝ) ≤ 2000 * s ^ (7 / 500 : ℝ) := by
    have hpow : (d_ss : ℝ) ^ 7 ≤ 128 * s ^ (7 / 500 : ℝ) := by
      calc (d_ss : ℝ) ^ 7 ≤ (2 * s ^ (1 / 500 : ℝ)) ^ 7 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hd_ss_le 7
        _ = 128 * (s ^ (1 / 500 : ℝ)) ^ (7 : ℕ) := by ring
        _ = 128 * s ^ ((1 / 500 : ℝ) * (7 : ℕ)) := by
            rw [← Real.rpow_natCast (s ^ (1 / 500 : ℝ)), ← Real.rpow_mul hs0.le]
        _ = 128 * s ^ (7 / 500 : ℝ) := by norm_num
    have hs7 : (1 : ℝ) ≤ s ^ (7 / 500 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
    dsimp only [m_ss]; push_cast; linarith only [hpow, hs7]
  have hMexc_le : (M_exc : ℝ) ≤ p.kExc * s ^ (21 / 250 : ℝ) := by
    rw [p.hKexc_eq]; dsimp only [M_exc]
    calc (((2 * m_ss + 1) ^ 6 : ℕ) : ℝ) = ((2 * m_ss + 1 : ℕ) : ℝ) ^ 6 := by push_cast; rfl
      _ ≤ (2000 * s ^ (7 / 500 : ℝ)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2m_le 6
      _ = (2000 : ℝ) ^ 6 * (s ^ (7 / 500 : ℝ)) ^ (6 : ℕ) := by ring
      _ = (2000 : ℝ) ^ 6 * s ^ ((7 / 500 : ℝ) * (6 : ℕ)) := by
          rw [← Real.rpow_natCast (s ^ (7 / 500 : ℝ)), ← Real.rpow_mul hs0.le]
      _ = (2000 : ℝ) ^ 6 * s ^ (21 / 250 : ℝ) := by norm_num
  have hDmiss_le : (D_miss : ℝ) ≤ p.kDmiss * s ^ (21 / 250 : ℝ) := by
    have hs21 : (1 : ℝ) ≤ s ^ (21 / 250 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
    have hK7 : (7 : ℝ) ≤ p.kExc := by rw [p.hKexc_eq]; norm_num
    rw [p.hKDmiss_eq]; dsimp only [D_miss]; push_cast; nlinarith only [hMexc_le, hs21, hK7]
  let c_ss : ℕ := V_max / d_ss + 1
  have hc_ss_pos : 0 < c_ss := Nat.succ_pos _
  have hVmax_cd : V_max ≤ c_ss * d_ss :=
    (Nat.lt_mul_div_succ V_max hd_ss_pos).le.trans (by dsimp only [c_ss]; rw [mul_comm])
  have hc_ss_le : (c_ss : ℝ) ≤ (C + 3) * s ^ (499 / 500 : ℝ) := by
    have hdiv : ((V_max / d_ss : ℕ) : ℝ) ≤ (V_max : ℝ) / (d_ss : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hd_ss_pos)]
      exact_mod_cast Nat.div_mul_le_self V_max d_ss
    have hV_le' : (V_max : ℝ) / (d_ss : ℝ) ≤ (C + 2) * s ^ (499 / 500 : ℝ) := by
      calc (V_max : ℝ) / (d_ss : ℝ)
          ≤ ((C + 2) * s) / s ^ (1 / 500 : ℝ) :=
            div_le_div₀ (by positivity) hVmax_r (Real.rpow_pos_of_pos hs0 _) hd_ss_ge
        _ = (C + 2) * (s ^ (1 : ℝ) / s ^ (1 / 500 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = (C + 2) * s ^ (499 / 500 : ℝ) := by rw [← Real.rpow_sub hs0]; norm_num
    have hs499 : (1 : ℝ) ≤ s ^ (499 / 500 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
    dsimp only [c_ss]; push_cast; linarith only [hdiv, hV_le', hs499]
  let q_ss : ℕ := Nat.log 2 (V_max ^ 11 * d_ss ^ 7 + 1) + 1
  have hVmax_q : V_max ^ 11 * d_ss ^ 7 < 4 ^ q_ss := by
    have hV_lt : V_max ^ 11 * d_ss ^ 7 + 1 < 2 ^ q_ss :=
      Nat.lt_pow_succ_log_self (by decide) (V_max ^ 11 * d_ss ^ 7 + 1)
    have hq_le : 2 ^ q_ss ≤ 4 ^ q_ss := Nat.pow_le_pow_left (by decide) q_ss
    omega
  have hq_ss_le : (q_ss : ℝ) ≤ (40 + 36 * (C + 2)) * Real.log s := by
    have hpow : 2 ^ Nat.log 2 (V_max ^ 11 * d_ss ^ 7 + 1) ≤ V_max ^ 11 * d_ss ^ 7 + 1 :=
      Nat.pow_log_le_self 2 (by omega)
    have hd_le_Cs : (d_ss : ℝ) ≤ (C + 2) * s := by
      have hs_le' : s ^ (1 / 500 : ℝ) ≤ s := by
        calc s ^ (1 / 500 : ℝ) ≤ s ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
          _ = s := Real.rpow_one s
      nlinarith only [hd_ss_le, hs_le', hC, hs0]
    have hbase_ge1 : (1 : ℝ) ≤ (C + 2) * s := by nlinarith only [hC, hs4]
    have hprod_le : ((V_max ^ 11 * d_ss ^ 7 + 1 : ℕ) : ℝ) ≤ 2 * ((C + 2) * s) ^ 18 := by
      have hV_le' : (V_max : ℝ) ^ 11 * (d_ss : ℝ) ^ 7 ≤ ((C + 2) * s) ^ 18 := by
        calc (V_max : ℝ) ^ 11 * (d_ss : ℝ) ^ 7
            ≤ ((C + 2) * s) ^ 11 * ((C + 2) * s) ^ 7 :=
              mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hVmax_r 11)
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le_Cs 7) (by positivity) (by positivity)
          _ = ((C + 2) * s) ^ 18 := by ring
      have hC_one : (1 : ℝ) ≤ ((C + 2) * s) ^ 18 := one_le_pow₀ hbase_ge1
      push_cast; linarith only [hV_le', hC_one]
    have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hlog_pow : (Nat.log 2 (V_max ^ 11 * d_ss ^ 7 + 1) : ℝ) * Real.log 2 ≤
        Real.log (2 * ((C + 2) * s) ^ 18) := by
      have hlogV_le : ((2 ^ Nat.log 2 (V_max ^ 11 * d_ss ^ 7 + 1) : ℕ) : ℝ) ≤
          2 * ((C + 2) * s) ^ 18 := (Nat.cast_le.mpr hpow).trans hprod_le
      have hlog := Real.log_le_log (by positivity) hlogV_le
      rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
    have hlog_rhs : Real.log (2 * ((C + 2) * s) ^ 18) ≤ (19 + 18 * (C + 2)) * Real.log s := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) hs0.ne']
      push_cast
      have hlogC : Real.log (C + 2) ≤ C + 2 := by
        have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < C + 2)
        linarith only [h]
      have hlog2_le : Real.log 2 ≤ Real.log s :=
        Real.log_le_log (by norm_num) (by linarith only [hs4])
      nlinarith only [hlogC, hlog2_le, hlog_s_ge1, hC]
    have hnat_le : (Nat.log 2 (V_max ^ 11 * d_ss ^ 7 + 1) : ℝ) ≤
        (38 + 36 * (C + 2)) * Real.log s := by
      nlinarith only [hlog_pow, hlog_rhs, hlog2_ge, hlog_s_pos]
    dsimp only [q_ss]; push_cast; nlinarith only [hnat_le, hlog_s_ge1]
  let tau_pair : ℕ := Nat.floor (s / (p.d : ℝ))
  have htau_pair_le : (tau_pair : ℝ) ≤ s / (p.d : ℝ) := Nat.floor_le (by positivity)
  have hs_div_d : (20 : ℝ) ≤ s / (p.d : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr p.hd_pos)]
    have hKD_nn : 0 ≤ p.kDmiss := by rw [p.hKDmiss_eq, p.hKexc_eq]; positivity
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hK_nn : 0 ≤ 100 * (C + 3) + 4 * Real.log 3 / p.ηGap + 4 * p.kDmiss := by
      have := p.hη0; positivity
    linarith only [hc1_bound, hK_nn]
  have htau3 : 3 ≤ tau_pair := by
    have hconst_le : (20 : ℝ) ≤ (tau_pair : ℝ) + 1 :=
      hs_div_d.trans (Nat.lt_floor_add_one _).le
    have hconst_le' : 19 ≤ tau_pair := by
      exact_mod_cast (by linarith only [hconst_le] : (19 : ℝ) ≤ (tau_pair : ℝ))
    omega
  have hstep_drop_ge : s / (4 * (p.d : ℝ)) ≤ (((tau_pair - 1) / 2 : ℕ) : ℝ) := by
    have hfl : s / (p.d : ℝ) - 1 ≤ (tau_pair : ℝ) := by
      have h := Nat.lt_floor_add_one (s / (p.d : ℝ))
      dsimp only [tau_pair]; linarith only [h]
    have hdiv : ((tau_pair - 1 : ℕ) : ℝ) ≤ 2 * (((tau_pair - 1) / 2 : ℕ) : ℝ) + 1 := by
      have : tau_pair - 1 ≤ 2 * ((tau_pair - 1) / 2) + 1 := by omega
      exact_mod_cast this
    have hsub : ((tau_pair - 1 : ℕ) : ℝ) = (tau_pair : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub] at hdiv
    have hs_le : s / (p.d : ℝ) / 2 ≤ s / (p.d : ℝ) - 3 := by linarith only [hs_div_d]
    have hdiv4 : s / (4 * (p.d : ℝ)) = (s / (p.d : ℝ)) / 4 := by ring
    linarith only [hfl, hdiv, hs_le, hdiv4]
  have hV₀_lt_drop : V₀.card < (p.rMax + 1) * ((tau_pair - 1) / 2) := by
    have hprod : (V_max : ℝ) < ((p.rMax + 1 : ℕ) : ℝ) * (((tau_pair -
      1) / 2 : ℕ) : ℝ) := by
      have hd_pos_r : (0 : ℝ) < (p.d : ℝ) := Nat.cast_pos.mpr p.hd_pos
      have hC_le : (4 * (C + 2) * (p.d : ℝ) + 5) * (s / (4 * (p.d : ℝ))) ≤
          ((p.rMax + 1 : ℕ) : ℝ) * (((tau_pair - 1) / 2 : ℕ) : ℝ) :=
        mul_le_mul (by push_cast; linarith only [p.hRmax_ge]) hstep_drop_ge
          (by positivity) (by positivity)
      have hceil_le : (4 * (C + 2) * (p.d : ℝ) + 5) * (s / (4 * (p.d : ℝ))) =
          (C + 2) * s + 5 * s / (4 * (p.d : ℝ)) := by
        field_simp [hd_pos_r.ne']
      have hpos : 0 < 5 * s / (4 * (p.d : ℝ)) := by positivity
      linarith only [hVmax_r, hC_le, hceil_le, hpos]
    have hprod' : (V_max : ℝ) < (((p.rMax + 1) * ((tau_pair - 1) / 2) : ℕ) : ℝ) := by
      rwa [Nat.cast_mul]
    have hlt_nat : V_max < (p.rMax + 1) * ((tau_pair - 1) / 2) := by exact_mod_cast hprod'
    omega
  let tau_weak : ℕ := Nat.floor (s ^ (4 / 5 : ℝ))
  have htau_weak_ge : (1 / 2 : ℝ) * s ^ (4 / 5 : ℝ) ≤ (tau_weak : ℝ) := by
    have h2le : (2 : ℝ) ≤ s ^ (4 / 5 : ℝ) := by
      have h4_le : (2 : ℝ) ≤ (4 : ℝ) ^ (4 / 5 : ℝ) := by
        have hpow_le : (2 : ℝ) ^ (5 : ℕ) ≤ ((4 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ) := by
          rw [← Real.rpow_natCast ((4 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
          norm_num
        by_contra hlt; push Not at hlt
        have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by decide : 5 ≠ 0)
        linarith only [hpow_le, this]
      exact h4_le.trans (Real.rpow_le_rpow (by norm_num) hs4 (by norm_num))
    have hfl := (Nat.lt_floor_add_one (s ^ (4 / 5 : ℝ))).le
    dsimp only [tau_weak]; linarith only [h2le, hfl]
  have htau_weak_le : (tau_weak : ℝ) ≤ s ^ (4 / 5 : ℝ) := Nat.floor_le (by positivity)
  have htau_big : 3 * M_exc + 4 < tau_weak := by
    have hp_le := p.hSexc1_le s hs_ge
    have hs21 : (1 : ℝ) ≤ s ^ (21 / 250 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
    have hlt_r : ((3 * M_exc + 4 : ℕ) : ℝ) < (tau_weak : ℝ) := by
      push_cast; nlinarith only [hMexc_le, hp_le, hs21, htau_weak_ge]
    exact_mod_cast hlt_r
  let U_stop : ℕ := Nat.floor (s ^ (1 / 2 : ℝ))
  have hUstop_ge : (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) ≤ (U_stop : ℝ) := by
    have h2le : (2 : ℝ) ≤ s ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hs0.le]; linarith only [hs4]
    have hfl := (Nat.lt_floor_add_one (s ^ (1 / 2 : ℝ))).le
    dsimp only [U_stop]; linarith only [h2le, hfl]
  have hUstop_le : (U_stop : ℝ) ≤ s ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
  have hUstop_ge1 : (1 : ℝ) ≤ (U_stop : ℝ) := by
    have h2le : (2 : ℝ) ≤ s ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hs0.le]; linarith only [hs4]
    linarith only [hUstop_ge, h2le]
  let r : ℝ := s ^ (-(1 / 200 : ℝ))
  have hr0 : 0 < r := Real.rpow_pos_of_pos hs0 _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith only [hs4]) (by norm_num)
  have hfloor_stop : 24 ≤ absEta r * (U_stop : ℝ) := by
    have hp_le := p.hSfl_le s hs_ge
    have hr6 : r ^ (6 : ℕ) = s ^ (-(3 / 100 : ℝ)) := by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
    have hmul : (48 * 288 / cMinAbs) * s ^ (3 / 100 : ℝ) * s ^ (-(3 / 100 : ℝ)) =
        48 * 288 / cMinAbs := by
      rw [mul_assoc, ← Real.rpow_add hs0]; norm_num
    have hsp : 0 < s ^ (-(3 / 100 : ℝ)) := Real.rpow_pos_of_pos hs0 _
    have hcpos := cMinAbs_pos
    have hstep : 48 * 288 / cMinAbs ≤ s ^ (1 / 2 : ℝ) * s ^ (-(3 / 100 : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right hp_le hsp.le
      rw [one_mul, hmul] at h; exact h
    unfold absEta
    rw [hr6]
    have hconst_le : 24 ≤ (cMinAbs * s ^ (-(3 / 100 : ℝ)) / 288) * ((1 / 2 :
      ℝ) * s ^ (1 / 2 : ℝ)) := by
      have hmul' := mul_le_mul_of_nonneg_left hstep (by positivity : (0 :
        ℝ) ≤ cMinAbs / (2 * 288))
      have hcMinAbs_eq : (cMinAbs / (2 * 288)) * (48 * 288 / cMinAbs) = 24 := by
        field_simp [hcpos.ne']; ring
      have hfifth : (cMinAbs / (2 * 288)) * (s ^ (1 / 2 : ℝ) * s ^ (-(3 / 100 : ℝ))) =
          (cMinAbs * s ^ (-(3 / 100 : ℝ)) / 288) * ((1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) := by ring
      linarith only [hmul', hcMinAbs_eq, hfifth]
    exact hconst_le.trans (mul_le_mul_of_nonneg_left hUstop_ge (by positivity))
  let T_abs : ℕ := Nat.ceil ((2 * Real.log s + Real.log (C + 2)) / absContractRate) + 1
  have hTabs_ge : 2 * Real.log s + Real.log (C + 2) ≤ (T_abs : ℝ) * absContractRate := by
    have hp_le := Nat.le_ceil ((2 * Real.log s + Real.log (C + 2)) / absContractRate)
    have hlogs_le : (2 * Real.log s + Real.log (C + 2)) / absContractRate ≤ (T_abs : ℝ) := by
      dsimp only [T_abs]; push_cast; linarith only [hp_le]
    exact (div_le_iff₀ absContractRate_pos).mp hlogs_le
  have hTabs_le : (T_abs : ℝ) ≤ p.cT * Real.log s := by
    have hnn : 0 ≤ (2 * Real.log s + Real.log (C + 2)) / absContractRate := by
      have : 0 ≤ Real.log (C + 2) := Real.log_nonneg (by linarith only [hC])
      have := absContractRate_pos
      positivity
    have hceil := (Nat.ceil_lt_add_one hnn).le
    have h3C : 3 * (C + 2) ≤ s := by
      have hKD_nn : 0 ≤ p.kDmiss := by rw [p.hKDmiss_eq, p.hKexc_eq]; positivity
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hK_nn : 0 ≤ 4 * Real.log 3 / p.ηGap + 20 * (p.d : ℝ) + 4 * p.kDmiss := by
        have := p.hη0; positivity
      linarith only [hc1_bound, hK_nn, hC]
    have hlog_add : Real.log (C + 2) + 2 * absContractRate ≤ Real.log s := by
      have habsContrac_le : 2 * absContractRate ≤ Real.log 3 := by
        have h1a : 2 * absContractRate ≤ 1 := by linarith only [absContractRate_le_half]
        have h1b : (1 : ℝ) ≤ Real.log 3 := by
          have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
          have h := Real.log_le_log (Real.exp_pos 1) he3
          rwa [Real.log_exp] at h
        linarith only [h1a, h1b]
      have hlogC_eq : Real.log (C + 2) + Real.log 3 = Real.log (3 * (C + 2)) := by
        rw [Real.log_mul (by norm_num) (by positivity), add_comm]
      have hlogC_le : Real.log (3 * (C + 2)) ≤ Real.log s := Real.log_le_log (by positivity) h3C
      linarith only [habsContrac_le, hlogC_eq, hlogC_le]
    have hpos := absContractRate_pos
    have hlogs_le : (2 * Real.log s + Real.log (C + 2)) / absContractRate + 2 ≤
        (3 / absContractRate) * Real.log s := by
      rw [show (3 / absContractRate) * Real.log s = (3 * Real.log s) / absContractRate by ring,
        show (2 * Real.log s + Real.log (C + 2)) / absContractRate + 2 =
          (2 * Real.log s + Real.log (C + 2) + 2 * absContractRate) / absContractRate by
            field_simp [hpos.ne']]
      exact div_le_div_of_nonneg_right (by linarith only [hlog_add]) hpos.le
    have habsContrac_le : (3 / absContractRate) * Real.log s ≤ p.cT * Real.log s := by
      rw [p.hCT_eq]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hpos.le)
        hlog_s_pos.le
    dsimp only [T_abs]; push_cast; linarith only [hceil, hlogs_le, habsContrac_le]
  have hTabs_dec : (1 - absContractRate) ^ T_abs * ((V_max * tau_weak :
    ℕ) : ℝ) ≤ (U_stop : ℝ) := by
    have h1m : 1 - absContractRate ≤ Real.exp (-absContractRate) := by
      have := Real.add_one_le_exp (-absContractRate); linarith only [this]
    have hpow_exp : (1 - absContractRate) ^ T_abs ≤
        Real.exp (-((T_abs : ℝ) * absContractRate)) := by
      calc (1 - absContractRate) ^ T_abs
          ≤ (Real.exp (-absContractRate)) ^ T_abs :=
            pow_le_pow_left₀ (by linarith only [absContractRate_le_half]) h1m T_abs
        _ = Real.exp ((T_abs : ℝ) * (-absContractRate)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-((T_abs : ℝ) * absContractRate)) := by ring_nf
    have hprod_le : ((V_max * tau_weak : ℕ) : ℝ) ≤ (C + 2) * s ^ 2 := by
      have htw : (tau_weak : ℝ) ≤ s := by
        calc (tau_weak : ℝ) ≤ s ^ (4 / 5 : ℝ) := htau_weak_le
          _ ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
          _ = s := Real.rpow_one s
      push_cast
      calc (V_max : ℝ) * (tau_weak : ℝ) ≤ ((C + 2) * s) * s :=
            mul_le_mul hVmax_r htw (Nat.cast_nonneg _) (by positivity)
        _ = (C + 2) * s ^ 2 := by ring
    have hexp_eq : Real.exp (-(2 * Real.log s + Real.log (C + 2))) * ((C + 2) * s ^ 2) = 1 := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log (by positivity),
        show (2 : ℝ) * Real.log s = Real.log (s ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
      field_simp [hs0.ne', (by positivity : (C + 2 : ℝ) ≠ 0)]
    have hexp_le : Real.exp (-((T_abs : ℝ) * absContractRate)) ≤
        Real.exp (-(2 * Real.log s + Real.log (C + 2))) :=
      Real.exp_le_exp.mpr (by linarith only [hTabs_ge])
    calc (1 - absContractRate) ^ T_abs * ((V_max * tau_weak : ℕ) : ℝ)
        ≤ Real.exp (-(2 * Real.log s + Real.log (C + 2))) * ((C + 2) * s ^ 2) :=
          mul_le_mul (hpow_exp.trans hexp_le) hprod_le (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = 1 := hexp_eq
      _ ≤ (U_stop : ℝ) := hUstop_ge1
  let L_sep := max (684 * 42 ^ p.d) (4 * (V_max + 1) * 171)
  let R_mult := 13 ^ T_abs * (4 * L_sep + 1)
  let markCost : ℝ :=
    (28 * (q_ss * (2 * c_ss)) : ℕ) +
    (T_abs : ℝ) * markBudget r V_max (V_max * tau_weak) + (U_stop : ℝ)
  have hMarks_le : markCost ≤ s ^ (999 / 1000 : ℝ) := by
    have ht1 : ((28 * (q_ss * (2 * c_ss)) : ℕ) : ℝ) ≤ (1 / 4 : ℝ) *
      s ^ (999 / 1000 : ℝ) := by
      have hlog_pow : Real.log s ≤ 2000 * s ^ (1 / 2000 : ℝ) := by
        have h := log_le_rpow_div (a := 1 / 2000) (by norm_num) hs1; linarith only [h]
      have hprod : ((28 * (q_ss * (2 * c_ss)) : ℕ) : ℝ) ≤
          56 * (C + 3) * (2000 * (40 + 36 * (C + 2))) * s ^ (1997 / 2000 : ℝ) := by
        push_cast
        have hq_le : (q_ss : ℝ) * (c_ss : ℝ) ≤
            ((40 + 36 * (C + 2)) * (2000 * s ^ (1 / 2000 : ℝ))) *
              ((C + 3) * s ^ (499 / 500 : ℝ)) :=
          mul_le_mul (hq_ss_le.trans (mul_le_mul_of_nonneg_left hlog_pow (by positivity)))
            hc_ss_le (Nat.cast_nonneg _) (by positivity)
        have hs_eq : s ^ (1 / 2000 : ℝ) * s ^ (499 / 500 : ℝ) = s ^ (1997 / 2000 : ℝ) := by
          rw [← Real.rpow_add hs0]; norm_num
        calc (28 : ℝ) * ((q_ss : ℝ) * (2 * (c_ss : ℝ)))
            = 56 * ((q_ss : ℝ) * (c_ss : ℝ)) := by ring
          _ ≤ 56 * (((40 + 36 * (C + 2)) * (2000 * s ^ (1 / 2000 : ℝ))) *
                ((C + 3) * s ^ (499 / 500 : ℝ))) :=
              mul_le_mul_of_nonneg_left hq_le (by norm_num)
          _ = 56 * (C + 3) * (2000 * (40 + 36 * (C + 2))) *
                (s ^ (1 / 2000 : ℝ) * s ^ (499 / 500 : ℝ)) := by ring
          _ = 56 * (C + 3) * (2000 * (40 + 36 * (C + 2))) * s ^ (1997 / 2000 : ℝ) := by rw [hs_eq]
      exact hprod.trans (p.hSm1_le s hs_ge)
    have ht2 : (T_abs : ℝ) * markBudget r V_max (V_max * tau_weak) ≤
        (1 / 4 : ℝ) * s ^ (999 / 1000 : ℝ) := by
      have hlog_pow : Real.log s ≤ 500 * s ^ (1 / 500 : ℝ) := by
        have h := log_le_rpow_div (a := 1 / 500) (by norm_num) hs1; linarith only [h]
      have hVu : ((V_max * tau_weak : ℕ) : ℝ) ≤ (C + 2) * s ^ (9 / 5 : ℝ) := by
        push_cast
        calc (V_max : ℝ) * (tau_weak : ℝ) ≤ ((C + 2) * s) * s ^ (4 / 5 : ℝ) :=
              mul_le_mul hVmax_r htau_weak_le (Nat.cast_nonneg _) (by positivity)
          _ = (C + 2) * (s ^ (1 : ℝ) * s ^ (4 / 5 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = (C + 2) * s ^ (9 / 5 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      have hsb := p.hstep_bud s hs_ge V_max (V_max * tau_weak) hVmax_r hVu
      have hprod : (T_abs : ℝ) * markBudget r V_max (V_max * tau_weak) ≤
          (p.cT * 500 * p.kSt) * s ^ (199 / 200 + 1 / 500 : ℝ) := by
        calc (T_abs : ℝ) * markBudget r V_max (V_max * tau_weak)
            ≤ (p.cT * (500 * s ^ (1 / 500 : ℝ))) * (p.kSt * s ^ (199 / 200 : ℝ)) :=
              mul_le_mul (hTabs_le.trans (mul_le_mul_of_nonneg_left hlog_pow p.hCT_pos.le))
                hsb (markBudget_nonneg _ _) (by have := p.hCT_pos; positivity)
          _ = (p.cT * 500 * p.kSt) * (s ^ (199 / 200 : ℝ) * s ^ (1 / 500 : ℝ)) := by ring
          _ = (p.cT * 500 * p.kSt) * s ^ (199 / 200 + 1 / 500 :
            ℝ) := by rw [← Real.rpow_add hs0]
      exact hprod.trans (p.hSm2_le s hs_ge)
    have ht3 : (U_stop : ℝ) ≤ (1 / 4 : ℝ) * s ^ (999 / 1000 : ℝ) := by
      have h := p.hSm3_le s hs_ge; rw [one_mul] at h; exact hUstop_le.trans h
    dsimp only [markCost]
    have hnn : 0 ≤ s ^ (999 / 1000 : ℝ) := Real.rpow_nonneg hs0.le _
    linarith only [ht1, ht2, ht3, hnn]
  have hRmult_le : (R_mult : ℝ) ≤ s ^ p.lossInc := by
    have hGrowthBound : (13 : ℝ) ^ T_abs ≤ s ^ (p.cT * Real.log 13) := by
      rw [Real.rpow_def_of_pos hs0,
        show (13 : ℝ) ^ T_abs = Real.exp ((T_abs : ℝ) * Real.log 13) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
      exact Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_right hTabs_le (Real.log_nonneg (by norm_num :
          (1 : ℝ) ≤ 13))
        have hcomm : Real.log s * (p.cT * Real.log 13) =
            p.cT * Real.log s * Real.log 13 := by ring
        linarith only [h, hcomm])
    have hLsep_le : 4 * (L_sep : ℝ) + 1 ≤ s ^ (2 : ℝ) := by
      have hL : (L_sep : ℝ) ≤ p.kLsep * s := by
        rw [p.hKLsep_eq]; dsimp only [L_sep]
        rw [Nat.cast_max]
        apply max_le
        · have hp_le : ((684 * 42 ^ p.d : ℕ) : ℝ) ≤ (684 * (42 : ℝ) ^ p.d) * s := by
            push_cast; exact le_mul_of_one_le_right (by positivity) hs1
          exact hp_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0.le)
        · have hV_le' : ((4 * (V_max + 1) * 171 : ℕ) : ℝ) ≤ (4 * (C + 3) * 171) * s := by
            push_cast; nlinarith only [hVmax_r, hs1]
          exact hV_le'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs0.le)
      have hR1 := p.hSR1_le s hs_ge
      rw [Real.rpow_one, one_mul] at hR1
      nlinarith only [hL, hR1, hs1]
    rw [p.hEstep_eq]; dsimp only [R_mult]; push_cast
    calc (13 : ℝ) ^ T_abs * (4 * (L_sep : ℝ) + 1)
        ≤ s ^ (p.cT * Real.log 13) * s ^ (2 : ℝ) :=
          mul_le_mul hGrowthBound hLsep_le (by positivity) (by positivity)
      _ = s ^ (p.cT * Real.log 13 + 2) := (Real.rpow_add hs0 _ _).symm
      _ ≤ s ^ (p.cT * Real.log 13 + 3) :=
          Real.rpow_le_rpow_of_exponent_le hs1 (by linarith only [])
  have h2Rmult_le : ((2 * R_mult : ℕ) : ℝ) ≤ s ^ (p.lossInc + 1) := by
    push_cast
    calc (2 : ℝ) * (R_mult : ℝ) ≤ s * s ^ p.lossInc :=
          mul_le_mul (by linarith only [hs4]) hRmult_le (Nat.cast_nonneg _) hs0.le
      _ = s ^ (1 : ℝ) * s ^ p.lossInc := by rw [Real.rpow_one]
      _ = s ^ (p.lossInc + 1) := by rw [← Real.rpow_add hs0, add_comm]
  rcases outer_cleaning_loop A hU32' p.d V_max c_ss d_ss q_ss tau_pair tau_weak U_stop T_abs
      p.hd_pos hP_den hc_ss_pos hd_ss_pos hVmax_cd hVmax_q htau3 hr0 hr1 hfloor_stop hTabs_dec
      p.rMax V₀ D₀ S₁ R₀ R₁ h0V₀ hV₀_le hV₀_lt_drop hcov₀ with
    ⟨D₀', S₁', R₀', R₁', hD₀', hS₁', hR₀', hR₁', horb⟩ |
    ⟨st, hD₀', hS₁', hR₀', hR₁', hP3'⟩
  · exfalso
    exact no_cyclic_orbit_in_two_pools p hs_ge hP_lb hD₀_le hR₀_le hS₁_le hR₁_le
      hD₀_le_s hS₁_le_s
      hmul_bound hMarks_le hRmult_le h2Rmult_le hD₀' hS₁' hR₀' hR₁'
      horb.choose_spec.2.1 horb.choose_spec.2.2
  · have hMarks_nn : 0 ≤ markCost := by
      dsimp only [markCost]; have := markBudget_nonneg (r := r) V_max (V_max * tau_weak)
      positivity
    have hP3_r : (st.suite.P₃.card : ℝ) ≤ markCost := by
      have hcardst_le : (st.suite.P₃.card : ℝ) ≤ ((28 * (q_ss * (2 *
        c_ss)) : ℕ) : ℝ) := by
        exact_mod_cast hP3'
      dsimp only [markCost]; have hnn := markBudget_nonneg (r := r) V_max (V_max * tau_weak)
      have : 0 ≤ (T_abs : ℝ) * markBudget r V_max (V_max * tau_weak) + (U_stop : ℝ) := by
        positivity
      linarith only [hcardst_le, this]
    exact separated_cover_of_clean_state hC hγeff p st hAne hU32' hP_den hVmax_ge2
      rfl hs_sq hs_ge hP_lb
      hD₀_le hR₀_le hS₁_le hR₁_le hD₀_le_s hS₁_le_s hmul_bound
        hVmax_r hV_fl h2m_le hMexc_le
      hDmiss_le htau_pair_le htau_big hUstop_ge hUstop_le hMarks_nn hMarks_le hRmult_le
      h2Rmult_le hD₀' hS₁' hR₀' hR₁' hP3_r

/-- Subcritical estimate with twice each initial error allowance. -/
theorem linear_cover_sharp_triple_lower_wide (C ε : ℝ) (hC : 0 < C)
    (hC_hi : C ≤ Real.sqrt 2 * Real.log 5 / Real.log 3) (hε : 0 < ε) :
    ∃ P₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → P₀ ≤ (Nat.card G).minFac →
      let T := Real.log ((Nat.card G).minFac : ℝ) / Real.log 5
      ∀ (A V D₀ S₁ : Finset G) (R₀ R₁ : ℕ),
        A.Nonempty → Uniform A 3 2 →
        let s : ℝ := Real.sqrt (A.card : ℝ)
        let s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
        A ⊆ V + V + signedBall R₀ D₀ + signedBall R₁ S₁ →
        (V.card : ℝ) ≤ C * s →
        (D₀.card : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
        Real.log (2 + (R₀ : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
        (S₁.card : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
        Real.log (2 + (R₁ : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
        (1 / 2 - ε) * T ^ 2 ≤ (A.card : ℝ) := by
  by_cases htriv : 1 / 2 - ε ≤ 0
  · refine ⟨1, fun G _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg htriv (sq_nonneg _)).trans (Nat.cast_nonneg _)
  obtain ⟨p⟩ := exists_twoPoolParameters C ε 1 hC hε (not_le.mp htriv)
  refine ⟨p.P₀, ?_⟩
  intro G _ _ _ hG hP T A V X Y a b hA hu s s₀ u₀ hcov hv hx ha hy hb
  exact (lower_bound_or_separated_cover hC zero_lt_one (not_le.mp htriv) p G hP
    A V X Y a b hA hu hcov hv hx ha hy hb).resolve_right fun h => h.2.not_ge hC_hi

end

end TripleSums
