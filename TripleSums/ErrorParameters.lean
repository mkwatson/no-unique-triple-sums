/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.RadixSum

/-!
We choose the parameters of the two error sets and verify the initial size bounds for a linear
cover. (Section 8 of the paper.)
-/

@[expose] public section

namespace TripleSums

open scoped Pointwise BigOperators
open Finset

noncomputable section

/-- Strengthened post-cleaning separated predicate recording the strict supercritical lower
bound `(√2 * log 5 / log 3) * s < |V|` and small-multiple separation of `V \ rest` from `V`
modulo `signedBall (M_sep * R₀) D₀ + signedBall (M_sep * R₁) S₁` for `1 ≤ j ≤ K_sep`. -/
def HasSeparatedCover (G : Type) [AddCommGroup G] [DecidableEq G]
    (C γ : ℝ) (K_sep M_sep : ℕ) (A : Finset G) : Prop :=
  let s : ℝ := Real.sqrt (A.card : ℝ)
  let s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  let u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
  ∃ (V rest D₀ S₁ : Finset G) (R₀ R₁ : ℕ),
    (0 : G) ∈ V ∧ rest ⊆ V ∧ (0 : G) ∈ rest ∧
    A ⊆ V + V + signedBall R₀ D₀ + signedBall R₁ S₁ ∧
    (Real.sqrt 2 * Real.log 5 / Real.log 3) * s < (V.card : ℝ) ∧
    (V.card : ℝ) ≤ C * s + 2 ∧
    (rest.card : ℝ) ≤ γ * s ∧
    (D₀.card : ℝ) ≤ s * Real.exp (-8 * s₀) ∧
    Real.log (2 + (R₀ : ℝ)) ≤ Real.exp (4.5 * s₀) ∧
    (S₁.card : ℝ) ≤ s * Real.exp (-u₀ / 5) ∧
    Real.log (2 + (R₁ : ℝ)) ≤ Real.exp (u₀ / 7) ∧
    (∀ y ∈ V \ rest, ∀ v ∈ V, y ≠ v →
      ∀ j ∈ Finset.Icc 1 K_sep,
        j • (y - v) ∉
          signedBall (M_sep * R₀) D₀ +
            signedBall (M_sep * R₁) S₁) ∧
    ∀ y ∈ V \ rest,
      ∃ u₁ ∈ V, ∃ u₂ ∈ V, ∃ u₃ ∈ V,
        ¬ (u₁ = y ∧ u₂ = y ∧ u₃ = y) ∧
        (3 : ℕ) • y - (u₁ + u₂ + u₃) ∈
          signedBall R₀ D₀ + signedBall R₁ S₁

/-! ### Elementary subexponential two-pool budget bounds -/

private lemma pow_div_fac_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (n + 1)
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  have hterm : x ^ n / (n.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
  exact hterm.trans hsum

private lemma u0_pow4_eq {s : ℝ} (hs1 : 1 ≤ s) :
    ((Real.log s) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = Real.log s := by
  have hl : 0 ≤ Real.log s := Real.log_nonneg hs1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hl]
  norm_num

private lemma log_le_s0_sq {s : ℝ} (hs : Real.exp 1 ≤ s) :
    Real.log s ≤ ((Real.log s) ^ ((3 : ℝ) / 5)) ^ (2 : ℕ) := by
  have hl1 : 1 ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos 1) hs
    rwa [Real.log_exp] at this
  have hl0 : 0 ≤ Real.log s := by linarith only [hl1]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hl0]
  calc Real.log s = (Real.log s) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (Real.log s) ^ ((3 : ℝ) / 5 * (2 : ℕ)) :=
        Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num)

private lemma log_le_const_mul_exp_u0 {s : ℝ} (hs1 : 1 ≤ s) :
    Real.log s ≤ 98304 * Real.exp (((Real.log s) ^ ((1 : ℝ) / 4)) / 8) := by
  have hl : 0 ≤ Real.log s := Real.log_nonneg hs1
  set u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
  have hu0 : 0 ≤ u₀ := Real.rpow_nonneg hl _
  have hfac := pow_div_fac_le_exp (show 0 ≤ u₀ / 8 by positivity) 4
  have hfactorial_eq : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfactorial_eq] at hfac
  have hu4 : u₀ ^ (4 : ℕ) = Real.log s := u0_pow4_eq hs1
  have hrew : (u₀ / 8) ^ (4 : ℕ) / 24 = Real.log s / 98304 := by
    rw [div_pow, hu4]; ring
  rw [hrew] at hfac
  linarith only [hfac]

private lemma log_le_two_mul_exp_s0 {s : ℝ} (hs : Real.exp 1 ≤ s) :
    Real.log s ≤ 2 * Real.exp (4 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
  have hleft := log_le_s0_sq hs
  have hl1 : 1 ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos 1) hs
    rwa [Real.log_exp] at this
  set s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  have hs0 : 0 ≤ s₀ := Real.rpow_nonneg (by linarith only [hl1]) _
  have hfac := pow_div_fac_le_exp hs0 2
  have hfactorial_eq : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfactorial_eq] at hfac
  have hexp : Real.exp s₀ ≤ Real.exp (4 * s₀) := Real.exp_le_exp.mpr (by linarith only [hs0])
  linarith only [hleft, hfac, hexp]

/-- Explicit threshold lemma for the two-pool subexponential error budget of
`linear_cover_sharp_triple_lower`: both post-cleaning two-pool error costs sum to at most `η *
s`, and the dilated post-cleaning pools still satisfy the separated error bounds. -/
private lemma twoPool_subexp_budget_bound
    {K₀ K₁ E₀ E₁ η : ℝ} (hK₀ : 1 ≤ K₀) (hK₁ : 0 ≤
      K₁) (hE₀ : 1 ≤ E₀) (hE₁ : 1 ≤ E₁)
    (hη : 0 < η) :
    ∃ S_bud : ℝ, 4 ≤ S_bud ∧
      ∀ s : ℝ, S_bud ≤ s →
        let s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        let u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
        ∀ d₀_init d₁_init r₀_init r₁_init d₀ d₁ l₀ l₁ : ℕ,
          (d₀_init : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
          Real.log (2 + (r₀_init : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
          (d₁_init : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
          Real.log (2 + (r₁_init : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
          (d₀ : ℝ) ≤ K₀ * (d₀_init : ℝ) →
          (d₁ : ℝ) ≤ K₀ * (d₁_init : ℝ) + K₁ * s ^ (999 / 1000 : ℝ) →
          (l₀ : ℝ) ≤ ((r₀_init : ℝ) + 2) * s ^ E₀ →
          (l₁ : ℝ) ≤ ((r₁_init : ℝ) + 5) * s ^ E₁ →
          (d₀ : ℝ) * Real.log (2 * (l₀ : ℝ) + 1) + (d₁ : ℝ) *
            Real.log (2 * (l₁ : ℝ) + 1) ≤
            η * s ∧
          (d₀ : ℝ) ≤ s * Real.exp (-8 * s₀) ∧
          Real.log (2 + (l₀ : ℝ)) ≤ Real.exp (4.5 * s₀) ∧
          (d₁ : ℝ) ≤ s * Real.exp (-u₀ / 5) ∧
          Real.log (2 + (l₁ : ℝ)) ≤ Real.exp (u₀ / 7) := by
  let K := 2 * K₀
  have hK : 1 ≤ K := by unfold K; linarith only [hK₀]
  let M₀ : ℝ := 2 * K * (4 + 2 * E₀) / η + K + 4 + 2 * E₀ + 10
  let M₁ : ℝ := 4 * K * (4 + 98304 * E₁) / η + 2 * K + 5 + 98304 * E₁ + 10
  have hM₀_ge1 : 1 ≤ M₀ := by
    have : 0 ≤ 2 * K * (4 + 2 * E₀) / η := by positivity
    dsimp only [M₀]; linarith only [this, hK, hE₀]
  have hM₁_ge1 : 1 ≤ M₁ := by
    have : 0 ≤ 4 * K * (4 + 98304 * E₁) / η := by positivity
    dsimp only [M₁]; linarith only [this, hK, hE₁]
  let U_min : ℝ := max 100 (56 * Real.log M₁ + 20 * Real.log M₀ + 60)
  have hU_ge : 100 ≤ U_min := le_max_left _ _
  have hU_log : 56 * Real.log M₁ + 20 * Real.log M₀ + 60 ≤ U_min := le_max_right _ _
  obtain ⟨S_p1, _, hSp1⟩ := exists_rpow_lt_rpow (a := 1999 / 2000) (b := 1)
    (K := K₁ * (4 + 98304 * E₁) + 2 * K₁ + 1) (c := η / 4)
    (by norm_num) (by positivity) (by positivity)
  obtain ⟨S_p2, _, hSp2⟩ := exists_rpow_lt_rpow (a := 1999 / 2000) (b := 1)
    (K := 2 * K₁ + 1) (c := 1)
    (by norm_num) (by positivity) (by norm_num)
  let S_exp : ℝ := Real.exp (U_min ^ (4 : ℕ))
  let S_bud : ℝ := max (max 4 S_exp) (max S_p1 S_p2)
  refine ⟨S_bud, (le_max_left _ _).trans (le_max_left _ _), fun s hs => ?_⟩
  dsimp only
  set s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  set u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
  have hs4 : 4 ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs
  have hs_exp : S_exp ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs
  have hs_p1 : S_p1 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hs_p2 : S_p2 ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  have hs0 : 0 < s := by linarith only [hs4]
  have hs1 : 1 ≤ s := by linarith only [hs4]
  have hse1 : Real.exp 1 ≤ s := by linarith only [Real.exp_one_lt_d9, hs4]
  have hlog_ge : U_min ^ (4 : ℕ) ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs_exp
    rwa [Real.log_exp] at this
  have hu₀_ge : U_min ≤ u₀ := by
    have hpow : U_min ^ (4 : ℕ) ≤ u₀ ^ (4 : ℕ) := by
      dsimp only [u₀]; rwa [u0_pow4_eq hs1]
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0)
      (Real.rpow_nonneg (Real.log_nonneg hs1) _) hpow
  have hu₀_100 : 100 ≤ u₀ := hU_ge.trans hu₀_ge
  have hlog_ge1 : 1 ≤ Real.log s := by
    have hU_one : (1 : ℝ) ≤ U_min := by linarith only [hU_ge]
    exact (one_le_pow₀ hU_one).trans hlog_ge
  have hs₀_ge_u₀ : u₀ ≤ s₀ :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
  have hs₀_100 : 100 ≤ s₀ := hu₀_100.trans hs₀_ge_u₀
  have hlog_M₀_nn : 0 ≤ Real.log M₀ := Real.log_nonneg hM₀_ge1
  have hlog_M₁_nn : 0 ≤ Real.log M₁ := Real.log_nonneg hM₁_ge1
  -- Auxiliary exponential dominance bounds from `u₀ ≥ U_min`.
  have hM₀_le_exp_s0 : M₀ ≤ Real.exp s₀ := by
    have hlogM₀_le : Real.log M₀ ≤ s₀ := by
      linarith only [hU_log, hu₀_ge, hs₀_ge_u₀, hlog_M₀_nn, hlog_M₁_nn]
    calc M₀ = Real.exp (Real.log M₀) := (Real.exp_log (by linarith only [hM₀_ge1])).symm
      _ ≤ Real.exp s₀ := Real.exp_le_exp.mpr hlogM₀_le
  have hM₀_le_exp_half : M₀ ≤ Real.exp (0.5 * s₀) := by
    have hlogM₀_le : Real.log M₀ ≤ 0.5 * s₀ := by
      linarith only [hU_log, hu₀_ge, hs₀_ge_u₀, hlog_M₀_nn, hlog_M₁_nn]
    calc M₀ = Real.exp (Real.log M₀) := (Real.exp_log (by linarith only [hM₀_ge1])).symm
      _ ≤ Real.exp (0.5 * s₀) := Real.exp_le_exp.mpr hlogM₀_le
  have hM₁_le_exp_u8 : M₁ ≤ Real.exp (u₀ / 8) := by
    have hlogM₁_le : Real.log M₁ ≤ u₀ / 8 := by
      linarith only [hU_log, hu₀_ge, hlog_M₀_nn, hlog_M₁_nn]
    calc M₁ = Real.exp (Real.log M₁) := (Real.exp_log (by linarith only [hM₁_ge1])).symm
      _ ≤ Real.exp (u₀ / 8) := Real.exp_le_exp.mpr hlogM₁_le
  have h2K_le_exp_u20 : 2 * K ≤ Real.exp (u₀ / 20) := by
    have hK_le : 2 * K ≤ M₁ := by
      dsimp only [M₁]; have : 0 ≤ 4 * K * (4 + 98304 * E₁) / η := by positivity
      linarith only [this, hE₁]
    have hlogK_le : Real.log (2 * K) ≤ u₀ / 20 := by
      have hlm : Real.log (2 * K) ≤ Real.log M₁ := Real.log_le_log (by positivity) hK_le
      linarith only [hlm, hU_log, hu₀_ge, hlog_M₀_nn, hlog_M₁_nn]
    calc 2 * K = Real.exp (Real.log (2 * K)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (u₀ / 20) := Real.exp_le_exp.mpr hlogK_le
  have hexp_u5_le_rpow : Real.exp (u₀ / 5) ≤ s ^ (1 / 2000 : ℝ) := by
    rw [Real.rpow_def_of_pos hs0]
    apply Real.exp_le_exp.mpr
    have hu4 : u₀ ^ (4 : ℕ) = Real.log s := u0_pow4_eq hs1
    have hu3 : (400 : ℝ) ≤ u₀ ^ (3 : ℕ) := by
      have hCubeBound : (100 : ℝ) ^ (3 : ℕ) ≤ u₀ ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hu₀_100 3
      norm_num at hCubeBound; linarith only [hCubeBound]
    have hmul : 400 * u₀ ≤ u₀ ^ (3 : ℕ) * u₀ :=
      mul_le_mul_of_nonneg_right hu3 (by linarith only [hu₀_100])
    have hp4 : u₀ ^ (3 : ℕ) * u₀ = Real.log s := by
      rw [← hu4]; ring
    linarith only [hmul, hp4]
  have hexp_u8_le_rpow : Real.exp (u₀ / 8) ≤ s ^ (1 / 2000 : ℝ) :=
    (Real.exp_le_exp.mpr (by linarith only [hu₀_100])).trans hexp_u5_le_rpow
  intro d₀_init d₁_init r₀_init r₁_init d₀ d₁ l₀ l₁ hd₀i
    hr₀i hd₁i hr₁i hd₀ hd₁ hl₀ hl₁
  have hr₀_pos : 0 < 2 + (r₀_init : ℝ) := by positivity
  have hr₁_pos : 0 < 2 + (r₁_init : ℝ) := by positivity
  have hsE₀_ge1 : (1 : ℝ) ≤ s ^ E₀ := Real.one_le_rpow hs1 (by linarith only [hE₀])
  have hsE₁_ge1 : (1 : ℝ) ≤ s ^ E₁ := Real.one_le_rpow hs1 (by linarith only [hE₁])
  -- Bound `Real.log (2 * l₀ + 1)` and `Real.log (2 + l₀)`.
  have hlog_l0_bound : Real.log (2 * (l₀ : ℝ) + 1) ≤ (4 + 2 * E₀) *
    Real.exp (4 * s₀) := by
    have hl₀_le : 2 * (l₀ : ℝ) + 1 ≤ 3 * (2 + (r₀_init : ℝ)) * s ^ E₀ := by
      have h2l : 2 * (l₀ : ℝ) ≤ 2 * (2 + (r₀_init : ℝ)) *
        s ^ E₀ := by linarith only [hl₀]
      have hge1 : (1 : ℝ) ≤ (2 + (r₀_init : ℝ)) * s ^ E₀ := by
        nlinarith only [hr₀_pos, hsE₀_ge1, Nat.cast_nonneg (α := ℝ) r₀_init]
      linarith only [h2l, hge1]
    have hlog := Real.log_le_log (by positivity) hl₀_le
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hs0 _).ne',
      Real.log_mul (by norm_num) hr₀_pos.ne', Real.log_rpow hs0] at hlog
    have hlog3 : Real.log 3 ≤ 2 * Real.exp (4 * s₀) := by
      have hlog_le'' : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans
        (by norm_num)
      have he : (1 : ℝ) ≤ Real.exp (4 * s₀) := Real.one_le_exp (by linarith only [hs₀_100])
      linarith only [hlog_le'', he]
    have hls := log_le_two_mul_exp_s0 hse1
    have hElogs : E₀ * Real.log s ≤ 2 * E₀ * Real.exp (4 * s₀) := by
      have := mul_le_mul_of_nonneg_left hls (by linarith only [hE₀] : 0 ≤ E₀)
      linarith only [this]
    linarith only [hlog, hlog3, hr₀i, hElogs]
  -- Bound `Real.log (2 * l₁ + 1)` and `Real.log (2 + l₁)`.
  have hlog_l1_bound : Real.log (2 * (l₁ : ℝ) + 1) ≤ (4 + 98304 *
    E₁) * Real.exp (u₀ / 8) := by
    have hl₁_le : 2 * (l₁ : ℝ) + 1 ≤ 7 * (2 + (r₁_init : ℝ)) * s ^ E₁ := by
      have hr5 : (r₁_init : ℝ) + 5 ≤ 3 * (2 + (r₁_init : ℝ)) := by
        linarith only [Nat.cast_nonneg (α := ℝ) r₁_init]
      have h2l : 2 * (l₁ : ℝ) ≤ 6 * (2 + (r₁_init : ℝ)) * s ^ E₁ := by
        have hmul := mul_le_mul_of_nonneg_right hr5 (Real.rpow_pos_of_pos hs0 E₁).le
        linarith only [hl₁, hmul]
      have hge1 : (1 : ℝ) ≤ (2 + (r₁_init : ℝ)) * s ^ E₁ := by
        nlinarith only [hr₁_pos, hsE₁_ge1, Nat.cast_nonneg (α := ℝ) r₁_init]
      linarith only [h2l, hge1]
    have hlog := Real.log_le_log (by positivity) hl₁_le
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hs0 _).ne',
      Real.log_mul (by norm_num) hr₁_pos.ne', Real.log_rpow hs0] at hlog
    have hlog7 : Real.log 7 ≤ 2 * Real.exp (u₀ / 8) := by
      have hlog_le' : Real.log 7 ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he := Real.exp_one_gt_d9
        have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [he, hsq, Real.exp_pos 1]
      have he : (1 : ℝ) ≤ Real.exp (u₀ / 8) := Real.one_le_exp (by linarith only [hu₀_100])
      linarith only [hlog_le', he]
    have hlu := log_le_const_mul_exp_u0 hs1
    have hElogs : E₁ * Real.log s ≤ 98304 * E₁ * Real.exp (u₀ / 8) := by
      have := mul_le_mul_of_nonneg_left hlu (by linarith only [hE₁] : 0 ≤ E₁)
      linarith only [this]
    linarith only [hlog, hlog7, hr₁i, hElogs]
  -- Pool 0 budget bound: `d₀ * log(2 l₀ + 1) ≤ (η / 2) * s`.
  have hpool0 : (d₀ : ℝ) * Real.log (2 * (l₀ : ℝ) + 1) ≤ (η / 2) * s := by
    have hd₀_exp : (d₀ : ℝ) ≤ K * s * Real.exp (-9 * s₀) := by
      have := mul_le_mul_of_nonneg_left hd₀i (by linarith only [hK₀] : 0 ≤ K₀)
      unfold K
      linarith only [hd₀, this]
    have hprod : (d₀ : ℝ) * Real.log (2 * (l₀ : ℝ) + 1) ≤
        (K * (4 + 2 * E₀) * Real.exp (-5 * s₀)) * s := by
      have hlog_nn : 0 ≤ Real.log (2 * (l₀ : ℝ) + 1) :=
        Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) l₀])
      calc (d₀ : ℝ) * Real.log (2 * (l₀ : ℝ) + 1)
          ≤ (K * s * Real.exp (-9 * s₀)) * ((4 + 2 * E₀) * Real.exp (4 * s₀)) :=
            mul_le_mul hd₀_exp hlog_l0_bound hlog_nn (by positivity)
        _ = K * (4 + 2 * E₀) * (Real.exp (-9 * s₀) * Real.exp (4 * s₀)) * s := by ring
        _ = (K * (4 + 2 * E₀) * Real.exp (-5 * s₀)) * s := by
            rw [← Real.exp_add]; ring_nf
    have hcoef : K * (4 + 2 * E₀) * Real.exp (-5 * s₀) ≤ η / 2 := by
      have hM : 2 * K * (4 + 2 * E₀) / η ≤ Real.exp (5 * s₀) := by
        have hK_le : 2 * K * (4 + 2 * E₀) / η ≤ M₀ := by
          dsimp only [M₀]; linarith only [hK, hE₀]
        have hexps₀_le : Real.exp s₀ ≤ Real.exp (5 * s₀) :=
          Real.exp_le_exp.mpr (by linarith only [hs₀_100])
        exact hK_le.trans (hM₀_le_exp_s0.trans hexps₀_le)
      have hmul := mul_le_mul_of_nonneg_right hM (Real.exp_pos (-5 * s₀)).le
      have hcancel : Real.exp (5 * s₀) * Real.exp (-5 * s₀) = 1 := by
        rw [← Real.exp_add]; simp
      rw [hcancel, div_mul_eq_mul_div] at hmul
      have hdiv := (div_le_iff₀ hη).mp hmul
      linarith only [hdiv]
    exact hprod.trans (mul_le_mul_of_nonneg_right hcoef hs0.le)
  -- Pool 1 budget bound: `d₁ * log(2 l₁ + 1) ≤ (η / 2) * s`.
  have hpool1 : (d₁ : ℝ) * Real.log (2 * (l₁ : ℝ) + 1) ≤ (η / 2) * s := by
    have hlog_nn : 0 ≤ Real.log (2 * (l₁ : ℝ) + 1) :=
      Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) l₁])
    have hd₁_exp : (d₁ : ℝ) ≤ K * s * Real.exp (-u₀ / 4) + K₁ *
      s ^ (999 / 1000 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hd₁i (by linarith only [hK₀] : 0 ≤ K₀)
      unfold K
      linarith only [hd₁, this]
    have hpartA : (K * s * Real.exp (-u₀ / 4)) * ((4 + 98304 * E₁) * Real.exp (u₀ / 8)) ≤
        (η / 4) * s := by
      have heq : (K * s * Real.exp (-u₀ / 4)) * ((4 + 98304 * E₁) * Real.exp (u₀ / 8)) =
          (K * (4 + 98304 * E₁) * Real.exp (-(u₀ / 8))) * s := by
        have : Real.exp (-u₀ / 4) * Real.exp (u₀ / 8) = Real.exp (-(u₀ / 8)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = K * (4 + 98304 * E₁) * (Real.exp (-u₀ / 4) *
          Real.exp (u₀ / 8)) * s := by ring
          _ = _ := by rw [this]
      rw [heq]
      have hM : 4 * K * (4 + 98304 * E₁) / η ≤ Real.exp (u₀ / 8) := by
        have hK_le : 4 * K * (4 + 98304 * E₁) / η ≤ M₁ := by
          dsimp only [M₁]; linarith only [hK, hE₁]
        exact hK_le.trans hM₁_le_exp_u8
      have hmul := mul_le_mul_of_nonneg_right hM (Real.exp_pos (-(u₀ / 8))).le
      have hcancel : Real.exp (u₀ / 8) * Real.exp (-(u₀ / 8)) = 1 := by
        rw [← Real.exp_add]; simp
      rw [hcancel, div_mul_eq_mul_div] at hmul
      have hdiv := (div_le_iff₀ hη).mp hmul
      have hcoef : K * (4 + 98304 * E₁) * Real.exp (-(u₀ / 8)) ≤ η /
        4 := by linarith only [hdiv]
      exact mul_le_mul_of_nonneg_right hcoef hs0.le
    have hpartB : (K₁ * s ^ (999 / 1000 : ℝ)) * ((4 + 98304 * E₁) * Real.exp (u₀ / 8)) ≤
        (η / 4) * s := by
      have hK₁_le : (K₁ * s ^ (999 / 1000 : ℝ)) * ((4 + 98304 * E₁) *
        Real.exp (u₀ / 8)) ≤
          (K₁ * (4 + 98304 * E₁)) * s ^ (1999 / 2000 : ℝ) := by
        have hpow : s ^ (999 / 1000 : ℝ) * s ^ (1 / 2000 : ℝ) = s ^ (1999 / 2000 : ℝ) := by
          rw [← Real.rpow_add hs0]; norm_num
        calc (K₁ * s ^ (999 / 1000 : ℝ)) * ((4 + 98304 * E₁) * Real.exp (u₀ / 8))
            = (K₁ * (4 + 98304 * E₁) * s ^ (999 / 1000 : ℝ)) * Real.exp (u₀ / 8) := by ring
          _ ≤ (K₁ * (4 + 98304 * E₁) * s ^ (999 / 1000 : ℝ)) * s ^ (1 / 2000 : ℝ) :=
              mul_le_mul_of_nonneg_left hexp_u8_le_rpow (by positivity)
          _ = (K₁ * (4 + 98304 * E₁)) * (s ^ (999 / 1000 : ℝ) *
            s ^ (1 / 2000 : ℝ)) := by ring
          _ = (K₁ * (4 + 98304 * E₁)) * s ^ (1999 / 2000 : ℝ) := by rw [hpow]
      have hSp1Spec := hSp1 s hs_p1
      rw [Real.rpow_one] at hSp1Spec
      have hK₁_le' : K₁ * (4 + 98304 * E₁) ≤ K₁ * (4 + 98304 * E₁) +
        2 * K₁ + 1 := by linarith only [hK₁]
      have hpow' := mul_le_mul_of_nonneg_right hK₁_le' (Real.rpow_nonneg hs0.le (1999 / 2000 :
        ℝ))
      linarith only [hK₁_le, hSp1Spec, hpow']
    have hprod := mul_le_mul hd₁_exp hlog_l1_bound hlog_nn (by positivity)
    linarith only [hprod, hpartA, hpartB]
  -- Now prove the four separated tail inequalities.
  have hd₀_sharp : (d₀ : ℝ) ≤ s * Real.exp (-8 * s₀) := by
    have hd₀_le : (d₀ : ℝ) ≤ K * (s * Real.exp (-9 * s₀)) :=
      by
        have hg := mul_le_mul_of_nonneg_left hd₀i (by linarith only [hK₀] : 0 ≤ K₀)
        unfold K
        linarith only [hd₀, hg]
    have hK_exp : K ≤ Real.exp s₀ :=
      (by dsimp only [M₀]; have : 0 ≤ 2 * K * (4 + 2 * E₀) / η := by positivity;
          linarith only [this, hE₀] : K ≤ M₀).trans hM₀_le_exp_s0
    calc (d₀ : ℝ) ≤ K * (s * Real.exp (-9 * s₀)) := hd₀_le
      _ ≤ Real.exp s₀ * (s * Real.exp (-9 * s₀)) :=
          mul_le_mul_of_nonneg_right hK_exp (by positivity)
      _ = s * (Real.exp s₀ * Real.exp (-9 * s₀)) := by ring
      _ = s * Real.exp (-8 * s₀) := by rw [← Real.exp_add]; ring_nf
  have hl₀_sharp : Real.log (2 + (l₀ : ℝ)) ≤ Real.exp (4.5 * s₀) := by
    have hle : 2 + (l₀ : ℝ) ≤ 2 * (l₀ : ℝ) + 1 ∨ l₀ = 0 := by
      rcases eq_or_ne l₀ 0 with rfl | hne
      · exact Or.inr rfl
      · left; have : (1 : ℝ) ≤ (l₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        linarith only [this]
    have hlog_le : Real.log (2 + (l₀ : ℝ)) ≤ (4 + 2 * E₀) * Real.exp (4 * s₀) := by
      rcases hle with h | rfl
      · exact (Real.log_le_log (by positivity) h).trans hlog_l0_bound
      · have hlog2 : Real.log (2 + ((0 : ℕ) : ℝ)) ≤ 2 := by
          simp only [Nat.cast_zero, add_zero]
          exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have he : (1 : ℝ) ≤ Real.exp (4 * s₀) :=
          Real.one_le_exp (by linarith only [hs₀_100])
        nlinarith only [hlog2, he, hE₀]
    have hcoef : 4 + 2 * E₀ ≤ Real.exp (0.5 * s₀) :=
      (by dsimp only [M₀]; have : 0 ≤ 2 * K * (4 + 2 * E₀) / η := by positivity;
          linarith only [this, hK] : 4 + 2 * E₀ ≤ M₀).trans hM₀_le_exp_half
    calc Real.log (2 + (l₀ : ℝ)) ≤ (4 + 2 * E₀) * Real.exp (4 * s₀) := hlog_le
      _ ≤ Real.exp (0.5 * s₀) * Real.exp (4 * s₀) :=
          mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      _ = Real.exp (4.5 * s₀) := by rw [← Real.exp_add]; ring_nf
  have hd₁_sharp : (d₁ : ℝ) ≤ s * Real.exp (-u₀ / 5) := by
    have hA : K₀ * (d₁_init : ℝ) ≤ (1 / 2) * (s * Real.exp (-u₀ / 5)) := by
      have hK₀_le : K₀ * (d₁_init : ℝ) ≤ K * (s * Real.exp (-u₀ / 4)) :=
        by
          have hg := mul_le_mul_of_nonneg_left hd₁i (by linarith only [hK₀] : 0 ≤ K₀)
          unfold K
          linarith only [hg]
      have hK_le : K ≤ (1 / 2) * Real.exp (u₀ / 20) := by linarith only [h2K_le_exp_u20]
      calc K₀ * (d₁_init : ℝ) ≤ K * (s * Real.exp (-u₀ / 4)) := hK₀_le
        _ ≤ ((1 / 2) * Real.exp (u₀ / 20)) * (s * Real.exp (-u₀ / 4)) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = (1 / 2) * (s * (Real.exp (u₀ / 20) * Real.exp (-u₀ / 4))) := by ring
        _ = (1 / 2) * (s * Real.exp (-u₀ / 5)) := by
          rw [← Real.exp_add, show u₀ / 20 + -u₀ / 4 = -u₀ / 5 by ring]
    have hB : K₁ * s ^ (999 / 1000 : ℝ) ≤ (1 / 2) * (s * Real.exp (-u₀ / 5)) := by
      have hmul : (2 * K₁) * s ^ (999 / 1000 : ℝ) * Real.exp (u₀ / 5) ≤ s := by
        have hK₁_le : (2 * K₁) * s ^ (999 / 1000 : ℝ) * Real.exp (u₀ / 5) ≤
            (2 * K₁ + 1) * s ^ (1999 / 2000 : ℝ) := by
          have hpow : s ^ (999 / 1000 : ℝ) * s ^ (1 / 2000 : ℝ) = s ^ (1999 / 2000 : ℝ) := by
            rw [← Real.rpow_add hs0]; norm_num
          have hle : (2 * K₁) * s ^ (1999 / 2000 : ℝ) ≤ (2 * K₁ +
            1) * s ^ (1999 / 2000 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only []) (Real.rpow_nonneg hs0.le _)
          calc (2 * K₁) * s ^ (999 / 1000 : ℝ) * Real.exp (u₀ / 5)
              ≤ (2 * K₁) * s ^ (999 / 1000 : ℝ) * s ^ (1 / 2000 : ℝ) :=
                mul_le_mul_of_nonneg_left hexp_u5_le_rpow (by positivity)
            _ = (2 * K₁) * (s ^ (999 / 1000 : ℝ) * s ^ (1 / 2000 : ℝ)) := by ring
            _ = (2 * K₁) * s ^ (1999 / 2000 : ℝ) := by rw [hpow]
            _ ≤ (2 * K₁ + 1) * s ^ (1999 / 2000 : ℝ) := hle
        have hSp2Spec := hSp2 s hs_p2
        rw [Real.rpow_one, one_mul] at hSp2Spec
        exact hK₁_le.trans hSp2Spec
      have hexp := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-u₀ / 5)).le
      have hcancel : Real.exp (u₀ / 5) * Real.exp (-u₀ / 5) = 1 := by
        rw [← Real.exp_add, show u₀ / 5 + -u₀ / 5 = 0 by ring, Real.exp_zero]
      have hrew : (2 * K₁) * s ^ (999 / 1000 : ℝ) * Real.exp (u₀ / 5) * Real.exp (-u₀ / 5) =
          2 * (K₁ * s ^ (999 / 1000 : ℝ)) := by
        rw [mul_assoc _ (Real.exp (u₀ / 5)), hcancel, mul_one]; ring
      linarith only [hexp, hrew]
    linarith only [hd₁, hA, hB]
  have hl₁_sharp : Real.log (2 + (l₁ : ℝ)) ≤ Real.exp (u₀ / 7) := by
    have hle : 2 + (l₁ : ℝ) ≤ 2 * (l₁ : ℝ) + 1 ∨ l₁ = 0 := by
      rcases eq_or_ne l₁ 0 with rfl | hne
      · exact Or.inr rfl
      · left; have : (1 : ℝ) ≤ (l₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        linarith only [this]
    have hlog_le : Real.log (2 + (l₁ : ℝ)) ≤ (4 + 98304 * E₁) * Real.exp (u₀ / 8) := by
      rcases hle with h | rfl
      · exact (Real.log_le_log (by positivity) h).trans hlog_l1_bound
      · simp only [Nat.cast_zero, add_zero]
        have hlog2 : Real.log 2 ≤ 2 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have he : (1 : ℝ) ≤ Real.exp (u₀ / 8) :=
          Real.one_le_exp (by linarith only [hu₀_100])
        nlinarith only [hlog2, he, hE₁]
    have hcoef : 4 + 98304 * E₁ ≤ Real.exp (u₀ / 56) := by
      have hE₁_le : 4 + 98304 * E₁ ≤ M₁ := by
        dsimp only [M₁]; have : 0 ≤ 4 * K * (4 + 98304 * E₁) / η := by positivity
        linarith only [this, hK]
      have hlm : Real.log (4 + 98304 * E₁) ≤ Real.log M₁ :=
        Real.log_le_log (by positivity) hE₁_le
      have hlogE₁_le : Real.log (4 + 98304 * E₁) ≤ u₀ / 56 := by
        linarith only [hlm, hU_log, hu₀_ge, hlog_M₀_nn]
      calc 4 + 98304 * E₁ = Real.exp (Real.log (4 + 98304 * E₁)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (u₀ / 56) := Real.exp_le_exp.mpr hlogE₁_le
    calc Real.log (2 + (l₁ : ℝ)) ≤ (4 + 98304 * E₁) * Real.exp (u₀ / 8) := hlog_le
      _ ≤ Real.exp (u₀ / 56) * Real.exp (u₀ / 8) :=
          mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      _ = Real.exp (u₀ / 7) := by rw [← Real.exp_add]; congr 1; ring
  exact ⟨by linarith only [hpool0, hpool1], hd₀_sharp, hl₀_sharp, hd₁_sharp, hl₁_sharp⟩

/-! ### Packaged `(C, ε, γ)`-only parameters and two-pool outer-cleaning driver -/

/-- Packaged `(C, ε, γ_out)`-only asymptotic parameters for the two-pool linear-cover
reduction. -/
structure TwoPoolParameters (C ε γ_out : ℝ) where
  /-- Target asymptotic slope `Real.log 5 / Real.sqrt (1 / 2 - ε)`. -/
  α : ℝ
  /-- Strict margin between `Real.sqrt 2 * Real.log 5` and `α`. -/
  ηGap : ℝ
  /-- Linear multiplier `60 + 6 * C` for normalization radius. -/
  kT : ℝ
  /-- Entropy root-density parameter. -/
  γ : ℝ
  /-- Normalization depth parameter. -/
  d : ℕ
  /-- Upper bound on outer cleaning rounds. -/
  rMax : ℕ
  /-- Contraction constant `4 / absContractRate`. -/
  cT : ℝ
  /-- Dense degree slack parameter. -/
  ηDeg : ℝ
  /-- Mark-budget constant per absorption step. -/
  kSt : ℝ
  /-- Pool-0 mark growth factor `(6 ^ d) ^ rMax`. -/
  K₀ : ℝ
  /-- Per-round radius exponent. -/
  lossInc : ℝ
  /-- Total pool-0 radius exponent. -/
  E₀ : ℝ
  /-- Total pool-1 radius exponent. -/
  E₁ : ℝ
  /-- Pool-1 additive mark multiplier. -/
  K₁ : ℝ
  /-- Exception count multiplier `2000 ^ 6`. -/
  kExc : ℝ
  /-- Degree-miss multiplier `35 * kExc`. -/
  kDmiss : ℝ
  /-- Separation-radius multiplier. -/
  kLsep : ℝ
  /-- Combined auxiliary multiplier. -/
  kMul : ℝ
  /-- Master threshold on `s = Real.sqrt |A|`. -/
  sMaster : ℝ
  /-- Master threshold on `(Nat.card G).minFac`. -/
  P₀ : ℕ
  hα_sq : α ^ 2 = (Real.log 5) ^ 2 / (1 / 2 - ε)
  hα_nn : 0 ≤ α
  hη0 : 0 < ηGap
  hη_le : ηGap ≤ 1 / 4
  hη_α : Real.sqrt 2 * Real.log 5 + 2 * ηGap ≤ α
  hKt_eq : kT = 60 + 6 * C
  hγ0 : 0 < γ
  hγ_ent : γ * (1 + Real.log (1 + kT / γ)) ≤ ηGap / 4
  hd_pos : 0 < d
  hd_ge : (4 * C + 16) / γ ≤ (d : ℝ)
  hd_out : 3 / γ_out ≤ (d : ℝ)
  hRmax_ge : 4 * (C + 2) * (d : ℝ) + 4 ≤ (rMax : ℝ)
  hCT_eq : cT = 4 / absContractRate
  hCT_pos : 0 < cT
  hηdeg0 : 0 < ηDeg
  hηdeg1 : ηDeg ≤ 1 / 2
  hηdeg_small : 4 * ηDeg * (Real.log 3) ^ 2 ≤ ηGap * Real.log 5 / 8
  hKst0 : 0 < kSt
  hK₀_eq : K₀ = ((6 ^ d : ℕ) : ℝ) ^ rMax
  hK₀_ge1 : 1 ≤ K₀
  hEstep_eq : lossInc = cT * Real.log 13 + 3
  hEstep_ge1 : 1 ≤ lossInc
  hE₀_eq : E₀ = ((rMax : ℝ) + 1) * lossInc + 10
  hE₁_eq : E₁ = ((rMax : ℝ) + 1) * (lossInc + 1) + 10
  hE₀_ge1 : 1 ≤ E₀
  hE₁_ge1 : 1 ≤ E₁
  hK₁_eq : K₁ = ((rMax : ℝ) + 2) * K₀ + 2
  hK₁_nn : 0 ≤ K₁
  hKexc_eq : kExc = (2000 : ℝ) ^ 6
  hKDmiss_eq : kDmiss = 35 * kExc
  hKLsep_eq : kLsep = max (684 * (42 : ℝ) ^ d) (4 * (C + 3) * 171)
  hKmul_eq : kMul = max (500 * kT * (7 : ℝ) ^ d + 2000 * (C + 3)) (12 *
    (K₁ + 2 * K₀ + 4) + 100)
  hSmaster_ge4 : 4 ≤ sMaster
  hP₀_den : 6 ^ d + 1 ≤ P₀
  hP₀_pow : 2 ^ (7 * (Nat.ceil sMaster + 1) ^ 2 + 30) + 1 ≤ P₀
  hstep_bud : ∀ s : ℝ, sMaster ≤ s → ∀ v u : ℕ,
    (v : ℝ) ≤ (C + 2) * s → (u : ℝ) ≤ (C + 2) * s ^ (9 / 5 : ℝ) →
    markBudget (s ^ (-(1 / 200 : ℝ))) v u ≤ kSt * s ^ (199 / 200 : ℝ)
  hbud : ∀ s : ℝ, sMaster ≤ s →
    let s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
    let u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
    ∀ d₀_init d₁_init r₀_init r₁_init d₀ d₁ l₀ l₁ : ℕ,
      (d₀_init : ℝ) ≤ 2 * s * Real.exp (-9 * s₀) →
      Real.log (2 + (r₀_init : ℝ)) ≤ 2 * Real.exp (4 * s₀) →
      (d₁_init : ℝ) ≤ 2 * s * Real.exp (-u₀ / 4) →
      Real.log (2 + (r₁_init : ℝ)) ≤ 2 * Real.exp (u₀ / 8) →
      (d₀ : ℝ) ≤ K₀ * (d₀_init : ℝ) →
      (d₁ : ℝ) ≤ K₀ * (d₁_init : ℝ) + K₁ * s ^ (999 / 1000 : ℝ) →
      (l₀ : ℝ) ≤ ((r₀_init : ℝ) + 2) * s ^ E₀ →
      (l₁ : ℝ) ≤ ((r₁_init : ℝ) + 5) * s ^ E₁ →
      (d₀ : ℝ) * Real.log (2 * (l₀ : ℝ) + 1) + (d₁ : ℝ) *
        Real.log (2 * (l₁ : ℝ) + 1) ≤
        (ηGap / 8) * s ∧
      (d₀ : ℝ) ≤ s * Real.exp (-8 * s₀) ∧
      Real.log (2 + (l₀ : ℝ)) ≤ Real.exp (4.5 * s₀) ∧
      (d₁ : ℝ) ≤ s * Real.exp (-u₀ / 5) ∧
      Real.log (2 + (l₁ : ℝ)) ≤ Real.exp (u₀ / 7)
  hSexc1_le : ∀ s : ℝ, sMaster ≤ s →
    (4 * kExc + 10) * s ^ (21 / 250 : ℝ) ≤ (1 / 2) * s ^ (4 / 5 : ℝ)
  hSexc2_le : ∀ s : ℝ, sMaster ≤ s →
    (3 * kExc + 10) * s ^ (21 / 250 : ℝ) ≤ (1 / 2) * s ^ (1 / 2 : ℝ)
  hSfl_le : ∀ s : ℝ, sMaster ≤ s →
    (48 * 288 / cMinAbs) * s ^ (3 / 100 : ℝ) ≤ 1 * s ^ (1 / 2 : ℝ)
  hSm1_le : ∀ s : ℝ, sMaster ≤ s →
    56 * (C + 3) * (2000 * (40 + 36 * (C + 2))) * s ^ (1997 / 2000 : ℝ) ≤
      (1 / 4) * s ^ (999 / 1000 : ℝ)
  hSm2_le : ∀ s : ℝ, sMaster ≤ s →
    (cT * 500 * kSt) * s ^ (199 / 200 + 1 / 500 : ℝ) ≤ (1 / 4) * s ^ (999 / 1000 : ℝ)
  hSm3_le : ∀ s : ℝ, sMaster ≤ s → 1 * s ^ (1 / 2 : ℝ) ≤ (1 /
    4) * s ^ (999 / 1000 : ℝ)
  hSR1_le : ∀ s : ℝ, sMaster ≤ s → (5 * kLsep + 20) * s ^ (1 : ℝ) ≤ 1 * s ^ (2 : ℝ)
  hSdeg_le : ∀ s : ℝ, sMaster ≤ s →
    (C + 2) * (2000 : ℝ) ^ 2 * s ^ (1 + 14 / 500 : ℝ) ≤ (ηGap / 10) * s ^ (2 : ℝ)
  hSca1_le : ∀ s : ℝ, sMaster ≤ s →
    4 * kDmiss * (Real.log 5) ^ 2 * s ^ (21 / 250 : ℝ) ≤ (ηGap *
      Real.log 5 / 16) * s ^ (1 : ℝ)
  hSca2_le : ∀ s : ℝ, sMaster ≤ s →
    (12 * kExc + 16) * (Real.log 3) ^ 2 * s ^ (21 / 250 : ℝ) ≤
      (ηGap * Real.log 5 / 16) * s ^ (1 / 2 : ℝ)
  hSrt_le : ∀ s : ℝ, sMaster ≤ s →
    (10 + kDmiss * (1 + 1 / ηDeg)) * s ^ (1 / 2 : ℝ) ≤ (1 / (d : ℝ)) * s ^ (1 : ℝ)
  hSlogm_le : ∀ s : ℝ, sMaster ≤ s → 20 * s ^ (1 / 2 : ℝ) ≤ (1 / 8) * s ^ (1 : ℝ)
  hSmul_le : ∀ s : ℝ, sMaster ≤ s → kMul * s ^ (1 : ℝ) ≤ 1 * s ^ (2 : ℝ)
  hSc1_le : ∀ s : ℝ, sMaster ≤ s →
    (100 * (C + 3) + 4 * Real.log 3 / ηGap + 20 * (d : ℝ) + 4 * kDmiss) * s ^ (0 : ℝ) ≤
      1 * s ^ (1 : ℝ)

/-- The two error pools admit a common choice of parameters below the half-square threshold. -/
lemma exists_twoPoolParameters (C ε γ_out : ℝ) (hC : 0 < C) (hε : 0 < ε)
    (htriv : 0 < 1 / 2 - ε) :
    Nonempty (TwoPoolParameters C ε γ_out) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  let α : ℝ := Real.sqrt ((Real.log 5) ^ 2 / (1 / 2 - ε))
  have hα_sq : α ^ 2 = (Real.log 5) ^ 2 / (1 / 2 - ε) := Real.sq_sqrt (by positivity)
  have hα_nn : 0 ≤ α := Real.sqrt_nonneg _
  have hα_gt : Real.sqrt 2 * Real.log 5 < α := by
    have hlog_lt : 2 * (Real.log 5) ^ 2 < (Real.log 5) ^ 2 / (1 / 2 - ε) := by
      rw [lt_div_iff₀ htriv]
      nlinarith only [hε, sq_pos_of_pos hlog5_pos]
    have hsqrtlog_eq : (Real.sqrt 2 * Real.log 5) ^ 2 = 2 * (Real.log 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith only [hlog_lt, hsqrtlog_eq, hα_sq, hα_nn]
  let η_gap : ℝ := min (1 / 4) ((α - Real.sqrt 2 * Real.log 5) / 2)
  have hη0 : 0 < η_gap := lt_min (by norm_num) (by linarith only [hα_gt])
  have hη_le : η_gap ≤ 1 / 4 := min_le_left _ _
  have hη_α : Real.sqrt 2 * Real.log 5 + 2 * η_gap ≤ α := by
    have hη_le' : η_gap ≤ (α - Real.sqrt 2 * Real.log 5) / 2 := min_le_right _ _
    linarith only [hη_le']
  let K_t : ℝ := 60 + 6 * C
  obtain ⟨γ, hγ0, _, hγ_ent⟩ := exists_entropy_gamma (η := η_gap / 4) (K := K_t)
    (by linarith only [hη0]) (by dsimp only [K_t]; positivity)
  let d : ℕ := max (Nat.ceil ((4 * C + 16) / γ)) (Nat.ceil (3 / γ_out)) + 10
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hd_ge : (4 * C + 16) / γ ≤ (d : ℝ) := by
    have hlog_lt := Nat.le_ceil ((4 * C + 16) / γ)
    have hceil_le : (Nat.ceil ((4 * C + 16) / γ) : ℝ) ≤ (d : ℝ) := by
      dsimp only [d]
      have : Nat.ceil ((4 * C + 16) / γ) ≤
          max (Nat.ceil ((4 * C + 16) / γ)) (Nat.ceil (3 / γ_out)) + 10 :=
        (le_max_left _ _).trans (Nat.le_add_right _ 10)
      exact_mod_cast this
    exact hlog_lt.trans hceil_le
  have hd_out : 3 / γ_out ≤ (d : ℝ) := by
    have hlog_lt := Nat.le_ceil (3 / γ_out)
    have hceil_le : (Nat.ceil (3 / γ_out) : ℝ) ≤ (d : ℝ) := by
      dsimp only [d]
      have : Nat.ceil (3 / γ_out) ≤
          max (Nat.ceil ((4 * C + 16) / γ)) (Nat.ceil (3 / γ_out)) + 10 :=
        (le_max_right _ _).trans (Nat.le_add_right _ 10)
      exact_mod_cast this
    exact hlog_lt.trans hceil_le
  let k_den : ℕ := 6 ^ d
  have hk_ge1 : 1 ≤ k_den := Nat.one_le_pow d 6 (by decide)
  let R_max : ℕ := Nat.ceil (4 * (C + 2) * (d : ℝ)) + 4
  have hRmax_ge : 4 * (C + 2) * (d : ℝ) + 4 ≤ (R_max : ℝ) := by
    have hlog_lt := Nat.le_ceil (4 * (C + 2) * (d : ℝ))
    dsimp only [R_max]; push_cast; linarith only [hlog_lt]
  let C_T : ℝ := 4 / absContractRate
  have hCT_pos : 0 < C_T := div_pos (by norm_num) absContractRate_pos
  let η_deg : ℝ := min (1 / 2) (η_gap * Real.log 5 / (32 * ((Real.log 3) ^ 2 + 1)))
  have hηdeg0 : 0 < η_deg := lt_min (by norm_num) (by positivity)
  have hηdeg1 : η_deg ≤ 1 / 2 := min_le_left _ _
  have hηdeg_small : 4 * η_deg * (Real.log 3) ^ 2 ≤ η_gap * Real.log 5 / 8 := by
    have hη_le' : η_deg ≤ η_gap * Real.log 5 / (32 * ((Real.log 3) ^ 2 + 1)) :=
      min_le_right _ _
    have hpos : 0 < (Real.log 3) ^ 2 + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hη_le' (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg (Real.log 3))
    have hfrac : (Real.log 3) ^ 2 / ((Real.log 3) ^ 2 + 1) ≤ 1 := by
      rw [div_le_one hpos]; linarith only []
    have heq : 4 * (η_gap * Real.log 5 / (32 * ((Real.log 3) ^ 2 + 1))) * (Real.log 3) ^ 2 =
        (η_gap * Real.log 5 / 8) * ((Real.log 3) ^ 2 / ((Real.log 3) ^ 2 + 1)) := by
      field_simp; ring
    calc 4 * η_deg * (Real.log 3) ^ 2
        ≤ (η_gap * Real.log 5 / 8) * ((Real.log 3) ^ 2 / ((Real.log 3) ^ 2 + 1)) := by
          linarith only [hmul, heq]
      _ ≤ η_gap * Real.log 5 / 8 := mul_le_of_le_one_right (by positivity) hfrac
  obtain ⟨K_st, hKst0, S_st, _, hstep_bud⟩ := markBudget_rpow_bound hC
  let K₀ : ℝ := (k_den : ℝ) ^ R_max
  have hK₀_ge1 : 1 ≤
    K₀ := by dsimp only [K₀]; exact_mod_cast Nat.one_le_pow R_max k_den hk_ge1
  let growth : ℝ := C_T * Real.log 13 + 3
  have hEstep_ge1 : 1 ≤ growth := by
    have : 0 ≤ C_T * Real.log 13 := mul_nonneg hCT_pos.le (Real.log_nonneg (by norm_num))
    dsimp only [growth]; linarith only [this]
  let E₀ : ℝ := ((R_max : ℝ) + 1) * growth + 10
  let E₁ : ℝ := ((R_max : ℝ) + 1) * (growth + 1) + 10
  have hE₀_ge1 : 1 ≤ E₀ := by
    have hnn : 0 ≤ ((R_max : ℝ) + 1) * growth := by positivity
    dsimp only [E₀]; linarith only [hnn]
  have hE₁_ge1 : 1 ≤ E₁ := by
    have hnn : 0 ≤ ((R_max : ℝ) + 1) * (growth + 1) := by positivity
    dsimp only [E₁]; linarith only [hnn]
  let K₁ : ℝ := ((R_max : ℝ) + 2) * K₀ + 2
  have hK₁_nn : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  obtain ⟨S_bud, hSbud4, hbud⟩ :=
    twoPool_subexp_budget_bound (K₀ := K₀) (K₁ := K₁) (E₀ :=
      E₀) (E₁ := E₁) (η := η_gap / 8)
      hK₀_ge1 hK₁_nn hE₀_ge1 hE₁_ge1 (by linarith only [hη0])
  let K_exc : ℝ := (2000 : ℝ) ^ 6
  let K_Dmiss : ℝ := 35 * K_exc
  let K_Lsep : ℝ := max (684 * (42 : ℝ) ^ d) (4 * (C + 3) * 171)
  let K_mul : ℝ :=
    max (500 * K_t * (7 : ℝ) ^ d + 2000 * (C + 3)) (12 * (K₁ + 2 * K₀ + 4) + 100)
  obtain ⟨S_exc1, _, hSexc1_le⟩ := exists_rpow_lt_rpow (a := 21 / 250) (b := 4 / 5)
    (K := 4 * K_exc + 10) (c := 1 / 2) (by norm_num) (by positivity) (by norm_num)
  obtain ⟨S_exc2, _, hSexc2_le⟩ := exists_rpow_lt_rpow (a := 21 / 250) (b := 1 / 2)
    (K := 3 * K_exc + 10) (c := 1 / 2) (by norm_num) (by positivity) (by norm_num)
  obtain ⟨S_fl, _, hSfl_le⟩ := exists_rpow_lt_rpow (a := 3 / 100) (b := 1 / 2)
    (K := 48 * 288 / cMinAbs) (c := 1) (by norm_num)
    (by have := cMinAbs_pos; positivity) (by norm_num)
  obtain ⟨S_m1, _, hSm1_le⟩ := exists_rpow_lt_rpow (a := 1997 / 2000) (b := 999 / 1000)
    (K := 56 * (C + 3) * (2000 * (40 + 36 * (C + 2)))) (c := 1 / 4)
    (by norm_num) (by positivity) (by norm_num)
  obtain ⟨S_m2, _, hSm2_le⟩ := exists_rpow_lt_rpow (a := 199 / 200 + 1 / 500) (b := 999 / 1000)
    (K := C_T * 500 * K_st) (c := 1 / 4) (by norm_num) (by positivity) (by norm_num)
  obtain ⟨S_m3, _, hSm3_le⟩ := exists_rpow_lt_rpow (a := 1 / 2) (b := 999 / 1000)
    (K := 1) (c := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨S_R1, _, hSR1_le⟩ := exists_rpow_lt_rpow (a := 1) (b := 2)
    (K := 5 * K_Lsep + 20) (c := 1) (by norm_num) (by positivity) (by norm_num)
  obtain ⟨S_deg, _, hSdeg_le⟩ := exists_rpow_lt_rpow (a := 1 + 14 / 500) (b := 2)
    (K := (C + 2) * (2000 : ℝ) ^ 2) (c := η_gap / 10)
    (by norm_num) (by positivity) (by linarith only [hη0])
  obtain ⟨S_ca1, _, hSca1_le⟩ := exists_rpow_lt_rpow (a := 21 / 250) (b := 1)
    (K := 4 * K_Dmiss * (Real.log 5) ^ 2) (c := η_gap * Real.log 5 / 16)
    (by norm_num) (by positivity) (by positivity)
  obtain ⟨S_ca2, _, hSca2_le⟩ := exists_rpow_lt_rpow (a := 21 / 250) (b := 1 / 2)
    (K := (12 * K_exc + 16) * (Real.log 3) ^ 2) (c := η_gap * Real.log 5 / 16)
    (by norm_num) (by positivity) (by positivity)
  obtain ⟨S_rt, _, hSrt_le⟩ := exists_rpow_lt_rpow (a := 1 / 2) (b := 1)
    (K := 10 + K_Dmiss * (1 + 1 / η_deg)) (c := 1 / (d : ℝ))
    (by norm_num) (by positivity) (by positivity)
  obtain ⟨S_logm, _, hSlogm_le⟩ := exists_rpow_lt_rpow (a := 1 / 2) (b := 1)
    (K := 20) (c := 1 / 8) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨S_mul, _, hSmul_le⟩ := exists_rpow_lt_rpow (a := 1) (b := 2)
    (K := K_mul) (c := 1) (by norm_num) (by positivity) (by norm_num)
  obtain ⟨S_c1, _, hSc1_le⟩ := exists_rpow_lt_rpow (a := 0) (b := 1)
    (K := 100 * (C + 3) + 4 * Real.log 3 / η_gap + 20 * (d : ℝ) + 4 * K_Dmiss)
    (c := 1) (by norm_num) (by positivity) (by norm_num)
  let L1 : ℝ := max (max S_bud S_st) (max S_exc1 S_exc2)
  let L2 : ℝ := max (max S_fl S_m1) (max S_m2 S_m3)
  let R1 : ℝ := max (max S_R1 S_deg) (max S_ca1 S_ca2)
  let R2 : ℝ := max (max S_rt S_logm) (max S_mul S_c1)
  let S_master : ℝ := max (max L1 L2) (max R1 R2)
  let P₀ : ℕ := max (6 ^ d + 1) (2 ^ (7 * (Nat.ceil S_master + 1) ^ 2 + 30) + 1)
  have hS_L1 : L1 ≤ S_master := (le_max_left L1 L2).trans (le_max_left _ _)
  have hS_L2 : L2 ≤ S_master := (le_max_right L1 L2).trans (le_max_left _ _)
  have hS_R1 : R1 ≤ S_master := (le_max_left R1 R2).trans (le_max_right _ _)
  have hS_R2 : R2 ≤ S_master := (le_max_right R1 R2).trans (le_max_right _ _)
  exact ⟨{
    α, ηGap := η_gap, kT := K_t, γ, d, rMax := R_max, cT := C_T, ηDeg :=
      η_deg, kSt := K_st, K₀,
    lossInc := growth, E₀, E₁, K₁, kExc := K_exc, kDmiss := K_Dmiss, kLsep := K_Lsep,
    kMul := K_mul, sMaster := S_master, P₀,
    hα_sq, hα_nn, hη0, hη_le, hη_α,
    hKt_eq := rfl, hγ0, hγ_ent, hd_pos, hd_ge, hd_out, hRmax_ge,
    hCT_eq := rfl, hCT_pos, hηdeg0, hηdeg1, hηdeg_small, hKst0,
    hK₀_eq := rfl, hK₀_ge1, hEstep_eq := rfl, hEstep_ge1,
    hE₀_eq := rfl, hE₁_eq := rfl, hE₀_ge1, hE₁_ge1,
    hK₁_eq := rfl, hK₁_nn,
    hKexc_eq := rfl, hKDmiss_eq := rfl, hKLsep_eq := rfl, hKmul_eq := rfl,
    hSmaster_ge4 := hSbud4.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hS_L1),
    hP₀_den := le_max_left _ _,
    hP₀_pow := le_max_right _ _,
    hstep_bud := fun s hs => hstep_bud s
      ((((le_max_right _ _).trans (le_max_left _ _)).trans hS_L1).trans hs),
    hbud := fun s hs => hbud s
      ((((le_max_left _ _).trans (le_max_left _ _)).trans hS_L1).trans hs),
    hSexc1_le := fun s hs => hSexc1_le s
      ((((le_max_left _ _).trans (le_max_right _ _)).trans hS_L1).trans hs),
    hSexc2_le := fun s hs => hSexc2_le s
      ((((le_max_right _ _).trans (le_max_right _ _)).trans hS_L1).trans hs),
    hSfl_le := fun s hs => hSfl_le s
      ((((le_max_left _ _).trans (le_max_left _ _)).trans hS_L2).trans hs),
    hSm1_le := fun s hs => hSm1_le s
      ((((le_max_right _ _).trans (le_max_left _ _)).trans hS_L2).trans hs),
    hSm2_le := fun s hs => hSm2_le s
      ((((le_max_left _ _).trans (le_max_right _ _)).trans hS_L2).trans hs),
    hSm3_le := fun s hs => hSm3_le s
      ((((le_max_right _ _).trans (le_max_right _ _)).trans hS_L2).trans hs),
    hSR1_le := fun s hs => hSR1_le s
      ((((le_max_left _ _).trans (le_max_left _ _)).trans hS_R1).trans hs),
    hSdeg_le := fun s hs => hSdeg_le s
      ((((le_max_right _ _).trans (le_max_left _ _)).trans hS_R1).trans hs),
    hSca1_le := fun s hs => hSca1_le s
      ((((le_max_left _ _).trans (le_max_right _ _)).trans hS_R1).trans hs),
    hSca2_le := fun s hs => hSca2_le s
      ((((le_max_right _ _).trans (le_max_right _ _)).trans hS_R1).trans hs),
    hSrt_le := fun s hs => hSrt_le s
      ((((le_max_left _ _).trans (le_max_left _ _)).trans hS_R2).trans hs),
    hSlogm_le := fun s hs => hSlogm_le s
      ((((le_max_right _ _).trans (le_max_left _ _)).trans hS_R2).trans hs),
    hSmul_le := fun s hs => hSmul_le s
      ((((le_max_left _ _).trans (le_max_right _ _)).trans hS_R2).trans hs),
    hSc1_le := fun s hs => hSc1_le s
      ((((le_max_right _ _).trans (le_max_right _ _)).trans hS_R2).trans hs) }⟩

/-- The strict size bound leaves a positive margin in the lower bound on `log P`. -/
lemma TwoPoolParameters.price_floor {C ε γ : ℝ} (p : TwoPoolParameters C ε γ)
    {s : ℝ} {n P : ℕ}
    (htriv : 0 < 1 / 2 - ε) (hs_sq : s ^ 2 = (n : ℝ)) (hs_nn : 0 ≤ s)
    (hp : 0 < P) (hgood : (n : ℝ) < (1 / 2 - ε) * (Real.log P / Real.log 5) ^ 2) :
    (Real.sqrt 2 * Real.log 5 + 2 * p.ηGap) * s < Real.log P := by
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hp_lt : p.α ^ 2 * s ^ 2 < (Real.log (P : ℝ)) ^ 2 := by
    rw [p.hα_sq, hs_sq]
    rw [div_pow] at hgood
    have hdiv : (n : ℝ) * (Real.log 5) ^ 2 / (1 / 2 - ε) <
        (Real.log (P : ℝ)) ^ 2 := (div_lt_iff₀ htriv).mpr (by
      have h' : (n : ℝ) * (Real.log 5) ^ 2 <
          (Real.log (P : ℝ)) ^ 2 * (1 / 2 - ε) := by
        have : (1 / 2 - ε) * ((Real.log (P : ℝ)) ^ 2 / (Real.log 5) ^ 2) =
            ((1 / 2 - ε) * (Real.log (P : ℝ)) ^ 2) / (Real.log 5) ^ 2 := by
          ring
        rw [this, lt_div_iff₀ (sq_pos_of_pos hlog5_pos)] at hgood
        linarith only [hgood]
      linarith only [h'])
    calc (Real.log 5) ^ 2 / (1 / 2 - ε) * (n : ℝ)
        = (n : ℝ) * (Real.log 5) ^ 2 / (1 / 2 - ε) := by ring
      _ < (Real.log (P : ℝ)) ^ 2 := hdiv
  have hlogP_nn : 0 ≤ Real.log (P : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hp)
  have hαs_lt : p.α * s < Real.log (P : ℝ) := by
    by_contra hle; push Not at hle
    have hsq := pow_le_pow_left₀ hlogP_nn hle 2
    rw [mul_pow] at hsq
    linarith only [hsq, hp_lt]
  have hmul := mul_le_mul_of_nonneg_right p.hη_α hs_nn
  linarith only [hmul, hαs_lt]

/-- At the starting scale each error alphabet has at most `s` letters. -/
lemma TwoPoolParameters.initial_sizes {C ε γ : ℝ} (p : TwoPoolParameters C ε γ)
    {s : ℝ} {a b R₀ R₁ : ℕ}
    (hs_ge : p.sMaster ≤ s) (hs0 : 0 < s) (hlog_s_pos : 0 < Real.log s)
    (hD₀_le : (a : ℝ) ≤ 2 * s * Real.exp (-9 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hR₀_le : Real.log (2 + (R₀ : ℝ)) ≤ 2 * Real.exp (4 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hS₁_le : (b : ℝ) ≤ 2 * s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 4))
    (hR₁_le : Real.log (2 + (R₁ : ℝ)) ≤ 2 * Real.exp (((Real.log s) ^ ((1 :
      ℝ) / 4)) / 8)) :
    (a : ℝ) ≤ s ∧ (b : ℝ) ≤ s := by
  have hbase := p.hbud s hs_ge a b R₀ R₁ a b 0 0
    hD₀_le hR₀_le hS₁_le hR₁_le (le_mul_of_one_le_left (by positivity) p.hK₀_ge1)
    ((le_mul_of_one_le_left (by positivity) p.hK₀_ge1).trans
      (le_add_of_nonneg_right (mul_nonneg p.hK₁_nn (by positivity))))
    (by rw [Nat.cast_zero]; positivity) (by rw [Nat.cast_zero]; positivity)
  have hD₀_le_s : (a : ℝ) ≤ s := by
    refine hbase.2.1.trans (mul_le_of_le_one_right hs0.le (Real.exp_le_one_iff.mpr ?_))
    have := Real.rpow_nonneg hlog_s_pos.le ((3 : ℝ) / 5)
    linarith only [this]
  have hS₁_le_s : (b : ℝ) ≤ s := by
    refine hbase.2.2.2.1.trans (mul_le_of_le_one_right hs0.le (Real.exp_le_one_iff.mpr ?_))
    have := Real.rpow_nonneg hlog_s_pos.le ((1 : ℝ) / 4)
    linarith only [this]
  exact ⟨hD₀_le_s, hS₁_le_s⟩

end

end TripleSums
