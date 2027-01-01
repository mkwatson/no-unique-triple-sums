/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.CoreSeparation
public import TripleSums.CoreAbsorption

/-!
We bound the volume needed to absorb a wing for both small and large alphabets. (Section 7 of
the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise

/-! ### ClosedBox from `Uniform A 3 2` and multi-pool non-locking -/

/-- Any `(3, 2)`-uniform set `A` forms a `ClosedBox` when repeated across `Fin 3`. -/
lemma closedBox_const_of_uniform {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hU : Uniform A 3 2) :
    ClosedBox (fun _ : Fin 3 => A) := by
  intro a haA
  let ma : Multiset G := ↑(List.ofFn a)
  obtain ⟨W, hW2, hW⟩ := hU (∑ i : Fin 3, a i) (sum_mem_nsmul_of_mem haA)
  obtain ⟨m₁, hm₁, m₂, hm₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
  obtain ⟨mb, hmbW, hmb_ne⟩ : ∃ mb ∈ W, mb ≠ ma := by
    by_cases hleft : m₁ = ma
    · exact ⟨m₂, hm₂, fun hright => hne12 (hleft.trans hright.symm)⟩
    · exact ⟨m₁, hm₁, hleft⟩
  obtain ⟨hmb_card, hmb_sub, hmb_sum⟩ := hW mb hmbW
  obtain ⟨l, rfl⟩ := Quotient.exists_rep mb
  have hl_len : l.length = 3 := by simpa using hmb_card
  let b : Fin 3 → G := fun i => l[i.val]'(hl_len.symm ▸ i.isLt)
  have hofFn_b : List.ofFn b = l := List.ext_getElem (by simp [hl_len]) (fun i hi _ => by
    have hi3 : i < 3 := by simpa [hl_len] using hi
    rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · omega)
  refine ⟨b, fun i => hmb_sub (b i) (Multiset.mem_coe.mpr (List.getElem_mem _)), ?_, ?_⟩
  · intro hba
    apply hmb_ne
    change (l : Multiset G) = ↑(List.ofFn a)
    rw [← hofFn_b, hba]
  · have hsum_ofFn : ∑ i : Fin 3, b i = (List.ofFn b).sum := by
      have hlist : List.ofFn b = [b 0, b 1, b 2] := by
        simp only [List.ofFn_succ, List.ofFn_zero]; rfl
      rw [hlist, Fin.sum_univ_three]; simp [add_assoc]
    calc ∑ i : Fin 3, b i = (List.ofFn b).sum := hsum_ofFn
      _ = l.sum := by rw [hofFn_b]
      _ = (l : Multiset G).sum := by simp
      _ = ∑ i : Fin 3, a i := hmb_sum

/-- General non-locking criterion for an arbitrary ball `B` containing `0`, via
`closedBox_minFac_le`. -/
theorem no_closed_box_of_ball {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (B : Finset G) (k : ℕ) (hk : 1 ≤ k) (h0B : (0 : G) ∈ B)
    (hdom_log : 2 * Real.log ((k • B).card : ℝ) < (k : ℝ) * Real.log (3 / 2 : ℝ))
    (hP_log : Real.log (((3 * k) • B).card : ℝ) < Real.log ((Nat.card G).minFac : ℝ)) :
    ∀ (U : Fin 3 → Finset G) (x : Fin 3 → G),
      (∀ i, (U i).Nonempty) →
      (∀ i, U i ⊆ {x i} + B) →
      ¬ ClosedBox U := by
  intro U x hne hsub hclosed
  have h0kB : (0 : G) ∈ k • B := zero_mem_nsmul_of_zero h0B k
  have hcard_pos : (0 : ℝ) < ((k • B).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0kB⟩
  have hdom_nat : (3 - 1) ^ k * (k • B).card ^ (3 - 1) < 3 ^ k := by
    have hlog_ineq : Real.log (((2 : ℝ) ^ k) * ((k • B).card : ℝ) ^ 2) <
        Real.log ((3 : ℝ) ^ k) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      rw [Real.log_div (by norm_num) (by norm_num)] at hdom_log
      push_cast at hdom_log ⊢
      linarith only [hdom_log]
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_ineq
  have hmin_le : (Nat.card G).minFac ≤ ((3 * k) • B).card :=
    closedBox_minFac_le (by decide : 2 ≤ 3) B U x hne hsub hclosed hk hdom_nat
  have hP_pos : (0 : ℝ) < ((Nat.card G).minFac : ℝ) := by
    exact_mod_cast Nat.minFac_pos (Nat.card G)
  have hlog_le : Real.log ((Nat.card G).minFac : ℝ) ≤ Real.log (((3 * k) • B).card : ℝ) :=
    Real.log_le_log hP_pos (by exact_mod_cast hmin_le)
  linarith only [hlog_le, hP_log]

private lemma nsmul_cost2Ball_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (E₀ P : Finset G) (k r : ℕ) :
    k • cost2Ball E₀ P r ⊆ (k * r) • E₀ + signedBall (k * r) P := by
  induction k with
  | zero =>
    intro x hx
    simp only [zero_smul, Finset.mem_zero] at hx
    subst hx
    simpa [zero_mul] using Finset.add_mem_add (Finset.mem_zero.mpr rfl)
      (zero_mem_radius_ball 0 P)
  | succ k ih =>
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := Finset.mem_add.mp (ih hu)
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := Finset.mem_add.mp hv
    rw [show a₁ + b₁ + (a₂ + b₂) = (a₁ + a₂) + (b₁ + b₂) by abel]
    refine Finset.add_mem_add ?_ ?_
    · rw [Nat.succ_mul, add_nsmul]; exact Finset.add_mem_add ha₁ ha₂
    · rw [Nat.succ_mul]
      exact add_mem_signedBall hb₁ hb₂

lemma log_card_nsmul_cost2Ball_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {E₀ P : Finset G} (h0E₀ : (0 : G) ∈ E₀) (k r : ℕ) :
    Real.log ((k • cost2Ball E₀ P r).card : ℝ) ≤
      Real.log (((k * r) • E₀).card : ℝ) + Real.log ((signedBall (k *
        r) P).card : ℝ) := by
  have hleft : (k • cost2Ball E₀ P r).card ≤
      ((k * r) • E₀).card * (signedBall (k * r) P).card :=
    (Finset.card_le_card (nsmul_cost2Ball_subset E₀ P k r)).trans Finset.card_add_le
  have hpos1 : (0 : ℝ) < ((k • cost2Ball E₀ P r).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr
      ⟨0, zero_mem_nsmul_of_zero (zero_mem_cost2Ball h0E₀ P r) k⟩
  have hpos2 : (0 : ℝ) < (((k * r) • E₀).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0,
      zero_mem_nsmul_of_zero h0E₀ (k * r)⟩
  have hpos3 : (0 : ℝ) < ((signedBall (k * r) P).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, zero_mem_radius_ball (k * r) P⟩
  have hcast : ((k • cost2Ball E₀ P r).card : ℝ) ≤
      (((k * r) • E₀).card : ℝ) * ((signedBall (k * r) P).card : ℝ) := by
    exact_mod_cast hleft
  calc Real.log ((k • cost2Ball E₀ P r).card : ℝ)
      ≤ Real.log ((((k * r) • E₀).card : ℝ) * ((signedBall (k *
        r) P).card : ℝ)) :=
        Real.log_le_log hpos1 hcast
    _ = Real.log (((k * r) • E₀).card : ℝ) +
          Real.log ((signedBall (k * r) P).card : ℝ) :=
        Real.log_mul hpos2.ne' hpos3.ne'

/-! ### Analytic ball-volume bounds for Pools 0, subexponential 1, and small-linear -/

lemma log_three_halves_gt' : (0.4 : ℝ) < Real.log (3 / 2 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp := Real.exp_bound' (x := (0.4 : ℝ)) (n := 4) (by norm_num) (by norm_num) (by decide)
  simp [Finset.sum_range_succ, Nat.factorial] at hexp; norm_num at hexp ⊢; linarith only [hexp]

private lemma log_four_gt_one' : (1 : ℝ) < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp := Real.exp_bound' (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num) (by decide)
  simp [Finset.sum_range_succ, Nat.factorial] at hexp; norm_num at hexp ⊢; linarith only [hexp]

private lemma log_1000_lt_7' : Real.log 1000 < 7 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7) 13
  simp [Finset.sum_range_succ, Nat.factorial] at hexp; norm_num at hexp ⊢; linarith only [hexp]

private lemma log_eight_sevenths_gt' : (0.13 : ℝ) < Real.log (8 / 7 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp := Real.exp_bound' (x := (0.13 : ℝ)) (n := 4) (by norm_num) (by norm_num) (by decide)
  simp [Finset.sum_range_succ, Nat.factorial] at hexp; norm_num at hexp ⊢; linarith only [hexp]

lemma log5_gt_16' : (1.6 : ℝ) < Real.log 5 := by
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

private lemma pow4_gt_rpow' {s : ℝ} {q : ℕ} (hs1 : 1 < s) (hq : 40 * Real.log s ≤ (q : ℝ)) :
    s ^ (40 : ℝ) < (4 : ℝ) ^ q := by
  have hs0 : 0 < s := by linarith only [hs1]
  have hlogs_pos : 0 < Real.log s := Real.log_pos hs1
  rw [Real.rpow_def_of_pos hs0, show (4 : ℝ) ^ q = Real.exp ((q : ℝ) * Real.log 4) by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
  exact Real.exp_lt_exp.mpr (by nlinarith only [hq, hlogs_pos, log_four_gt_one'])

lemma u0_bounds {s : ℝ} (eb : LargeScaleBounds s) :
    let u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
    (10 : ℝ) ^ (6 : ℕ) ≤ u₀ ∧
    1000 * Real.log s ≤ 0.01 * Real.exp (u₀ / 2) ∧
    200 * Real.log s ≤ Real.exp (u₀ / 8) ∧
    s ^ ((9995 : ℝ) / 10000) ≤ s * Real.exp (-u₀ / 2) := by
  dsimp only
  set u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
  have hlogs_pos : 0 < Real.log s := by linarith only [eb.hlogs_25]
  have hu0_ge : (10 : ℝ) ^ (6 : ℕ) ≤ u₀ := by
    have hpow_le : ((10 : ℝ) ^ (24 : ℕ)) ^ ((1 : ℝ) / 4) ≤ u₀ :=
      Real.rpow_le_rpow (by positivity)
        (by have : (10 : ℝ) ^ (24 : ℕ) ≤ (10 : ℝ) ^ (25 : ℕ) := by norm_num
            linarith only [this, eb.hlogs_25]) (by norm_num)
    have hpow_eq : ((10 : ℝ) ^ (24 : ℕ)) ^ ((1 : ℝ) / 4) = (10 : ℝ) ^ (6 : ℕ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 24, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (10 : ℝ) 6]; norm_num
    linarith only [hpow_le, hpow_eq]
  have hu0_1e6 : (1000000 : ℝ) ≤ u₀ := by
    simpa [show (10 : ℝ) ^ (6 : ℕ) = 1000000 by norm_num] using hu0_ge
  have hu0_pow4 : u₀ ^ (4 : ℕ) = Real.log s := by
    dsimp only [u₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hlogs_pos.le]; norm_num
  have hFuelBound : 1000 * Real.log s ≤ 0.01 * Real.exp (u₀ / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u₀ / 2) 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one] at hsum
    have h6_le : (u₀ / 2) ^ (6 : ℕ) / 720 ≤ Real.exp (u₀ / 2) := by
      have hp : 0 ≤ 1 + u₀ / 2 + (u₀ / 2) ^ 2 / 2 + (u₀ / 2) ^ 3 / 6 +
          (u₀ / 2) ^ 4 / 24 + (u₀ / 2) ^ 5 / 120 := by positivity
      linarith only [hsum, hp]
    have hdeg6 : 1000 * u₀ ^ (4 : ℕ) ≤ 0.01 * ((u₀ / 2) ^ (6 : ℕ) / 720) := by
      have hu2 : (1000000000000 : ℝ) ≤ u₀ ^ (2 : ℕ) := by nlinarith only [hu0_1e6]
      have hu4_nn : 0 ≤ u₀ ^ (4 : ℕ) := by positivity
      have hrewrite : 0.01 * ((u₀ / 2) ^ (6 : ℕ) / 720) =
          (0.01 / (64 * 720)) * u₀ ^ (2 : ℕ) * u₀ ^ (4 : ℕ) := by ring
      rw [hrewrite]
      have hcoeff : (1000 : ℝ) ≤ (0.01 / (64 * 720)) * u₀ ^ (2 :
        ℕ) := by linarith only [hu2]
      exact mul_le_mul_of_nonneg_right hcoeff hu4_nn
    rw [hu0_pow4] at hdeg6
    linarith only [hdeg6, h6_le]
  have hLogBound : 200 * Real.log s ≤ Real.exp (u₀ / 8) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u₀ / 8) 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one] at hsum
    have h6_le : (u₀ / 8) ^ (6 : ℕ) / 720 ≤ Real.exp (u₀ / 8) := by
      have hp : 0 ≤ 1 + u₀ / 8 + (u₀ / 8) ^ 2 / 2 + (u₀ / 8) ^ 3 / 6 +
          (u₀ / 8) ^ 4 / 24 + (u₀ / 8) ^ 5 / 120 := by positivity
      linarith only [hsum, hp]
    have hdeg6 : 200 * u₀ ^ (4 : ℕ) ≤ (u₀ / 8) ^ (6 : ℕ) / 720 := by
      have hu2 : (1000000000000 : ℝ) ≤ u₀ ^ (2 : ℕ) := by nlinarith only [hu0_1e6]
      have hu4_nn : 0 ≤ u₀ ^ (4 : ℕ) := by positivity
      have hrewrite : (u₀ / 8) ^ (6 : ℕ) / 720 =
          (1 / (262144 * 720)) * u₀ ^ (2 : ℕ) * u₀ ^ (4 : ℕ) := by ring
      rw [hrewrite]
      have hcoeff : (200 : ℝ) ≤ (1 / (262144 * 720)) * u₀ ^ (2 :
        ℕ) := by linarith only [hu2]
      exact mul_le_mul_of_nonneg_right hcoeff hu4_nn
    rw [hu0_pow4] at hdeg6
    linarith only [hdeg6, h6_le]
  have hrpow : s ^ ((9995 : ℝ) / 10000) ≤ s * Real.exp (-u₀ / 2) := by
    have hexpu₀_le : Real.exp (u₀ / 2) ≤ s ^ ((5 : ℝ) / 10000) := by
      rw [Real.rpow_def_of_pos eb.hs_pos]
      have hu_le : u₀ ≤ Real.log s / 10000 := by
        have hu2 : (1000000000000 : ℝ) ≤ u₀ ^ (2 : ℕ) := by nlinarith only [hu0_1e6]
        have hu3 : (1000000000000000000 : ℝ) ≤ u₀ ^ (3 : ℕ) := by
          have : u₀ ^ (3 : ℕ) = u₀ ^ (2 : ℕ) * u₀ := by ring
          rw [this]; nlinarith only [hu0_1e6, hu2]
        have hu_pos : 0 < u₀ := by linarith only [hu0_1e6]
        have hu₀_eq : u₀ ^ (4 : ℕ) = u₀ ^ (3 : ℕ) * u₀ := by ring
        rw [← hu0_pow4, hu₀_eq]
        nlinarith only [hu3, hu_pos]
      exact Real.exp_le_exp.mpr (by linarith only [hu_le, hlogs_pos])
    have hs_le : s ^ ((9995 : ℝ) / 10000) * Real.exp (u₀ / 2) ≤ s := by
      calc s ^ ((9995 : ℝ) / 10000) * Real.exp (u₀ / 2)
          ≤ s ^ ((9995 : ℝ) / 10000) * s ^ ((5 : ℝ) / 10000) :=
            mul_le_mul_of_nonneg_left hexpu₀_le (Real.rpow_nonneg eb.hs_pos.le _)
        _ = s ^ (((9995 : ℝ) / 10000) + (5 : ℝ) / 10000) := (Real.rpow_add eb.hs_pos _ _).symm
        _ = s := by norm_num
    have hexp := mul_le_mul_of_nonneg_right hs_le (Real.exp_pos (-u₀ / 2)).le
    rw [mul_assoc, ← Real.exp_add, show u₀ / 2 + -u₀ / 2 = 0 by ring,
      Real.exp_zero, mul_one] at hexp
    exact hexp
  exact ⟨hu0_ge, hFuelBound, hLogBound, hrpow⟩

lemma log_card_pool0_le {G : Type} [AddCommGroup G] [DecidableEq G]
    {s : ℝ} (eb : LargeScaleBounds s) {F₀ : Finset G} {r₀ mul_r m : ℕ}
    (hm3 : m ≤ 3) (hF₀ : (F₀.card : ℝ) ≤ s * Real.exp (-13 *
      (Real.log s) ^ ((3 : ℝ) / 5)))
    (hr₀ : Real.log (2 + (r₀ : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hmul : (mul_r : ℝ) ≤ s ^ (200 : ℝ)) :
    Real.log ((signedBall (m * Nat.ceil s * mul_r * r₀) F₀).card :
      ℝ) ≤ 0.01 * s := by
  set s₀ : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by positivity) eb.hs0_15
  let k : ℕ := Nat.ceil s
  have hk_hi : (k : ℝ) ≤ 2 * s := by
    have hk_lt : (k : ℝ) < s + 1 := Nat.ceil_lt_add_one eb.hs_pos.le
    linarith only [hk_lt, eb.hs_gt1]
  rw [signedBall_eq_ballOn]
  set B : ℝ := s * Real.exp (-13 * s₀)
  have hB_pos : 0 < B := by have := eb.hs_pos; positivity
  have hr₀_le : (r₀ : ℝ) ≤ Real.exp (Real.exp (3.6 * s₀)) := by
    have hr₀_le' : 2 + (r₀ : ℝ) ≤ Real.exp (Real.exp (3.6 * s₀)) := by
      have := Real.exp_le_exp.mpr hr₀
      rwa [Real.exp_log (by positivity)] at this
    linarith only [hr₀_le']
  set M : ℝ := 6 * s ^ (201 : ℝ) * Real.exp (Real.exp (3.6 * s₀))
  have hM_pos : 0 < M := by have := eb.hs_pos; positivity
  have hNM : ((m * k * mul_r * r₀ : ℕ) : ℝ) ≤ M := by
    have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
    have hmk : (m : ℝ) * (k : ℝ) ≤ 6 * s := by nlinarith only [hm_le, hk_hi, eb.hs_pos]
    have hs201 : s * s ^ (200 : ℝ) = s ^ (201 : ℝ) := by
      calc s * s ^ (200 : ℝ) = s ^ (1 : ℝ) * s ^ (200 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ ((1 : ℝ) + 200) := (Real.rpow_add eb.hs_pos _ _).symm
        _ = s ^ (201 : ℝ) := by norm_num
    push_cast
    calc (m : ℝ) * (k : ℝ) * (mul_r : ℝ) * (r₀ : ℝ)
        ≤ (6 * s) * s ^ (200 : ℝ) * Real.exp (Real.exp (3.6 * s₀)) :=
          mul_le_mul (mul_le_mul hmk hmul (Nat.cast_nonneg _) (by linarith only [eb.hs_pos]))
            hr₀_le (Nat.cast_nonneg _) (by have := eb.hs_pos; positivity)
      _ = M := by dsimp only [M]; rw [mul_assoc 6, hs201]
  have hvol := log_card_signedBall_le_of_le hB_pos hM_pos hF₀ hNM
  have hdiv_eq : M / (2 * B) = 3 * s ^ (200 : ℝ) * Real.exp (13 * s₀ +
    Real.exp (3.6 * s₀)) := by
    dsimp only [M, B]
    have hne : s ≠ 0 := eb.hs_pos.ne'
    have hs201 : s ^ (201 : ℝ) = s * s ^ (200 : ℝ) := by
      calc s ^ (201 : ℝ) = s ^ ((1 : ℝ) + 200) := by norm_num
        _ = s ^ (1 : ℝ) * s ^ (200 : ℝ) := Real.rpow_add eb.hs_pos _ _
        _ = s * s ^ (200 : ℝ) := by rw [Real.rpow_one]
    rw [hs201, show -13 * s₀ = -(13 * s₀) by ring, Real.exp_add, Real.exp_neg]
    field_simp [hne]; ring
  have hlog_term : 1 + Real.log (1 + M / (2 * B)) ≤ 3 * Real.exp (3.6 * s₀) := by
    rw [hdiv_eq]
    have h1_le : (1 : ℝ) ≤ s ^ (200 : ℝ) * Real.exp (13 * s₀ + Real.exp (3.6 * s₀)) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow eb.hs_gt1.le (by norm_num))
        (Real.one_le_exp (by positivity))
    have harg : 1 + 3 * s ^ (200 : ℝ) * Real.exp (13 * s₀ + Real.exp (3.6 * s₀)) ≤
        4 * s ^ (200 : ℝ) * Real.exp (13 * s₀ + Real.exp (3.6 *
          s₀)) := by linarith only [h1_le]
    have hlog1 := Real.log_le_log (by have := eb.hs_pos; positivity) harg
    rw [Real.log_mul (by have := eb.hs_pos; positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by have := eb.hs_pos; positivity), Real.log_rpow eb.hs_pos,
      Real.log_exp] at hlog1
    have hlog4 : Real.log 4 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h13_le : 4 + 13 * s₀ ≤ Real.exp (3.5 * s₀) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 3.5 * s₀) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one] at hsum
      nlinarith only [hsum, eb.hs0_15]
    have h35_36 : Real.exp (3.5 * s₀) ≤ Real.exp (3.6 * s₀) :=
      Real.exp_le_exp.mpr (by linarith only [eb.hs0_15])
    linarith only [hlog1, hlog4, h13_le, eb.hlogs_le_exp35, h35_36, eb.hlogs_25]
  have hexp_dec : 6 * Real.exp (-13 * s₀) * Real.exp (3.6 * s₀) ≤ 0.01 := by
    rw [mul_assoc, ← Real.exp_add, show -13 * s₀ + 3.6 * s₀ = -(9.4 * s₀) by ring,
      Real.exp_neg,
      mul_inv_le_iff₀ (Real.exp_pos _)]
    have hadd := Real.add_one_le_exp (9.4 * s₀)
    nlinarith only [hadd, eb.hs0_15]
  have hB_le : 2 * B * (1 + Real.log (1 + M / (2 * B))) ≤
      s * (6 * Real.exp (-13 * s₀) * Real.exp (3.6 * s₀)) := by
    have hm := mul_le_mul_of_nonneg_left hlog_term (by positivity : 0 ≤ 2 * B)
    dsimp only [B] at hm; linarith only [hm]
  have hs_le : s * (6 * Real.exp (-13 * s₀) * Real.exp (3.6 * s₀)) ≤ 0.01 * s := by
    nlinarith only [hexp_dec, eb.hs_pos]
  linarith only [hvol, hB_le, hs_le]

lemma log_card_subexp_pool_le {G : Type} [AddCommGroup G] [DecidableEq G]
    {s : ℝ} (eb : LargeScaleBounds s) {P : Finset G} {r m : ℕ}
    (hm3 : m ≤ 3)
    (hP : (P.card : ℝ) ≤ 2 * s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 2))
    (hr : (r : ℝ) ≤ s ^ (200 : ℝ)) :
    Real.log ((signedBall (m * Nat.ceil s * r) P).card : ℝ) ≤ 0.01 * s := by
  set u₀ : ℝ := (Real.log s) ^ ((1 : ℝ) / 4)
  have ⟨hu0_ge, hFuelBound, _, _⟩ := u0_bounds eb
  have hu0_pos : 0 < u₀ := lt_of_lt_of_le (by positivity) hu0_ge
  let k : ℕ := Nat.ceil s
  have hk_hi : (k : ℝ) ≤ 2 * s := by
    have hk_lt : (k : ℝ) < s + 1 := Nat.ceil_lt_add_one eb.hs_pos.le
    linarith only [hk_lt, eb.hs_gt1]
  rw [signedBall_eq_ballOn]
  set B : ℝ := 2 * s * Real.exp (-u₀ / 2)
  have hB_pos : 0 < B := by have := eb.hs_pos; positivity
  set M : ℝ := 6 * s ^ (201 : ℝ)
  have hM_pos : 0 < M := by have := eb.hs_pos; positivity
  have hNM : ((m * k * r : ℕ) : ℝ) ≤ M := by
    have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
    have hmk : (m : ℝ) * (k : ℝ) ≤ 6 * s := by nlinarith only [hm_le, hk_hi, eb.hs_pos]
    have hs201 : s * s ^ (200 : ℝ) = s ^ (201 : ℝ) := by
      calc s * s ^ (200 : ℝ) = s ^ (1 : ℝ) * s ^ (200 : ℝ) := by rw [Real.rpow_one]
        _ = s ^ ((1 : ℝ) + 200) := (Real.rpow_add eb.hs_pos _ _).symm
        _ = s ^ (201 : ℝ) := by norm_num
    push_cast
    calc (m : ℝ) * (k : ℝ) * (r : ℝ) ≤ (6 * s) * s ^ (200 : ℝ) :=
          mul_le_mul hmk hr (Nat.cast_nonneg _) (by linarith only [eb.hs_pos])
      _ = M := by dsimp only [M]; rw [mul_assoc 6, hs201]
  have hvol := log_card_signedBall_le_of_le hB_pos hM_pos hP hNM
  have hdiv_eq : M / (2 * B) = (3 / 2 : ℝ) * s ^ (200 : ℝ) * Real.exp (u₀ / 2) := by
    dsimp only [M, B]
    have hne : s ≠ 0 := eb.hs_pos.ne'
    have hs201 : s ^ (201 : ℝ) = s * s ^ (200 : ℝ) := by
      calc s ^ (201 : ℝ) = s ^ ((1 : ℝ) + 200) := by norm_num
        _ = s ^ (1 : ℝ) * s ^ (200 : ℝ) := Real.rpow_add eb.hs_pos _ _
        _ = s * s ^ (200 : ℝ) := by rw [Real.rpow_one]
    rw [hs201, show -u₀ / 2 = -(u₀ / 2) by ring, Real.exp_neg]; field_simp [hne]; ring
  have hlog_term : 1 + Real.log (1 + M / (2 * B)) ≤ 250 * Real.log s := by
    rw [hdiv_eq]
    have h1_le : (1 : ℝ) ≤ s ^ (200 : ℝ) * Real.exp (u₀ / 2) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow eb.hs_gt1.le (by norm_num))
        (Real.one_le_exp (by positivity))
    have harg : 1 + (3 / 2 : ℝ) * s ^ (200 : ℝ) * Real.exp (u₀ / 2) ≤
        3 * s ^ (200 : ℝ) * Real.exp (u₀ / 2) := by linarith only [h1_le]
    have hlog1 := Real.log_le_log (by have := eb.hs_pos; positivity) harg
    rw [Real.log_mul (by have := eb.hs_pos; positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by have := eb.hs_pos; positivity), Real.log_rpow eb.hs_pos,
      Real.log_exp] at hlog1
    have hlog3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hu_le : u₀ ≤ Real.log s := by
      have hu₀_eq : u₀ = (Real.log s) ^ ((1 : ℝ) / 4) := rfl
      have hlogs_le : (Real.log s) ^ ((1 : ℝ) / 4) ≤ (Real.log s) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [eb.hlogs_25]) (by norm_num)
      rwa [Real.rpow_one] at hlogs_le
    linarith only [hlog1, hlog3, hu_le, eb.hlogs_25]
  have hB_le : 2 * B * (1 + Real.log (1 + M / (2 * B))) ≤
      s * (1000 * Real.log s * Real.exp (-u₀ / 2)) := by
    have hm := mul_le_mul_of_nonneg_left hlog_term (by positivity : 0 ≤ 2 * B)
    dsimp only [B] at hm; linarith only [hm]
  have hlogs_le : 1000 * Real.log s * Real.exp (-u₀ / 2) ≤ 0.01 := by
    rw [show -u₀ / 2 = -(u₀ / 2) by ring, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    exact hFuelBound
  have hs_le : s * (1000 * Real.log s * Real.exp (-u₀ / 2)) ≤ 0.01 * s := by
    have := mul_le_mul_of_nonneg_left hlogs_le eb.hs_pos.le; linarith only [this]
  linarith only [hvol, hB_le, hs_le]

private lemma x_mul_log_four_div_le {x : ℝ} (hx0 : 0 < x) (hxc : x ≤ (10 : ℝ) ^ (-7 : ℤ)) :
    x * Real.log (4 / x) ≤ 8 * (10 : ℝ) ^ (-6 : ℤ) := by
  let u : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (4 / x)))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  have hu8 : u ^ (8 : ℕ) = 4 / x := by
    have hu_eq'' : u ^ (2 : ℕ) = Real.sqrt (Real.sqrt (4 / x)) := Real.sq_sqrt (by positivity)
    have hu_eq' : (u ^ (2 : ℕ)) ^ (2 : ℕ) = Real.sqrt (4 / x) := by
      rw [hu_eq'']; exact Real.sq_sqrt (by positivity)
    have hu_eq : ((u ^ (2 : ℕ)) ^ (2 : ℕ)) ^ (2 : ℕ) = 4 / x := by
      rw [hu_eq']; exact Real.sq_sqrt (by positivity)
    calc u ^ (8 : ℕ) = ((u ^ (2 : ℕ)) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ = 4 / x := hu_eq
  have hlog_le : Real.log (4 / x) ≤ 8 * u := by
    rw [← hu8, Real.log_pow]
    have hleft := Real.log_le_sub_one_of_pos hu_pos
    push_cast; linarith only [hleft]
  have hxu8 : (x * u) ^ (8 : ℕ) ≤ ((10 : ℝ) ^ (-6 : ℤ)) ^ (8 : ℕ) := by
    rw [mul_pow, hu8, show x ^ (8 : ℕ) * (4 / x) = 4 * x ^ (7 : ℕ) by field_simp [hx0.ne']]
    have hx7 : x ^ (7 : ℕ) ≤ ((10 : ℝ) ^ (-7 : ℤ)) ^ (7 : ℕ) :=
      pow_le_pow_left₀ hx0.le hxc 7
    have hnum : 4 * ((10 : ℝ) ^ (-7 : ℤ)) ^ (7 : ℕ) ≤ ((10 :
      ℝ) ^ (-6 : ℤ)) ^ (8 : ℕ) := by
      norm_num
    linarith only [hx7, hnum]
  have hxu : x * u ≤ (10 : ℝ) ^ (-6 : ℤ) := by
    by_contra hlt
    push Not at hlt
    have hpow := pow_lt_pow_left₀ hlt (by positivity) (by decide : 8 ≠ 0)
    linarith only [hpow, hxu8]
  calc x * Real.log (4 / x) ≤ x * (8 * u) := mul_le_mul_of_nonneg_left hlog_le hx0.le
    _ = 8 * (x * u) := by ring
    _ ≤ 8 * (10 : ℝ) ^ (-6 : ℤ) := mul_le_mul_of_nonneg_left hxu (by norm_num)

lemma log_card_small_linear_pool_le {G : Type} [AddCommGroup G] [DecidableEq G]
    {s x C_exp : ℝ} (eb : LargeScaleBounds s) {P : Finset G} {r m A_pow : ℕ}
    (hm3 : m ≤ 3) (hx0 : 0 < x) (hxc : x ≤ (10 : ℝ) ^ (-7 : ℤ))
    (hCexp : 0 ≤ C_exp) (hCexp_hi : C_exp ≤ 175) (hApow : A_pow ≤ 230)
    (hP : (P.card : ℝ) ≤ 4 * x * s)
    (hr : (r : ℝ) ≤ Real.exp C_exp * (4 / x) ^ A_pow) :
    Real.log ((signedBall (m * Nat.ceil s * r) P).card : ℝ) ≤ 0.02 * s := by
  let k : ℕ := Nat.ceil s
  have hk_hi : (k : ℝ) ≤ 2 * s := by
    have hk_lt : (k : ℝ) < s + 1 := Nat.ceil_lt_add_one eb.hs_pos.le
    linarith only [hk_lt, eb.hs_gt1]
  rw [signedBall_eq_ballOn]
  set B : ℝ := 4 * x * s
  have hB_pos : 0 < B := by have := eb.hs_pos; positivity
  set M : ℝ := 6 * s * Real.exp C_exp * (4 / x) ^ A_pow
  have hM_pos : 0 < M := by have := eb.hs_pos; positivity
  have hNM : ((m * k * r : ℕ) : ℝ) ≤ M := by
    have hm_le : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
    have hmk : (m : ℝ) * (k : ℝ) ≤ 6 * s := by nlinarith only [hm_le, hk_hi, eb.hs_pos]
    push_cast
    calc (m : ℝ) * (k : ℝ) * (r : ℝ) ≤ (6 * s) * (Real.exp C_exp * (4 / x) ^ A_pow) :=
          mul_le_mul hmk hr (Nat.cast_nonneg _) (by linarith only [eb.hs_pos])
      _ = M := by dsimp only [M]; ring
  have hvol := log_card_signedBall_le_of_le hB_pos hM_pos hP hNM
  have hdiv_le : M / (2 * B) ≤ 3 * Real.exp C_exp * (4 / x) ^ (A_pow + 1) := by
    dsimp only [M, B]
    have hne_s : s ≠ 0 := eb.hs_pos.ne'
    have hne_x : x ≠ 0 := hx0.ne'
    have hk_lt : (6 * s * Real.exp C_exp * (4 / x) ^ A_pow) / (2 * (4 * x * s)) =
        (3 / 16 : ℝ) * Real.exp C_exp * (4 / x) ^ (A_pow + 1) := by
      rw [pow_succ]; field_simp [hne_s, hne_x]; ring
    rw [hk_lt]
    have hnn : 0 ≤ Real.exp C_exp * (4 / x) ^ (A_pow + 1) := by positivity
    nlinarith only [hnn]
  have h4x_gt1 : (1 : ℝ) ≤ 4 / x := by
    rw [one_le_div hx0]; linarith only [hxc, show (10 : ℝ) ^ (-7 : ℤ) ≤ 4 by norm_num]
  have hlog_term : 1 + Real.log (1 + M / (2 * B)) ≤ 180 + 231 * Real.log (4 / x) := by
    have h1_le : (1 : ℝ) ≤ Real.exp C_exp * (4 / x) ^ (A_pow + 1) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hCexp) (one_le_pow₀ h4x_gt1)
    have harg : 1 + M / (2 * B) ≤ 4 * Real.exp C_exp * (4 / x) ^ (A_pow + 1) := by
      linarith only [hdiv_le, h1_le]
    have hlog1 := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at hlog1
    have hlog4 : Real.log 4 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hA : ((A_pow + 1 : ℕ) : ℝ) ≤ 231 := by
      exact_mod_cast (show A_pow + 1 ≤ 231 by omega)
    have hlog4x_nn : 0 ≤ Real.log (4 / x) := Real.log_nonneg h4x_gt1
    nlinarith only [hlog1, hlog4, hCexp_hi, hA, hlog4x_nn]
  have hxlog := x_mul_log_four_div_le hx0 hxc
  have hB_le : 2 * B * (1 + Real.log (1 + M / (2 * B))) ≤
      8 * s * (180 * x + 231 * (x * Real.log (4 / x))) := by
    have hm := mul_le_mul_of_nonneg_left hlog_term (by positivity : 0 ≤ 2 * B)
    dsimp only [B] at hm; linarith only [hm]
  have hx_le : 8 * (180 * x + 231 * (x * Real.log (4 / x))) ≤ 0.02 := by
    have hxc' : x ≤ 1 / 10000000 := hxc.trans (by norm_num)
    have hxlog' : x * Real.log (4 / x) ≤ 8 / 1000000 := hxlog.trans (by norm_num)
    linarith only [hxc', hxlog']
  have hs_le : 8 * s * (180 * x + 231 * (x * Real.log (4 / x))) ≤ 0.02 * s := by
    have := mul_le_mul_of_nonneg_left hx_le eb.hs_pos.le; linarith only [this]
  linarith only [hvol, hB_le, hs_le]

/-! ### Unified small-wing and large-wing two-pool absorption helpers -/

/-- Small-wing absorption: absorbs `S₀` into Pool 1 when `P₀` has subexponential size `≤ s *
exp (-u₀ / 2) + 1` and `|V ∪ S₀| ≤ s ^ 1.02`, outputting `P_out` of size `≤
  P₀.card + s ^
0.999` and radius `r_out ≤ s ^ 181`. -/
lemma absorb_wing_small
    {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {s : ℝ} (eb : LargeScaleBounds s)
    (hlogP_ge : (1.6 : ℝ) * s < Real.log ((Nat.card G).minFac : ℝ))
    {A V S₀ F₀ P₀ : Finset G} {r₀ : ℕ} {InCore : G → G → Prop} [DecidableRel InCore]
    (hcp : CorePairProp V InCore) (hU : Uniform A 3 2)
    (hF₀ : (F₀.card : ℝ) ≤ s * Real.exp (-13 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hr₀ : Real.log (2 + (r₀ : ℝ)) ≤ Real.exp (3.6 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hP₀ : (P₀.card : ℝ) ≤ s * Real.exp (-((Real.log s) ^ ((1 : ℝ) / 4)) / 2) + 1)
    (hVS_le : ((V ∪ S₀).card : ℝ) ≤ s ^ ((102 : ℝ) / 100))
    (hcov : A ⊆ (coreSumset V InCore ∪ S₀) +
      cost2Ball (signedBall r₀ F₀) P₀ 2) :
    ∃ (P_out : Finset G) (r_out : ℕ),
      1 ≤ r_out ∧
      (P_out.card : ℝ) ≤ (P₀.card : ℝ) + s ^ ((999 : ℝ) / 1000) ∧
      (r_out : ℝ) ≤ s ^ (181 : ℝ) ∧
      A ⊆ coreSumset V InCore + cost2Ball (signedBall r₀ F₀) P_out r_out := by
  have hs0 : 0 < s := eb.hs_pos
  have hs1 : 1 < s := eb.hs_gt1
  have hlogs_pos : 0 < Real.log s := Real.log_pos hs1
  have hrpow_mono : ∀ {a b : ℝ}, a ≤ b → s ^ a ≤ s ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le hs1.le h
  have hconst_le : ∀ {K : ℝ}, K ≤ (10 : ℝ) ^ (50 : ℕ) →
    K ≤ s ^ ((1 : ℝ) / 1000000) := fun h =>
    h.trans eb.hconst_le_rpow
  have h1_le_rpow : ∀ {a : ℝ}, 0 ≤ a → (1 : ℝ) ≤ s ^ a :=
    fun h => Real.one_le_rpow hs1.le h
  set E₀ : Finset G := signedBall r₀ F₀
  have h0E₀ : (0 : G) ∈ E₀ := zero_mem_radius_ball r₀ F₀
  have hsymE₀ : ∀ x ∈ E₀, -x ∈ E₀ := fun _ hx => neg_mem_radius_ball hx
  let d_abs : ℕ := Nat.ceil (s ^ ((22 : ℝ) / 1000))
  let c_abs : ℕ := (V ∪ S₀).card / d_abs + 1
  let q_abs : ℕ := Nat.ceil (40 * Real.log s) + 100
  let fuel : ℕ := Nat.ceil (20 * Real.log s) + 20
  let M_end : ℕ :=
    4 * (7 * (2 * (7 * d_abs ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d_abs ^ 6) + 1) ^ 5 + 1)
  have hd_lo : s ^ ((22 : ℝ) / 1000) ≤ (d_abs : ℝ) := Nat.le_ceil _
  have hd_pos : 0 < d_abs := by
    have : (0 : ℝ) < (d_abs : ℝ) := lt_of_lt_of_le (by positivity) hd_lo
    exact_mod_cast this
  have hd_hi : (d_abs : ℝ) ≤ 2 * s ^ ((22 : ℝ) / 1000) := by
    have hd_lt : (d_abs : ℝ) < s ^ ((22 : ℝ) / 1000) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hd_lt, h1_le_rpow (by norm_num : (0 : ℝ) ≤ (22 : ℝ) / 1000)]
  have hc_pos : 0 < c_abs := Nat.succ_pos _
  have hVS_cd : (V ∪ S₀).card ≤ c_abs * d_abs := by
    have := Nat.div_add_mod (V ∪ S₀).card d_abs; have := Nat.mod_lt (V ∪ S₀).card hd_pos
    dsimp only [c_abs]; nlinarith
  have hc_hi : (c_abs : ℝ) ≤ 2 * s ^ ((998 : ℝ) / 1000) := by
    have hdiv : (((V ∪ S₀).card / d_abs : ℕ) : ℝ) ≤ ((V ∪
      S₀).card : ℝ) / (d_abs : ℝ) :=
      Nat.cast_div_le
    have hcardV_le : ((V ∪ S₀).card : ℝ) / (d_abs : ℝ) ≤ s ^ ((998 : ℝ) / 1000) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hd_pos)]
      calc ((V ∪ S₀).card : ℝ) ≤ s ^ ((102 : ℝ) / 100) := hVS_le
        _ = s ^ ((998 : ℝ) / 1000) * s ^ ((22 : ℝ) / 1000) := by
            rw [← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ ((998 : ℝ) / 1000) * (d_abs : ℝ) :=
          mul_le_mul_of_nonneg_left hd_lo (by positivity)
    have hs_one : (1 : ℝ) ≤ s ^ ((998 : ℝ) / 1000) := h1_le_rpow (by norm_num)
    dsimp only [c_abs]; push_cast; linarith only [hdiv, hcardV_le, hs_one]
  have hq_lo : 40 * Real.log s ≤ (q_abs : ℝ) := by
    have := Nat.le_ceil (40 * Real.log s); dsimp only [q_abs]; push_cast; linarith
  have hq_hi : (q_abs : ℝ) ≤ 50 * Real.log s := by
    have hceil_lt : (Nat.ceil (40 * Real.log s) : ℝ) < 40 * Real.log s + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    dsimp only [q_abs]; push_cast; linarith only [hceil_lt, eb.hlogs_25]
  have hfuel_hi : (fuel : ℝ) ≤ 25 * Real.log s := by
    have hceil_lt : (Nat.ceil (20 * Real.log s) : ℝ) < 20 * Real.log s + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    dsimp only [fuel]; push_cast; linarith only [hceil_lt, eb.hlogs_25]
  have hVS_q : (V ∪ S₀).card ^ 11 * d_abs ^ 7 < 4 ^ q_abs := by
    have hd_s : (d_abs : ℝ) ≤ s := by
      have hconst_le'' : (2 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      calc (d_abs : ℝ) ≤ 2 * s ^ ((22 : ℝ) / 1000) := hd_hi
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((22 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_right hconst_le'' (by positivity)
        _ = s ^ ((1 : ℝ) / 1000000 + (22 : ℝ) / 1000) := (Real.rpow_add hs0 _ _).symm
        _ ≤ s ^ (1 : ℝ) := hrpow_mono (by norm_num)
        _ = s := Real.rpow_one s
    have hV2 : ((V ∪ S₀).card : ℝ) ≤ s ^ (2 : ℝ) :=
      hVS_le.trans (hrpow_mono (by norm_num))
    have hprod : (((V ∪ S₀).card ^ 11 * d_abs ^ 7 : ℕ) : ℝ) ≤ s ^ (40 : ℝ) := by
      push_cast
      calc ((V ∪ S₀).card : ℝ) ^ (11 : ℕ) * (d_abs : ℝ) ^ (7 : ℕ)
          ≤ (s ^ (2 : ℝ)) ^ (11 : ℕ) * s ^ (7 : ℕ) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hV2 11)
              (pow_le_pow_left₀ (by positivity) hd_s 7) (by positivity) (by positivity)
        _ = s ^ (29 : ℝ) := by
            rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s 7,
              ← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ (40 : ℝ) := hrpow_mono (by norm_num)
    exact_mod_cast hprod.trans_lt (pow4_gt_rpow' hs1 hq_lo)
  have hMend_hi : (M_end : ℝ) ≤ s ^ ((950 : ℝ) / 1000) := by
    have hd1 : (1 : ℝ) ≤ (d_abs : ℝ) := by exact_mod_cast hd_pos
    have hd_le : (2 * (7 * (d_abs : ℝ) ^ (7 : ℕ)) + 1) ≤ 15 * (d_abs : ℝ) ^ (7 : ℕ) := by
      have := one_le_pow₀ hd1 (n := 7); linarith only [this]
    have hd_le' : (2 * (6 * (d_abs : ℝ) ^ (6 : ℕ)) + 1) ≤ 15 * (d_abs : ℝ) ^ (7 : ℕ) := by
      have hDegreePow := pow_le_pow_right₀ hd1 (by decide : 6 ≤ 7)
      have := one_le_pow₀ hd1 (n := 7); linarith only [this, hDegreePow]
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
        ≤ 100 * (15 : ℝ) ^ (6 : ℕ) * (2 * s ^ ((22 : ℝ) / 1000)) ^ (42 : ℕ) :=
          hM_le.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_hi 42) (by positivity))
      _ = (100 * (15 : ℝ) ^ (6 : ℕ) * (2 : ℝ) ^ (42 : ℕ)) *
            (s ^ ((22 : ℝ) / 1000)) ^ (42 : ℕ) := by rw [mul_pow]; ring
      _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((924 : ℝ) / 1000) := by
          rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le]
          exact mul_le_mul hK (by norm_num) (by positivity) (by positivity)
      _ = s ^ ((1 : ℝ) / 1000000 + (924 : ℝ) / 1000) := (Real.rpow_add hs0 _ _).symm
      _ ≤ s ^ ((950 : ℝ) / 1000) := hrpow_mono (by norm_num)
  have hAdded_hi : ((fuel * (26 * q_abs * c_abs) + M_end : ℕ) : ℝ) ≤
    s ^ ((999 : ℝ) / 1000) := by
    have hFabs : ((fuel * (26 * q_abs * c_abs) : ℕ) : ℝ) ≤ s ^ ((9985 : ℝ) / 10000) := by
      have hK : (70000 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      have hfuel_le : ((fuel * (26 * q_abs * c_abs) : ℕ) : ℝ) ≤
          70000 * Real.log s * Real.log s * s ^ ((998 : ℝ) / 1000) := by
        push_cast
        have hm : (fuel : ℝ) * (26 * (q_abs : ℝ) * (c_abs : ℝ)) ≤
            (25 * Real.log s) * (26 * (50 * Real.log s) * (2 * s ^ ((998 : ℝ) / 1000))) :=
          mul_le_mul hfuel_hi
            (mul_le_mul (mul_le_mul_of_nonneg_left hq_hi (by norm_num)) hc_hi
              (by positivity) (by positivity)) (by positivity) (by positivity)
        have hnn : 0 ≤ Real.log s * Real.log s * s ^ ((998 : ℝ) / 1000) := by positivity
        linarith only [hm, hnn]
      calc ((fuel * (26 * q_abs * c_abs) : ℕ) : ℝ)
          ≤ 70000 * Real.log s * Real.log s * s ^ ((998 : ℝ) / 1000) := hfuel_le
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((1 : ℝ) / 1000000) * s ^ ((1 : ℝ) / 1000000) *
              s ^ ((998 : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hK eb.hlogs_le_rpow (by positivity) (by positivity))
                eb.hlogs_le_rpow (by positivity) (by positivity)) (by positivity)
        _ = s ^ ((1 : ℝ) / 1000000 + (1 : ℝ) / 1000000 + (1 : ℝ) /
          1000000 + (998 : ℝ) / 1000) := by
            rw [← Real.rpow_add hs0, ← Real.rpow_add hs0, ← Real.rpow_add hs0]
        _ ≤ s ^ ((9985 : ℝ) / 10000) := hrpow_mono (by norm_num)
    have hconst_le'' : (2 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
    have hM2 : (M_end : ℝ) ≤ s ^ ((9985 : ℝ) / 10000) :=
      hMend_hi.trans (hrpow_mono (by norm_num))
    push_cast at hFabs ⊢
    calc (fuel : ℝ) * (26 * (q_abs : ℝ) * (c_abs : ℝ)) + (M_end : ℝ)
        ≤ 2 * s ^ ((9985 : ℝ) / 10000) := by linarith only [hFabs, hM2]
      _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((9985 : ℝ) / 10000) :=
          mul_le_mul_of_nonneg_right hconst_le'' (by positivity)
      _ = s ^ ((1 : ℝ) / 1000000 + (9985 : ℝ) / 10000) := (Real.rpow_add hs0 _ _).symm
      _ ≤ s ^ ((999 : ℝ) / 1000) := hrpow_mono (by norm_num)
  have hr_cap : ((1000 ^ fuel * 2 + 1 : ℕ) : ℝ) ≤ s ^ (181 : ℝ) := by
    have hFuelBound : (1000 : ℝ) ^ fuel ≤ s ^ (175 : ℝ) := by
      rw [Real.rpow_def_of_pos hs0,
        show (1000 : ℝ) ^ fuel = Real.exp ((fuel : ℝ) * Real.log 1000) by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
      exact Real.exp_le_exp.mpr (by nlinarith only [hfuel_hi, log_1000_lt_7', eb.hlogs_25])
    have hconst_le' : (3 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
    have hs_one' : (1 : ℝ) ≤ s ^ (175 : ℝ) := h1_le_rpow (by norm_num)
    push_cast
    calc
      (1000 : ℝ) ^ fuel * 2 + 1 ≤ 3 * s ^ (175 : ℝ) := by
        linarith only [hFuelBound, hs_one']
      _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ (175 : ℝ) :=
          mul_le_mul_of_nonneg_right hconst_le' (by positivity)
      _ = s ^ ((1 : ℝ) / 1000000 + 175) := (Real.rpow_add hs0 _ _).symm
      _ ≤ s ^ (181 : ℝ) := hrpow_mono (by norm_num)
  have hnoBox : ∀ (P' : Finset G) (r' : ℕ), P₀ ⊆ P' →
      P'.card ≤ P₀.card + fuel * (26 * q_abs * c_abs) → r' ≤ 1000 ^ fuel * 2 →
      ∀ (U : Fin 3 → Finset G) (x : Fin 3 → G),
        (∀ i, (U i).Nonempty) → (∀ i, U i ⊆ {x i} + cost2Ball E₀ P' r') →
        ¬ ClosedBox U := by
    intro P' r' _ hP'c hr'c
    have hP'_sub : (P'.card : ℝ) ≤ 2 * s * Real.exp (-((Real.log s) ^ ((1 :
      ℝ) / 4)) / 2) := by
      have hnat : P'.card ≤ P₀.card + (fuel * (26 * q_abs * c_abs) + M_end) :=
        hP'c.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
      have hcast : (P'.card : ℝ) ≤ (P₀.card : ℝ) +
          ((fuel * (26 * q_abs * c_abs) + M_end : ℕ) : ℝ) := by exact_mod_cast hnat
      have hconst_le'' : (2 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      have h1_999 : 1 + s ^ ((999 : ℝ) / 1000) ≤ s ^ ((9995 : ℝ) / 10000) := by
        have h1_le := h1_le_rpow (by norm_num : (0 : ℝ) ≤ (999 : ℝ) / 1000)
        calc 1 + s ^ ((999 : ℝ) / 1000) ≤ 2 * s ^ ((999 : ℝ) /
          1000) := by linarith only [h1_le]
          _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((999 : ℝ) / 1000) :=
              mul_le_mul_of_nonneg_right hconst_le'' (by positivity)
          _ = s ^ ((1 : ℝ) / 1000000 + (999 : ℝ) / 1000) := (Real.rpow_add hs0 _ _).symm
          _ ≤ s ^ ((9995 : ℝ) / 10000) := hrpow_mono (by norm_num)
      have hsub := (u0_bounds eb).2.2.2
      linarith only [hcast, hP₀, hAdded_hi, h1_999, hsub]
    have hr'_200 : (r' : ℝ) ≤ s ^ (200 : ℝ) := by
      have hr_le : (r' : ℝ) ≤ ((1000 ^ fuel * 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (hr'c.trans (Nat.le_succ _))
      exact hr_le.trans (hr_cap.trans (hrpow_mono (by norm_num)))
    let k : ℕ := Nat.ceil s
    have hk_lo : s ≤ (k : ℝ) := Nat.le_ceil s
    have hk1 : 1 ≤ k := by exact_mod_cast (lt_of_lt_of_le hs1 hk_lo).le
    have hlog_m : ∀ m : ℕ, m ≤ 3 →
        Real.log (((m * k) • cost2Ball E₀ P' r').card : ℝ) ≤ 0.02 * s := by
      intro m hm3
      have hsplit := log_card_nsmul_cost2Ball_le (P := P') h0E₀ (m * k) r'
      have hE : ((m * k * r') • E₀) = signedBall (m * k * r' * r₀) F₀ :=
        signedBall_nsmul (m * k * r') r₀ F₀
      rw [hE] at hsplit
      have ht0 := log_card_pool0_le eb hm3 hF₀ hr₀ hr'_200
      have ht1 := log_card_subexp_pool_le eb hm3 hP'_sub hr'_200
      linarith only [hsplit, ht0, ht1]
    refine no_closed_box_of_ball (cost2Ball E₀ P' r') k hk1
      (zero_mem_cost2Ball h0E₀ P' r') ?_ ?_
    · have hlog := hlog_m 1 (by decide); rw [one_mul] at hlog
      nlinarith only [hlog, hk_lo, log_three_halves_gt', hs0]
    · have hlog := hlog_m 3 le_rfl
      linarith only [hlog, hlogP_ge, hs0]
  obtain ⟨S_rem, P_fin, r_fin, _, _, hr0_fin, hPfin_c, hrfin_le, hcov_abs, hterm⟩ :=
    twoPool_split_core_single_letter_absorb hcp hU h0E₀ hsymE₀ hc_pos hd_pos le_rfl S₀ P₀ 2
      (by decide) hVS_cd hVS_q hcov hnoBox
  have hSrem_le : S_rem.card ≤ M_end := by
    rcases hterm with h | hgeo
    · exact h
    · have hS0_le : (S₀.card : ℝ) ≤ s ^ ((102 : ℝ) / 100) :=
        (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)).trans hVS_le
      have hpow_gt : s ^ ((102 : ℝ) / 100) < ((8 : ℝ) / 7) ^ fuel := by
        have hfl : 20 * Real.log s ≤ (fuel : ℝ) := by
          have := Nat.le_ceil (20 * Real.log s); dsimp only [fuel]; push_cast; linarith
        rw [Real.rpow_def_of_pos hs0, show ((8 : ℝ) / 7) ^ fuel =
            Real.exp ((fuel : ℝ) * Real.log (8 / 7)) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
        exact Real.exp_lt_exp.mpr (by nlinarith only [hfl, log_eight_sevenths_gt', eb.hlogs_25])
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
  let P_out : Finset G := P_fin ∪ S_rem
  let r_out : ℕ := r_fin + 1
  refine ⟨P_out, r_out, by omega, ?_, ?_, ?_⟩
  · have hnat : P_out.card ≤ P₀.card + (fuel * (26 * q_abs * c_abs) + M_end) := by
      have hu : P_out.card ≤ P_fin.card + S_rem.card := Finset.card_union_le P_fin S_rem; omega
    have hcast : (P_out.card : ℝ) ≤ (P₀.card : ℝ) +
        ((fuel * (26 * q_abs * c_abs) + M_end : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith only [hcast, hAdded_hi]
  · have hr_le : (r_out : ℝ) ≤ ((1000 ^ fuel * 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_le_add_right hrfin_le 1)
    exact hr_le.trans hr_cap
  · intro a ha
    obtain ⟨r_el, hr_el, e, he, hsum⟩ := Finset.mem_add.mp (hcov_abs ha)
    rcases Finset.mem_union.mp hr_el with hC | hS
    · exact Finset.mem_add.mpr ⟨r_el, hC, e,
        Cost2.up h0E₀ he Finset.subset_union_left (Nat.le_succ _), hsum⟩
    · have hrS : Cost2 E₀ P_out 1 r_el := Cost2.unit h0E₀ (Finset.mem_union_right _ hS)
      have he' : Cost2 E₀ P_out r_fin e := Cost2.up h0E₀ he Finset.subset_union_left le_rfl
      refine Finset.mem_add.mpr ⟨0, zero_mem_coreSumset hcp, e + r_el, he'.plus hrS, ?_⟩
      rw [zero_add, add_comm e r_el, hsum]

/-- Large-wing absorption (polynomial-in-`1/x` radius): absorbs `S₀` (`|S₀| ≤ (4 / x) * s`)
when `s ^ (-0.01) < x ≤ 10 ^ (-7)`, `|P₀| ≤ 2 * x * s`, and `|V ∪ S₀| ≤ (10 / x) * s`,
outputting `P_out` of size `≤ 4 * x * s` and radius `r_out ≤ exp 80 * (4 / x) ^ 112`. -/
lemma absorb_wing_large
    {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {s x : ℝ} (eb : LargeScaleBounds s)
    (hlogP_ge : (1.6 : ℝ) * s < Real.log ((Nat.card G).minFac : ℝ))
    (hx_lo : s ^ (-(1 : ℝ) / 100) < x) (hx_hi : x ≤ (10 : ℝ) ^ (-7 : ℤ))
    {A V S₀ E_base P₀ : Finset G} {InCore : G → G → Prop} [DecidableRel InCore]
    (hcp : CorePairProp V InCore) (hU : Uniform A 3 2)
    (h0E : (0 : G) ∈ E_base) (hsymE : ∀ z ∈ E_base, -z ∈ E_base)
    (hE_vol : ∀ (m r' : ℕ), m ≤ 3 → (r' : ℝ) ≤ Real.exp 80 * (4 / x) ^ (112 : ℕ) →
      Real.log (((m * Nat.ceil s * r') • E_base).card : ℝ) ≤ 0.04 * s)
    (hP₀ : (P₀.card : ℝ) ≤ 2 * x * s)
    (hS₀ : (S₀.card : ℝ) ≤ (4 / x) * s)
    (hVS_le : ((V ∪ S₀).card : ℝ) ≤ (10 / x) * s)
    (hcov : A ⊆ (coreSumset V InCore ∪ S₀) + cost2Ball E_base P₀ 2) :
    ∃ (P_out : Finset G) (r_out : ℕ),
      1 ≤ r_out ∧
      (P_out.card : ℝ) ≤ 4 * x * s ∧
      (r_out : ℝ) ≤ Real.exp 80 * (4 / x) ^ (112 : ℕ) ∧
      A ⊆ coreSumset V InCore + cost2Ball E_base P_out r_out := by
  have hs0 : 0 < s := eb.hs_pos
  have hs1 : 1 < s := eb.hs_gt1
  have hlogs_pos : 0 < Real.log s := Real.log_pos hs1
  have hx0 : 0 < x := lt_trans (by positivity) hx_lo
  have hrpow_mono : ∀ {a b : ℝ}, a ≤ b → s ^ a ≤ s ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_le hs1.le h
  have hconst_le : ∀ {K : ℝ}, K ≤ (10 : ℝ) ^ (50 : ℕ) →
    K ≤ s ^ ((1 : ℝ) / 1000000) := fun h =>
    h.trans eb.hconst_le_rpow
  have h1_le_rpow : ∀ {a : ℝ}, 0 ≤ a → (1 : ℝ) ≤ s ^ a :=
    fun h => Real.one_le_rpow hs1.le h
  have hinv_x : 1 / x < s ^ ((1 : ℝ) / 100) := by
    rw [div_lt_iff₀ hx0]
    have hmul := mul_lt_mul_of_pos_left hx_lo (by positivity : 0 < s ^ ((1 : ℝ) / 100))
    rwa [← Real.rpow_add hs0, show (1 : ℝ) / 100 + -(1 : ℝ) / 100 = 0 by ring,
      Real.rpow_zero] at hmul
  have h4x_lt : 4 / x < 4 * s ^ ((1 : ℝ) / 100) := by
    have : 4 / x = 4 * (1 / x) := by ring
    rw [this]; linarith only [hinv_x]
  have h4x_gt : (4 : ℝ) ≤ 4 / x := by
    rw [le_div_iff₀ hx0]; linarith only [hx_hi, show (10 : ℝ) ^ (-7 : ℤ) ≤ 1 by norm_num]
  have hxs_gt : s ^ ((99 : ℝ) / 100) < x * s := by
    have hmul := mul_lt_mul_of_pos_right hx_lo hs0
    have heq : s ^ (-(1 : ℝ) / 100) * s = s ^ ((99 : ℝ) / 100) := by
      calc s ^ (-(1 : ℝ) / 100) * s = s ^ (-(1 : ℝ) / 100) * s ^ (1 :
        ℝ) := by rw [Real.rpow_one]
        _ = s ^ (-(1 : ℝ) / 100 + 1) := (Real.rpow_add hs0 _ _).symm
        _ = s ^ ((99 : ℝ) / 100) := by norm_num
    rwa [heq] at hmul
  let d_abs : ℕ := Nat.ceil ((10 : ℝ) ^ (5 : ℕ) * (Real.log s) ^ (2 : ℕ) / x ^ (2 : ℕ))
  let c_abs : ℕ := (V ∪ S₀).card / d_abs + 1
  let q_abs : ℕ := Nat.ceil (40 * Real.log s) + 100
  let fuel : ℕ := Nat.ceil (16 * Real.log (4 / x)) + 10
  let M_end : ℕ :=
    4 * (7 * (2 * (7 * d_abs ^ 7) + 1) ^ 6 + 6 * (2 * (6 * d_abs ^ 6) + 1) ^ 5 + 1)
  have hd_lo : (10 : ℝ) ^ (5 : ℕ) * (Real.log s) ^ (2 : ℕ) / x ^ (2 :
    ℕ) ≤ (d_abs : ℝ) :=
    Nat.le_ceil _
  have hd_pos : 0 < d_abs := by
    have : (0 : ℝ) < (d_abs : ℝ) := lt_of_lt_of_le (by positivity) hd_lo
    exact_mod_cast this
  have hd_hi : (d_abs : ℝ) ≤ s ^ ((201 : ℝ) / 10000) := by
    have hd_lt : (d_abs : ℝ) < (10 : ℝ) ^ (5 : ℕ) * (Real.log s) ^ (2 :
      ℕ) / x ^ (2 : ℕ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hinv2 : 1 / x ^ (2 : ℕ) ≤ s ^ ((2 : ℝ) / 100) := by
      have hsq := pow_le_pow_left₀ (by positivity) hinv_x.le 2
      rw [div_pow, one_pow, ← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le] at hsq
      convert hsq using 1; norm_num
    have hge1 : (1 : ℝ) ≤ (10 : ℝ) ^ (5 : ℕ) * (Real.log s) ^ (2 :
      ℕ) / x ^ (2 : ℕ) := by
      have hl : (1 : ℝ) ≤ Real.log s := by linarith only [eb.hlogs_25]
      have hx1 : x ^ (2 : ℕ) ≤ 1 := by
        have : x ≤ 1 := hx_hi.trans (by norm_num)
        nlinarith only [this, hx0]
      rw [le_div_iff₀ (by positivity)]
      nlinarith [one_le_pow₀ hl (n := 2), hx1]
    have hK : (2 * (10 : ℝ) ^ (5 : ℕ) : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) :=
      hconst_le (by norm_num)
    calc (d_abs : ℝ)
        ≤ 2 * ((10 : ℝ) ^ (5 : ℕ) * (Real.log s) ^ (2 : ℕ) / x ^ (2 : ℕ)) := by
            linarith only [hd_lt, hge1]
      _ = (2 * (10 : ℝ) ^ (5 : ℕ)) * (Real.log s * Real.log s) * (1 / x ^ (2 : ℕ)) := by ring
      _ ≤ s ^ ((1 : ℝ) / 1000000) * (s ^ ((1 : ℝ) / 1000000) * s ^ ((1 : ℝ) / 1000000)) *
            s ^ ((2 : ℝ) / 100) :=
          mul_le_mul (mul_le_mul hK (mul_le_mul eb.hlogs_le_rpow eb.hlogs_le_rpow
            (by positivity) (by positivity)) (by positivity) (by positivity))
            hinv2 (by positivity) (by positivity)
      _ = s ^ ((1 : ℝ) / 1000000 + ((1 : ℝ) / 1000000 + (1 : ℝ) /
        1000000) + (2 : ℝ) / 100) := by
          rw [← Real.rpow_add hs0, ← Real.rpow_add hs0, ← Real.rpow_add hs0]
      _ ≤ s ^ ((201 : ℝ) / 10000) := hrpow_mono (by norm_num)
  have hc_pos : 0 < c_abs := Nat.succ_pos _
  have hVS_cd : (V ∪ S₀).card ≤ c_abs * d_abs := by
    have := Nat.div_add_mod (V ∪ S₀).card d_abs; have := Nat.mod_lt (V ∪ S₀).card hd_pos
    dsimp only [c_abs]; nlinarith
  have hc_hi : (c_abs : ℝ) ≤ 2 * (10 : ℝ) ^ (-4 : ℤ) * x * s /
    (Real.log s) ^ (2 : ℕ) := by
    have hdiv : (((V ∪ S₀).card / d_abs : ℕ) : ℝ) ≤ ((V ∪
      S₀).card : ℝ) / (d_abs : ℝ) :=
      Nat.cast_div_le
    have hcardV_le : ((V ∪ S₀).card : ℝ) / (d_abs : ℝ) ≤
        (10 : ℝ) ^ (-4 : ℤ) * x * s / (Real.log s) ^ (2 : ℕ) := by
      have hden_pos : 0 < (10 : ℝ) ^ (5 : ℕ) * (Real.log s) ^ (2 : ℕ) / x ^ (2 : ℕ) := by
        have := eb.hlogs_25; positivity
      have hle1 : ((V ∪ S₀).card : ℝ) / (d_abs : ℝ) ≤
          ((10 / x) * s) / ((10 : ℝ) ^ (5 : ℕ) * (Real.log s) ^ (2 : ℕ) / x ^ (2 : ℕ)) :=
        div_le_div₀ (by positivity) hVS_le hden_pos hd_lo
      have heq : ((10 / x) * s) / ((10 : ℝ) ^ (5 : ℕ) * (Real.log s) ^ (2 :
        ℕ) / x ^ (2 : ℕ)) =
          (10 : ℝ) ^ (-4 : ℤ) * x * s / (Real.log s) ^ (2 : ℕ) := by
        have hne_l : Real.log s ≠ 0 := by linarith only [eb.hlogs_25]
        field_simp [hx0.ne', hne_l]
      linarith only [hle1, heq]
    have h1_le : (1 : ℝ) ≤ (10 : ℝ) ^ (-4 : ℤ) * x * s / (Real.log s) ^ (2 : ℕ) := by
      have hl_pos : 0 < (Real.log s) ^ (2 : ℕ) := by have := eb.hlogs_25; positivity
      rw [le_div_iff₀ hl_pos]
      have hK : ((10 : ℝ) ^ (4 : ℕ) : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) :=
        hconst_le (by norm_num)
      have hprod : (10 : ℝ) ^ (4 : ℕ) * (Real.log s) ^ (2 : ℕ) ≤
        s ^ ((99 : ℝ) / 100) := by
        calc (10 : ℝ) ^ (4 : ℕ) * (Real.log s) ^ (2 : ℕ)
            = (10 : ℝ) ^ (4 : ℕ) * (Real.log s * Real.log s) := by ring
          _ ≤ s ^ ((1 : ℝ) / 1000000) * (s ^ ((1 : ℝ) / 1000000) *
            s ^ ((1 : ℝ) / 1000000)) :=
              mul_le_mul hK (mul_le_mul eb.hlogs_le_rpow eb.hlogs_le_rpow (by positivity)
                (by positivity)) (by positivity) (by positivity)
          _ = s ^ ((1 : ℝ) / 1000000 + ((1 : ℝ) / 1000000 + (1 : ℝ) / 1000000)) := by
              rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
          _ ≤ s ^ ((99 : ℝ) / 100) := hrpow_mono (by norm_num)
      have hmul : (10 : ℝ) ^ (4 : ℕ) * (Real.log s) ^ (2 : ℕ) ≤ x * s :=
        hprod.trans hxs_gt.le
      have hmul' := mul_le_mul_of_nonneg_left hmul (by positivity : (0 :
        ℝ) ≤ (10 : ℝ) ^ (-4 : ℤ))
      have hcancel : (10 : ℝ) ^ (-4 : ℤ) * ((10 : ℝ) ^ (4 : ℕ) * (Real.log s) ^ (2 : ℕ)) =
          (Real.log s) ^ (2 : ℕ) := by rw [← mul_assoc]; norm_num
      have hassoc : (10 : ℝ) ^ (-4 : ℤ) * (x * s) = (10 : ℝ) ^ (-4 : ℤ) * x * s := by ring
      linarith only [hmul', hcancel, hassoc]
    have h2eq : 2 * (10 : ℝ) ^ (-4 : ℤ) * x * s / (Real.log s) ^ (2 : ℕ) =
        2 * ((10 : ℝ) ^ (-4 : ℤ) * x * s / (Real.log s) ^ (2 : ℕ)) := by ring
    dsimp only [c_abs]; push_cast; linarith only [hdiv, hcardV_le, h1_le, h2eq]
  have hq_lo : 40 * Real.log s ≤ (q_abs : ℝ) := by
    have := Nat.le_ceil (40 * Real.log s); dsimp only [q_abs]; push_cast; linarith
  have hq_hi : (q_abs : ℝ) ≤ 50 * Real.log s := by
    have hceil_lt : (Nat.ceil (40 * Real.log s) : ℝ) < 40 * Real.log s + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    dsimp only [q_abs]; push_cast; linarith only [hceil_lt, eb.hlogs_25]
  have hfuel_lo : 16 * Real.log (4 / x) + 10 ≤ (fuel : ℝ) := by
    have := Nat.le_ceil (16 * Real.log (4 / x)); dsimp only [fuel]; push_cast; linarith
  have hfuel_hi_x : (fuel : ℝ) ≤ 16 * Real.log (4 / x) + 11 := by
    have hceil_lt : (Nat.ceil (16 * Real.log (4 / x)) : ℝ) < 16 * Real.log (4 / x) + 1 :=
      Nat.ceil_lt_add_one
        (by have := Real.log_nonneg (by linarith only [h4x_gt] : 1 ≤ 4 / x); positivity)
    dsimp only [fuel]; push_cast; linarith only [hceil_lt]
  have hfuel_le_logs : (fuel : ℝ) ≤ Real.log s := by
    have hlog4x : Real.log (4 / x) ≤ 0.02 * Real.log s := by
      have harg : 4 / x ≤ s ^ ((2 : ℝ) / 100) := by
        have hconst_le' : (4 : ℝ) ≤ s ^ ((1 : ℝ) / 100) :=
          (hconst_le (by norm_num : (4 : ℝ) ≤ (10 : ℝ) ^ (50 :
            ℕ))).trans (hrpow_mono (by norm_num))
        calc 4 / x ≤ 4 * s ^ ((1 : ℝ) / 100) := h4x_lt.le
          _ ≤ s ^ ((1 : ℝ) / 100) * s ^ ((1 : ℝ) / 100) :=
              mul_le_mul_of_nonneg_right hconst_le' (by positivity)
          _ = s ^ ((2 : ℝ) / 100) := by rw [← Real.rpow_add hs0]; norm_num
      have hlog := Real.log_le_log (by positivity) harg
      rw [Real.log_rpow hs0] at hlog; linarith only [hlog]
    linarith only [hfuel_hi_x, hlog4x, eb.hlogs_25]
  have hVS_q : (V ∪ S₀).card ^ 11 * d_abs ^ 7 < 4 ^ q_abs := by
    have hV2 : ((V ∪ S₀).card : ℝ) ≤ s ^ (2 : ℝ) := by
      have hScaleBound : (10 : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) := hconst_le (by norm_num)
      calc ((V ∪ S₀).card : ℝ) ≤ 10 * (1 / x) * s := by
            linarith only [hVS_le, show (10 / x) * s = 10 * (1 / x) * s by ring]
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((1 : ℝ) / 100) * s ^ (1 : ℝ) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hScaleBound hinv_x.le (by positivity) (by positivity)) hs0.le
        _ = s ^ ((1 : ℝ) / 1000000 + (1 : ℝ) / 100 + 1) := by
            rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]
        _ ≤ s ^ (2 : ℝ) := hrpow_mono (by norm_num)
    have hd_s : (d_abs : ℝ) ≤ s :=
      hd_hi.trans ((hrpow_mono (by norm_num : (201 : ℝ) / 10000 ≤
        1)).trans_eq (Real.rpow_one s))
    have hprod : (((V ∪ S₀).card ^ 11 * d_abs ^ 7 : ℕ) : ℝ) ≤ s ^ (40 : ℝ) := by
      push_cast
      calc ((V ∪ S₀).card : ℝ) ^ (11 : ℕ) * (d_abs : ℝ) ^ (7 : ℕ)
          ≤ (s ^ (2 : ℝ)) ^ (11 : ℕ) * s ^ (7 : ℕ) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hV2 11)
              (pow_le_pow_left₀ (by positivity) hd_s 7) (by positivity) (by positivity)
        _ = s ^ (29 : ℝ) := by
            rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s 7,
              ← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ (40 : ℝ) := hrpow_mono (by norm_num)
    exact_mod_cast hprod.trans_lt (pow4_gt_rpow' hs1 hq_lo)
  have hMend_le_xs : (M_end : ℝ) ≤ x * s := by
    have hd1 : (1 : ℝ) ≤ (d_abs : ℝ) := by exact_mod_cast hd_pos
    have hd_le : (2 * (7 * (d_abs : ℝ) ^ (7 : ℕ)) + 1) ≤ 15 * (d_abs : ℝ) ^ (7 : ℕ) := by
      have := one_le_pow₀ hd1 (n := 7); linarith only [this]
    have hd_le' : (2 * (6 * (d_abs : ℝ) ^ (6 : ℕ)) + 1) ≤ 15 * (d_abs : ℝ) ^ (7 : ℕ) := by
      have hDegreePow := pow_le_pow_right₀ hd1 (by decide : 6 ≤ 7)
      have := one_le_pow₀ hd1 (n := 7); linarith only [this, hDegreePow]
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
    have hK : (100 * (15 : ℝ) ^ (6 : ℕ) : ℝ) ≤ s ^ ((1 : ℝ) / 1000000) :=
      hconst_le (by norm_num)
    have hM_rpow : (M_end : ℝ) ≤ s ^ ((99 : ℝ) / 100) := by
      calc (M_end : ℝ)
          ≤ 100 * (15 : ℝ) ^ (6 : ℕ) * (s ^ ((201 : ℝ) / 10000)) ^ (42 : ℕ) :=
            hM_le.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_hi 42) (by positivity))
        _ ≤ s ^ ((1 : ℝ) / 1000000) * s ^ ((8442 : ℝ) / 10000) := by
            rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le]
            exact mul_le_mul hK (by norm_num) (by positivity) (by positivity)
        _ = s ^ ((1 : ℝ) / 1000000 + (8442 : ℝ) / 10000) := (Real.rpow_add hs0 _ _).symm
        _ ≤ s ^ ((99 : ℝ) / 100) := hrpow_mono (by norm_num)
    exact hM_rpow.trans hxs_gt.le
  have hMarks_le : ((fuel * (26 * q_abs * c_abs) : ℕ) : ℝ) ≤ x * s := by
    push_cast
    have hm : (fuel : ℝ) * (26 * (q_abs : ℝ) * (c_abs : ℝ)) ≤
        Real.log s * (26 * (50 * Real.log s) *
          (2 * (10 : ℝ) ^ (-4 : ℤ) * x * s / (Real.log s) ^ (2 : ℕ))) :=
      mul_le_mul hfuel_le_logs
        (mul_le_mul (mul_le_mul_of_nonneg_left hq_hi (by norm_num)) hc_hi
          (by positivity) (by positivity)) (by positivity) (by positivity)
    have hne_l : Real.log s ≠ 0 := by linarith only [eb.hlogs_25]
    have hsimp : Real.log s * (26 * (50 * Real.log s) *
        (2 * (10 : ℝ) ^ (-4 : ℤ) * x * s / (Real.log s) ^ (2 : ℕ))) = 0.26 * (x * s) := by
      field_simp [hne_l]; norm_num
    nlinarith only [hm, hsimp, hx0, hs0]
  have hr_cap : ((1000 ^ fuel * 2 + 1 : ℕ) : ℝ) ≤ Real.exp 80 * (4 / x) ^ (112 : ℕ) := by
    have hFuelBound : (1000 : ℝ) ^ fuel ≤ Real.exp 77 * (4 / x) ^ (112 : ℕ) := by
      have hlog4x_nn : 0 ≤ Real.log (4 / x) := Real.log_nonneg (by linarith only [h4x_gt])
      rw [show (1000 : ℝ) ^ fuel = Real.exp ((fuel : ℝ) * Real.log 1000) by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)],
        show (4 / x) ^ (112 : ℕ) = Real.exp ((112 : ℝ) * Real.log (4 / x)) by
          rw [show (112 : ℝ) = ((112 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
            Real.exp_log (by positivity)],
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [hfuel_hi_x, log_1000_lt_7', hlog4x_nn])
    have hexpx_one : (1 : ℝ) ≤ Real.exp 77 * (4 / x) ^ (112 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num))
        (one_le_pow₀ (by linarith only [h4x_gt]))
    have h3e : (3 : ℝ) * Real.exp 77 ≤ Real.exp 80 := by
      have hconst_le'' : (3 : ℝ) ≤ Real.exp 3 := by
        have := Real.add_one_le_exp (3 : ℝ)
        linarith only [this]
      have hm := mul_le_mul_of_nonneg_right hconst_le'' (Real.exp_pos 77).le
      rwa [← Real.exp_add, show (3 : ℝ) + 77 = 80 by norm_num] at hm
    push_cast
    have hmul := mul_le_mul_of_nonneg_right h3e (by positivity : 0 ≤ (4 / x) ^ (112 : ℕ))
    nlinarith only [hFuelBound, hexpx_one, hmul]
  have hnoBox : ∀ (P' : Finset G) (r' : ℕ), P₀ ⊆ P' →
      P'.card ≤ P₀.card + fuel * (26 * q_abs * c_abs) → r' ≤ 1000 ^ fuel * 2 →
      ∀ (U : Fin 3 → Finset G) (x_c : Fin 3 → G),
        (∀ i, (U i).Nonempty) → (∀ i, U i ⊆ {x_c i} + cost2Ball E_base P' r') →
        ¬ ClosedBox U := by
    intro P' r' _ hP'c hr'c
    have hP'_le : (P'.card : ℝ) ≤ 4 * x * s := by
      have hcast : (P'.card : ℝ) ≤ (P₀.card : ℝ) + ((fuel * (26 *
        q_abs * c_abs) : ℕ) : ℝ) := by
        exact_mod_cast hP'c
      linarith only [hcast, hP₀, hMarks_le, mul_pos hx0 hs0]
    have hr'_le : (r' : ℝ) ≤ Real.exp 80 * (4 / x) ^ (112 : ℕ) := by
      have hr_le : (r' : ℝ) ≤ ((1000 ^ fuel * 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (hr'c.trans (Nat.le_succ _))
      exact hr_le.trans hr_cap
    let k : ℕ := Nat.ceil s
    have hk_lo : s ≤ (k : ℝ) := Nat.le_ceil s
    have hk1 : 1 ≤ k := by exact_mod_cast (lt_of_lt_of_le hs1 hk_lo).le
    have hlog_m : ∀ m : ℕ, m ≤ 3 →
        Real.log (((m * k) • cost2Ball E_base P' r').card : ℝ) ≤ 0.06 * s := by
      intro m hm3
      have hsplit := log_card_nsmul_cost2Ball_le (P := P') h0E (m * k) r'
      have htE := hE_vol m r' hm3 hr'_le
      have htP := log_card_small_linear_pool_le eb hm3 hx0 hx_hi (by norm_num) (by norm_num)
        (by decide) hP'_le hr'_le
      linarith only [hsplit, htE, htP]
    refine no_closed_box_of_ball (cost2Ball E_base P' r') k hk1 (zero_mem_cost2Ball h0E P' r') ?_ ?_
    · have hlog := hlog_m 1 (by decide); rw [one_mul] at hlog
      nlinarith only [hlog, hk_lo, log_three_halves_gt', hs0]
    · have hlog := hlog_m 3 le_rfl
      linarith only [hlog, hlogP_ge, hs0]
  obtain ⟨S_rem, P_fin, r_fin, _, _, _, hPfin_c, hrfin_le, hcov_abs, hterm⟩ :=
    twoPool_split_core_single_letter_absorb hcp hU h0E hsymE hc_pos hd_pos le_rfl S₀ P₀ 2
      (by decide) hVS_cd hVS_q hcov hnoBox
  have hSrem_le : (S_rem.card : ℝ) ≤ x * s := by
    rcases hterm with h | hgeo
    · exact (Nat.cast_le.mpr h).trans hMend_le_xs
    · have hpow_ge : 4 / x ^ (2 : ℕ) ≤ ((8 : ℝ) / 7) ^ fuel := by
        have hlog4x_nn : 0 ≤ Real.log (4 / x) := Real.log_nonneg (by linarith only [h4x_gt])
        have hlogx_le : Real.log (4 / x ^ (2 : ℕ)) ≤ (fuel : ℝ) * Real.log (8 / 7) := by
          have harg : 4 / x ^ (2 : ℕ) ≤ (4 / x) ^ (2 : ℕ) := by
            rw [div_pow]; have : (4 : ℝ) ≤ 4 ^ (2 : ℕ) := by norm_num
            exact div_le_div_of_nonneg_right this (by positivity)
          have hl := Real.log_le_log (by positivity) harg
          rw [Real.log_pow] at hl; push_cast at hl
          nlinarith only [hl, hfuel_lo, log_eight_sevenths_gt', hlog4x_nn]
        have hexp := Real.exp_le_exp.mpr hlogx_le
        rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
        exact hexp
      have hgeoR : (8 : ℝ) ^ fuel * (S_rem.card : ℝ) ≤ (7 : ℝ) ^ fuel *
        (S₀.card : ℝ) := by
        exact_mod_cast hgeo
      have hdiv : (S_rem.card : ℝ) ≤ (S₀.card : ℝ) / ((8 : ℝ) / 7) ^ fuel := by
        rw [le_div_iff₀ (by positivity), div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith only [hgeoR]
      calc (S_rem.card : ℝ) ≤ (S₀.card : ℝ) / ((8 : ℝ) / 7) ^ fuel := hdiv
        _ ≤ ((4 / x) * s) / (4 / x ^ (2 : ℕ)) :=
            div_le_div₀ (by positivity) hS₀ (by positivity) hpow_ge
        _ = x * s := by field_simp [hx0.ne']
  let P_out : Finset G := P_fin ∪ S_rem
  let r_out : ℕ := r_fin + 1
  refine ⟨P_out, r_out, by omega, ?_, ?_, ?_⟩
  · have hcast : (P_out.card : ℝ) ≤ (P₀.card : ℝ) +
        ((fuel * (26 * q_abs * c_abs) : ℕ) : ℝ) + (S_rem.card : ℝ) := by
      have hu : P_out.card ≤ P_fin.card + S_rem.card := Finset.card_union_le P_fin S_rem
      have hcardP_le : P_out.card ≤ P₀.card + fuel * (26 * q_abs * c_abs) +
        S_rem.card := by omega
      exact_mod_cast hcardP_le
    linarith only [hcast, hP₀, hMarks_le, hSrem_le]
  · have hr_le : (r_out : ℝ) ≤ ((1000 ^ fuel * 2 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_le_add_right hrfin_le 1)
    exact hr_le.trans hr_cap
  · intro a ha
    obtain ⟨r_el, hr_el, e, he, hsum⟩ := Finset.mem_add.mp (hcov_abs ha)
    rcases Finset.mem_union.mp hr_el with hC | hS
    · exact Finset.mem_add.mpr ⟨r_el, hC, e,
        Cost2.up h0E he Finset.subset_union_left (Nat.le_succ _), hsum⟩
    · have hrS : Cost2 E_base P_out 1 r_el := Cost2.unit h0E (Finset.mem_union_right _ hS)
      have he' : Cost2 E_base P_out r_fin e := Cost2.up h0E he Finset.subset_union_left le_rfl
      refine Finset.mem_add.mpr ⟨0, zero_mem_coreSumset hcp, e + r_el, he'.plus hrS, ?_⟩
      rw [zero_add, add_comm e r_el, hsum]

end TripleSums
