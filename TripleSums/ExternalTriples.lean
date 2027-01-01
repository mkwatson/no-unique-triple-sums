/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.EscapingCoordinates

/-!
We cover a positive fraction of the remainder when many triples have outputs outside their
clusters. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section MainTheorem

/-- Exiting triples `W_out ⊆ X^3` (`|W_out| ≥ (1/2) |X|^3`, `|X| ≥ 0.999 |R_S|`) produce
`V_add` (`|V_add| ≤ s * exp(20.5 * s₀)`) and `(F_out, r_out)` adding at most `(1/2) * M_mark`
marks and multiplying radius by at most `s ^ C_r`, covering at least `(10^7 * (log s)^4)⁻¹ *
|R_S|` elements of `R_S` inside `(V ∪ V_add) + (V ∪ V_add) + B_{r_out}(F_out)`. -/
theorem external_triples :
    ∃ (α_in C_r S₀ : ℝ), 0 < α_in ∧ 1 ≤ C_r ∧ 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R R_S X V V'_raw F₀ F_S F_E : Finset G} {r₀ r_S r_E M_mark M_rad : ℕ} {θ s : ℝ},
        S₀ ≤ s →
        let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        R_S.Nonempty → R_S ⊆ R → X ⊆ R_S → (0 : G) ∈ V → V'_raw.Nonempty →
        F₀ ⊆ F_S → F_S ⊆ F_E → 1 ≤ r₀ → r₀ ≤ r_S → r_S ≤ r_E →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
        (R.card : ℝ) ≤ 2 * s ^ (2 : ℝ) →
        s ^ (2 : ℝ) * Real.exp (-1002 * s0) ≤ (R_S.card : ℝ) →
        (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
        (0.999 : ℝ) * (R_S.card : ℝ) ≤ (X.card : ℝ) →
        (V.card : ℝ) ≤ s ^ (1 + α_in) →
        (V'_raw.card : ℝ) ≤ s ^ (1.0000001 : ℝ) →
        (F_E.card : ℝ) ≤ (1 / 4 : ℝ) * s ^ (2 : ℝ) →
        ((F_E \ F₀).card : ℝ) ≤ (1 / 8 : ℝ) * (M_mark : ℝ) →
        (0.9 : ℝ) * s * Real.exp (-19.2 * s0) ≤ (M_mark : ℝ) →
        Real.exp ((Real.log s) ^ 2 / 5) * (r_E : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
        θ ≤ Real.exp (-2 * s0) →
        (∀ x ∈ R \ R_S, ∀ y ∈ R \ R_S, x - y ∈ ballOn F_S (2 * r_S) → x = y) →
        (∀ x ∈ R \ R_S, x ∈ V + V + ballOn F_S r_S) →
        ∀ (leftPoint rightPoint : G → G) (W_out : Finset (G × G × G)) (z :
          G × G × G → G × G × G),
          (∀ x ∈ X, leftPoint x ∈ V'_raw ∧ rightPoint x ∈ V'_raw ∧
            x - (leftPoint x + rightPoint x) ∈ ballOn F_E r_E) →
          (∀ ω ∈ W_out, ω.1 ∈ X ∧ ω.2.1 ∈ X ∧ ω.2.2 ∈ X) →
          (1 / 2 : ℝ) * (X.card : ℝ) ^ 3 ≤ (W_out.card : ℝ) →
          (∀ ω ∈ W_out, (z ω).1 ∈ R ∧ (z ω).2.1 ∈ R ∧ (z ω).2.2 ∈ R) →
          (∀ ω ∈ W_out, (z ω).1 ∉ R_S ∨ (z ω).2.1 ∉ R_S ∨ (z ω).2.2 ∉ R_S) →
          (∀ ω ∈ W_out, (ω.1 + ω.2.1 + ω.2.2) - ((z ω).1 + (z ω).2.1 + (z ω).2.2) ∈
            ballOn F_E r_E) →
          (∀ t : G × G × G, (W_out.filter fun ω => z ω = t).card ≤ 6) →
          ∃ (V_add F_out : Finset G) (r_out : ℕ),
            F_E ⊆ F_out ∧ r_E ≤ r_out ∧
            (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
            ((F_out \ F_E).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) ∧
            (r_out : ℝ) ≤ s ^ C_r * (r_E : ℝ) ∧
            (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
              ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ) := by
  let c_0 : ℝ := 1 / 100000
  let c_1 : ℝ := c_0 / 96
  let c_r1 : ℝ := c_1 / 64
  let c_r2 : ℝ := c_r1 / 64
  let c_r3 : ℝ := c_r2 / 64
  let c_sp : ℝ := c_r3 / 5
  obtain ⟨α_A, C_A, S_A, hαA_pos, _, hCA_12, hSA_2, hoccupied⟩ :=
    occupied_coordinate_alternative 0.49 1 (1 / 10000) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num)
  obtain ⟨S_sp, hSsp_2, hsplit⟩ := split_by_output c_0 (by positivity)
  obtain ⟨S_r1, hSr1_2, hrob1⟩ := refine_triple_fibres c_1 (by positivity)
  obtain ⟨S_r2, hSr2_2, hrob2⟩ := refine_triple_fibres c_r1 (by positivity)
  obtain ⟨S_r3, hSr3_2, hrob3⟩ := refine_triple_fibres c_r2 (by positivity)
  obtain ⟨C_sp, S_core, hCsp_1, hScore_2, hcore⟩ :=
      external_of_sparse_pairs (c_P := c_sp) (by positivity)
  let α_in : ℝ := min α_A (1 / 10000)
  let C_r : ℝ := C_A + C_sp + 60
  let L_thr : ℝ := max (max ((10 : ℝ) ^ (25 : ℕ)) (100 * C_r + 1000))
    (max (max (Real.log S_A) (Real.log S_sp))
      (max (max (Real.log S_r1) (Real.log S_r2)) (max (Real.log S_r3) (Real.log S_core))))
  let S₀ : ℝ := Real.exp L_thr
  refine ⟨α_in, C_r, S₀, lt_min hαA_pos (by norm_num), by dsimp only [C_r]; linarith, by
    have hconst_le'' : (2 : ℝ) ≤ L_thr :=
      (by norm_num : (2 : ℝ) ≤
        (10 : ℝ) ^ (25 : ℕ)).trans ((le_max_left _ _).trans (le_max_left _ _))
    have := Real.add_one_le_exp L_thr; dsimp only [S₀]; linarith, ?_⟩
  intro G _ _ R R_S X V V'_raw F₀ F_S F_E r₀ r_S r_E M_mark M_rad θ s hs s0
    hRSne hRSR hXsub h0V hV'ne hF0S hFSE hr0 hr0S hrSE hPack hR_ub hRS_ge hRS_le hX_ge
    hV_le hV'_le hFE_le hFE_bud hMmark hMrad hθ hRS_sep hRS_cov leftPoint rightPoint W_out z
    hyz hWsub hWdens hzR hz_out husum hz6
  classical
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs
  have hlogs : L_thr ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hlogs)
  have hlogs_Cr : 100 * C_r + 1000 ≤ Real.log s :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hlogs)
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hs1 : 1 < s := by
    have := Real.exp_lt_exp.mpr hlogs_pos; rwa [Real.exp_zero, Real.exp_log hs0] at this
  have hs0_ge : (10 ^ 15 : ℝ) ≤ s0 := by
    have hpow_le : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) ≤ s0 :=
      Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
    have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) = (10 ^ 15 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [hpow_le, hpow_eq]
  have hS_from_log : ∀ {T : ℝ}, 2 ≤ T → Real.log T ≤ Real.log s → T ≤ s :=
      fun hT2 hle =>
    (Real.log_le_log_iff (by linarith) hs0).mp hle
  have hs_A : S_A ≤ s := hS_from_log hSA_2
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hlogs)))
  have hs_sp : S_sp ≤ s := hS_from_log hSsp_2
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hlogs)))
  have hs_r1 : S_r1 ≤ s := hS_from_log hSr1_2
    ((le_max_left _ _).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogs))))
  have hs_r2 : S_r2 ≤ s := hS_from_log hSr2_2
    ((le_max_right _ _).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogs))))
  have hs_r3 : S_r3 ≤ s := hS_from_log hSr3_2
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogs))))
  have hs_core : S_core ≤ s := hS_from_log hScore_2
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogs))))
  have hF0E : F₀ ⊆ F_E := hF0S.trans hFSE
  have hr0E : r₀ ≤ r_E := hr0S.trans hrSE
  have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
  -- Useful asymptotic bounds from `log s ≥ max(10^25, 100 C_r + 1000)`.
  have hM_eq : (0.9 : ℝ) * s * Real.exp (-19.2 * s0) = 0.9 * (s * Real.exp (-19.2 * s0)) := by
    ring
  have hs98_M : 10 * s ^ (0.98 : ℝ) ≤ (1 / 10 : ℝ) * (M_mark : ℝ) := by
    have hs0_le : 19.2 * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s :=
      mul_s0_le_tiny_logs hlogs25 (by norm_num)
    have hconst_le : (200 : ℝ) ≤ s ^ (0.01 : ℝ) :=
      (by norm_num at hlogs25; linarith only [hlogs25] : (200 : ℝ) ≤ Real.log s).trans
        (logs_le_rpow_of_large hs0 hlogs25 (by norm_num))
    have hs_le' : 200 * s ^ (0.98 : ℝ) ≤ s * Real.exp (-19.2 * s0) := by
      calc 200 * s ^ (0.98 : ℝ) ≤ s ^ (0.01 : ℝ) * s ^ (0.98 : ℝ) :=
            mul_le_mul_of_nonneg_right hconst_le (by positivity)
        _ = Real.exp (Real.log s * 0.99) := by
            rw [← Real.rpow_add hs0, Real.rpow_def_of_pos hs0]; norm_num
        _ ≤ Real.exp (Real.log s + (-19.2 * s0)) :=
            Real.exp_le_exp.mpr (by linarith only [hs0_le, hlogs_pos])
        _ = s * Real.exp (-19.2 * s0) := by rw [Real.exp_add, Real.exp_log hs0]
    linarith only [hs_le', hMmark, hM_eq, show (0 : ℝ) ≤ s * Real.exp (-19.2 *
      s0) by positivity]
  have hMmark_985 : s ^ (0.985 : ℝ) ≤ (M_mark : ℝ) := by
    have hs0_le : 19.2 * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s :=
      mul_s0_le_tiny_logs hlogs25 (by norm_num)
    have hconst_leBound : (2 : ℝ) ≤ s ^ (0.01 : ℝ) :=
      (by norm_num at hlogs25; linarith only [hlogs25] : (2 : ℝ) ≤ Real.log s).trans
        (logs_le_rpow_of_large hs0 hlogs25 (by norm_num))
    have hs_le' : 2 * s ^ (0.985 : ℝ) ≤ s * Real.exp (-19.2 * s0) := by
      calc 2 * s ^ (0.985 : ℝ) ≤ s ^ (0.01 : ℝ) * s ^ (0.985 : ℝ) :=
            mul_le_mul_of_nonneg_right hconst_leBound (by positivity)
        _ = Real.exp (Real.log s * 0.995) := by
            rw [← Real.rpow_add hs0, Real.rpow_def_of_pos hs0]; norm_num
        _ ≤ Real.exp (Real.log s + (-19.2 * s0)) :=
            Real.exp_le_exp.mpr (by linarith only [hs0_le, hlogs_pos])
        _ = s * Real.exp (-19.2 * s0) := by rw [Real.exp_add, Real.exp_log hs0]
    linarith only [hs_le', hMmark, hM_eq, show (0 : ℝ) ≤ s * Real.exp (-19.2 *
      s0) by positivity]
  have hMmark_exp20 : s * Real.exp (-20 * s0) ≤ (M_mark : ℝ) := by
    have hconst_leBound : (2 : ℝ) ≤ Real.exp (0.8 * s0) := by
      have := Real.add_one_le_exp (0.8 * s0); linarith only [this, hs0_ge]
    have hs_le' : 2 * (s * Real.exp (-20 * s0)) ≤ s * Real.exp (-19.2 * s0) := by
      calc _ ≤ Real.exp (0.8 * s0) * (s * Real.exp (-20 * s0)) :=
            mul_le_mul_of_nonneg_right hconst_leBound (by positivity)
        _ = s * (Real.exp (0.8 * s0) * Real.exp (-20 * s0)) := by ring
        _ = s * Real.exp (-19.2 * s0) := by rw [← Real.exp_add]; congr 2; ring
    linarith only [hs_le', hMmark, hM_eq, show (0 : ℝ) ≤ s * Real.exp (-19.2 *
      s0) by positivity]
  have hsCr_exp : s ^ C_r ≤ Real.exp ((Real.log s) ^ 2 / 20) := by
    rw [Real.rpow_def_of_pos hs0]
    exact Real.exp_le_exp.mpr (by nlinarith only [hlogs_Cr, hCA_12, hCsp_1])
  have hlog4_win : ∀ c : ℝ, c_sp ≤ c → (1 / (10 ^ 7 * (Real.log s) ^ 4)) ≤ c := by
    intro c hc
    have hlogs_le : (1 / (10 ^ 7 * (Real.log s) ^ 4)) ≤ c_sp := by
      have hlog_big : (10 ^ 10 : ℝ) ≤ Real.log s := by norm_num at hlogs25 ⊢; linarith
      have hlog4 : (10 ^ 40 : ℝ) ≤ (Real.log s) ^ 4 := by
        calc (10 ^ 40 : ℝ) = (10 ^ 10 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.log s) ^ 4 := pow_le_pow_left₀ (by norm_num) hlog_big 4
      rw [div_le_iff₀ (by positivity)]
      dsimp only [c_sp, c_r3, c_r2, c_r1, c_1, c_0]
      nlinarith only [hlog4]
    exact hlogs_le.trans hc
  have hWout_ge : (0.49 : ℝ) * (R_S.card : ℝ) ^ 3 ≤ (W_out.card : ℝ) := by
    have hX3 : (0.999 : ℝ) ^ 3 * (R_S.card : ℝ) ^ 3 ≤ (X.card : ℝ) ^ 3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hX_ge 3
    have hc : (0.49 : ℝ) * (R_S.card : ℝ) ^ 3 ≤
        (1 / 2 : ℝ) * ((0.999 : ℝ) ^ 3 * (R_S.card : ℝ) ^ 3) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 3)
    exact hc.trans ((mul_le_mul_of_nonneg_left hX3 (by norm_num)).trans hWdens)
  -- Call `occupied_coordinate_alternative` at `rest = R_S`, `c_W = 0.49`, `c_rel = 1`, `α_out =
  -- 10^-4`.
  rcases hoccupied hs_A hRSne hRSne hRSR Subset.rfl h0V hF0S hFSE hr0 hr0S hrSE hPack hR_ub
      hRS_ge hRS_le (by rw [one_mul])
      (hV_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le
        (by dsimp only [α_in]; linarith [min_le_left α_A (1 / 10000 : ℝ)])))
      (by linarith only [hFE_le, Real.rpow_pos_of_pos hs0 (2 : ℝ)])
      (by linarith only [hFE_bud, Nat.cast_nonneg (α := ℝ) M_mark])
      hMmark_exp20
      ((mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith only [sq_nonneg (Real.log s)]))
        (Nat.cast_nonneg _)).trans hMrad)
      hθ hRS_sep hRS_cov
      (fun x hx => by rw [Finset.sdiff_self] at hx; exact absurd hx (Finset.notMem_empty x)) z
      (fun ω hω =>
        ⟨hXsub (hWsub ω hω).1, hXsub (hWsub ω hω).2.1, hXsub (hWsub ω hω).2.2⟩)
      hWout_ge hzR hz_out husum hz6 with
    ⟨F_A, r_A, captured, hFEA, hrEA, hFAdiff, hrA_ub, hRcov_sub, hRcov_ge, hRcov⟩ |
    ⟨i₁, i₂, i₃, W₃, S₁, S₂, F_A, r_A, firstLetter, nextLetter, nextPoint,
      lastPoint, hi12, hi3,
      hW3sub, hW3ge,
      hFEA, hrEA, hFAdiff, hrA_ub, hS1_le, hS2_le, hcz3, hsum3, hfib3, hcov3⟩
  · -- Direct dense cover: win immediately with `V_add = ∅`.
    refine ⟨∅, F_A, r_A, hFEA, hrEA,
      by rw [Finset.card_empty, Nat.cast_zero]; exact mul_nonneg hs0.le (Real.exp_pos _).le,
      by linarith only [hFAdiff, hs98_M, Nat.cast_nonneg (α := ℝ) M_mark],
      hrA_ub.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hs1.le (by dsimp only [C_r]; linarith))
          (Nat.cast_nonneg _)),
      ?_⟩
    have hcov_sub : captured ⊆ R_S ∩ ((V ∪ ∅) + (V ∪ ∅) + ballOn F_A r_A) :=
        fun x hx =>
      Finset.mem_inter.mpr ⟨hRcov_sub hx, by rw [Finset.union_empty]; exact hRcov x hx⟩
    have hc_ge : (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
        (0.49 / 1000000) * (R_S.card : ℝ) :=
      mul_le_mul_of_nonneg_right
        (hlog4_win _ (by dsimp only [c_sp, c_r3, c_r2, c_r1, c_1, c_0]; norm_num)) hRSpos.le
    exact hc_ge.trans (hRcov_ge.trans (by exact_mod_cast Finset.card_le_card hcov_sub))
  -- Run `split_by_output` on `W₃`.
  have hW3_ne : W₃.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (W₃.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by norm_num) (pow_pos hRSpos 3)) hW3ge
    exact_mod_cast hpos)
  have hW3_c0 : c_0 * (R_S.card : ℝ) ^ 3 ≤ (W₃.card : ℝ) := by
    have : c_0 ≤ 0.49 / 32256 := by dsimp only [c_0]; norm_num
    exact (mul_le_mul_of_nonneg_right this (pow_nonneg hRSpos.le 3)).trans hW3ge
  have hex_w1 : ∀ ω ∈ W₃, ∃ w₁ ∈ S₁, tripleCoord i₁ ω - (firstLetter ω +
    w₁) ∈
      ballOn F_A r_A := fun ω hω => by
    obtain ⟨w₁, hw₁, e, he, hsum⟩ := Finset.mem_add.mp (hcov3 ω hω).1
    exact ⟨w₁, hw₁, by rwa [show tripleCoord i₁ ω - (firstLetter ω + w₁) = e by
      have : tripleCoord i₁ ω - firstLetter ω = w₁ + e := hsum.symm
      calc _ = (tripleCoord i₁ ω - firstLetter ω) - w₁ := by abel
        _ = (w₁ + e) - w₁ := by rw [this]
        _ = e := by abel]⟩
  have hex_w2 : ∀ ω ∈ W₃, ∃ w₂ ∈ S₂, tripleCoord i₂ ω - (nextLetter ω + w₂) ∈
      ballOn F_A r_A := fun ω hω => by
    obtain ⟨w₂, hw₂, e, he, hsum⟩ := Finset.mem_add.mp (hcov3 ω hω).2
    exact ⟨w₂, hw₂, by rwa [show tripleCoord i₂ ω - (nextLetter ω + w₂) = e by
      have : tripleCoord i₂ ω - nextLetter ω = w₂ + e := hsum.symm
      calc _ = (tripleCoord i₂ ω - nextLetter ω) - w₂ := by abel
        _ = (w₂ + e) - w₂ := by rw [this]
        _ = e := by abel]⟩
  let leftValue (ω : G × G × G) : G := if h : ω ∈ W₃ then (hex_w1 ω h).choose else 0
  let rightValue (ω : G × G × G) : G := if h : ω ∈ W₃ then (hex_w2 ω h).choose else 0
  have hw1_spec : ∀ ω ∈ W₃, leftValue ω ∈ S₁ ∧
      tripleCoord i₁ ω - (firstLetter ω + leftValue ω) ∈ ballOn F_A r_A :=
    fun ω hω => by simp only [leftValue, hω, ↓reduceDIte]; exact (hex_w1 ω hω).choose_spec
  have hw2_spec : ∀ ω ∈ W₃, rightValue ω ∈ S₂ ∧
      tripleCoord i₂ ω - (nextLetter ω + rightValue ω) ∈ ballOn F_A r_A :=
    fun ω hω => by simp only [rightValue, hω, ↓reduceDIte]; exact (hex_w2 ω hω).choose_spec
  have hS1_ne : S₁.Nonempty := by
      obtain ⟨ω, hω⟩ := hW3_ne; exact ⟨leftValue ω, (hw1_spec ω hω).1⟩
  have hS2_ne : S₂.Nonempty := by
      obtain ⟨ω, hω⟩ := hW3_ne; exact ⟨rightValue ω, (hw2_spec ω hω).1⟩
  have hV_10001 : (V.card : ℝ) ≤ s ^ (1.0001 : ℝ) :=
    hV_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le
      (by have : α_in ≤ 1 / 10000 := min_le_right _ _; linarith))
  have hV'_10001 : (V'_raw.card : ℝ) ≤ s ^ (1.0001 : ℝ) :=
    hV'_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
  have hFA_card : (F_A.card : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ) := by
    have hcardF_eq : (F_A.card : ℝ) = (F_E.card : ℝ) + ((F_A \ F_E).card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hFEA] : F_A.card = F_E.card + (F_A \ F_E).card)
    have hs_le' : s ^ (0.98 : ℝ) ≤ (1 / 4 : ℝ) * s ^ (2 : ℝ) := by
      have hconst_le' : (4 : ℝ) ≤ s ^ (1.02 : ℝ) :=
        (by norm_num at hlogs25; linarith only [hlogs25] : (4 : ℝ) ≤ Real.log s).trans
          (logs_le_rpow_of_large hs0 hlogs25 (by norm_num))
      have hm : 4 * s ^ (0.98 : ℝ) ≤ s ^ (2 : ℝ) := by
        calc _ ≤ s ^ (1.02 : ℝ) * s ^ (0.98 : ℝ) :=
              mul_le_mul_of_nonneg_right hconst_le' (Real.rpow_nonneg hs0.le _)
          _ = s ^ (2 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      linarith only [hm]
    linarith only [hcardF_eq, hFE_le, hFAdiff, hs_le']
  have hFA_bud : ((F_A \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) := by
    have hsub : F_A \ F₀ ⊆ (F_E \ F₀) ∪ (F_A \ F_E) := fun x hx => by
      obtain ⟨hA, hzero⟩ := Finset.mem_sdiff.mp hx
      by_cases hE : x ∈ F_E
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hE, hzero⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hA, hE⟩)
    have hcardF_le : ((F_A \ F₀).card : ℝ) ≤ ((F_E \ F₀).card : ℝ) +
      ((F_A \ F_E).card : ℝ) :=
        by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith only [hcardF_le, hFE_bud, hFAdiff, hs98_M, Nat.cast_nonneg (α := ℝ) M_mark]
  have hMrad_A : Real.exp ((Real.log s) ^ 2 / 10) * (r_A : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) :=
      by
    have hCA_le : s ^ C_A ≤ Real.exp ((Real.log s) ^ 2 / 20) :=
      (Real.rpow_le_rpow_of_exponent_le hs1.le (by dsimp only [C_r]; linarith)).trans hsCr_exp
    calc Real.exp ((Real.log s) ^ 2 / 10) * (r_A : ℝ)
        ≤ Real.exp ((Real.log s) ^ 2 / 10) * (s ^ C_A * (r_E : ℝ)) :=
          mul_le_mul_of_nonneg_left hrA_ub (Real.exp_pos _).le
      _ ≤ Real.exp ((Real.log s) ^ 2 / 10) * (Real.exp ((Real.log s) ^ 2 / 20) * (r_E : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCA_le (Nat.cast_nonneg _))
            (Real.exp_pos _).le
      _ = Real.exp ((Real.log s) ^ 2 / 10 + (Real.log s) ^ 2 / 20) * (r_E : ℝ) := by
          rw [← mul_assoc, ← Real.exp_add]
      _ ≤ Real.exp ((Real.log s) ^ 2 / 5) * (r_E : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by linarith only [sq_nonneg (Real.log s)]))
            (Nat.cast_nonneg _)
      _ ≤ ((M_rad * r₀ : ℕ) : ℝ) := hMrad
  -- Helper for dense-label alphabet `V_dense` and common finishing helpers.
  let V_dense := V'_raw.filter fun v =>
    (R_S.card : ℝ) / (s * Real.exp (19.8 * s0)) <
      ((X.filter fun x => leftPoint x = v).card : ℝ) + ((X.filter fun x => rightPoint x =
        v).card : ℝ)
  have hVdense_card : (V_dense.card : ℝ) ≤ s * Real.exp (20.5 * s0) := by
    have hconst_le'' :=
        card_V_dense_le (V'_raw := V'_raw) (leftPoint := leftPoint) (rightPoint :=
          rightPoint) (s0 := s0) hs0 hRSne hXsub
    have hconst_leBound : (2 : ℝ) ≤ Real.exp (0.7 * s0) := by
      have := Real.add_one_le_exp (0.7 * s0); linarith only [this, hs0_ge]
    calc (V_dense.card : ℝ) ≤ 2 * s * Real.exp (19.8 * s0) := hconst_le''
      _ = s * (2 * Real.exp (19.8 * s0)) := by ring
      _ ≤ s * (Real.exp (0.7 * s0) * Real.exp (19.8 * s0)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hconst_leBound (Real.exp_pos
            _).le) hs0.le
      _ = s * Real.exp (20.5 * s0) := by rw [← Real.exp_add]; congr 2; ring
  have hnot_dense : ∀ v ∈ V'_raw, v ∉ V_dense →
      ((X.filter fun x =>
        leftPoint x = v).card : ℝ) ≤ (R_S.card : ℝ) / (s * Real.exp (19.8 * s0)) ∧
      ((X.filter fun x =>
        rightPoint x = v).card : ℝ) ≤ (R_S.card : ℝ) / (s * Real.exp (19.8 * s0)) := by
    intro v hvV hnd
    have hle : ((X.filter fun x => leftPoint x = v).card : ℝ) +
        ((X.filter fun x => rightPoint x = v).card : ℝ) ≤
        (R_S.card : ℝ) / (s * Real.exp (19.8 * s0)) :=
      not_lt.mp fun hgt => hnd (Finset.mem_filter.mpr ⟨hvV, hgt⟩)
    exact ⟨by linarith only [hle, Nat.cast_nonneg (α := ℝ) (X.filter fun x => rightPoint x =
      v).card],
      by linarith only [hle, Nat.cast_nonneg (α :=
        ℝ) (X.filter fun x => leftPoint x = v).card]⟩
  -- Shared budget helper for intermediate balls `(F_m, r_m)` between `F_E` and `F_lab`.
  have hmid_ok : ∀ (F_m : Finset G) (r_m : ℕ), F_E ⊆ F_m → r_E ≤ r_m →
      ((F_m \ F_E).card : ℝ) ≤ 4 * s ^ (0.98 : ℝ) →
      (r_m : ℝ) ≤ s ^ (C_A + 50) * (r_E : ℝ) →
      (F_m.card : ℝ) ≤ s ^ (2 : ℝ) ∧
      ((F_m \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) ∧
      Real.exp ((Real.log s) ^ 2 / 20) * (r_m : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) ∧
      s ^ (20 : ℝ) * (r_m : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) := by
    intro F_m r_m hFEm hrEm hFm_diff hrm_ub
    have hFm_card : (F_m.card : ℝ) ≤ s ^ (2 : ℝ) := by
      have hcardF_eq : (F_m.card : ℝ) = (F_E.card : ℝ) + ((F_m \ F_E).card : ℝ) := by
        exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hFEm] : F_m.card = F_E.card + (F_m \ F_E).card)
      have hconst_le' : (8 : ℝ) ≤ s ^ (1.02 : ℝ) :=
        (by norm_num at hlogs25; linarith only [hlogs25] : (8 : ℝ) ≤ Real.log s).trans
          (logs_le_rpow_of_large hs0 hlogs25 (by norm_num))
      have hs_le' : 4 * s ^ (0.98 : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ) := by
        have hm : 8 * s ^ (0.98 : ℝ) ≤ s ^ (2 : ℝ) := by
          calc _ ≤ s ^ (1.02 : ℝ) * s ^ (0.98 : ℝ) :=
              mul_le_mul_of_nonneg_right hconst_le' (Real.rpow_nonneg hs0.le _)
            _ = s ^ (2 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        linarith only [hm]
      linarith only [hcardF_eq, hFE_le, hFm_diff, hs_le', Real.rpow_pos_of_pos hs0 (2 : ℝ)]
    have hFm_bud : ((F_m \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) := by
      have hsub : F_m \ F₀ ⊆ (F_E \ F₀) ∪ (F_m \ F_E) := fun x hx => by
        obtain ⟨hm, hzero⟩ := Finset.mem_sdiff.mp hx
        by_cases hE : x ∈ F_E
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hE, hzero⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hm, hE⟩)
      have hcardF_le : ((F_m \ F₀).card : ℝ) ≤
          ((F_E \ F₀).card : ℝ) + ((F_m \ F_E).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith only [hcardF_le, hFE_bud, hFm_diff, hs98_M, Nat.cast_nonneg (α := ℝ) M_mark]
    have hMrad_20 : Real.exp ((Real.log s) ^ 2 / 20) * (r_m : ℝ) ≤
        ((M_rad * r₀ : ℕ) : ℝ) := by
      have hC_le : s ^ (C_A + 50) ≤ Real.exp ((Real.log s) ^ 2 / 20) :=
        (Real.rpow_le_rpow_of_exponent_le hs1.le (by dsimp only [C_r]; linarith)).trans hsCr_exp
      calc Real.exp ((Real.log s) ^ 2 / 20) * (r_m : ℝ)
          ≤ Real.exp ((Real.log s) ^ 2 / 20) * (s ^ (C_A + 50) * (r_E : ℝ)) :=
            mul_le_mul_of_nonneg_left hrm_ub (Real.exp_pos _).le
        _ ≤ Real.exp ((Real.log s) ^ 2 / 20) * (Real.exp ((Real.log s) ^ 2 / 20) * (r_E : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _))
              (Real.exp_pos _).le
        _ = Real.exp ((Real.log s) ^ 2 / 20 + (Real.log s) ^ 2 / 20) * (r_E : ℝ) := by
            rw [← mul_assoc, ← Real.exp_add]
        _ ≤ Real.exp ((Real.log s) ^ 2 / 5) * (r_E : ℝ) :=
            mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (by linarith only [sq_nonneg (Real.log s)]))
              (Nat.cast_nonneg _)
        _ ≤ ((M_rad * r₀ : ℕ) : ℝ) := hMrad
    have hs20 : s ^ (20 : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 20) :=
      (Real.rpow_le_rpow_of_exponent_le hs1.le (by dsimp only [C_r]; linarith)).trans hsCr_exp
    exact ⟨hFm_card, hFm_bud, hMrad_20,
      (mul_le_mul_of_nonneg_right hs20 (Nat.cast_nonneg _)).trans hMrad_20⟩
  -- Shared finisher for a sparse pair subset `W_sp ⊆ W₃` (`|W_sp| ≥ c_sp |R_S|^3`).
  have hfinish_sparse : ∀ {i_a i_b : Fin 3} (hab : i_a ≠ i_b)
      {F_lab : Finset G} {r_lab : ℕ} {W_sp : Finset (G × G × G)} {u_a v_a u_b v_b : G → G},
      F_E ⊆ F_lab → r_E ≤ r_lab →
      ((F_lab \ F_E).card : ℝ) ≤ 4 * s ^ (0.98 : ℝ) →
      (r_lab : ℝ) ≤ s ^ (C_A + 50) * (r_E : ℝ) →
      W_sp ⊆ W₃ → c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_sp.card : ℝ) →
      (∀ x ∈ X, (u_a x = leftPoint x ∧ v_a x = rightPoint x) ∨ (u_a x = rightPoint x ∧
        v_a x = leftPoint x)) →
      (∀ x ∈ X, (u_b x = leftPoint x ∧ v_b x = rightPoint x) ∨ (u_b x = rightPoint x ∧
        v_b x = leftPoint x)) →
      (∀ ω ∈ W_sp,
        v_a (tripleCoord i_a ω) ∈ V + ballOn F_lab r_lab ∧
        u_a (tripleCoord i_a ω) ∉ V_dense ∧ u_b (tripleCoord i_b ω) ∉ V_dense ∧
        u_a (tripleCoord i_a ω) + u_b (tripleCoord i_b ω) ∈
          R_S + ballOn F_lab (3 * r_lab)) →
      ∃ (V_add F_out : Finset G) (r_out : ℕ),
        F_E ⊆ F_out ∧ r_E ≤ r_out ∧
        (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
        ((F_out \ F_E).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) ∧
        (r_out : ℝ) ≤ s ^ C_r * (r_E : ℝ) ∧
        (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
          ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ) := by
    intro i_a i_b hab F_lab r_lab W_sp u_a v_a u_b v_b hFElab hrElab hFlab_diff hrlab_ub
      hWsp_sub hWsp_ge hua_yz hub_yz hWsp_ok
    obtain ⟨hFlab_card, hFlab_bud, hMrad_lab, _⟩ :=
        hmid_ok F_lab r_lab hFElab hrElab hFlab_diff hrlab_ub
    obtain ⟨hPsub, hPge⟩ := sparse_pair_proj_ge hab hRSne hXsub
      (fun ω hω => hWsub ω (hW3sub (hWsp_sub hω))) hWsp_ge
    let P := W_sp.image fun ω => (tripleCoord i_a ω, tripleCoord i_b ω)
    have hdeg_of_swap : ∀ (f g : G → G) (x : G), x ∈ X →
        ((f x = leftPoint x ∧ g x = rightPoint x) ∨ (f x = rightPoint x ∧ g x =
          leftPoint x)) → f x ∉ V_dense →
        (∀ t ∈ X, (f t = leftPoint t ∧ g t = rightPoint t) ∨ (f t = rightPoint t ∧ g t =
          leftPoint t)) →
        ((X.filter fun t =>
          f t = f x).card : ℝ) ≤ (R_S.card : ℝ) / (s * Real.exp (19.8 * s0)) := by
      intro f g x hx hfg hnd hall
      have hfxV : f x ∈ V'_raw := by
        rcases hfg with ⟨hconst_le'', _⟩ | ⟨hconst_le'', _⟩ <;> rw [hconst_le'']
        · exact (hyz x hx).1
        · exact (hyz x hx).2.1
      have hle : ((X.filter fun t => leftPoint t = f x).card : ℝ) +
          ((X.filter fun t => rightPoint t = f x).card : ℝ) ≤
          (R_S.card : ℝ) / (s * Real.exp (19.8 * s0)) :=
        not_lt.mp fun hgt => hnd (Finset.mem_filter.mpr ⟨hfxV, hgt⟩)
      have hsub : (X.filter fun t => f t = f x) ⊆
          (X.filter fun t => leftPoint t = f x) ∪ (X.filter fun t => rightPoint t = f x) :=
            fun t ht => by
        obtain ⟨htX, hte⟩ := Finset.mem_filter.mp ht
        rcases hall t htX with ⟨hconst_le'', _⟩ | ⟨hconst_le'', _⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htX,
            hconst_le''.symm.trans hte⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htX,
            hconst_le''.symm.trans hte⟩)
      have hc : ((X.filter fun t => f t = f x).card : ℝ) ≤
          ((X.filter fun t =>
            leftPoint t = f x).card : ℝ) + ((X.filter fun t => rightPoint t =
              f x).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      exact hc.trans hle
    obtain ⟨V_add, F_out, r_out, hFlab_out, hrlab_out, hVadd_c, hFout_diff, hrout_ub,
        hcov_out⟩ :=
      hcore hs_core hRSne hXsub h0V (hF0E.trans hFElab) hr0 (hr0E.trans hrElab) hPack hRS_ge hRS_le
        hV'_le hFlab_card (by linarith only [hFlab_bud, Nat.cast_nonneg (α := ℝ) M_mark])
        hMmark hMrad_lab hθ u_a v_a u_b v_b P hPsub hPge
        (fun p hp => by
          obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
          have hx := tripleCoord_mem (hWsub ω (hW3sub (hWsp_sub hω))) i_a
          have hok := hWsp_ok ω hω
          have hyz_x := hyz _ hx
          rcases hua_yz _ hx with ⟨hconst_le'', hpow_eq⟩ | ⟨hconst_le'', hpow_eq⟩
          · exact ⟨hconst_le'' ▸ hyz_x.1, hpow_eq ▸ hyz_x.2.1,
              by rw [hconst_le'', hpow_eq]; exact ballOn_mono hFElab hrElab hyz_x.2.2,
              hok.1, hdeg_of_swap u_a v_a _ hx (Or.inl ⟨hconst_le'', hpow_eq⟩) hok.2.1 hua_yz⟩
          · exact ⟨hconst_le'' ▸ hyz_x.2.1, hpow_eq ▸ hyz_x.1,
              by rw [hconst_le'', hpow_eq, add_comm]; exact ballOn_mono hFElab hrElab hyz_x.2.2,
              hok.1, hdeg_of_swap u_a v_a _ hx (Or.inr ⟨hconst_le'',
                hpow_eq⟩) hok.2.1 hua_yz⟩)
        (fun p hp => by
          obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
          have hx := tripleCoord_mem (hWsub ω (hW3sub (hWsp_sub hω))) i_b
          have hok := hWsp_ok ω hω
          have hyz_x := hyz _ hx
          rcases hub_yz _ hx with ⟨hconst_le'', hpow_eq⟩ | ⟨hconst_le'', hpow_eq⟩
          · exact ⟨hconst_le'' ▸ hyz_x.1, hpow_eq ▸ hyz_x.2.1,
              by rw [hconst_le'', hpow_eq]; exact ballOn_mono hFElab hrElab hyz_x.2.2,
              hdeg_of_swap u_b v_b _ hx (Or.inl ⟨hconst_le'', hpow_eq⟩) hok.2.2.1 hub_yz⟩
          · exact ⟨hconst_le'' ▸ hyz_x.2.1, hpow_eq ▸ hyz_x.1,
              by rw [hconst_le'', hpow_eq, add_comm]; exact ballOn_mono hFElab hrElab hyz_x.2.2,
              hdeg_of_swap u_b v_b _ hx (Or.inr ⟨hconst_le'', hpow_eq⟩) hok.2.2.1 hub_yz⟩)
        (fun p hp => by
          obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
          exact (hWsp_ok ω hω).2.2.2)
    have hFout_E : ((F_out \ F_E).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) := by
      have hsub : F_out \ F_E ⊆ (F_out \ F_lab) ∪ (F_lab \ F_E) := fun x hx => by
        obtain ⟨ho, hE⟩ := Finset.mem_sdiff.mp hx
        by_cases hl : x ∈ F_lab
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hl, hE⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ho, hl⟩)
      have hcardF_le : ((F_out \ F_E).card : ℝ) ≤
          ((F_out \ F_lab).card : ℝ) + ((F_lab \ F_E).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      linarith only [hcardF_le, hFout_diff, hFlab_diff, hs98_M, Nat.cast_nonneg (α := ℝ) M_mark]
    have hrout_E : (r_out : ℝ) ≤ s ^ C_r * (r_E : ℝ) := by
      calc (r_out : ℝ) ≤ s ^ C_sp * (r_lab : ℝ) := hrout_ub
        _ ≤ s ^ C_sp * (s ^ (C_A + 50) * (r_E : ℝ)) :=
            mul_le_mul_of_nonneg_left hrlab_ub (Real.rpow_nonneg hs0.le _)
        _ = (s ^ C_sp * s ^ (C_A + 50)) * (r_E : ℝ) := by ring
        _ = s ^ (C_sp + (C_A + 50)) * (r_E : ℝ) := by rw [← Real.rpow_add hs0]
        _ ≤ s ^ C_r * (r_E : ℝ) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hs1.le (by dsimp only [C_r]; linarith))
              (Nat.cast_nonneg _)
    exact ⟨V_add, F_out, r_out, hFElab.trans hFlab_out, hrElab.trans hrlab_out, hVadd_c,
      hFout_E, hrout_E, hcov_out⟩
  -- Shared finisher for a dense-label subset `W_d ⊆ W₃` (`|W_d| ≥ c_sp |R_S|^3`).
  have hfinish_dense :
      ∀ {k : Fin 3} {F_lab : Finset G} {r_lab : ℕ} {W_d : Finset (G × G × G)},
      F_E ⊆ F_lab → r_E ≤ r_lab →
      ((F_lab \ F_E).card : ℝ) ≤ 4 * s ^ (0.98 : ℝ) →
      (r_lab : ℝ) ≤ s ^ (C_A + 50) * (r_E : ℝ) →
      W_d ⊆ W₃ → c_sp * (R_S.card : ℝ) ^ 3 ≤ (W_d.card : ℝ) →
      (∀ ω ∈ W_d, tripleCoord k ω ∈
        (V ∪ V_dense) + (V ∪ V_dense) + ballOn F_lab (2 * r_lab)) →
      ∃ (V_add F_out : Finset G) (r_out : ℕ),
        F_E ⊆ F_out ∧ r_E ≤ r_out ∧
        (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
        ((F_out \ F_E).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) ∧
        (r_out : ℝ) ≤ s ^ C_r * (r_E : ℝ) ∧
        (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
          ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ) := by
    intro k F_lab r_lab W_d hFElab hrElab hFlab_diff hrlab_ub hWd_sub hWd_ge hWd_cov
    have hproj := dense_coord_proj_ge (k := k) hRSne
      (fun ω hω => let h := hWsub ω (hW3sub (hWd_sub hω))
      ⟨hXsub h.1, hXsub h.2.1, hXsub h.2.2⟩)
      hWd_ge
    have hsub : W_d.image (tripleCoord k) ⊆
        R_S ∩ ((V ∪ V_dense) + (V ∪ V_dense) + ballOn F_lab (2 * r_lab)) := fun x hx => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_inter.mpr
        ⟨hXsub (tripleCoord_mem (hWsub ω (hW3sub (hWd_sub hω))) k), hWd_cov ω hω⟩
    have h2s : (2 : ℝ) * s ^ (C_A + 50) ≤ s ^ C_r := by
      have hconst_leBound : (2 : ℝ) ≤ s ^ (10 : ℝ) :=
        (by norm_num at hlogs25; linarith only [hlogs25] : (2 : ℝ) ≤ Real.log s).trans
          (logs_le_rpow_of_large hs0 hlogs25 (by norm_num))
      calc (2 : ℝ) * s ^ (C_A + 50) ≤ s ^ (10 : ℝ) * s ^ (C_A + 50) :=
            mul_le_mul_of_nonneg_right hconst_leBound (Real.rpow_nonneg hs0.le _)
        _ = s ^ (C_A + 60) := by rw [← Real.rpow_add hs0]; congr 1; ring
        _ ≤ s ^ C_r := Real.rpow_le_rpow_of_exponent_le hs1.le (by dsimp only [C_r]; linarith)
    refine ⟨V_dense, F_lab, 2 * r_lab, hFElab, by omega, hVdense_card,
      by linarith only [hFlab_diff, hs98_M, Nat.cast_nonneg (α := ℝ) M_mark],
      by rw [Nat.cast_mul, Nat.cast_ofNat]
         calc (2 : ℝ) * (r_lab : ℝ) ≤ 2 * (s ^ (C_A + 50) * (r_E : ℝ)) :=
              mul_le_mul_of_nonneg_left hrlab_ub (by norm_num)
            _ = (2 * s ^ (C_A + 50)) * (r_E : ℝ) := by ring
            _ ≤ s ^ C_r * (r_E : ℝ) := mul_le_mul_of_nonneg_right h2s (Nat.cast_nonneg _),
      (mul_le_mul_of_nonneg_right (hlog4_win _ le_rfl) hRSpos.le).trans
        (hproj.trans (by exact_mod_cast Finset.card_le_card hsub))⟩
  have captureOutputs :
    ∃ (V_add F_out : Finset G) (r_out : ℕ),
      F_E ⊆ F_out ∧ r_E ≤ r_out ∧
      (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
      ((F_out \ F_E).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) ∧
      (r_out : ℝ) ≤ s ^ C_r * (r_E : ℝ) ∧
      (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
        ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ) := by
    rcases hsplit hs_sp hi12 hRSne h0V hV'ne hS1_ne hS2_ne (hF0E.trans hFEA) hr0 (hr0E.trans hrEA)
        hPack hRS_ge hRS_le hV_10001 hV'_10001
        (hS1_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
        (hS2_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
        hFA_card hFA_bud hMmark_985 hMrad_A hθ firstLetter nextLetter nextPoint lastPoint
          leftValue rightValue
        (fun ω => leftPoint (tripleCoord i₃ ω)) (fun ω => rightPoint (tripleCoord i₃ ω))
        (fun ω hω => let h := hWsub ω (hW3sub hω); ⟨hXsub h.1, hXsub h.2.1, hXsub h.2.2⟩)
        hW3_c0
        (fun ω hω =>
          let hc := hcz3 ω hω; let hx3 := tripleCoord_mem (hWsub ω (hW3sub hω)) i₃
          ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, (hw1_spec ω hω).1, (hw2_spec ω hω).1,
            (hyz _ hx3).1, (hyz _ hx3).2.1⟩)
        (fun ω hω => (hw1_spec ω hω).2) (fun ω hω => (hw2_spec ω hω).2)
        (fun ω hω => by
          rw [← hi3]
          exact ballOn_mono hFEA hrEA (hyz _ (tripleCoord_mem (hWsub ω (hW3sub hω)) i₃)).2.2)
        (fun ω hω => ballOn_mono hFEA (by omega) (hsum3 ω hω)) hfib3 with
      ⟨F₁, r₁, captured, hFA1, hrA1, hF1diff, hr1_ub, hRcov_sub, hRcov_ge, hRcov⟩ |
      ⟨F₁, r₁, W', hFA1, hrA1, hF1diff, hr1_ub, hW'sub, hW'ge, hA1_sum⟩ |
      ⟨F₁, r₁, W', leftEntry, rightEntry, hFA1, hrA1, hF1diff, hr1_ub,
        hW'sub, hW'ge, hA2_spec⟩
    · -- Direct cover from `split_by_output`.
      have hF1_E : ((F₁ \ F_E).card : ℝ) ≤ 2 * s ^ (0.98 : ℝ) := by
        have hsub : F₁ \ F_E ⊆ (F₁ \ F_A) ∪ (F_A \ F_E) := fun x hx => by
          obtain ⟨hconst_le'', hE⟩ := Finset.mem_sdiff.mp hx
          by_cases hA : x ∈ F_A
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hA, hE⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hconst_le'', hA⟩)
        have hcardF₁_le : ((F₁ \ F_E).card : ℝ) ≤
            ((F₁ \ F_A).card : ℝ) + ((F_A \ F_E).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hs_le : s ^ (0.96 : ℝ) ≤ s ^ (0.98 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
        linarith only [hcardF₁_le, hF1diff, hFAdiff, hs_le]
      have hr1_E : (r₁ : ℝ) ≤ s ^ C_r * (r_E : ℝ) := by
        calc (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ) := hr1_ub
          _ ≤ s ^ (8 : ℝ) * (s ^ C_A * (r_E : ℝ)) :=
              mul_le_mul_of_nonneg_left hrA_ub (Real.rpow_nonneg hs0.le _)
          _ = s ^ (8 + C_A) * (r_E : ℝ) := by rw [← mul_assoc, ← Real.rpow_add hs0]
          _ ≤ s ^ C_r * (r_E : ℝ) := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le hs1.le (by dsimp only [C_r]; linarith))
                (Nat.cast_nonneg _)
      refine ⟨∅, F₁, r₁, hFEA.trans hFA1, hrEA.trans hrA1,
        by rw [Finset.card_empty, Nat.cast_zero]; exact mul_nonneg hs0.le (Real.exp_pos _).le,
        by linarith only [hF1_E, hs98_M, Nat.cast_nonneg (α := ℝ) M_mark], hr1_E, ?_⟩
      have hcov_sub : captured ⊆ R_S ∩ ((V ∪ ∅) + (V ∪ ∅) + ballOn F₁ r₁) :=
          fun x hx =>
        Finset.mem_inter.mpr ⟨hRcov_sub hx, by rw [Finset.union_empty]; exact hRcov x hx⟩
      exact (mul_le_mul_of_nonneg_right
        (hlog4_win _ (by dsimp only [c_sp, c_r3, c_r2, c_r1, c_1, c_0]; norm_num))
        hRSpos.le).trans (hRcov_ge.trans (by exact_mod_cast Finset.card_le_card hcov_sub))
    · -- `w₁ + w₂ ∈ R_S + B_{r₁}(F₁)` on `W'`.
      exact escape_first_output (V_dense := V_dense) (C_r := C_r) hs1 hs0 hRSpos
        (by dsimp only [c_sp, c_r3, c_r2, c_r1, c_1, c_0]; norm_num) hi12 hRSne hXsub h0V hV'ne
        hS1_ne hS2_ne hF0E hFEA hFA1 hr0 hr0E hrEA hrA1 hPack hRS_ge hRS_le hV_10001 hV'_10001
        hS1_le hS2_le hMmark_985 hθ hFAdiff hF1diff hrA_ub hr1_ub hW'sub hW'ge leftPoint
          rightPoint firstLetter nextLetter
        leftValue rightValue (fun ω hω => hWsub ω (hW3sub hω)) hyz
        (fun ω hω => ⟨(hcz3 ω hω).1, (hcz3 ω hω).2.1⟩) hw1_spec hw2_spec hA1_sum
        (hrob1 hs_r1) (hrob2 hs_r2)
        hmid_ok hfinish_dense hfinish_sparse
    · -- `w₁ + leftEntry, w₂ + rightEntry ∈ R_S + B_{r₁}(F₁)`.
      exact escape_second_output (V_dense := V_dense) (C_r := C_r) hs1 hs0 hlogs25
        (by dsimp only [c_sp]; ring) hi12 hi3 hRSne hXsub h0V hV'ne hS1_ne hS2_ne hF0E hFEA hFA1
        hr0 hr0E hrEA hrA1 hPack hRS_ge hRS_le hV_10001 hV'_10001 hS1_le hS2_le hMmark_985 hθ
        hFAdiff hF1diff hrA_ub hr1_ub hW'sub hW'ge leftPoint rightPoint firstLetter
          nextLetter leftValue rightValue leftEntry rightEntry
        (fun ω hω => hWsub ω (hW3sub hω)) hyz
        (fun ω hω => ⟨(hcz3 ω hω).1, (hcz3 ω hω).2.1⟩) hw1_spec hw2_spec hA2_spec
        (hrob1 hs_r1) (hrob2 hs_r2) (hrob3 hs_r3)
        hmid_ok hfinish_dense hfinish_sparse
  exact captureOutputs

end MainTheorem

end TripleSums
