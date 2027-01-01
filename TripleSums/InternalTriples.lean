/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.ExceptionalTriples

/-!
When many triples stay within their clusters, short-sum matching gives a decrease in the number
of uncovered representatives. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section Asymptotics

/-- Asymptotic helper inequalities for `log s ≥ 10^25` used in `internal_triples`. -/
private lemma internal_threshold {s : ℝ} (hs : Real.exp ((10 : ℝ) ^ (25 : ℕ)) ≤ s) :
    let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
    0 < s ∧ 1 < s ∧ 0 < Real.log s ∧ (10 ^ 15 : ℝ) ≤ s0 ∧
    (∀ C : ℝ, 0 ≤ C → C ≤ 10 ^ 4 → C * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s) ∧
    (∀ α : ℝ, (10 : ℝ) ^ (-8 : ℤ) ≤ α → Real.log s ≤ s ^ α) ∧
    (∀ C α : ℝ, 0 < C → C ≤ 10 ^ 20 → (10 : ℝ) ^ (-7 : ℤ) ≤ α →
      C ≤ s ^ α) ∧
    Real.exp (-2 * s0) ≤ (10 : ℝ) ^ (-4 : ℤ) ∧
    24 * s * Real.exp (19.2 * s0) ≤ s * Real.exp (20.5 * s0) := by
  intro s0
  have hlogs : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs; linarith
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs
  have hs1 : 1 < s := by
    have := Real.exp_lt_exp.mpr hlogs_pos; rwa [Real.exp_zero, Real.exp_log hs0] at this
  have hs0_ge : (10 ^ 15 : ℝ) ≤ s0 := by
    have hpow_le'' : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) ≤ s0 :=
      Real.rpow_le_rpow (by positivity) hlogs (by norm_num)
    have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) = (10 ^ 15 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [hpow_le'', hpow_eq]
  have hs0_ratio : (10 ^ 10 : ℝ) * s0 ≤ Real.log s := by
    have hpow_le' : (10 ^ 10 : ℝ) ≤ (Real.log s) ^ ((2 : ℝ) / 5) := by
      have hpow_le'' : ((10 : ℝ) ^ (25 : ℕ)) ^ ((2 : ℝ) / 5) ≤
        (Real.log s) ^ ((2 : ℝ) / 5) :=
        Real.rpow_le_rpow (by positivity) hlogs (by norm_num)
      have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((2 : ℝ) / 5) = (10 ^ 10 : ℝ) := by
        rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith only [hpow_le'', hpow_eq]
    calc (10 ^ 10 : ℝ) * s0 ≤ (Real.log s) ^ ((2 : ℝ) / 5) * (Real.log s) ^ ((3 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right hpow_le' (by positivity)
      _ = Real.log s := by rw [← Real.rpow_add hlogs_pos]; norm_num
  have hC_s0_le : ∀ C : ℝ, 0 ≤ C → C ≤ 10 ^ 4 →
      C * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s := by
    intro C hC0 hC4
    have hC_le : C * s0 ≤ (10 ^ 4 : ℝ) * s0 := mul_le_mul_of_nonneg_right hC4 (by positivity)
    have hs0_eq : (10 ^ 4 : ℝ) * s0 = (10 : ℝ) ^ (-6 : ℤ) * ((10 ^ 10 :
      ℝ) * s0) := by ring_nf
    have hthird :=
        mul_le_mul_of_nonneg_left hs0_ratio (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (-6 : ℤ))
    linarith only [hC_le, hs0_eq, hthird]
  have hlogs_le_rpow : ∀ α : ℝ, (10 : ℝ) ^ (-8 : ℤ) ≤ α → Real.log s ≤ s ^ α := by
    intro α hα
    have hloglog_le : Real.log (Real.log s) ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
      have hlt := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogs_pos ((1 : ℝ) / 4))
      rw [Real.log_rpow hlogs_pos] at hlt
      have hconst_le'' : (4 : ℝ) ≤ (Real.log s) ^ ((1 : ℝ) / 4) := by
        have ha : ((10 : ℝ) ^ (25 : ℕ)) ^ ((1 : ℝ) / 4) ≤ (Real.log s) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hlogs (by norm_num)
        have hb : (4 : ℝ) ≤ ((10 : ℝ) ^ (25 : ℕ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]
          calc (4 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) := by norm_num
            _ ≤ (10 : ℝ) ^ (((25 : ℕ) : ℝ) * ((1 : ℝ) / 4)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        exact hb.trans ha
      have hprod : 4 * (Real.log s) ^ ((1 : ℝ) / 4) ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
        calc 4 * (Real.log s) ^ ((1 : ℝ) / 4)
            ≤ (Real.log s) ^ ((1 : ℝ) / 4) * (Real.log s) ^ ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right hconst_le'' (by positivity)
          _ = (Real.log s) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hlogs_pos]; norm_num
      linarith only [hlt, hprod]
    have hlogs_le : (Real.log s) ^ ((1 : ℝ) / 2) ≤ (10 : ℝ) ^ (-8 : ℤ) * Real.log s := by
      have hpow_le : (10 ^ 8 : ℝ) ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.le_sqrt (by norm_num) hlogs_pos.le).mpr (by norm_num at hlogs ⊢; linarith)
      have hprod : (10 ^ 8 : ℝ) * (Real.log s) ^ ((1 : ℝ) / 2) ≤ Real.log s := by
        calc _ ≤ (Real.log s) ^ ((1 : ℝ) / 2) * (Real.log s) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = Real.log s := by rw [← Real.rpow_add hlogs_pos]; norm_num
      have hm :=
          mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (-8 : ℤ))
      have hsimp : (10 : ℝ) ^ (-8 : ℤ) * ((10 ^ 8 : ℝ) * (Real.log s) ^ ((1 : ℝ) / 2)) =
          (Real.log s) ^ ((1 : ℝ) / 2) := by rw [← mul_assoc]; norm_num
      rw [hsimp] at hm; exact hm
    have hmul' := hloglog_le.trans (hlogs_le.trans (mul_le_mul_of_nonneg_right hα hlogs_pos.le))
    calc Real.log s = Real.exp (Real.log (Real.log s)) := (Real.exp_log hlogs_pos).symm
      _ ≤ Real.exp (Real.log s * α) := Real.exp_le_exp.mpr (by rw [mul_comm]; exact hmul')
      _ = s ^ α := (Real.rpow_def_of_pos hs0 _).symm
  have hconst_rpow : ∀ (C α : ℝ), 0 < C → C ≤ 10 ^ 20 →
      (10 : ℝ) ^ (-7 : ℤ) ≤ α → C ≤ s ^ α := by
    intro C α hC hC20 hα
    have hlogC : Real.log C ≤ 100 := by
      have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have hlog5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
      have hlog10 : Real.log 10 = Real.log 2 + Real.log 5 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      calc Real.log C ≤ Real.log ((10 : ℝ) ^ (20 : ℕ)) := Real.log_le_log hC hC20
        _ = 20 * Real.log 10 := by rw [Real.log_pow]; norm_num
        _ ≤ 100 := by linarith only [hlog2, hlog5, hlog10]
    have hmul : 100 ≤ Real.log s * α := by
      have h := mul_le_mul hlogs hα (by positivity) (by positivity)
      have hconst_le : (100 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ) * (10 : ℝ) ^ (-7 :
        ℤ) := by norm_num
      exact hconst_le.trans h
    rw [Real.rpow_def_of_pos hs0, ← Real.exp_log hC]
    exact Real.exp_le_exp.mpr (by linarith only [hlogC, hmul])
  have hexp_tiny : Real.exp (-2 * s0) ≤ (10 : ℝ) ^ (-4 : ℤ) := by
    have hexps0_le : Real.exp (-2 * s0) ≤ Real.exp (-20 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith only [hs0_ge])
    have hexp_le : Real.exp (-20 : ℝ) ≤ (10 : ℝ) ^ (-4 : ℤ) := by
      rw [Real.exp_neg, show ((10 : ℝ) ^ (-4 : ℤ)) = (10000 : ℝ)⁻¹ by norm_num]
      refine inv_anti₀ (by norm_num) ?_
      have ha : (10 : ℝ) ≤ Real.exp 5 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have hb : Real.exp 20 = (Real.exp 5) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hb]
      calc (10000 : ℝ) = 10 ^ 4 := by norm_num
        _ ≤ (Real.exp 5) ^ 4 := pow_le_pow_left₀ (by norm_num) ha 4
    exact hexps0_le.trans hexp_le
  have h24_exp : 24 * s * Real.exp (19.2 * s0) ≤ s * Real.exp (20.5 * s0) := by
    have hconst_le' : (24 : ℝ) ≤ Real.exp (1.3 * s0) := by
      have := Real.add_one_le_exp (1.3 * s0); linarith only [this, hs0_ge]
    calc 24 * s * Real.exp (19.2 * s0) = s * (24 * Real.exp (19.2 * s0)) := by ring
      _ ≤ s * (Real.exp (1.3 * s0) * Real.exp (19.2 * s0)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hconst_le' (Real.exp_pos
            _).le) hs0.le
      _ = s * Real.exp (20.5 * s0) := by rw [← Real.exp_add]; ring_nf
  exact ⟨hs0, hs1, hlogs_pos, hs0_ge, hC_s0_le, hlogs_le_rpow, hconst_rpow, hexp_tiny, h24_exp⟩

end Asymptotics

section MainTheorem

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Final averaging step for internal triples: once `|W_good| ≥ 0.4 * |R_S|^3` and every triple
in `W_good` falls into `(2, 2, 0)` (`W_A`) or `(2, 1, 1)` (`W_B`), pigeonhole over `T_clean^2`
produces `V_add` of size `≤ 4 * D_thr` covering at least `(1/8) * |R_S|` elements of `R_S`. -/
private lemma internal_average {R_S T_clean F' : Finset G} {r' D_thr : ℕ}
    {P_of : G → Finset G} {leftPoint rightPoint : G → G} {W_good : Finset (G × G × G)}
    (hRSne : R_S.Nonempty) (hTc_sub : T_clean ⊆ R_S) (hTc_ne : T_clean.Nonempty)
    (hdeg : ∀ t ∈ T_clean, (P_of (leftPoint t)).card ≤ D_thr ∧
      (P_of (rightPoint t)).card ≤ D_thr)
    (hWsub : ∀ ω ∈ W_good, ω.1 ∈ T_clean ∧ ω.2.1 ∈ T_clean ∧ ω.2.2 ∈ T_clean)
    (hWgood_ge : 0.4 * (R_S.card : ℝ) ^ 3 ≤ (W_good.card : ℝ))
    (hdich : ∀ ω ∈ W_good,
      (ω.2.2 ∈
        (P_of (leftPoint ω.2.1) ∪ P_of (rightPoint ω.2.1)) + (P_of (leftPoint ω.2.1) ∪
          P_of (rightPoint ω.2.1)) +
        ballOn F' (3 * r')) ∨
      (ω.1 ∈
        (P_of (leftPoint ω.2.1) ∪ P_of (rightPoint ω.2.1) ∪ P_of (leftPoint ω.2.2) ∪
          P_of (rightPoint ω.2.2)) +
        (P_of (leftPoint ω.2.1) ∪ P_of (rightPoint ω.2.1) ∪ P_of (leftPoint ω.2.2) ∪
          P_of (rightPoint ω.2.2)) +
        ballOn F' (3 * r'))) :
    ∃ V_add : Finset G, V_add.card ≤ 4 * D_thr ∧
      (1 / 8 : ℝ) * (R_S.card : ℝ) ≤
        ((R_S ∩ (V_add + V_add + ballOn F' (3 * r'))).card : ℝ) := by
  classical
  let W_A := W_good.filter fun ω =>
    ω.2.2 ∈
      (P_of (leftPoint ω.2.1) ∪ P_of (rightPoint ω.2.1)) + (P_of (leftPoint ω.2.1) ∪
        P_of (rightPoint ω.2.1)) +
      ballOn F' (3 * r')
  let W_B := W_good.filter fun ω =>
    ω.1 ∈ (P_of (leftPoint ω.2.1) ∪ P_of (rightPoint ω.2.1) ∪ P_of (leftPoint ω.2.2) ∪
      P_of (rightPoint ω.2.2)) +
      (P_of (leftPoint ω.2.1) ∪ P_of (rightPoint ω.2.1) ∪ P_of (leftPoint ω.2.2) ∪
        P_of (rightPoint ω.2.2)) +
      ballOn F' (3 * r')
  have hcov : W_good ⊆ W_A ∪ W_B := fun ω hω => by
    rcases hdich ω hω with hA | hB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hω, hB⟩)
  have hAB : (W_good.card : ℝ) ≤ (W_A.card : ℝ) + (W_B.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
  have hTc_le_RS : (T_clean.card : ℝ) ≤ (R_S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hTc_sub
  by_cases hA_big : 0.2 * (R_S.card : ℝ) ^ 3 ≤ (W_A.card : ℝ)
  · have hfib := Finset.card_eq_sum_card_fiberwise (f := fun ω : G × G × G => (ω.1, ω.2.1))
      (s := W_A) (t := T_clean ×ˢ T_clean) fun ω hω => by
        have h := hWsub ω (Finset.mem_filter.mp hω).1
        exact Finset.mem_product.mpr ⟨h.1, h.2.1⟩
    have hex_p : ∃ p ∈ T_clean ×ˢ T_clean,
        0.2 * (R_S.card : ℝ) ≤ ((W_A.filter fun ω => (ω.1, ω.2.1) = p).card : ℝ) := by
      by_contra hall; push Not at hall
      have hsum : (W_A.card : ℝ) < 0.2 * (R_S.card : ℝ) ^ 3 := by
        calc (W_A.card : ℝ) = ∑ p ∈ T_clean ×ˢ T_clean,
              ((W_A.filter fun ω => (ω.1, ω.2.1) = p).card : ℝ) := by exact_mod_cast hfib
          _ < ∑ _p ∈ T_clean ×ˢ T_clean, (0.2 * (R_S.card : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty (hTc_ne.product hTc_ne) hall
          _ = (T_clean.card : ℝ) ^ 2 * (0.2 * (R_S.card : ℝ)) := by
              rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
          _ ≤ (R_S.card : ℝ) ^ 2 * (0.2 * (R_S.card : ℝ)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hTc_le_RS 2)
                (by positivity)
          _ = 0.2 * (R_S.card : ℝ) ^ 3 := by ring
      linarith only [hA_big, hsum]
    obtain ⟨p, hp, hp_ge⟩ := hex_p
    have ht₁C : p.2 ∈ T_clean := (Finset.mem_product.mp hp).2
    let V_add := P_of (leftPoint p.2) ∪ P_of (rightPoint p.2)
    have hVcard : V_add.card ≤ 4 * D_thr := by
      have hu := Finset.card_union_le (P_of (leftPoint p.2)) (P_of (rightPoint p.2))
      have hd := hdeg p.2 ht₁C; dsimp only [V_add]; omega
    have hinj : Set.InjOn (fun ω : G × G × G => ω.2.2)
        ((W_A.filter fun ω => (ω.1, ω.2.1) = p) : Set _) :=
          fun ω₁ hfst ω₂ hsnd hdiagonal => by
      have e1 := Prod.mk.inj (Finset.mem_filter.mp hfst).2
      have e2 := Prod.mk.inj (Finset.mem_filter.mp hsnd).2
      exact Prod.ext (e1.1.trans e2.1.symm) (Prod.ext (e1.2.trans e2.2.symm) hdiagonal)
    have him : (W_A.filter fun ω => (ω.1, ω.2.1) = p).image (fun ω => ω.2.2) ⊆
        R_S ∩ (V_add + V_add + ballOn F' (3 * r')) := by
      intro t₂ ht₂
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp ht₂
      obtain ⟨hωA, hωp⟩ := Finset.mem_filter.mp hω
      obtain ⟨hωG, hmem⟩ := Finset.mem_filter.mp hωA
      rw [(Prod.mk.inj hωp).2] at hmem
      exact Finset.mem_inter.mpr ⟨hTc_sub (hWsub ω hωG).2.2, hmem⟩
    have hc : ((W_A.filter fun ω => (ω.1, ω.2.1) = p).card : ℝ) ≤
        ((R_S ∩ (V_add + V_add + ballOn F' (3 * r'))).card : ℝ) := by
      have hnat : (W_A.filter fun ω => (ω.1, ω.2.1) = p).card ≤
          (R_S ∩ (V_add + V_add + ballOn F' (3 * r'))).card := by
        calc _ = ((W_A.filter fun ω => (ω.1, ω.2.1) = p).image (fun ω => ω.2.2)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ _ := Finset.card_le_card him
      exact_mod_cast hnat
    exact ⟨V_add, hVcard, by linarith only [hp_ge, hc, hRSpos]⟩
  · have hB_big : 0.2 * (R_S.card : ℝ) ^ 3 ≤ (W_B.card : ℝ) := by
      linarith only [hWgood_ge, hAB, lt_of_not_ge hA_big]
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun ω : G × G × G => (ω.2.1, ω.2.2))
      (s := W_B) (t := T_clean ×ˢ T_clean) fun ω hω => by
        have h := hWsub ω (Finset.mem_filter.mp hω).1
        exact Finset.mem_product.mpr ⟨h.2.1, h.2.2⟩
    have hex_p : ∃ p ∈ T_clean ×ˢ T_clean,
        0.2 * (R_S.card : ℝ) ≤ ((W_B.filter fun ω => (ω.2.1, ω.2.2) = p).card : ℝ) := by
      by_contra hall; push Not at hall
      have hsum : (W_B.card : ℝ) < 0.2 * (R_S.card : ℝ) ^ 3 := by
        calc (W_B.card : ℝ) = ∑ p ∈ T_clean ×ˢ T_clean,
              ((W_B.filter fun ω => (ω.2.1, ω.2.2) = p).card : ℝ) := by exact_mod_cast hfib
          _ < ∑ _p ∈ T_clean ×ˢ T_clean, (0.2 * (R_S.card : ℝ)) :=
              Finset.sum_lt_sum_of_nonempty (hTc_ne.product hTc_ne) hall
          _ = (T_clean.card : ℝ) ^ 2 * (0.2 * (R_S.card : ℝ)) := by
              rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
          _ ≤ (R_S.card : ℝ) ^ 2 * (0.2 * (R_S.card : ℝ)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hTc_le_RS 2)
                (by positivity)
          _ = 0.2 * (R_S.card : ℝ) ^ 3 := by ring
      linarith only [hB_big, hsum]
    obtain ⟨p, hp, hp_ge⟩ := hex_p
    have ht₁C : p.1 ∈ T_clean := (Finset.mem_product.mp hp).1
    have ht₂C : p.2 ∈ T_clean := (Finset.mem_product.mp hp).2
    let V_add := P_of (leftPoint p.1) ∪ P_of (rightPoint p.1) ∪ P_of (leftPoint p.2) ∪
      P_of (rightPoint p.2)
    have hVcard : V_add.card ≤ 4 * D_thr := by
      have u1 := Finset.card_union_le
        (P_of (leftPoint p.1) ∪ P_of (rightPoint p.1) ∪ P_of (leftPoint p.2)) (P_of
          (rightPoint p.2))
      have u2 := Finset.card_union_le (P_of (leftPoint p.1) ∪ P_of (rightPoint p.1))
        (P_of (leftPoint p.2))
      have u3 := Finset.card_union_le (P_of (leftPoint p.1)) (P_of (rightPoint p.1))
      have a := hdeg p.1 ht₁C; have b := hdeg p.2 ht₂C; dsimp only [V_add]; omega
    have hinj : Set.InjOn (fun ω : G × G × G => ω.1)
        ((W_B.filter fun ω => (ω.2.1, ω.2.2) = p) : Set _) := fun ω₁ hfst ω₂ hsnd h1eq =>
          by
      have e1 := Prod.mk.inj (Finset.mem_filter.mp hfst).2
      have e2 := Prod.mk.inj (Finset.mem_filter.mp hsnd).2
      exact Prod.ext h1eq (Prod.ext (e1.1.trans e2.1.symm) (e1.2.trans e2.2.symm))
    have him : (W_B.filter fun ω => (ω.2.1, ω.2.2) = p).image (fun ω => ω.1) ⊆
        R_S ∩ (V_add + V_add + ballOn F' (3 * r')) := by
      intro x hx
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hωB, hωp⟩ := Finset.mem_filter.mp hω
      obtain ⟨hωG, hmem⟩ := Finset.mem_filter.mp hωB
      have e := Prod.mk.inj hωp; rw [e.1, e.2] at hmem
      exact Finset.mem_inter.mpr ⟨hTc_sub (hWsub ω hωG).1, hmem⟩
    have hc : ((W_B.filter fun ω => (ω.2.1, ω.2.2) = p).card : ℝ) ≤
        ((R_S ∩ (V_add + V_add + ballOn F' (3 * r'))).card : ℝ) := by
      have hnat : (W_B.filter fun ω => (ω.2.1, ω.2.2) = p).card ≤
          (R_S ∩ (V_add + V_add + ballOn F' (3 * r'))).card := by
        calc _ = ((W_B.filter fun ω => (ω.2.1, ω.2.2) = p).image (fun ω => ω.1)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ _ := Finset.card_le_card him
      exact_mod_cast hnat
    exact ⟨V_add, hVcard, by linarith only [hp_ge, hc, hRSpos]⟩

omit [AddCommGroup G] in
/-- Count triples dropped by restricting `W_in` to `T_clean^3` (input) and `u ω ∈ T₀^3`
(output). -/
private lemma internal_drop_bounds {R_S X T₀ T_clean : Finset G}
    {W_in : Finset (G × G × G)} {u : G × G × G → G × G × G}
    (hXsub : X ⊆ R_S)
    (hWsub : ∀ ω ∈ W_in, ω.1 ∈ X ∧ ω.2.1 ∈ X ∧ ω.2.2 ∈ X)
    (huRS : ∀ ω ∈ W_in, (u ω).1 ∈ R_S ∧ (u ω).2.1 ∈ R_S ∧ (u ω).2.2 ∈ R_S)
    (hu6 : ∀ t : G × G × G, (W_in.filter fun ω => u ω = t).card ≤ 6) :
    ((W_in.filter fun ω =>
      ¬ (ω.1 ∈ T_clean ∧ ω.2.1 ∈ T_clean ∧ ω.2.2 ∈ T_clean)).card : ℝ) ≤
      3 * ((R_S \ T_clean).card : ℝ) * (R_S.card : ℝ) ^ 2 ∧
    ((W_in.filter fun ω =>
      ¬ ((u ω).1 ∈ T₀ ∧ (u ω).2.1 ∈ T₀ ∧ (u ω).2.2 ∈ T₀)).card : ℝ) ≤
      18 * ((R_S \ T₀).card : ℝ) * (R_S.card : ℝ) ^ 2 := by
  classical
  have hbad_box : ∀ (S : Finset G),
      ((((R_S \ S) ×ˢ (R_S ×ˢ R_S)) ∪
        ((R_S ×ˢ ((R_S \ S) ×ˢ R_S)) ∪ (R_S ×ˢ (R_S ×ˢ (R_S \ S))))).card) ≤
        3 * (R_S \ S).card * R_S.card ^ 2 := by
    intro S
    have hleft := Finset.card_union_le ((R_S \ S) ×ˢ (R_S ×ˢ R_S))
      ((R_S ×ˢ ((R_S \ S) ×ˢ R_S)) ∪ (R_S ×ˢ (R_S ×ˢ (R_S \ S))))
    have hright := Finset.card_union_le (R_S ×ˢ ((R_S \ S) ×ˢ R_S)) (R_S
      ×ˢ (R_S ×ˢ (R_S \ S)))
    simp only [Finset.card_product] at hleft hright
    have hthird : (((R_S \ S) ×ˢ (R_S ×ˢ R_S)) ∪
        ((R_S ×ˢ ((R_S \ S) ×ˢ R_S)) ∪ (R_S ×ˢ (R_S ×ˢ (R_S \ S))))).card ≤
        (R_S \ S).card * (R_S.card * R_S.card) + R_S.card * ((R_S \ S).card * R_S.card) +
        R_S.card * (R_S.card * (R_S \ S).card) := by omega
    linarith only [hthird, show (R_S \ S).card * (R_S.card * R_S.card) +
        R_S.card * ((R_S \ S).card * R_S.card) + R_S.card * (R_S.card * (R_S \ S).card) =
        3 * (R_S \ S).card * R_S.card ^ 2 by ring]
  have hmem_box : ∀ {S : Finset G} {t : G × G × G},
      t.1 ∈ R_S → t.2.1 ∈ R_S → t.2.2 ∈ R_S →
        ¬ (t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S) →
      t ∈ ((R_S \ S) ×ˢ (R_S ×ˢ R_S)) ∪
        ((R_S ×ˢ ((R_S \ S) ×ˢ R_S)) ∪ (R_S ×ˢ (R_S ×ˢ (R_S \ S)))) := by
    intro S t hleft hright hthird hnot
    by_cases c1 : t.1 ∈ S
    · by_cases c2 : t.2.1 ∈ S
      · have c3 : t.2.2 ∉ S := fun c3 => hnot ⟨c1, c2, c3⟩
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨hleft,
            Finset.mem_product.mpr ⟨hright, Finset.mem_sdiff.mpr ⟨hthird, c3⟩⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨hleft,
            Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hright, c2⟩, hthird⟩⟩))
    · exact Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hleft, c1⟩,
          Finset.mem_product.mpr ⟨hright, hthird⟩⟩)
  constructor
  · have hsub : (W_in.filter fun ω =>
      ¬ (ω.1 ∈ T_clean ∧ ω.2.1 ∈ T_clean ∧ ω.2.2 ∈ T_clean)) ⊆
        ((R_S \ T_clean) ×ˢ (R_S ×ˢ R_S)) ∪
        ((R_S ×ˢ ((R_S \ T_clean) ×ˢ R_S)) ∪ (R_S ×ˢ (R_S ×ˢ (R_S \ T_clean)))) :=
          fun ω hω => by
      obtain ⟨hωW, hnot⟩ := Finset.mem_filter.mp hω
      exact hmem_box (hXsub (hWsub ω hωW).1) (hXsub (hWsub ω hωW).2.1)
        (hXsub (hWsub ω hωW).2.2) hnot
    exact_mod_cast (Finset.card_le_card hsub).trans (hbad_box T_clean)
  · let DropOut :=
      W_in.filter fun ω => ¬ ((u ω).1 ∈ T₀ ∧ (u ω).2.1 ∈ T₀ ∧ (u ω).2.2 ∈ T₀)
    let OutBad := ((R_S \ T₀) ×ˢ (R_S ×ˢ R_S)) ∪
      ((R_S ×ˢ ((R_S \ T₀) ×ˢ R_S)) ∪ (R_S ×ˢ (R_S ×ˢ (R_S \ T₀))))
    have hmaps : ∀ ω ∈ DropOut, u ω ∈ OutBad := fun ω hω => by
      obtain ⟨hωW, hnot⟩ := Finset.mem_filter.mp hω
      exact hmem_box (huRS ω hωW).1 (huRS ω hωW).2.1 (huRS ω hωW).2.2 hnot
    have hfib := Finset.card_eq_sum_card_fiberwise (f := u) (s := DropOut) (t := OutBad) hmaps
    have hle6 : DropOut.card ≤ 6 * OutBad.card := by
      rw [hfib]
      calc ∑ t ∈ OutBad, (DropOut.filter fun ω => u ω = t).card
          ≤ ∑ _t ∈ OutBad, 6 := Finset.sum_le_sum fun t _ =>
              (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
                (hu6 t)
        _ = 6 * OutBad.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hnat : DropOut.card ≤ 18 * (R_S \ T₀).card * R_S.card ^ 2 := by
      have hleft := hle6.trans (Nat.mul_le_mul_left 6 (hbad_box T₀))
      linarith only [hleft]
    exact_mod_cast hnat

/-- Four-stage `short_sum_matching` (`qMax = 6, 5, 4, 3`) for internal triples `W_in ⊆ X^3`
(`|W_in| ≥ (1/2) |X|^3`, `|X| ≥ 0.999 |R_S|`) produces `V_add` of size at most `s * exp(20.5 *
s₀)` and `(F_out, r_out)` adding at most `(1/20) * M_mark` marks and multiplying radius by at
most `9000`, covering at least `(1/8) * |R_S|` elements of `R_S`. -/
theorem internal_triples :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R_S X V'_raw F₀ F_E : Finset G} {r₀ r_E M_mark M_rad : ℕ} {θ s : ℝ},
        S₀ ≤ s →
        let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        R_S.Nonempty → X ⊆ R_S → (0 : G) ∈ V'_raw →
        F₀ ⊆ F_E → 1 ≤ r₀ → r₀ ≤ r_E →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
        s ^ (2 : ℝ) * Real.exp (-1002 * s0) ≤ (R_S.card : ℝ) →
        (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
        (0.999 : ℝ) * (R_S.card : ℝ) ≤ (X.card : ℝ) →
        (V'_raw.card : ℝ) ≤ s ^ (1.0000001 : ℝ) →
        ((F_E \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) →
        (0.9 : ℝ) * s * Real.exp (-19.2 * s0) ≤ (M_mark : ℝ) →
        (100000 : ℝ) * (r_E : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
        θ ≤ Real.exp (-2 * s0) →
        ∀ (leftPoint rightPoint : G → G) (W_in : Finset (G × G × G)) (u :
          G × G × G → G × G × G),
          (∀ x ∈ X, leftPoint x ∈ V'_raw ∧ rightPoint x ∈ V'_raw ∧
            x - (leftPoint x + rightPoint x) ∈ ballOn F_E r_E) →
          (∀ ω ∈ W_in, ω.1 ∈ X ∧ ω.2.1 ∈ X ∧ ω.2.2 ∈ X) →
          (1 / 2 : ℝ) * (X.card : ℝ) ^ 3 ≤ (W_in.card : ℝ) →
          (∀ ω ∈ W_in, (u ω).1 ∈ R_S ∧ (u ω).2.1 ∈ R_S ∧ (u ω).2.2 ∈ R_S) →
          (∀ ω ∈ W_in, ({(u ω).1, (u ω).2.1, (u ω).2.2} : Multiset G) ≠
            {ω.1, ω.2.1, ω.2.2}) →
          (∀ ω ∈ W_in, (ω.1 + ω.2.1 + ω.2.2) - ((u ω).1 + (u ω).2.1 + (u ω).2.2) ∈
            ballOn F_E r_E) →
          (∀ t : G × G × G, (W_in.filter fun ω => u ω = t).card ≤ 6) →
          ∃ (V_add F_out : Finset G) (r_out : ℕ),
            F_E ⊆ F_out ∧ r_E ≤ r_out ∧
            (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
            ((F_out \ F_E).card : ℝ) ≤ (1 / 20 : ℝ) * (M_mark : ℝ) ∧
            (r_out : ℝ) ≤ 9000 * (r_E : ℝ) ∧
            (1 / 8 : ℝ) * (R_S.card : ℝ) ≤
              ((R_S ∩ (V_add + V_add + ballOn F_out r_out)).card : ℝ) := by
  refine ⟨Real.exp ((10 : ℝ) ^ (25 : ℕ)), by
    have := Real.add_one_le_exp ((10 : ℝ) ^ (25 : ℕ)); norm_num at this ⊢; linarith, ?_⟩
  intro G _ _ R_S X V'_raw F₀ F_E r₀ r_E M_mark M_rad θ s hs s0
    hRSne hXsub h0V hF0E hr0 hr0E hPack hRS_ge hRS_le hX_ge hV_le hFE_bud hMmark hMrad hθ
    leftPoint rightPoint W_in u hyz hWsub hWdens huRS hubag husum hu6
  classical
  obtain ⟨hs0, hs1, hlogs_pos, hs0_ge, hC_s0_le, hlogs_le_rpow, hconst_rpow, hexp_tiny,
      h24_exp⟩ :=
    internal_threshold hs
  have hlogs : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  -- Choose `short_sum_matching` parameters `d, c, q`.
  let xd : ℝ := s ^ ((10 : ℝ) ^ (-5 : ℤ))
  let d : ℕ := Nat.floor xd
  have hd_ge : (1 / 2 : ℝ) * s ^ ((10 : ℝ) ^ (-5 : ℤ)) ≤ (d : ℝ) := by
    change (1 / 2 : ℝ) * xd ≤ (d : ℝ)
    have hxd_lt : xd < (d : ℝ) + 1 := Nat.lt_floor_add_one xd
    have hconst_le' : (2 : ℝ) ≤ xd :=
      hconst_rpow 2 ((10 : ℝ) ^ (-5 : ℤ)) (by norm_num) (by norm_num) (by norm_num)
    linarith only [hxd_lt, hconst_le']
  have hd_pos : 0 < d := by
    have hpos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by positivity) hd_ge
    exact_mod_cast hpos
  have hd_le : (d : ℝ) ≤ s ^ ((10 : ℝ) ^ (-5 : ℤ)) := Nat.floor_le (by positivity)
  let c : ℕ := Nat.ceil ((V'_raw.card : ℝ) / (d : ℝ))
  have hc_pos : 0 < c := Nat.ceil_pos.mpr
    (div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0V⟩)) (Nat.cast_pos.mpr hd_pos))
  have hcd : V'_raw.card ≤ c * d := by
    have hconst_le' :=
        (div_le_iff₀ (Nat.cast_pos.mpr hd_pos)).mp (Nat.le_ceil ((V'_raw.card : ℝ) / (d : ℝ)))
    exact_mod_cast hconst_le'
  have hc_le : (c : ℝ) ≤ 3 * s ^ (1 - 9.9 * (10 : ℝ) ^ (-6 : ℤ)) := by
    have hc_lt : (c : ℝ) < (V'_raw.card : ℝ) / (d : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hcardV_le : (V'_raw.card : ℝ) / (d : ℝ) ≤ 2 * s ^ (1 - 9.9 * (10 :
      ℝ) ^ (-6 : ℤ)) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hd_pos)]
      calc (V'_raw.card : ℝ) ≤ s ^ (1.0000001 : ℝ) := hV_le
        _ = 2 * s ^ (1 - 9.9 * (10 : ℝ) ^ (-6 : ℤ)) *
            ((1 / 2 : ℝ) * s ^ ((10 : ℝ) ^ (-5 : ℤ))) := by
            rw [show (2 : ℝ) * s ^ (1 - 9.9 * (10 : ℝ) ^ (-6 : ℤ)) *
                ((1 / 2 : ℝ) * s ^ ((10 : ℝ) ^ (-5 : ℤ))) =
              s ^ (1 - 9.9 * (10 : ℝ) ^ (-6 : ℤ)) * s ^ ((10 : ℝ) ^ (-5 : ℤ)) by ring,
              ← Real.rpow_add hs0]; norm_num
        _ ≤ 2 * s ^ (1 - 9.9 * (10 : ℝ) ^ (-6 : ℤ)) * (d : ℝ) :=
            mul_le_mul_of_nonneg_left hd_ge (by positivity)
    have hs_one : (1 : ℝ) ≤ s ^ (1 - 9.9 * (10 : ℝ) ^ (-6 : ℤ)) :=
      Real.one_le_rpow hs1.le (by norm_num)
    linarith only [hc_lt, hcardV_le, hs_one]
  let q : ℕ := Nat.ceil (20 * Real.log s)
  have hq_le : (q : ℝ) ≤ 21 * Real.log s := by
    have hadd' := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 20 * Real.log s)
    have hlog1 : (1 : ℝ) ≤ Real.log s := by norm_num at hlogs; linarith
    dsimp only [q]; linarith only [hadd', hlog1]
  have hq_ok : X.card * V'_raw.card ^ 9 * d ^ 7 < 4 ^ q := by
    have hX_le : (X.card : ℝ) ≤ s ^ (2 : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hXsub : (X.card : ℝ) ≤
        (R_S.card : ℝ)).trans hRS_le
    have hlhs : ((X.card * V'_raw.card ^ 9 * d ^ 7 : ℕ) : ℝ) ≤ s ^ (12 : ℝ) := by
      push_cast
      have hV9 : (V'_raw.card : ℝ) ^ 9 ≤ s ^ (9.5 : ℝ) := by
        calc (V'_raw.card : ℝ) ^ 9 ≤ (s ^ (1.0000001 : ℝ)) ^ 9 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hV_le 9
          _ = s ^ (9.0000009 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
          _ ≤ s ^ (9.5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      have hd7 : (d : ℝ) ^ 7 ≤ s ^ (0.5 : ℝ) := by
        calc (d : ℝ) ^ 7 ≤ (s ^ ((10 : ℝ) ^ (-5 : ℤ))) ^ 7 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le 7
          _ = s ^ (7 * (10 : ℝ) ^ (-5 : ℤ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; ring_nf
          _ ≤ s ^ (0.5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      calc (X.card : ℝ) * (V'_raw.card : ℝ) ^ 9 * (d : ℝ) ^ 7
          ≤ s ^ (2 : ℝ) * s ^ (9.5 : ℝ) * s ^ (0.5 : ℝ) :=
            mul_le_mul (mul_le_mul hX_le hV9 (by positivity) (by positivity)) hd7
              (by positivity) (by positivity)
        _ = s ^ (12 : ℝ) := by rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
    have hrhs : s ^ (12 : ℝ) < ((4 ^ q : ℕ) : ℝ) := by
      have hlog4 : (3 / 4 : ℝ) ≤ Real.log 4 := by
        linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hq_ge : 20 * Real.log s ≤ (q : ℝ) := Nat.le_ceil _
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_def_of_pos hs0,
        ← Real.rpow_natCast (4 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact Real.exp_lt_exp.mpr (by nlinarith only [hlog4, hq_ge, hlogs_pos])
    exact_mod_cast (hlhs.trans_lt hrhs)
  -- Run `four_candidate_sets`.
  obtain ⟨F', r', X₁, X₂, X₃, X₄, hFEF', hrEr', hr'_le, hF'diff, hX₁c, hX₂c, hX₃c,
      hX₄c, hmatch⟩ :=
    four_candidate_sets h0V (hr0.trans hr0E) hcd hc_pos hd_pos hq_ok
  have hF'diff_mark : ((F' \ F_E).card : ℝ) ≤ (1 / 20 : ℝ) * (M_mark : ℝ) := by
    have hcardF_le : ((F' \ F_E).card : ℝ) ≤ 44 * (q : ℝ) * (c : ℝ) := by
      exact_mod_cast hF'diff
    have h44_ub : 44 * (q : ℝ) * (c : ℝ) ≤ s ^ (1 - 5 * (10 : ℝ) ^ (-6 : ℤ)) := by
      have hprod_le : 44 * 21 * 3 ≤ s ^ ((10 : ℝ) ^ (-6 : ℤ)) :=
        hconst_rpow (44 * 21 * 3) _ (by norm_num) (by norm_num) (by norm_num)
      have hlogs_le : Real.log s ≤ s ^ ((10 : ℝ) ^ (-6 : ℤ)) := hlogs_le_rpow _ (by norm_num)
      calc 44 * (q : ℝ) * (c : ℝ)
          ≤ 44 * (21 * Real.log s) * (3 * s ^ (1 - 9.9 * (10 : ℝ) ^ (-6 : ℤ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by norm_num)) hc_le
              (by positivity) (by positivity)
        _ = (44 * 21 * 3) * Real.log s * s ^ (1 - 9.9 * (10 : ℝ) ^ (-6 : ℤ)) := by ring
        _ ≤ s ^ ((10 : ℝ) ^ (-6 : ℤ)) * s ^ ((10 : ℝ) ^ (-6 : ℤ)) *
              s ^ (1 - 9.9 * (10 : ℝ) ^ (-6 : ℤ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hprod_le hlogs_le hlogs_pos.le (by positivity)) (by positivity)
        _ = s ^ (1 - 7.9 * (10 : ℝ) ^ (-6 : ℤ)) := by
            rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ (1 - 5 * (10 : ℝ) ^ (-6 : ℤ)) :=
            Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
    have hM_lb : s ^ (1 - 5 * (10 : ℝ) ^ (-6 : ℤ)) ≤ (1 / 20 : ℝ) * (M_mark : ℝ) := by
      have hconst_le : (100 : ℝ) ≤ s ^ ((10 : ℝ) ^ (-6 : ℤ)) :=
        hconst_rpow 100 _ (by norm_num) (by norm_num) (by norm_num)
      have hs0_le' : 19.2 * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s :=
        hC_s0_le 19.2 (by norm_num) (by norm_num)
      have hmul : (100 : ℝ) * s ^ (1 - 5 * (10 : ℝ) ^ (-6 : ℤ)) ≤
          s * Real.exp (-19.2 * s0) := by
        calc (100 : ℝ) * s ^ (1 - 5 * (10 : ℝ) ^ (-6 : ℤ))
            ≤ s ^ ((10 : ℝ) ^ (-6 : ℤ)) * s ^ (1 - 5 * (10 : ℝ) ^ (-6 : ℤ)) :=
              mul_le_mul_of_nonneg_right hconst_le (by positivity)
          _ = Real.exp (Real.log s * (1 - 4 * (10 : ℝ) ^ (-6 : ℤ))) := by
              rw [← Real.rpow_add hs0, Real.rpow_def_of_pos hs0]; congr 2; norm_num
          _ ≤ Real.exp (Real.log s + (-19.2 * s0)) := Real.exp_le_exp.mpr (by
              norm_num at hs0_le' ⊢; linarith only [hs0_le', hlogs_pos])
          _ = s * Real.exp (-19.2 * s0) := by rw [Real.exp_add, Real.exp_log hs0]
      have hre : (0.9 : ℝ) * s * Real.exp (-19.2 * s0) = 0.9 * (s * Real.exp (-19.2 * s0)) := by
        ring
      linarith only [hmul, hMmark, hre]
    exact hcardF_le.trans (h44_ub.trans hM_lb)
  -- Heavy-degree & singleton pruning on `T₀ ⊆ X ⊆ R_S` with `D_thr = ⌊6 s exp(19.2
  -- s₀)⌋`.
  let D_thr : ℕ := Nat.floor (6 * s * Real.exp (19.2 * s0))
  have hDthr_ge : 6 * s * Real.exp (19.2 * s0) < (D_thr : ℝ) + 1 := Nat.lt_floor_add_one _
  have hDthr_le : (D_thr : ℝ) ≤ 6 * s * Real.exp (19.2 * s0) := Nat.floor_le (by positivity)
  have hFdiff_cap : (F' \ F₀).card + 2 * R_S.card / (D_thr + 1) ≤ M_mark := by
    have hcardF_le' : ((F' \ F₀).card : ℝ) ≤ ((F_E \ F₀).card : ℝ) +
      ((F' \ F_E).card : ℝ) := by
      have hsub : F' \ F₀ ⊆ (F_E \ F₀) ∪ (F' \ F_E) := fun x hx => by
        obtain ⟨hx', hx0⟩ := Finset.mem_sdiff.mp hx
        by_cases hE : x ∈ F_E
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hE, hx0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx', hE⟩)
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcardR_le : ((2 * R_S.card / (D_thr + 1) : ℕ) : ℝ) ≤
        (1 / 3 : ℝ) * s * Real.exp (-19.2 * s0) := by
      have hdiv_le : ((2 * R_S.card / (D_thr + 1) : ℕ) : ℝ) ≤
          (2 * (R_S.card : ℝ)) / ((D_thr : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (2 * R_S.card) (D_thr + 1)
      have hnum : (2 * (R_S.card : ℝ)) / ((D_thr : ℝ) + 1) ≤
          (2 * s ^ (2 : ℝ)) / (6 * s * Real.exp (19.2 * s0)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hRS_le (by norm_num))
          (by positivity) hDthr_ge.le
      have heq : (2 * s ^ (2 : ℝ)) / (6 * s * Real.exp (19.2 * s0)) =
          (1 / 3 : ℝ) * s * Real.exp (-19.2 * s0) := by
        rw [show (-19.2 : ℝ) * s0 = -(19.2 * s0) by ring, Real.exp_neg,
          show s ^ (2 : ℝ) = s * s by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]]
        field_simp [hs0.ne', (Real.exp_pos _).ne']; ring
      exact hdiv_le.trans (hnum.trans heq.le)
    have htotR : ((F' \ F₀).card : ℝ) + ((2 * R_S.card / (D_thr + 1) : ℕ) : ℝ) ≤
        (M_mark : ℝ) := by
      have hs_le : (1 / 3 : ℝ) * s * Real.exp (-19.2 * s0) ≤ (2 / 5 : ℝ) *
        (M_mark : ℝ) := by
        linarith only [hMmark, show (0 : ℝ) ≤ s * Real.exp (-19.2 * s0) by positivity]
      linarith only [hcardF_le', hFE_bud, hF'diff_mark, hcardR_le, hs_le]
    exact_mod_cast htotR
  have h10r' : 10 * r' + 2 ≤ M_rad * r₀ := by
    have hr_le : (10 * r' + 2 : ℝ) ≤ 100000 * (r_E : ℝ) := by
      have hre1 : (1 : ℝ) ≤ (r_E : ℝ) := by exact_mod_cast (hr0.trans hr0E)
      have hr'R : (r' : ℝ) ≤ 3000 * (r_E : ℝ) := by exact_mod_cast hr'_le
      linarith only [hre1, hr'R]
    exact_mod_cast (hr_le.trans hMrad)
  let T₀ := X.filter fun x => ∀ y ∈ R_S, y ≠ x → x - y ∉ ballOn F' (10 * r')
  let P_of := partnerSet T₀ F' r' leftPoint rightPoint
  let T_clean := T₀.filter fun t =>
    (P_of (leftPoint t)).card ≤ D_thr ∧ (P_of (rightPoint t)).card ≤ D_thr ∧
    t ∉ (V'_raw ∪ {0}) + ballOn F' r'
  obtain ⟨hXT0, hT0_clean⟩ := heavy_and_sing_bounds hXsub (hF0E.trans hFEF')
    (le_trans (hr0.trans hr0E) hrEr') hPack hFdiff_cap h10r' leftPoint rightPoint
    (fun x hx => ⟨(hyz x hx).1, (hyz x hx).2.1, ballOn_mono hFEF' hrEr' (hyz x hx).2.2⟩)
  have hθ_tiny : θ ≤ (10 : ℝ) ^ (-4 : ℤ) := hθ.trans hexp_tiny
  have hRS_lb_rpow : s ^ (1.999999 : ℝ) ≤ (R_S.card : ℝ) := by
    have hs0_le : 1002 * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s :=
      hC_s0_le 1002 (by norm_num) (by norm_num)
    have hs_le : s ^ (1.999999 : ℝ) ≤ s ^ (2 : ℝ) * Real.exp (-1002 * s0) := by
      rw [Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos hs0, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by norm_num at hs0_le ⊢; linarith only [hs0_le])
    exact hs_le.trans hRS_ge
  have hV_tiny : (V'_raw.card : ℝ) + 1 ≤ (10 : ℝ) ^ (-4 : ℤ) * (R_S.card : ℝ) := by
    have hcardV_le : (V'_raw.card : ℝ) + 1 ≤ 2 * s ^ (1.0000001 : ℝ) := by
      have : (1 : ℝ) ≤ s ^ (1.0000001 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
      linarith only [hV_le, this]
    have hs_le : 20000 * s ^ (1.0000001 : ℝ) ≤ s ^ (1.999999 : ℝ) := by
      have hc : (20000 : ℝ) ≤ s ^ (0.5 : ℝ) :=
        hconst_rpow 20000 _ (by norm_num) (by norm_num) (by norm_num)
      calc _ ≤ s ^ (0.5 : ℝ) * s ^ (1.0000001 : ℝ) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = s ^ (1.5000001 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ (1.999999 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
    have hs_le' : 20000 * s ^ (1.0000001 : ℝ) ≤ (R_S.card : ℝ) := hs_le.trans hRS_lb_rpow
    norm_num; linarith only [hcardV_le, hs_le']
  have hRS_T0 : ((R_S \ T₀).card : ℝ) ≤ 0.002 * (R_S.card : ℝ) := by
    have hsub : R_S \ T₀ ⊆ (R_S \ X) ∪ (X \ T₀) := fun x hx => by
      obtain ⟨hxS, hx0⟩ := Finset.mem_sdiff.mp hx
      by_cases hxX : x ∈ X
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxX, hx0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, hxX⟩)
    have hcardR_le : ((R_S \ T₀).card : ℝ) ≤ ((R_S \ X).card : ℝ) +
      ((X \ T₀).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcardR_eq : ((R_S \ X).card : ℝ) + (X.card : ℝ) = (R_S.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset hXsub] : (R_S \ X).card + X.card = R_S.card)
    have hθR : θ * (R_S.card : ℝ) ≤ (10 : ℝ) ^ (-4 : ℤ) * (R_S.card : ℝ) :=
      mul_le_mul_of_nonneg_right hθ_tiny (Nat.cast_nonneg _)
    norm_num at hθR; linarith only [hcardR_le, hcardR_eq, hX_ge, hXT0, hθR]
  have hRS_Tc : ((R_S \ T_clean).card : ℝ) ≤ 0.004 * (R_S.card : ℝ) := by
    have hsub : R_S \ T_clean ⊆ (R_S \ T₀) ∪ (T₀ \ T_clean) := fun x hx => by
      obtain ⟨hxS, hxc⟩ := Finset.mem_sdiff.mp hx
      by_cases hx0 : x ∈ T₀
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx0, hxc⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, hx0⟩)
    have hcardR_le : ((R_S \ T_clean).card : ℝ) ≤
        ((R_S \ T₀).card : ℝ) + ((T₀ \ T_clean).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hθR : θ * (R_S.card : ℝ) ≤ (10 : ℝ) ^ (-4 : ℤ) * (R_S.card : ℝ) :=
      mul_le_mul_of_nonneg_right hθ_tiny (Nat.cast_nonneg _)
    norm_num at hθR hV_tiny; linarith only [hcardR_le, hRS_T0, hT0_clean, hθR, hV_tiny]
  have hTc_sub_T0 : T_clean ⊆ T₀ := Finset.filter_subset _ _
  have hTc_sub_RS : T_clean ⊆ R_S := hTc_sub_T0.trans ((Finset.filter_subset _ _).trans hXsub)
  have hTc_ge : 0.996 * (R_S.card : ℝ) ≤ (T_clean.card : ℝ) := by
    have hcardR_eq : ((R_S \ T_clean).card : ℝ) + (T_clean.card : ℝ) = (R_S.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
        Finset.sdiff_union_of_subset hTc_sub_RS] : (R_S \ T_clean).card + T_clean.card = R_S.card)
    linarith only [hcardR_eq, hRS_Tc]
  -- Bound `Bad4` and count surviving good triples `W_good`.
  let Bad4 := (T_clean ×ˢ (T_clean ×ˢ T_clean)).filter fun ω =>
    (∃ a ∈ X₁ (ω.1 + rightPoint ω.2.1 + leftPoint ω.2.2 + rightPoint ω.2.2),
      leftPoint ω.2.1 - a ∈
      ballOn F' r') ∨
    (∃ a ∈ X₂ (ω.1 + leftPoint ω.2.2 + rightPoint ω.2.2), rightPoint ω.2.1 -
      a ∈ ballOn F' r') ∨
    (∃ a ∈ X₃ (ω.1 + rightPoint ω.2.2), leftPoint ω.2.2 - a ∈ ballOn F' r') ∨
    (∃ a ∈ X₄ ω.1, rightPoint ω.2.2 - a ∈ ballOn F' r')
  have hiso : ∀ a ∈ T₀, ∀ b ∈ T₀, a - b ∈ ballOn F' (10 * r') → a = b :=
      fun a ha b hb hd => by
    by_contra hne
    exact (Finset.mem_filter.mp ha).2 b (hXsub (Finset.mem_filter.mp hb).1) (Ne.symm hne) hd
  have hBad4_le : (Bad4.card : ℝ) ≤ 0.001 * (R_S.card : ℝ) ^ 3 := by
    let M₁ := 7 * (14 * d ^ 7 + 1) ^ 6
    let M₂ := 6 * (12 * d ^ 6 + 1) ^ 5
    let M₃ := 5 * (10 * d ^ 5 + 1) ^ 4
    let M₄ := 4 * (8 * d ^ 4 + 1) ^ 3
    have hnat := bad_triples_count_le hTc_sub_T0 hiso leftPoint rightPoint
      (fun t ht => let h := hyz t (Finset.mem_filter.mp ht).1;
        ⟨h.1, h.2.1, ballOn_mono hFEF' hrEr' h.2.2⟩)
      (fun t ht => (Finset.mem_filter.mp ht).2.2.1) X₁ X₂ X₃ X₄ hX₁c hX₂c hX₃c hX₄c
    have hM_ub : (M₁ : ℝ) ≤ s ^ (0.0005 : ℝ) := by
      dsimp only [M₁]; push_cast
      have hd_le' : 14 * (d : ℝ) ^ 7 + 1 ≤ 15 * s ^ (7 * (10 : ℝ) ^ (-5 : ℤ)) := by
        have hd7 : (d : ℝ) ^ 7 ≤ s ^ (7 * (10 : ℝ) ^ (-5 : ℤ)) := by
          calc (d : ℝ) ^ 7 ≤ (s ^ ((10 : ℝ) ^ (-5 : ℤ))) ^ 7 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le 7
            _ = s ^ (7 * (10 : ℝ) ^ (-5 : ℤ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; ring_nf
        have h1s : (1 : ℝ) ≤ s ^ (7 * (10 : ℝ) ^ (-5 : ℤ)) :=
            Real.one_le_rpow hs1.le (by norm_num)
        linarith only [hd7, h1s]
      have hc7 : 7 * (15 : ℝ) ^ 6 ≤ s ^ (0.00008 : ℝ) :=
        hconst_rpow _ _ (by norm_num) (by norm_num) (by norm_num)
      calc 7 * (14 * (d : ℝ) ^ 7 + 1) ^ 6
          ≤ 7 * (15 * s ^ (7 * (10 : ℝ) ^ (-5 : ℤ))) ^ 6 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd_le' 6) (by norm_num)
        _ = (7 * (15 : ℝ) ^ 6) * (s ^ (7 * (10 : ℝ) ^ (-5 : ℤ))) ^ 6 := by rw [mul_pow]; ring
        _ ≤ s ^ (0.00008 : ℝ) * s ^ (0.00042 : ℝ) := by
            rw [← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs0.le]
            exact mul_le_mul hc7 (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
              (by positivity) (by positivity)
        _ = s ^ (0.0005 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    have hMle : ∀ (a b k e : ℕ), a ≤ 7 → b ≤ 14 → k ≤ 7 → e ≤ 6 →
        ((a * (b * d ^ k + 1) ^ e : ℕ) : ℝ) ≤ (M₁ : ℝ) := by
      intro a b k e ha hb hk he
      have hb_le : b * d ^ k + 1 ≤ 14 * d ^ 7 + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul hb (Nat.pow_le_pow_right hd_pos hk)) 1
      have hb_le' : (b * d ^ k + 1) ^ e ≤ (14 * d ^ 7 + 1) ^ 6 :=
        (Nat.pow_le_pow_left hb_le e).trans (Nat.pow_le_pow_right (by omega) he)
      exact_mod_cast Nat.mul_le_mul ha hb_le'
    have hD_rpow : (D_thr : ℝ) ≤ s ^ (1.000002 : ℝ) := by
      have hs0_le' : 19.2 * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s :=
        hC_s0_le 19.2 (by norm_num) (by norm_num)
      have hconst_le'' : (6 : ℝ) ≤ s ^ ((10 : ℝ) ^ (-6 : ℤ)) :=
        hconst_rpow 6 _ (by norm_num) (by norm_num) (by norm_num)
      calc (D_thr : ℝ) ≤ 6 * s * Real.exp (19.2 * s0) := hDthr_le
        _ ≤ s ^ ((10 : ℝ) ^ (-6 : ℤ)) * s * Real.exp ((10 : ℝ) ^ (-6 : ℤ) * Real.log s) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hconst_le'' hs0.le)
              (Real.exp_le_exp.mpr hs0_le') (Real.exp_pos _).le (by positivity)
        _ = s ^ ((10 : ℝ) ^ (-6 : ℤ)) * s ^ (1 : ℝ) * s ^ ((10 : ℝ) ^ (-6 : ℤ)) := by
            rw [Real.rpow_one, Real.rpow_def_of_pos hs0, mul_comm (Real.log s)]
        _ = s ^ (1.000002 : ℝ) := by rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
    have hm2 : (M₂ : ℝ) ≤ s ^ (0.0005 : ℝ) :=
      (hMle 6 12 6 5 (by omega) (by omega) (by omega) (by omega)).trans hM_ub
    have hm3 : (M₃ : ℝ) ≤ s ^ (0.0005 : ℝ) :=
      (hMle 5 10 5 4 (by omega) (by omega) (by omega) (by omega)).trans hM_ub
    have hm4 : (M₄ : ℝ) ≤ s ^ (0.0005 : ℝ) :=
      (hMle 4 8 4 3 (by omega) (by omega) (by omega) (by omega)).trans hM_ub
    have hV' : (V'_raw.card : ℝ) ≤ s ^ (1.000002 : ℝ) :=
      hV_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    have hfac : (V'_raw.card : ℝ) * ((M₁ : ℝ) + (M₃ : ℝ)) +
        (D_thr : ℝ) * ((M₂ : ℝ) + (M₄ : ℝ)) ≤ 0.001 * (R_S.card : ℝ) := by
      have hcardV_le : (V'_raw.card : ℝ) * ((M₁ : ℝ) + (M₃ : ℝ)) ≤ 2 *
        s ^ (1.000502 : ℝ) :=
          by
        calc _ ≤ s ^ (1.000002 : ℝ) * (2 * s ^ (0.0005 : ℝ)) :=
              mul_le_mul hV' (by linarith only [hM_ub, hm3]) (by positivity) (by positivity)
          _ = 2 * (s ^ (1.000002 : ℝ) * s ^ (0.0005 : ℝ)) := by ring
          _ = 2 * s ^ (1.000502 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      have hD_le : (D_thr : ℝ) * ((M₂ : ℝ) + (M₄ : ℝ)) ≤ 2 * s ^ (1.000502 : ℝ) := by
        calc _ ≤ s ^ (1.000002 : ℝ) * (2 * s ^ (0.0005 : ℝ)) :=
              mul_le_mul hD_rpow (by linarith only [hm2, hm4]) (by positivity) (by positivity)
          _ = 2 * (s ^ (1.000002 : ℝ) * s ^ (0.0005 : ℝ)) := by ring
          _ = 2 * s ^ (1.000502 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      have h4k : 4000 * s ^ (1.000502 : ℝ) ≤ s ^ (1.999999 : ℝ) := by
        have hc : (4000 : ℝ) ≤ s ^ (0.5 : ℝ) :=
          hconst_rpow 4000 _ (by norm_num) (by norm_num) (by norm_num)
        calc _ ≤ s ^ (0.5 : ℝ) * s ^ (1.000502 : ℝ) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
          _ = s ^ (1.500502 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
          _ ≤ s ^ (1.999999 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      linarith only [hcardV_le, hD_le, h4k.trans hRS_lb_rpow]
    have hTc_le_RS : (T_clean.card : ℝ) ≤ (R_S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hTc_sub_RS
    have hnatR : (Bad4.card : ℝ) ≤
        ((T_clean.card ^ 2 * (V'_raw.card * (M₁ + M₃) + D_thr * (M₂ + M₄)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_add, Nat.cast_add] at hnatR
    calc (Bad4.card : ℝ) ≤ (R_S.card : ℝ) ^ 2 * (0.001 * (R_S.card : ℝ)) :=
          hnatR.trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hTc_le_RS 2) hfac
            (add_nonneg
              (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
              (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))
            (sq_nonneg _))
      _ = 0.001 * (R_S.card : ℝ) ^ 3 := by ring
  let W_good := W_in.filter fun ω =>
    (ω.1 ∈ T_clean ∧ ω.2.1 ∈ T_clean ∧ ω.2.2 ∈ T_clean) ∧
    ((u ω).1 ∈ T₀ ∧ (u ω).2.1 ∈ T₀ ∧ (u ω).2.2 ∈ T₀) ∧
    ω ∉ Bad4
  have hWgood_ge : 0.4 * (R_S.card : ℝ) ^ 3 ≤ (W_good.card : ℝ) := by
    obtain ⟨hDropIn, hDropOut⟩ := internal_drop_bounds hXsub hWsub huRS hu6
    let DropIn :=
        W_in.filter fun ω => ¬ (ω.1 ∈ T_clean ∧ ω.2.1 ∈ T_clean ∧ ω.2.2 ∈ T_clean)
    let DropOut :=
        W_in.filter fun ω => ¬ ((u ω).1 ∈ T₀ ∧ (u ω).2.1 ∈ T₀ ∧ (u ω).2.2 ∈ T₀)
    have hcovW : W_in ⊆ W_good ∪ (DropIn ∪ (DropOut ∪ Bad4)) := by
      intro ω hω
      by_cases hxd_lt : ω.1 ∈ T_clean ∧ ω.2.1 ∈ T_clean ∧ ω.2.2 ∈ T_clean
      · by_cases hconst_le' : (u ω).1 ∈ T₀ ∧ (u ω).2.1 ∈ T₀ ∧ (u ω).2.2 ∈ T₀
        · by_cases hs_one : ω ∈ Bad4
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right
              _ hs_one))
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω,
              hxd_lt, hconst_le', hs_one⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hconst_le'⟩)))
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hxd_lt⟩))
    have hWin_le : (W_in.card : ℝ) ≤ (W_good.card : ℝ) + (DropIn.card : ℝ) +
        (DropOut.card : ℝ) + (Bad4.card : ℝ) := by
      have hcard := (Finset.card_le_card hcovW).trans (Finset.card_union_le _ _)
      have hcard' := Finset.card_union_le DropIn (DropOut ∪ Bad4)
      have hcard'' := Finset.card_union_le DropOut Bad4
      have : W_in.card ≤ W_good.card + DropIn.card + DropOut.card + Bad4.card := by omega
      exact_mod_cast this
    have hWin_ge : 0.49 * (R_S.card : ℝ) ^ 3 ≤ (W_in.card : ℝ) := by
      have hX3 : (0.999 : ℝ) ^ 3 * (R_S.card : ℝ) ^ 3 ≤ (X.card : ℝ) ^ 3 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hX_ge 3
      have hc : (0.49 : ℝ) * (R_S.card : ℝ) ^ 3 ≤
          (1 / 2 : ℝ) * ((0.999 : ℝ) ^ 3 * (R_S.card : ℝ) ^ 3) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 3)
      exact hc.trans ((mul_le_mul_of_nonneg_left hX3 (by norm_num)).trans hWdens)
    have hDI : (DropIn.card : ℝ) ≤ 0.012 * (R_S.card : ℝ) ^ 3 := by
      calc (DropIn.card : ℝ) ≤ 3 * (0.004 * (R_S.card : ℝ)) * (R_S.card : ℝ) ^ 2 :=
            hDropIn.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hRS_Tc (by norm_num)) (sq_nonneg _))
        _ = 0.012 * (R_S.card : ℝ) ^ 3 := by ring
    have hDO : (DropOut.card : ℝ) ≤ 0.036 * (R_S.card : ℝ) ^ 3 := by
      calc (DropOut.card : ℝ) ≤ 18 * (0.002 * (R_S.card : ℝ)) * (R_S.card : ℝ) ^ 2 :=
            hDropOut.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hRS_T0 (by norm_num)) (sq_nonneg _))
        _ = 0.036 * (R_S.card : ℝ) ^ 3 := by ring
    linarith only [hWin_le, hWin_ge, hDI, hDO, hBad4_le]
  -- Every `ω ∈ W_good` satisfies `(2, 2, 0)` or `(2, 1, 1)`.
  have hdich : ∀ ω ∈ W_good,
      (ω.2.2 ∈
        (P_of (leftPoint ω.2.1) ∪ P_of (rightPoint ω.2.1)) + (P_of (leftPoint ω.2.1) ∪
          P_of (rightPoint ω.2.1)) +
        ballOn F' (3 * r')) ∨
      (ω.1 ∈
        (P_of (leftPoint ω.2.1) ∪ P_of (rightPoint ω.2.1) ∪ P_of (leftPoint ω.2.2) ∪
          P_of (rightPoint ω.2.2)) +
        (P_of (leftPoint ω.2.1) ∪ P_of (rightPoint ω.2.1) ∪ P_of (leftPoint ω.2.2) ∪
          P_of (rightPoint ω.2.2)) +
        ballOn F' (3 * r')) := by
    intro ω hω
    obtain ⟨hωW, ⟨hxC, ht1C, ht2C⟩, huT0, hnotBad⟩ := Finset.mem_filter.mp hω
    have hxT0 := hTc_sub_T0 hxC; have ht1T0 := hTc_sub_T0 ht1C; have ht2T0 := hTc_sub_T0 ht2C
    have hxX := (Finset.mem_filter.mp hxT0).1
    have ht1X := (Finset.mem_filter.mp ht1T0).1
    have ht2X := (Finset.mem_filter.mp ht2T0).1
    have hu1X := (Finset.mem_filter.mp huT0.1).1
    have hu2X := (Finset.mem_filter.mp huT0.2.1).1
    have hu3X := (Finset.mem_filter.mp huT0.2.2).1
    let w : Fin 6 → G := fun i =>
      if i.val % 2 = 0 then leftPoint (tripleCoord (pairOf i) (u ω))
      else rightPoint (tripleCoord (pairOf i) (u ω))
    have hwV : ∀ i : Fin 6, w i ∈ V'_raw := fun i => by
      dsimp only [w]
      have hcoord : tripleCoord (pairOf i) (u ω) ∈ X := by
        generalize hp : pairOf i = p; fin_cases p <;> simp [tripleCoord, hu1X, hu2X, hu3X]
      split_ifs
      · exact (hyz _ hcoord).1
      · exact (hyz _ hcoord).2.1
    have hsum6 : ω.1 + leftPoint ω.2.1 + rightPoint ω.2.1 + leftPoint ω.2.2 +
      rightPoint ω.2.2 - ∑ i : Fin 6, w i ∈
        ballOn F_E (6 * r_E) := by
      have hadd := add_mem_ballOn (add_mem_ballOn (add_mem_ballOn
        (add_mem_ballOn (add_mem_ballOn (husum ω hωW)
          (ballOn_sub_symm (hyz ω.2.1 ht1X).2.2))
          (ballOn_sub_symm (hyz ω.2.2 ht2X).2.2))
          (hyz (u ω).1 hu1X).2.2) (hyz (u ω).2.1 hu2X).2.2) (hyz (u ω).2.2 hu3X).2.2
      have hwsum : ∑ i : Fin 6, w i =
          leftPoint (u ω).1 + rightPoint (u ω).1 + leftPoint (u ω).2.1 + rightPoint (u ω).2.1 +
            leftPoint (u ω).2.2 + rightPoint (u ω).2.2 := by
        rw [Fin.sum_univ_six]; simp [w, pairOf, tripleCoord]
      have halg : ((ω.1 + ω.2.1 + ω.2.2) - ((u ω).1 + (u ω).2.1 + (u ω).2.2)) +
          ((leftPoint ω.2.1 + rightPoint ω.2.1) - ω.2.1) + ((leftPoint ω.2.2 +
            rightPoint ω.2.2) - ω.2.2) +
          ((u ω).1 - (leftPoint (u ω).1 + rightPoint (u ω).1)) +
            ((u ω).2.1 - (leftPoint (u ω).2.1 + rightPoint (u ω).2.1)) +
          ((u ω).2.2 - (leftPoint (u ω).2.2 + rightPoint (u ω).2.2)) =
          ω.1 + leftPoint ω.2.1 + rightPoint ω.2.1 + leftPoint ω.2.2 + rightPoint ω.2.2 -
            ∑ i : Fin 6, w i := by
        rw [hwsum]; abel
      rw [halg, show r_E + r_E + r_E + r_E + r_E + r_E = 6 * r_E by omega] at hadd; exact hadd
    have hnotB : ¬ ((∃ a ∈ X₁ (ω.1 + rightPoint ω.2.1 + leftPoint ω.2.2 +
      rightPoint ω.2.2),
          leftPoint ω.2.1 - a ∈ ballOn F' r') ∨
        (∃ a ∈ X₂ (ω.1 + leftPoint ω.2.2 + rightPoint ω.2.2), rightPoint ω.2.1 -
          a ∈ ballOn F' r') ∨
        (∃ a ∈ X₃ (ω.1 + rightPoint ω.2.2), leftPoint ω.2.2 - a ∈ ballOn F' r') ∨
        (∃ a ∈ X₄ ω.1, rightPoint ω.2.2 - a ∈ ballOn F' r')) := fun h =>
      hnotBad (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hxC, Finset.mem_product.mpr ⟨ht1C, ht2C⟩⟩, h⟩)
    push Not at hnotB
    obtain ⟨i₁, i₂, i₃, i₄, S₄, hS4c, hdisj, hm₁, hm₂, hm₃, hm₄, hrem⟩ :=
      hmatch ω.1 (leftPoint ω.2.1) (rightPoint ω.2.1) (leftPoint ω.2.2)
        (rightPoint ω.2.2) w hxX
        (hyz _ ht1X).1 (hyz _ ht1X).2.1 (hyz _ ht2X).1 (hyz _ ht2X).2.1 hwV hsum6
        (Finset.mem_filter.mp hxC).2.2.2 hnotB.1 hnotB.2.1 hnotB.2.2.1 hnotB.2.2.2
    exact four_match_dichotomy hiso leftPoint rightPoint
      (fun t ht => ballOn_mono hFEF' hrEr' (hyz t (Finset.mem_filter.mp ht).1).2.2)
      ω.1 ω.2.1 ω.2.2 hxT0 ht1T0 ht2T0 (u ω) huT0 (hubag ω hωW)
      i₁ i₂ i₃ i₄ S₄ hS4c hdisj w (fun _ => rfl) hm₁ hm₂ hm₃ hm₄ hrem
  -- Average over `T_clean^2`.
  have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
  have hTc_ne : T_clean.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (T_clean.card : ℝ) := by linarith only [hTc_ge, hRSpos]
    exact_mod_cast this)
  obtain ⟨V_add, hVcard, hcov_ge⟩ := internal_average hRSne hTc_sub_RS hTc_ne
    (fun t ht => ⟨(Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).2.2.1⟩)
    (fun ω hω => (Finset.mem_filter.mp hω).2.1) hWgood_ge hdich
  have hVadd_card : (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) := by
    have hcardV_le : (V_add.card : ℝ) ≤ 4 * (D_thr : ℝ) := by exact_mod_cast hVcard
    linarith only [hcardV_le, hDthr_le, h24_exp]
  have hr_out_le : ((3 * r' : ℕ) : ℝ) ≤ 9000 * (r_E : ℝ) := by
    have : 3 * r' ≤ 9000 * r_E := by omega
    exact_mod_cast this
  exact ⟨V_add, F', 3 * r', hFEF', by omega, hVadd_card, hF'diff_mark, hr_out_le, hcov_ge⟩

end MainTheorem

end TripleSums
