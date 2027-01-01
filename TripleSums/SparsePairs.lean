/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.TwoCoordinates

/-!
We exclude a sparse family of pairs using the binary tree estimate and deduce the bounds for
insertion. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * x ^ ((1 : ℝ) / 2) := by
  have hlt := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ((1 : ℝ) / 2))
  rw [Real.log_rpow hx] at hlt
  linarith only [hlt]

private lemma seven_twelfths_le_log_two : (7 / 12 : ℝ) ≤ Real.log 2 := by
  have hleft := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have hright := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  have hprod : Real.log 2 = Real.log (3 / 2) + Real.log (4 / 3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  norm_num at hleft hright; linarith only [hleft, hright, hprod]

/-- Auxiliary log-power bound: when `10^25 ≤ log s`, `C * (log s)^(3/5) ≤ 10^(-6) * log s` for
every `0 ≤ C ≤ 10^4`. -/
lemma mul_s0_le_tiny_logs {s C : ℝ} (hlogs : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s)
    (hC4 : C ≤ 10 ^ 4) :
    C * (Real.log s) ^ ((3 : ℝ) / 5) ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s := by
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs; linarith
  have hpow_le : (10 ^ 10 : ℝ) ≤ (Real.log s) ^ ((2 : ℝ) / 5) := by
    have hpow_le' : ((10 : ℝ) ^ (25 : ℕ)) ^ ((2 : ℝ) / 5) ≤ (Real.log s) ^ ((2 :
      ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) hlogs (by norm_num)
    have hpow_eq : (10 ^ 10 : ℝ) = ((10 : ℝ) ^ (25 : ℕ)) ^ ((2 : ℝ) / 5) := by
      rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [hpow_le', hpow_eq]
  have hratio : (10 ^ 10 : ℝ) * (Real.log s) ^ ((3 : ℝ) / 5) ≤ Real.log s := by
    calc _ ≤ (Real.log s) ^ ((2 : ℝ) / 5) * (Real.log s) ^ ((3 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = Real.log s := by rw [← Real.rpow_add hlogs_pos]; norm_num
  have hC_le : C * (Real.log s) ^ ((3 : ℝ) / 5) ≤
      (10 ^ 4 : ℝ) * (Real.log s) ^ ((3 : ℝ) / 5) :=
    mul_le_mul_of_nonneg_right hC4 (by positivity)
  have hpow_eq : (10 ^ 4 : ℝ) * (Real.log s) ^ ((3 : ℝ) / 5) =
      (10 : ℝ) ^ (-6 : ℤ) * ((10 ^ 10 : ℝ) * (Real.log s) ^ ((3 : ℝ) / 5)) := by
    rw [← mul_assoc]; congr 1; norm_num
  have hthird :=
      mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (-6 : ℤ))
  linarith only [hC_le, hpow_eq, hthird]

/-- For `10^25 ≤ log s`, `log s ≤ s^α` whenever `10^(-8) ≤ α`. -/
lemma logs_le_rpow_of_large {s α : ℝ} (hs0 : 0 < s)
    (hlogs : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s) (hα : (10 : ℝ) ^ (-8 : ℤ) ≤ α) :
    Real.log s ≤ s ^ α := by
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs; linarith
  have hloglog_le : Real.log (Real.log s) ≤ 2 * (Real.log s) ^ ((1 : ℝ) / 2) :=
      log_le_two_sqrt hlogs_pos
  have hpow_le : (2 * 10 ^ 8 : ℝ) ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.le_sqrt (by norm_num) hlogs_pos.le).mpr (by norm_num at hlogs ⊢; linarith)
  have hprod : (2 * 10 ^ 8 : ℝ) * (Real.log s) ^ ((1 : ℝ) / 2) ≤ Real.log s := by
    calc _ ≤ (Real.log s) ^ ((1 : ℝ) / 2) * (Real.log s) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = Real.log s := by rw [← Real.rpow_add hlogs_pos]; norm_num
  have hlogs_le : 2 * (Real.log s) ^ ((1 : ℝ) / 2) ≤ (10 : ℝ) ^ (-8 : ℤ) * Real.log s := by
    have hm :=
        mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (-8 : ℤ))
    have hs : (10 : ℝ) ^ (-8 : ℤ) * ((2 * 10 ^ 8 : ℝ) * (Real.log s) ^ ((1 : ℝ) / 2)) =
        2 * (Real.log s) ^ ((1 : ℝ) / 2) := by rw [← mul_assoc]; congr 1; norm_num
    linarith only [hm, hs]
  have hloglog_le' : Real.log (Real.log s) ≤ α * Real.log s :=
    hloglog_le.trans (hlogs_le.trans (mul_le_mul_of_nonneg_right hα hlogs_pos.le))
  calc Real.log s = Real.exp (Real.log (Real.log s)) := (Real.exp_log hlogs_pos).symm
    _ ≤ Real.exp (Real.log s * α) := Real.exp_le_exp.mpr (by linarith only [hloglog_le'])
    _ = s ^ α := (Real.rpow_def_of_pos hs0 α).symm

omit [AddCommGroup G] in
/-- Dyadic degree binning for a dense pair set `P ⊆ X ×ˢ X` with bounded coordinate degrees. -/
lemma dyadic_bin_pairs {R_S X : Finset G} {P : Finset (G × G)} {u₁ u₂ : G → G}
    {c_P D_cap s : ℝ} (hcP : 0 < c_P) (hs : Real.exp 100 ≤ s)
    (hRSne : R_S.Nonempty) (hXsub : X ⊆ R_S) (hRS_le : (R_S.card : ℝ) ≤ s ^ (2 : ℝ))
    (hPsub : P ⊆ X ×ˢ X) (hPdens : c_P * (R_S.card : ℝ) ^ 2 ≤ (P.card : ℝ))
    (hdeg1 : ∀ p ∈ P, ((X.filter fun x => u₁ x = u₁ p.1).card : ℝ) ≤ D_cap)
    (hdeg2 : ∀ p ∈ P, ((X.filter fun x => u₂ x = u₂ p.2).card : ℝ) ≤ D_cap) :
    let X₁ := P.image Prod.fst
    let X₂ := P.image Prod.snd
    ∃ (D₁ D₂ : ℕ) (P_bin : Finset (G × G)) (W₁ W₂ : Finset G) (E₁₂ :
      Finset (G × G)),
      1 ≤ D₁ ∧ 1 ≤ D₂ ∧ (D₁ : ℝ) ≤ D_cap ∧ (D₂ : ℝ) ≤ D_cap ∧
      P_bin ⊆ P ∧
      (c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ^ 2 ≤ (P_bin.card : ℝ) ∧
      W₁ = P_bin.image (fun p => u₁ p.1) ∧
      W₂ = P_bin.image (fun p => u₂ p.2) ∧
      E₁₂ = P_bin.image (fun p => (u₁ p.1, u₂ p.2)) ∧
      E₁₂ ⊆ W₁ ×ˢ W₂ ∧
      (∀ w₁ ∈ W₁, D₁ ≤ (X₁.filter fun x => u₁ x = w₁).card) ∧
      (∀ w₂ ∈ W₂, D₂ ≤ (X₂.filter fun x => u₂ x = w₂).card) ∧
      (W₁.card : ℝ) * (D₁ : ℝ) ≤ (R_S.card : ℝ) ∧
      (W₂.card : ℝ) * (D₂ : ℝ) ≤ (R_S.card : ℝ) ∧
      (P_bin.card : ℝ) ≤ 4 * (D₁ : ℝ) * (D₂ : ℝ) * (E₁₂.card : ℝ) := by
  classical
  intro X₁ X₂
  have hlogs : (100 : ℝ) ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs
  have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
  let d₁ (w : G) : ℕ := (X₁.filter fun x => u₁ x = w).card
  let d₂ (w : G) : ℕ := (X₂.filter fun x => u₂ x = w).card
  have hX₁_sub : X₁ ⊆ X := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_product.mp (hPsub hp)).1
  have hX₂_sub : X₂ ⊆ X := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_product.mp (hPsub hp)).2
  let L_bin : ℕ := Nat.log 2 R_S.card + 1
  have hLbin_le : (L_bin : ℝ) ≤ 4 * Real.log s := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 R_S.card) ≤ (R_S.card : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (Finset.card_pos.mpr hRSne).ne'
    have hlog2 : (7 / 12 : ℝ) ≤ Real.log 2 := seven_twelfths_le_log_two
    have hcardlog_le : (Nat.log 2 R_S.card : ℝ) * Real.log 2 ≤ 2 * Real.log s := by
      have hle := Real.log_le_log (by positivity) (hpow.trans hRS_le)
      rw [Real.log_pow, Real.log_rpow hs0] at hle; linarith only [hle]
    have hle_left' : (Nat.log 2 R_S.card : ℝ) * (7 / 12) ≤ 2 * Real.log s :=
      (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)).trans hcardlog_le
    have hcardlog_le' : (Nat.log 2 R_S.card : ℝ) ≤ 4 * Real.log s -
      1 := by linarith only [hle_left', hlogs]
    dsimp only [L_bin]; push_cast; linarith only [hcardlog_le']
  have hd_lt : ∀ (n : ℕ), 1 ≤ n → n ≤ R_S.card → Nat.log 2 n < L_bin := fun n _ hle =>
    Nat.lt_succ_of_le (Nat.log_mono_right hle)
  let binOf (p : G × G) : Fin L_bin × Fin L_bin :=
    (⟨min (Nat.log 2 (d₁ (u₁ p.1))) (L_bin - 1), by dsimp only [L_bin]; omega⟩,
     ⟨min (Nat.log 2 (d₂ (u₂ p.2))) (L_bin - 1), by dsimp only [L_bin]; omega⟩)
  have hne_fin : Nonempty (Fin L_bin × Fin L_bin) :=
    ⟨(⟨0, by dsimp only [L_bin]; omega⟩, ⟨0, by dsimp only [L_bin]; omega⟩)⟩
  obtain ⟨⟨k₁, k₂⟩, hbin_ge⟩ := exists_pigeonhole_fibre hne_fin P binOf
  let P_bin := P.filter fun p => binOf p = (k₁, k₂)
  have hPbin_sub : P_bin ⊆ P := Finset.filter_subset _ _
  have hPbin_ge : (c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ^ 2 ≤ (P_bin.card : ℝ) :=
      by
    have hcard_fin : (Fintype.card (Fin L_bin × Fin L_bin) : ℝ) = (L_bin : ℝ) ^ 2 := by
      rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
    rw [hcard_fin] at hbin_ge
    have hL2 : (L_bin : ℝ) ^ 2 ≤ 16 * (Real.log s) ^ 2 := by
      calc (L_bin : ℝ) ^ 2 ≤ (4 * Real.log s) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hLbin_le 2
        _ = 16 * (Real.log s) ^ 2 := by ring
    have hcardc_le : (c_P * (R_S.card : ℝ) ^ 2) / (16 * (Real.log s) ^ 2) ≤
        (P.card : ℝ) / (L_bin : ℝ) ^ 2 :=
      div_le_div₀ (by positivity) hPdens (by positivity) hL2
    have heq : (c_P * (R_S.card : ℝ) ^ 2) / (16 * (Real.log s) ^ 2) =
        (c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ^ 2 := by ring
    linarith only [hcardc_le, heq, hbin_ge]
  have hPbin_ne : P_bin.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (P_bin.card : ℝ) := lt_of_lt_of_le (by positivity) hPbin_ge
    exact_mod_cast this)
  let D₁ : ℕ := 2 ^ k₁.val
  let D₂ : ℕ := 2 ^ k₂.val
  have hd1_bounds : ∀ p ∈ P_bin, D₁ ≤ d₁ (u₁ p.1) ∧ d₁ (u₁ p.1) < 2 * D₁ := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    have hpos : 1 ≤ d₁ (u₁ p.1) := Finset.card_pos.mpr
      ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP, rfl⟩⟩
    have hle : d₁ (u₁ p.1) ≤ R_S.card :=
      Finset.card_le_card ((Finset.filter_subset _ _).trans (hX₁_sub.trans hXsub))
    have hlt := hd_lt _ hpos hle
    have hkeq : k₁.val = Nat.log 2 (d₁ (u₁ p.1)) := by
      have h := congrArg (fun q => q.1.val) (Finset.mem_filter.mp hp).2
      dsimp only [binOf] at h
      have hmin : min (Nat.log 2 (d₁ (u₁ p.1))) (L_bin - 1) = Nat.log 2 (d₁ (u₁ p.1)) :=
        min_eq_left (by omega)
      linarith only [h, hmin]
    refine ⟨?_, ?_⟩
    · dsimp only [D₁]; rw [hkeq]; exact Nat.pow_log_le_self 2 (by omega)
    · dsimp only [D₁]; rw [hkeq, mul_comm, ← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
  have hd2_bounds : ∀ p ∈ P_bin, D₂ ≤ d₂ (u₂ p.2) ∧ d₂ (u₂ p.2) < 2 * D₂ := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    have hpos : 1 ≤ d₂ (u₂ p.2) := Finset.card_pos.mpr
      ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP, rfl⟩⟩
    have hle : d₂ (u₂ p.2) ≤ R_S.card :=
      Finset.card_le_card ((Finset.filter_subset _ _).trans (hX₂_sub.trans hXsub))
    have hlt := hd_lt _ hpos hle
    have hkeq : k₂.val = Nat.log 2 (d₂ (u₂ p.2)) := by
      have h := congrArg (fun q => q.2.val) (Finset.mem_filter.mp hp).2
      dsimp only [binOf] at h
      have hmin : min (Nat.log 2 (d₂ (u₂ p.2))) (L_bin - 1) = Nat.log 2 (d₂ (u₂ p.2)) :=
        min_eq_left (by omega)
      linarith only [h, hmin]
    refine ⟨?_, ?_⟩
    · dsimp only [D₂]; rw [hkeq]; exact Nat.pow_log_le_self 2 (by omega)
    · dsimp only [D₂]; rw [hkeq, mul_comm, ← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
  obtain ⟨p₀, hp₀⟩ := hPbin_ne
  have hD₁_cap : (D₁ : ℝ) ≤ D_cap := by
    have hD₁_eq : D₁ ≤ (X.filter fun x => u₁ x = u₁ p₀.1).card :=
      (hd1_bounds p₀ hp₀).1.trans
        (Finset.card_le_card (Finset.filter_subset_filter _ hX₁_sub))
    exact (by exact_mod_cast hD₁_eq : (D₁ : ℝ) ≤ _).trans (hdeg1 p₀ (hPbin_sub hp₀))
  have hD₂_cap : (D₂ : ℝ) ≤ D_cap := by
    have hD₂_eq : D₂ ≤ (X.filter fun x => u₂ x = u₂ p₀.2).card :=
      (hd2_bounds p₀ hp₀).1.trans
        (Finset.card_le_card (Finset.filter_subset_filter _ hX₂_sub))
    exact (by exact_mod_cast hD₂_eq : (D₂ : ℝ) ≤ _).trans (hdeg2 p₀ (hPbin_sub hp₀))
  let W₁ := P_bin.image fun p => u₁ p.1
  let W₂ := P_bin.image fun p => u₂ p.2
  let E₁₂ := P_bin.image fun p => (u₁ p.1, u₂ p.2)
  refine ⟨D₁, D₂, P_bin, W₁, W₂, E₁₂, Nat.one_le_pow _ _ (by decide),
    Nat.one_le_pow _ _ (by decide), hD₁_cap, hD₂_cap, hPbin_sub, hPbin_ge, rfl, rfl, rfl, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  · intro w₁ hw₁; obtain ⟨p, hp, rfl⟩ :=
      Finset.mem_image.mp hw₁; exact (hd1_bounds p hp).1
  · intro w₂ hw₂; obtain ⟨p, hp, rfl⟩ :=
      Finset.mem_image.mp hw₂; exact (hd2_bounds p hp).1
  · have hdis : (W₁ : Set G).PairwiseDisjoint (fun w₁ => X₁.filter fun x => u₁ x = w₁) :=
      by
      intro a _ b _ hab
      exact disjoint_left.mpr fun x hcardlog_le hcardlog_le' =>
        hab ((Finset.mem_filter.mp hcardlog_le).2.symm.trans (Finset.mem_filter.mp hcardlog_le').2)
    have hnat : W₁.card * D₁ ≤ R_S.card := by
      calc W₁.card * D₁ = ∑ _w ∈ W₁, D₁ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ W₁, (X₁.filter fun x => u₁ x = w).card :=
            Finset.sum_le_sum fun w hw => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw; exact (hd1_bounds p hp).1
        _ = (W₁.biUnion fun w => X₁.filter fun x => u₁ x = w).card :=
            (Finset.card_biUnion hdis).symm
        _ ≤ R_S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ =>
            (Finset.filter_subset _ _).trans (hX₁_sub.trans hXsub))
    exact_mod_cast hnat
  · have hdis : (W₂ : Set G).PairwiseDisjoint (fun w₂ => X₂.filter fun x => u₂ x = w₂) :=
      by
      intro a _ b _ hab
      exact disjoint_left.mpr fun x hcardlog_le hcardlog_le' =>
        hab ((Finset.mem_filter.mp hcardlog_le).2.symm.trans (Finset.mem_filter.mp hcardlog_le').2)
    have hnat : W₂.card * D₂ ≤ R_S.card := by
      calc W₂.card * D₂ = ∑ _w ∈ W₂, D₂ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ w ∈ W₂, (X₂.filter fun x => u₂ x = w).card :=
            Finset.sum_le_sum fun w hw => by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw; exact (hd2_bounds p hp).1
        _ = (W₂.biUnion fun w => X₂.filter fun x => u₂ x = w).card :=
            (Finset.card_biUnion hdis).symm
        _ ≤ R_S.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ =>
            (Finset.filter_subset _ _).trans (hX₂_sub.trans hXsub))
    exact_mod_cast hnat
  · have hfib := Finset.card_eq_sum_card_fiberwise (f := fun p : G × G => (u₁ p.1, u₂ p.2))
      (s := P_bin) (t := E₁₂) (fun p hp => Finset.mem_image_of_mem _ hp)
    have hnat : P_bin.card ≤ 4 * D₁ * D₂ * E₁₂.card := by
      rw [hfib]
      calc ∑ e ∈ E₁₂, (P_bin.filter fun p => (u₁ p.1, u₂ p.2) = e).card
          ≤ ∑ _e ∈ E₁₂, (4 * D₁ * D₂) := by
            refine Finset.sum_le_sum fun e he => ?_
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
            have hsub : (P_bin.filter fun q => (u₁ q.1, u₂ q.2) = (u₁ p.1, u₂ p.2)) ⊆
                (X₁.filter fun x =>
                  u₁ x = u₁ p.1) ×ˢ (X₂.filter fun x => u₂ x = u₂ p.2) := by
              intro q hq
              obtain ⟨hqB, hqe⟩ := Finset.mem_filter.mp hq
              exact Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hPbin_sub hqB),
                  (Prod.mk.inj hqe).1⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hPbin_sub hqB),
                   (Prod.mk.inj hqe).2⟩⟩
            have hc := Finset.card_le_card hsub; rw [Finset.card_product] at hc
            have hcardlog_le := (hd1_bounds p hp).2; have hcardlog_le' := (hd2_bounds p hp).2
            have hmul : d₁ (u₁ p.1) * d₂ (u₂ p.2) ≤ (2 * D₁) * (2 * D₂) :=
              Nat.mul_le_mul hcardlog_le.le hcardlog_le'.le
            calc _ ≤ (2 * D₁) * (2 * D₂) := hc.trans hmul
              _ = 4 * D₁ * D₂ := by ring
        _ = 4 * D₁ * D₂ * E₁₂.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast hnat

/-- Sub-branch 2b contradiction: if `W₂_high` carries at least `(1/4) * |E₁₂|` edges, then
`maximal_separated_cover` at radius `3 * r_D` produces `S₂` of size `≤
  s exp(-19.7 s₀) ≤ (1/10)
M_mark`, contradicting `PackingHalted` on `R_S`. -/
lemma high_right_contradiction {R_S X₂ V'_raw F₀ F_lab F_D W₂ W₂_high : Finset G}
    {r₀ r_lab r_D M_mark M_rad M₂ : ℕ} {θ s c_P : ℝ}
    (hs0 : 0 < s) (hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s)
    (hs0_ge : (10 ^ 15 : ℝ) ≤ (Real.log s) ^ ((3 : ℝ) / 5))
    (hcP : 0 < c_P) (hRSne : R_S.Nonempty) (hX₂_sub : X₂ ⊆ R_S)
    (hFlabD : F_lab ⊆ F_D) (hr_labD : r_lab ≤ r_D)
    (hPack : PackingHalted R_S F₀ r₀ M_mark M_rad θ)
    (hRS_ge : s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (R_S.card : ℝ))
    (hV'_le : (V'_raw.card : ℝ) ≤ s ^ (1.0000001 : ℝ))
    (hFlab_bud : ((F_lab \ F₀).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ))
    (hFD_mark : ((F_D \ F_lab).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ))
    (hMmark : (0.9 : ℝ) * s * Real.exp (-19.2 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (M_mark : ℝ))
    (h14rD : 14 * r_D + 2 ≤ M_rad * r₀)
    (hθ : θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hM2_gt : (W₂.card : ℝ) / (s * Real.exp (-19.7 * (Real.log s) ^ ((3 : ℝ) / 5))) <
      (M₂ : ℝ) + 1)
    (hW2h_sub : W₂_high ⊆ W₂)
    (hW2h_deg : ∀ w ∈ W₂_high, M₂ <
      (W₂.filter fun v => v - w ∈ ballOn F_D (3 * r_D)).card)
    (u₂ v₂ : G → G)
    (hx2 : ∀ x ∈ X₂, v₂ x ∈ V'_raw ∧ x - (u₂ x + v₂ x) ∈ ballOn F_lab r_lab)
    (hX2h_ge : (c_P / (256 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ≤
      ((X₂.filter fun x => u₂ x ∈ W₂_high).card : ℝ))
    (h256_exp : 256 * (Real.log s) ^ 2 / c_P ≤ Real.exp (0.5 * (Real.log s) ^ ((3 : ℝ) / 5))) :
    False := by
  classical
  let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  change (10 ^ 15 : ℝ) ≤ s0 at hs0_ge
  change s ^ (2 : ℝ) * Real.exp (-1002 * s0) ≤ (R_S.card : ℝ) at hRS_ge
  change (0.9 : ℝ) * s * Real.exp (-19.2 * s0) ≤ (M_mark : ℝ) at hMmark
  change θ ≤ Real.exp (-2 * s0) at hθ
  change (W₂.card : ℝ) / (s * Real.exp (-19.7 * s0)) < (M₂ : ℝ) + 1 at hM2_gt
  change 256 * (Real.log s) ^ 2 / c_P ≤ Real.exp (0.5 * s0) at h256_exp
  obtain ⟨S₂, hS2sub, hS2cov, hS2mul⟩ := maximal_separated_cover hW2h_deg
  have hS2_le : (S₂.card : ℝ) ≤ s * Real.exp (-19.7 * s0) := by
    have hmulR : (S₂.card : ℝ) * ((M₂ : ℝ) + 1) ≤ (W₂.card : ℝ) := by
        exact_mod_cast hS2mul
    have hpos_se : 0 < s * Real.exp (-19.7 * s0) := by positivity
    have hleft : (S₂.card : ℝ) * ((W₂.card : ℝ) / (s * Real.exp (-19.7 * s0))) ≤
        (W₂.card : ℝ) :=
      (mul_le_mul_of_nonneg_left hM2_gt.le (Nat.cast_nonneg _)).trans hmulR
    by_cases hW2e : W₂.card = 0
    · have : S₂.card = 0 := by
        have := Finset.card_le_card (hS2sub.trans hW2h_sub); omega
      rw [this, Nat.cast_zero]; exact hpos_se.le
    · have hW2p : (0 : ℝ) < (W₂.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW2e)
      have hmul' := mul_le_mul_of_nonneg_right hleft hpos_se.le
      have hlhs : (S₂.card : ℝ) * ((W₂.card : ℝ) / (s * Real.exp (-19.7 * s0))) *
          (s * Real.exp (-19.7 * s0)) = (S₂.card : ℝ) * (W₂.card : ℝ) := by
        field_simp [hpos_se.ne']
      rw [hlhs, mul_comm (W₂.card : ℝ)] at hmul'
      exact le_of_mul_le_mul_right hmul' hW2p
  have hS2_mark : (S₂.card : ℝ) ≤ (1 / 10 : ℝ) * (M_mark : ℝ) := by
    have hexp05 : (20 : ℝ) ≤ Real.exp (0.5 * s0) := by
      have := Real.add_one_le_exp (0.5 * s0); linarith only [this, hs0_ge]
    have hleft : 20 * (s * Real.exp (-19.7 * s0)) ≤ s * Real.exp (-19.2 * s0) := by
      calc 20 * (s * Real.exp (-19.7 * s0))
          ≤ Real.exp (0.5 * s0) * (s * Real.exp (-19.7 * s0)) :=
            mul_le_mul_of_nonneg_right hexp05 (by positivity)
        _ = s * (Real.exp (0.5 * s0) * Real.exp (-19.7 * s0)) := by ring
        _ = s * Real.exp (-19.2 * s0) := by rw [← Real.exp_add]; ring_nf
    linarith only [hS2_le, hleft, hMmark, show (0 : ℝ) ≤ s * Real.exp (-19.2 *
      s0) by positivity]
  have hmark_tot : ((F_D \ F₀) ∪ S₂).card ≤ M_mark := by
    have hsub : F_D \ F₀ ⊆ (F_lab \ F₀) ∪ (F_D \ F_lab) := fun x hx => by
      obtain ⟨hD, hzero⟩ := Finset.mem_sdiff.mp hx
      by_cases hl : x ∈ F_lab
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hl, hzero⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hD, hl⟩)
    have hleft : (((F_D \ F₀) ∪ S₂).card : ℝ) ≤
        ((F_lab \ F₀).card : ℝ) + ((F_D \ F_lab).card : ℝ) + (S₂.card : ℝ) := by
      have ha := Finset.card_union_le (F_D \ F₀) S₂
      have hb := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have : ((F_D \ F₀) ∪ S₂).card ≤
          (F_lab \ F₀).card + (F_D \ F_lab).card + S₂.card := by omega
      exact_mod_cast this
    have hle : (((F_D \ F₀) ∪ S₂).card : ℝ) ≤ (M_mark : ℝ) := by
      linarith only [hleft, hFlab_bud, hFD_mark, hS2_mark, Nat.cast_nonneg (α := ℝ) M_mark]
    exact_mod_cast hle
  let X2h := X₂.filter fun x => u₂ x ∈ W₂_high
  let X_dup := X2h.filter fun x => ∃ x' ∈ X2h, x' ≠ x ∧ v₂ x' = v₂ x
  let X_uniq := X2h \ X_dup
  have huniq_le : X_uniq.card ≤ V'_raw.card := by
    have hinj : Set.InjOn v₂ (X_uniq : Set G) := by
      intro x₁ hfst x₂ hsnd heq
      by_contra hne
      exact (Finset.mem_sdiff.mp hfst).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hfst).1, x₂, (Finset.mem_sdiff.mp hsnd).1, Ne.symm hne,
          heq.symm⟩)
    have him : X_uniq.image v₂ ⊆ V'_raw := fun v hv => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact (hx2 x (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1).1
    calc X_uniq.card = (X_uniq.image v₂).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ V'_raw.card := Finset.card_le_card him
  have hdup_le : (X_dup.card : ℝ) ≤ θ * (R_S.card : ℝ) := by
    have hsub : X_dup ⊆ R_S.filter fun x => ∃ y ∈ R_S, y ≠ x ∧
        x - y ∈ ballOn (F₀ ∪ ((F_D \ F₀) ∪ S₂)) (M_rad * r₀) := by
      intro x hx
      obtain ⟨hx2h, x', hx'2h, hne', hv_eq⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxX2, hxu⟩ := Finset.mem_filter.mp hx2h
      obtain ⟨hx'X2, hx'u⟩ := Finset.mem_filter.mp hx'2h
      obtain ⟨s₁, hs₁, e₁, he₁, hu₁_eq⟩ := Finset.mem_add.mp (hS2cov hxu)
      obtain ⟨s₂, hs₂, e₂, he₂, hu₂_eq⟩ := Finset.mem_add.mp (hS2cov hx'u)
      have hFD_in : F_D ⊆ F₀ ∪ ((F_D \ F₀) ∪ S₂) := fun a ha => by
        by_cases hzero : a ∈ F₀
        · exact Finset.mem_union_left _ hzero
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, hzero⟩))
      have hS2_in : S₂ ⊆ F₀ ∪ ((F_D \ F₀) ∪ S₂) :=
        Finset.subset_union_right.trans Finset.subset_union_right
      have hb1 := sub_mem_ballOn (ballOn_mono hFlabD hr_labD (hx2 x hxX2).2)
        (ballOn_mono hFlabD hr_labD (hx2 x' hx'X2).2)
      have hb2 := sub_mem_ballOn he₁ he₂
      have hb3 :=
          sub_mem_ballOn (mem_ballOn_one (hS2_in hs₁)) (mem_ballOn_one (hS2_in hs₂))
      have hcomb := add_mem_ballOn
        (ballOn_mono hFD_in le_rfl (add_mem_ballOn hb1 hb2)) hb3
      have halg : (x - (u₂ x + v₂ x) - (x' - (u₂ x' + v₂ x')) + (e₁ - e₂)) +
          (s₁ - s₂) = x - x' := by
        rw [← hu₁_eq, ← hu₂_eq, hv_eq]; abel
      rw [halg] at hcomb
      exact Finset.mem_filter.mpr ⟨hX₂_sub hxX2, x', hX₂_sub hx'X2, hne',
        ballOn_mono Subset.rfl (by omega) hcomb⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : (X_dup.card : ℝ) ≤ _).trans
      (hPack ((F_D \ F₀) ∪ S₂) hmark_tot)
  have hsplit : (X2h.card : ℝ) = (X_dup.card : ℝ) + (X_uniq.card : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)] : X2h.card =
        X_dup.card + X_uniq.card)
  have hX2h_ub : (X2h.card : ℝ) ≤
      Real.exp (-2 * s0) * (R_S.card : ℝ) + s ^ (1.0000001 : ℝ) := by
    have huniqR : (X_uniq.card : ℝ) ≤ (V'_raw.card : ℝ) := by exact_mod_cast huniq_le
    have hθR : θ * (R_S.card : ℝ) ≤ Real.exp (-2 * s0) * (R_S.card : ℝ) :=
      mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _)
    linarith only [hsplit, hdup_le, huniqR, hV'_le, hθR]
  have hRS_lb_rpow : s ^ (1.999999 : ℝ) ≤ (R_S.card : ℝ) := by
    have hs0_le : 1002 * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s :=
      mul_s0_le_tiny_logs hlogs25 (by norm_num)
    have hleft : s ^ (1.999999 : ℝ) ≤ s ^ (2 : ℝ) * Real.exp (-1002 * s0) := by
      rw [Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos hs0, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by norm_num at hs0_le hlogs25; linarith only [hs0_le, hlogs25])
    exact hleft.trans hRS_ge
  have hV'_tiny : s ^ (1.0000001 : ℝ) ≤ Real.exp (-2 * s0) * (R_S.card : ℝ) := by
    have h2s : 2 * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s :=
      mul_s0_le_tiny_logs hlogs25 (by norm_num)
    have hleft : s ^ (1.0000001 : ℝ) ≤ Real.exp (-2 * s0) * s ^ (1.999999 : ℝ) := by
      rw [Real.rpow_def_of_pos hs0, Real.rpow_def_of_pos hs0, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by norm_num at h2s hlogs25; linarith only [h2s, hlogs25])
    exact hleft.trans (mul_le_mul_of_nonneg_left hRS_lb_rpow (Real.exp_pos _).le)
  have h2exp_lt : 2 * Real.exp (-2 * s0) < c_P / (256 * (Real.log s) ^ 2) := by
    have hconst_lt : (2 : ℝ) < Real.exp (1.5 * s0) := by
      have := Real.add_one_le_exp (1.5 * s0); linarith only [this, hs0_ge]
    have hmul : 2 * (256 * (Real.log s) ^ 2 / c_P) < Real.exp (2 * s0) := by
      calc 2 * (256 * (Real.log s) ^ 2 / c_P)
          < Real.exp (1.5 * s0) * (256 * (Real.log s) ^ 2 / c_P) :=
            mul_lt_mul_of_pos_right hconst_lt (by positivity)
        _ ≤ Real.exp (1.5 * s0) * Real.exp (0.5 * s0) :=
            mul_le_mul_of_nonneg_left h256_exp (Real.exp_pos _).le
        _ = Real.exp (2 * s0) := by rw [← Real.exp_add]; ring_nf
    have hpos_e : 0 < Real.exp (2 * s0) := Real.exp_pos _
    have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
    have hlt :=
        mul_lt_mul_of_pos_right hmul (by positivity : 0 < c_P / (256 * (Real.log s) ^ 2) *
        Real.exp (-2 * s0))
    have hlhs : 2 * (256 * (Real.log s) ^ 2 / c_P) *
        (c_P / (256 * (Real.log s) ^ 2) * Real.exp (-2 * s0)) =
        2 * Real.exp (-2 * s0) := by field_simp [hcP.ne', hlogs_pos.ne']
    have hrhs : Real.exp (2 * s0) * (c_P / (256 * (Real.log s) ^ 2) * Real.exp (-2 * s0)) =
        c_P / (256 * (Real.log s) ^ 2) := by
      rw [mul_left_comm, ← Real.exp_add]; simp
    linarith only [hlt, hlhs, hrhs]
  have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
  have hlt_R := mul_lt_mul_of_pos_right h2exp_lt hRSpos
  linarith only [hX2h_ge, hX2h_ub, hV'_tiny, hlt_R]

/-- Sub-branch 2c contradiction: on `E'₁₂ ⊆ W₁_low ×ˢ W₂_low` (`|E'₁₂| ≥ (1/2)
|E₁₂|`),
`greedy_k_tuple_extract` discards `≤ (1/2) |E'₁₂|` edges and contradicts
`two_ary_stationary_contradiction 1.01 1.01`. -/
lemma low_pair_contradiction {R_S W₁ W₂ W₁_low W₂_low F_lab F_D : Finset G}
    {E'₁₂ : Finset (G × G)} {r_lab r_D K K₀ M₁ M₂ : ℕ} {s c_P : ℝ}
    (hs0 : 0 < s) (hs1 : 1 < s) (hcP : 0 < c_P)
    (hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s)
    (hK₀_le : K₀ ≤ K) (hK_rpow : s ^ (0.999999 : ℝ) ≤ (K : ℝ))
    (hW₁_ne : W₁.Nonempty) (hW₂_ne : W₂.Nonempty)
    (hW₁_le : (W₁.card : ℝ) ≤ s ^ (1.0000001 : ℝ))
    (hW₂_le : (W₂.card : ℝ) ≤ s ^ (1.0000001 : ℝ))
    (hRS_le : (R_S.card : ℝ) ≤ s ^ (2 : ℝ))
    (hFlabD : F_lab ⊆ F_D) (hr3D : 3 * r_lab ≤ r_D)
    (hW1l_sub : W₁_low ⊆ W₁) (hW2l_sub : W₂_low ⊆ W₂)
    (hE'sub : E'₁₂ ⊆ W₁_low ×ˢ W₂_low)
    (hE'cov : ∀ e ∈ E'₁₂, ∃ z ∈ R_S, e.1 + e.2 - z ∈ ballOn F_lab (3 * r_lab))
    (hnb1 : ∀ w₁ ∈ W₁_low, (W₁_low.filter fun u =>
      u - w₁ ∈ ballOn F_D r_D).card ≤ M₁)
    (hnb2 : ∀ w₂ ∈ W₂_low, (W₂_low.filter fun v =>
      v - w₂ ∈ ballOn F_D (3 * r_D)).card ≤ M₂)
    (hM1_le : (M₁ : ℝ) ≤
      (W₁.card : ℝ) / (s * Real.exp (20.3 * (Real.log s) ^ ((3 : ℝ) / 5))))
    (hM2_le : (M₂ : ℝ) ≤
      (W₂.card : ℝ) / (s * Real.exp (-19.7 * (Real.log s) ^ ((3 : ℝ) / 5))))
    (hE'_ge : (c_P / (128 * (Real.log s) ^ 2)) * ((W₁.card : ℝ) * (W₂.card : ℝ)) ≤
      (E'₁₂.card : ℝ))
    (hk_exp : 256 * ((tree2K 1.01 1.01 : ℝ) * (Real.log s) ^ 2) / c_P ≤
      Real.exp (0.6 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (h256_rpow : 256 * (Real.log s) ^ 2 / c_P ≤ s ^ (0.999999 * tree2Eps 1.01 1.01))
    (hFD_cap : ∀ n₁p n₂p n₁m n₂m : ℕ, n₁p + n₂p + n₁m + n₂m ≤
      4 * 2 ^ tree2Height 1.01 1.01 →
      ∀ z ∈ W₁ - W₁,
        HasTwoAlphabetWitness W₁ W₂ K
          (ballOn F_lab (4 * 2 ^ tree2Height 1.01 1.01 * (6 * r_lab)))
          (tree2C0 1.01 1.01) n₁p n₂p n₁m n₂m z → z ∈ ballOn F_D r_D)
    (h2ary : ∀ {W₁' W₂' F₀' F_D' : Finset G} {r₀' r_D' K' : ℕ} {E'' : Finset (G × G)},
      K₀ ≤ K' → W₁'.Nonempty → W₂'.Nonempty → E''.Nonempty →
        E'' ⊆ W₁' ×ˢ W₂' →
      (W₁'.card : ℝ) ≤ (K' : ℝ) ^ ((1.01 : ℝ) + 0.01) →
      (W₂'.card : ℝ) ≤ (K' : ℝ) ^ ((1.01 : ℝ) + 0.01) →
      (K' : ℝ) ^ (-tree2Eps 1.01 1.01) ≤
        (E''.card : ℝ) / ((W₁'.card : ℝ) * (W₂'.card : ℝ)) →
      (∀ n₁p n₂p n₁m n₂m : ℕ, n₁p + n₂p + n₁m + n₂m ≤
        4 * 2 ^ tree2Height 1.01 1.01 →
        ∀ z ∈ W₁' - W₁',
          HasTwoAlphabetWitness W₁' W₂' K'
            (ballOn F₀' (4 * 2 ^ tree2Height 1.01 1.01 * r₀'))
            (tree2C0 1.01 1.01) n₁p n₂p n₁m n₂m z → z ∈ ballOn F_D' r_D') →
      ∀ (perm : Fin (tree2K 1.01 1.01) → Equiv.Perm ↥E''),
        (∀ (i : Fin (tree2K 1.01 1.01)) (e : ↥E''),
          (e.val.1 + e.val.2) - ((perm i e).val.1 + (perm i e).val.2) ∈
            ballOn F₀' r₀') →
        (∀ i j : Fin (tree2K 1.01 1.01), i ≠ j → ∀ e : ↥E'',
          (perm i e).val.1 - (perm j e).val.1 ∉ ballOn F_D' r_D') → False) :
    False := by
  classical
  let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  let k2 : ℕ := tree2K 1.01 1.01
  change (M₁ : ℝ) ≤ (W₁.card : ℝ) / (s * Real.exp (20.3 * s0)) at hM1_le
  change (M₂ : ℝ) ≤ (W₂.card : ℝ) / (s * Real.exp (-19.7 * s0)) at hM2_le
  change 256 * ((k2 : ℝ) * (Real.log s) ^ 2) / c_P ≤ Real.exp (0.6 * s0) at hk_exp
  have hk2_1 : 1 ≤ k2 := le_trans (by decide) (tree2K_ge_two 1.01 1.01)
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hW₁pos : (0 : ℝ) < (W₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁_ne)
  have hW₂pos : (0 : ℝ) < (W₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₂_ne)
  obtain ⟨E'', perm, hE''sub, hE''loss, hπerr, hπsep⟩ :=
    greedy_k_tuple_extract (k := k2) (M₁ := M₁) (M₂ := M₂) hk2_1 hE'sub
      (ballOn_mono hFlabD hr3D) hE'cov hnb1 hnb2
  have hdisc_le : (((k2 - 1) * M₁ * M₂ * R_S.card : ℕ) : ℝ) ≤
      (c_P / (256 * (Real.log s) ^ 2)) * ((W₁.card : ℝ) * (W₂.card : ℝ)) := by
    have hk_sub : ((k2 - 1 : ℕ) : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast Nat.sub_le k2 1
    have hse1 : 0 < s * Real.exp (20.3 * s0) := by positivity
    have hse2 : 0 < s * Real.exp (-19.7 * s0) := by positivity
    have hprod_den : (s * Real.exp (20.3 * s0)) * (s * Real.exp (-19.7 * s0)) =
        s ^ (2 : ℝ) * Real.exp (0.6 * s0) := by
      have hs2 : s * s = s ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      calc _ = (s * s) * (Real.exp (20.3 * s0) * Real.exp (-19.7 * s0)) := by ring
        _ = s ^ (2 : ℝ) * Real.exp (0.6 * s0) := by rw [hs2, ← Real.exp_add]; ring_nf
    have hstep1 : (((k2 - 1) * M₁ * M₂ * R_S.card : ℕ) : ℝ) ≤
        (k2 : ℝ) * Real.exp (-0.6 * s0) * ((W₁.card : ℝ) * (W₂.card : ℝ)) := by
      push_cast
      calc ((k2 - 1 : ℕ) : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * (R_S.card : ℝ)
          ≤ (k2 : ℝ) * ((W₁.card : ℝ) / (s * Real.exp (20.3 * s0))) *
              ((W₂.card : ℝ) / (s * Real.exp (-19.7 * s0))) * s ^ (2 : ℝ) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul hk_sub hM1_le (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              hM2_le (Nat.cast_nonneg _) (by positivity)) hRS_le (Nat.cast_nonneg _) (by positivity)
        _ = (k2 : ℝ) * (s ^ (2 : ℝ) / (s ^ (2 : ℝ) * Real.exp (0.6 * s0))) *
              ((W₁.card : ℝ) * (W₂.card : ℝ)) := by
            rw [← hprod_den]; field_simp [hse1.ne', hse2.ne']
        _ = (k2 : ℝ) * Real.exp (-0.6 * s0) * ((W₁.card : ℝ) * (W₂.card : ℝ)) := by
            rw [show (-0.6 : ℝ) * s0 = -(0.6 * s0) by ring, Real.exp_neg]
            field_simp [(Real.rpow_pos_of_pos hs0 _).ne', (Real.exp_pos _).ne']
    have hstep2 : (k2 : ℝ) * Real.exp (-0.6 * s0) ≤ c_P / (256 * (Real.log s) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right hk_exp
        (by positivity : 0 ≤ (c_P / (256 * (Real.log s) ^ 2)) * Real.exp (-0.6 * s0))
      have hlhs : 256 * ((k2 : ℝ) * (Real.log s) ^ 2) / c_P *
          (c_P / (256 * (Real.log s) ^ 2) * Real.exp (-0.6 * s0)) =
          (k2 : ℝ) * Real.exp (-0.6 * s0) := by
        field_simp [hcP.ne', hlogs_pos.ne']
      have hrhs : Real.exp (0.6 * s0) *
          (c_P / (256 * (Real.log s) ^ 2) * Real.exp (-0.6 * s0)) =
          c_P / (256 * (Real.log s) ^ 2) := by
        rw [mul_left_comm, ← Real.exp_add]; simp
      dsimp only [k2] at hlhs hm ⊢; linarith only [hm, hlhs, hrhs]
    exact hstep1.trans (mul_le_mul_of_nonneg_right hstep2 (by positivity))
  have hE''_ge : (c_P / (256 * (Real.log s) ^ 2)) * ((W₁.card : ℝ) * (W₂.card : ℝ)) ≤
      (E''.card : ℝ) := by
    have hlossR : (E'₁₂.card : ℝ) ≤
        (E''.card : ℝ) + (((k2 - 1) * M₁ * M₂ * R_S.card : ℕ) : ℝ) := by
      exact_mod_cast hE''loss
    have hre : (c_P / (128 * (Real.log s) ^ 2)) * ((W₁.card : ℝ) * (W₂.card : ℝ)) =
        2 * ((c_P / (256 * (Real.log s) ^ 2)) * ((W₁.card : ℝ) * (W₂.card : ℝ))) := by ring
    linarith only [hE'_ge, hlossR, hdisc_le, hre]
  have hE''_ne : E''.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (E''.card : ℝ) := lt_of_lt_of_le (by positivity) hE''_ge
    exact_mod_cast this)
  have hE''_subW : E'' ⊆ W₁ ×ˢ W₂ :=
    hE''sub.trans (hE'sub.trans (Finset.product_subset_product hW1l_sub hW2l_sub))
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_rpow
  have hK_pow_W : s ^ (1.0000001 : ℝ) ≤ (K : ℝ) ^ ((1.01 : ℝ) + 0.01) := by
    calc s ^ (1.0000001 : ℝ) ≤ s ^ (0.999999 * ((1.01 : ℝ) + 0.01)) :=
          Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      _ = (s ^ (0.999999 : ℝ)) ^ ((1.01 : ℝ) + 0.01) := Real.rpow_mul hs0.le _ _
      _ ≤ (K : ℝ) ^ ((1.01 : ℝ) + 0.01) :=
          Real.rpow_le_rpow (by positivity) hK_rpow (by norm_num)
  have hρ_ge : (K : ℝ) ^ (-tree2Eps 1.01 1.01) ≤
      (E''.card : ℝ) / ((W₁.card : ℝ) * (W₂.card : ℝ)) := by
    have hε_pos : 0 < tree2Eps 1.01 1.01 := tree2Eps_pos 1.01 1.01
    have hK_eps : s ^ (0.999999 * tree2Eps 1.01 1.01) ≤ (K : ℝ) ^ tree2Eps 1.01 1.01 := by
      rw [Real.rpow_mul hs0.le]
      exact Real.rpow_le_rpow (by positivity) hK_rpow hε_pos.le
    have hinv : (K : ℝ) ^ (-tree2Eps 1.01 1.01) ≤ c_P / (256 * (Real.log s) ^ 2) := by
      rw [Real.rpow_neg hKpos.le]
      have hleft :=
          (inv_le_inv₀ (Real.rpow_pos_of_pos hKpos _) (by positivity)).mpr
          (h256_rpow.trans hK_eps)
      simpa [inv_div] using hleft
    exact hinv.trans ((le_div_iff₀ (mul_pos hW₁pos hW₂pos)).mpr hE''_ge)
  exact h2ary hK₀_le hW₁_ne hW₂_ne hE''_ne hE''_subW (hW₁_le.trans hK_pow_W)
    (hW₂_le.trans hK_pow_W)
    hρ_ge hFD_cap perm
    (fun i e => by simpa [show 2 * (3 * r_lab) = 6 * r_lab by omega] using hπerr i e) hπsep

/-- Auxiliary arithmetic bounds on the insertion ball `(F_D, r_D)` in
`external_of_sparse_pairs`. -/
lemma external_insertion_bounds {W₁ W₂ F_lab F_D : Finset G}
    {r_lab r_D K M_mark R_max : ℕ} {s C0_2 C_ins C_big ε2 : ℝ}
    (hs0 : 0 < s) (hs1 : 1 < s) (hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s)
    (hs0_ge : (10 ^ 15 : ℝ) ≤ (Real.log s) ^ ((3 : ℝ) / 5))
    (h1_le_se : (1 : ℝ) ≤ s * Real.exp (-20.2 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hK_le : (K : ℝ) ≤ 2 * s * Real.exp (-20.2 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hC_ins_def : C_ins =
      ((R_max + 1 : ℕ) : ℝ) ^ 4 * (64 * (3 : ℝ) ^ R_max * C0_2 * (40 * (R_max : ℝ) + 10)))
    (hC_ins_le : C_ins ≤ C_big) (hRmax_le_big : 12 * (R_max : ℝ) ≤ C_big)
    (hC0_ge1 : 1 ≤ C0_2)
    (hCbig_le_exp : C_big ≤ Real.exp (0.1 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hCbig_rpow : C_big ≤ s ^ (min (0.001 : ℝ) (ε2 / 4)))
    (hlogs_le_exp01 : (Real.log s) ^ 2 ≤ Real.exp (0.05 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hW₁_ne : W₁.Nonempty) (hW₁_leV : (W₁.card : ℝ) ≤ s ^ (1.0000001 : ℝ))
    (hW₂_leV : (W₂.card : ℝ) ≤ s ^ (1.0000001 : ℝ))
    (hFlabD : F_lab ⊆ F_D) (hrlab1 : 1 ≤ r_lab)
    (hFlab_le : (F_lab.card : ℝ) ≤ s ^ (2 : ℝ))
    (hMmark : (0.9 : ℝ) * s * Real.exp (-19.2 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (M_mark : ℝ))
    (hFD_diff : ((F_D \ F_lab).card : ℝ) ≤ ((R_max + 1 : ℕ) : ℝ) ^ 4 *
      (64 * (3 : ℝ) ^ R_max * C0_2 *
        (3 + 2 * (K : ℝ) * (R_max : ℝ) *
          Real.log (2 * (max W₁.card W₂.card : ℝ)) / Real.log 2)))
    (hrD_le : r_D ≤ F_D.card + 2 * (W₁ - W₁).card * R_max * (6 * r_lab) + 6 * r_lab) :
    ((F_D \ F_lab).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) ∧
    (r_D : ℝ) ≤ s ^ (4 : ℝ) * (r_lab : ℝ) := by
  let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  change (10 ^ 15 : ℝ) ≤ s0 at hs0_ge
  change (1 : ℝ) ≤ s * Real.exp (-20.2 * s0) at h1_le_se
  change (K : ℝ) ≤ 2 * s * Real.exp (-20.2 * s0) at hK_le
  change C_big ≤ Real.exp (0.1 * s0) at hCbig_le_exp
  change (Real.log s) ^ 2 ≤ Real.exp (0.05 * s0) at hlogs_le_exp01
  change (0.9 : ℝ) * s * Real.exp (-19.2 * s0) ≤ (M_mark : ℝ) at hMmark
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hdiff_ub : ((F_D \ F_lab).card : ℝ) ≤ C_ins * (s * Real.exp (-20.2 * s0) * Real.log s) :=
      by
    have hmaxW : (max (W₁.card : ℝ) (W₂.card : ℝ)) ≤ s ^ (2 : ℝ) := by
      have hcardW₁_le : (W₁.card : ℝ) ≤ s ^ (2 : ℝ) :=
        hW₁_leV.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
      have hcardW₂_le : (W₂.card : ℝ) ≤ s ^ (2 : ℝ) :=
        hW₂_leV.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
      exact max_le hcardW₁_le hcardW₂_le
    have hmaxW1 : (1 : ℝ) ≤ max (W₁.card : ℝ) (W₂.card : ℝ) := by
      have hcardW₁_one : 1 ≤ W₁.card := Nat.succ_le_of_lt (Finset.card_pos.mpr hW₁_ne)
      exact (by exact_mod_cast hcardW₁_one : (1 : ℝ) ≤ (W₁.card :
        ℝ)).trans (le_max_left _ _)
    have hlog_w : Real.log (2 * (max (W₁.card : ℝ) (W₂.card : ℝ))) / Real.log 2 ≤
        10 * Real.log s := by
      have hlog2 : (7 / 12 : ℝ) ≤ Real.log 2 := seven_twelfths_le_log_two
      have hle : 2 * max (W₁.card : ℝ) (W₂.card : ℝ) ≤ s ^ (3 : ℝ) := by
        have h2s : (2 : ℝ) ≤ s := by
          have := Real.add_one_le_exp (Real.log s)
          rw [Real.exp_log hs0] at this; norm_num at hlogs25; linarith
        calc 2 * max (W₁.card : ℝ) (W₂.card : ℝ) ≤ s * s ^ (2 : ℝ) :=
              mul_le_mul h2s hmaxW (by positivity) hs0.le
          _ = s ^ (1 : ℝ) * s ^ (2 : ℝ) := by rw [Real.rpow_one]
          _ = s ^ (3 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      have hlog_num : Real.log (2 * max (W₁.card : ℝ) (W₂.card : ℝ)) ≤ 3 * Real.log s :=
          by
        have := Real.log_le_log (by linarith only [hmaxW1]) hle
        rwa [Real.log_rpow hs0] at this
      rw [div_le_iff₀ (by linarith only [hlog2])]
      have hlogs_le : 3 * Real.log s ≤ 10 * Real.log s * (7 / 12) := by linarith only [hlogs_pos]
      have h_10b : 10 * Real.log s * (7 / 12) ≤ 10 * Real.log s * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
      linarith only [hlog_num, hlogs_le, h_10b]
    have hbrack : 3 + 2 * (K : ℝ) * (R_max : ℝ) *
        Real.log (2 * (max (W₁.card : ℝ) (W₂.card : ℝ))) / Real.log 2 ≤
        (40 * (R_max : ℝ) + 10) * (s * Real.exp (-20.2 * s0) * Real.log s) := by
      have hK_mul : 2 * (K : ℝ) * (R_max : ℝ) *
          Real.log (2 * (max (W₁.card : ℝ) (W₂.card : ℝ))) / Real.log 2 ≤
          40 * (R_max : ℝ) * (s * Real.exp (-20.2 * s0) * Real.log s) := by
        rw [mul_div_assoc]
        calc _ ≤ 2 * (2 * s * Real.exp (-20.2 * s0)) * (R_max : ℝ) * (10 * Real.log s) :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hK_le (by norm_num)) (Nat.cast_nonneg _)) hlog_w
                (div_nonneg (Real.log_nonneg (by linarith only [hmaxW1]))
                  (Real.log_pos (by norm_num)).le)
                (by positivity)
          _ = 40 * (R_max : ℝ) * (s * Real.exp (-20.2 * s0) * Real.log s) := by ring
      have hlog1 : (1 : ℝ) ≤ Real.log s := by norm_num at hlogs25; linarith
      have hs_one : (1 : ℝ) ≤ s * Real.exp (-20.2 * s0) * Real.log s := by
          nlinarith only [h1_le_se, hlog1]
      nlinarith only [hK_mul, hs_one]
    have hFD' : ((F_D \ F_lab).card : ℝ) ≤ ((R_max + 1 : ℕ) : ℝ) ^ 4 *
        (64 * (3 : ℝ) ^ R_max * C0_2 *
          (3 + 2 * (K : ℝ) * (R_max : ℝ) *
            Real.log (2 * (max (W₁.card : ℝ) (W₂.card : ℝ))) / Real.log 2)) := by
      simpa [Nat.cast_max] using hFD_diff
    refine hFD'.trans ?_
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbrack (by positivity : 0 ≤ 64 * (3 : ℝ) ^ R_max * C0_2))
      (by positivity : 0 ≤ ((R_max + 1 : ℕ) : ℝ) ^ 4)
    have heq : ((R_max + 1 : ℕ) : ℝ) ^ 4 * (64 * (3 : ℝ) ^ R_max * C0_2 *
        ((40 * (R_max : ℝ) + 10) * (s * Real.exp (-20.2 * s0) * Real.log s))) =
        C_ins * (s * Real.exp (-20.2 * s0) * Real.log s) := by rw [hC_ins_def]; ring
    linarith only [hmul, heq]
  refine ⟨?_, ?_⟩
  · have hC_log : C_ins * Real.log s ≤ (1 / 5 : ℝ) * Real.exp s0 := by
      have hlog_le : Real.log s ≤ Real.exp (0.05 * s0) := by
        have hlogs_le' : Real.log s ≤ (Real.log s) ^ 2 := by
          have : (1 : ℝ) ≤ Real.log s := by norm_num at hlogs25; linarith
          nlinarith only [this]
        exact hlogs_le'.trans hlogs_le_exp01
      have hconst_le' : (5 : ℝ) ≤ Real.exp (0.85 * s0) := by
        have := Real.add_one_le_exp (0.85 * s0); linarith only [this, hs0_ge]
      calc C_ins * Real.log s ≤ Real.exp (0.1 * s0) * Real.exp (0.05 * s0) :=
            mul_le_mul (hC_ins_le.trans hCbig_le_exp) hlog_le hlogs_pos.le (Real.exp_pos _).le
        _ = Real.exp (0.15 * s0) := by rw [← Real.exp_add]; ring_nf
        _ ≤ (1 / 5 : ℝ) * Real.exp (0.85 * s0) * Real.exp (0.15 * s0) := by
            have : (1 : ℝ) ≤ (1 / 5 : ℝ) * Real.exp (0.85 * s0) := by
              linarith only [hconst_le']
            nlinarith only [this, Real.exp_pos (0.15 * s0)]
        _ = (1 / 5 : ℝ) * Real.exp s0 := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    have hfinal : C_ins * (s * Real.exp (-20.2 * s0) * Real.log s) ≤
        (1 / 5 : ℝ) * s * Real.exp (-19.2 * s0) := by
      calc C_ins * (s * Real.exp (-20.2 * s0) * Real.log s)
          = (C_ins * Real.log s) * (s * Real.exp (-20.2 * s0)) := by ring
        _ ≤ ((1 / 5 : ℝ) * Real.exp s0) * (s * Real.exp (-20.2 * s0)) :=
            mul_le_mul_of_nonneg_right hC_log (by positivity)
        _ = (1 / 5 : ℝ) * s * (Real.exp s0 * Real.exp (-20.2 * s0)) := by ring
        _ = (1 / 5 : ℝ) * s * Real.exp (-19.2 * s0) := by rw [← Real.exp_add]; ring_nf
    linarith only [hdiff_ub, hfinal, hMmark, show (0 : ℝ) ≤
      s * Real.exp (-19.2 * s0) by positivity]
  · have hFD_card : (F_D.card : ℝ) ≤ 2 * s ^ (2 : ℝ) := by
      have hcardF_eq : (F_D.card : ℝ) = (F_lab.card : ℝ) + ((F_D \ F_lab).card : ℝ) := by
        exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hFlabD] : F_D.card = F_lab.card + (F_D \ F_lab).card)
      have hC_le : C_ins ≤ s ^ (0.001 : ℝ) :=
        hC_ins_le.trans
          (hCbig_rpow.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (min_le_left _ _)))
      have hlog_le : Real.log s ≤ s ^ (0.001 : ℝ) :=
          logs_le_rpow_of_large hs0 hlogs25 (by norm_num)
      have hexp1 : Real.exp (-20.2 * s0) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith only [hs0_ge])
      have hdiff_s2 : ((F_D \ F_lab).card : ℝ) ≤ s ^ (2 : ℝ) := by
        calc ((F_D \ F_lab).card : ℝ) ≤ C_ins * (s * Real.exp (-20.2 * s0) * Real.log s) :=
            hdiff_ub
          _ ≤ s ^ (0.001 : ℝ) * (s * 1 * s ^ (0.001 : ℝ)) :=
              mul_le_mul hC_le (mul_le_mul (mul_le_mul_of_nonneg_left hexp1 hs0.le) hlog_le
                hlogs_pos.le (by positivity)) (by positivity) (by positivity)
          _ = s ^ (0.001 : ℝ) * s ^ (1 : ℝ) * s ^ (0.001 : ℝ) := by
              rw [mul_one, Real.rpow_one]; ring
          _ = s ^ (1.002 : ℝ) := by rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
          _ ≤ s ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      linarith only [hcardF_eq, hFlab_le, hdiff_s2]
    have hW1diff : ((W₁ - W₁).card : ℝ) ≤ s ^ (2.1 : ℝ) := by
      have hcardW₁_le : ((W₁ - W₁).card : ℝ) ≤ (W₁.card : ℝ) * (W₁.card : ℝ) := by
        exact_mod_cast Finset.card_sub_le
      calc ((W₁ - W₁).card : ℝ) ≤ s ^ (1.0000001 : ℝ) * s ^ (1.0000001 : ℝ) :=
            hcardW₁_le.trans (mul_le_mul hW₁_leV hW₁_leV (Nat.cast_nonneg _) (by positivity))
        _ = s ^ (2.0000002 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ (2.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
    have hRmax_le : 12 * (R_max : ℝ) ≤ s ^ (0.001 : ℝ) :=
      hRmax_le_big.trans
        (hCbig_rpow.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (min_le_left _ _)))
    have hrlab1R : (1 : ℝ) ≤ (r_lab : ℝ) := by exact_mod_cast hrlab1
    have hrDR : (r_D : ℝ) ≤
        (F_D.card : ℝ) + 12 * (R_max : ℝ) * ((W₁ - W₁).card : ℝ) * (r_lab : ℝ) +
        6 * (r_lab : ℝ) := by
      have hcast : (r_D : ℝ) ≤ (F_D.card : ℝ) +
          2 * ((W₁ - W₁).card : ℝ) * (R_max : ℝ) * (6 * (r_lab : ℝ)) +
            6 * (r_lab : ℝ) := by
        exact_mod_cast hrD_le
      linarith only [hcast]
    have hterm1 : (F_D.card : ℝ) ≤ (1 / 3 : ℝ) * s ^ (4 : ℝ) * (r_lab : ℝ) := by
      have hconst_le'' : (6 : ℝ) ≤ s ^ (2 : ℝ) :=
        (by norm_num : (6 : ℝ) ≤
          100).trans ((by norm_num at hlogs25; linarith : (100 : ℝ) ≤ Real.log s).trans
          (logs_le_rpow_of_large hs0 hlogs25 (by norm_num)))
      have hm : 2 * s ^ (2 : ℝ) ≤ (1 / 3 : ℝ) * s ^ (4 : ℝ) := by
        have : 6 * s ^ (2 : ℝ) ≤ s ^ (2 : ℝ) * s ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_right hconst_le'' (by positivity)
        rw [← Real.rpow_add hs0, show (2 : ℝ) + 2 = 4 by norm_num] at this; linarith only [this]
      exact hFD_card.trans (hm.trans (le_mul_of_one_le_right (by positivity) hrlab1R))
    have hterm2 : 12 * (R_max : ℝ) * ((W₁ - W₁).card : ℝ) * (r_lab : ℝ) ≤
        (1 / 3 : ℝ) * s ^ (4 : ℝ) * (r_lab : ℝ) := by
      have hconst_leBound : (3 : ℝ) ≤ s ^ (1 : ℝ) :=
        (by norm_num : (3 : ℝ) ≤
          100).trans ((by norm_num at hlogs25; linarith : (100 : ℝ) ≤ Real.log s).trans
          (logs_le_rpow_of_large hs0 hlogs25 (by norm_num)))
      have hm : 3 * (12 * (R_max : ℝ) * ((W₁ - W₁).card : ℝ)) ≤ s ^ (4 : ℝ) := by
        calc _ ≤ s ^ (1 : ℝ) * (s ^ (0.001 : ℝ) * s ^ (2.1 : ℝ)) :=
              mul_le_mul hconst_leBound (mul_le_mul hRmax_le hW1diff (Nat.cast_nonneg
                _) (by positivity))
                (by positivity) (by positivity)
          _ = s ^ (3.101 : ℝ) := by rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
          _ ≤ s ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      have hdiv : 12 * (R_max : ℝ) * ((W₁ - W₁).card : ℝ) ≤
          (1 / 3 : ℝ) * s ^ (4 : ℝ) := by linarith only [hm]
      exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
    have hterm3 : 6 * (r_lab : ℝ) ≤ (1 / 3 : ℝ) * s ^ (4 : ℝ) * (r_lab : ℝ) := by
      have hconst_le : (18 : ℝ) ≤ s ^ (4 : ℝ) :=
        (by norm_num : (18 : ℝ) ≤
          100).trans ((by norm_num at hlogs25; linarith : (100 : ℝ) ≤ Real.log s).trans
          (logs_le_rpow_of_large hs0 hlogs25 (by norm_num)))
      have : (6 : ℝ) ≤ (1 / 3 : ℝ) * s ^ (4 : ℝ) := by linarith only [hconst_le]
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    linarith only [hrDR, hterm1, hterm2, hterm3]

end

end TripleSums
