/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.LightFibres

/-!
We capture on the right side of a split and exclude the possibility that all the relevant
fibres are light. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Finishing step for `light_right_contradiction` after insertion capture yields `(F', B)`. -/
private lemma cover_light_right
    {R_S R_iso letters S₁ F₀ F_A B : Finset G} {r₀ r_A M_mark M_rad : ℕ}
    {W_iso F' : Finset (G × G × G)} {c_W θ s : ℝ}
    (hs2 : 2 ≤ s) (hlogs1000 : 1000 ≤ Real.log s)
    (hr0 : 1 ≤ r₀) (hr0A : r₀ ≤ r_A)
    (h100_005 : (100 : ℝ) ≤ s ^ (0.005 : ℝ))
    (hRne : R_S.Nonempty) (hRiso_sub : R_iso ⊆ R_S)
    (hR_le : (R_S.card : ℝ) ≤ s ^ (2 : ℝ))
    (hV_le : (letters.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hS₁_le : (S₁.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hFA_le : (F_A.card : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ))
    (hPack : PackingHalted R_S F₀ r₀ M_mark M_rad θ)
    (hFA_bud : ((F_A \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ))
    (hMmark : s ^ (0.985 : ℝ) ≤ (M_mark : ℝ))
    (hMrad : Real.exp ((Real.log s) ^ 2 / 10) * (r_A : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ))
    (hW_iso : ∀ ω ∈ W_iso, ω.1 ∈ R_iso ∧ ω.2.1 ∈ R_iso ∧ ω.2.2 ∈ R_iso)
    (hW_card_le : (W_iso.card : ℝ) ≤ (R_S.card : ℝ) ^ 3)
    (hF'sub : F' ⊆ W_iso) (hF'_ge : (c_W / 96) * (R_S.card : ℝ) ^ 3 ≤ (F'.card : ℝ))
    (firstLetter nextLetter nextPoint lastPoint leftValue : G × G × G → G)
    (hmem : ∀ ω ∈ W_iso, firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧
      lastPoint ω ∈ R_S ∧
      leftValue ω ∈ S₁)
    (hsumW : ∀ ω ∈
      W_iso, (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω +
        nextPoint ω + lastPoint ω) ∈
      ballOn F_A (2 * r_A))
    (hB_le : (B.card : ℝ) ≤ s ^ (0.91 : ℝ))
    (hBcov : ∀ ω ∈ F', nextPoint ω - leftValue ω ∈ ballOn B B.card +
      ballOn (ballOn F_A (5 * r_A)) (2 * (F'.image fun ω => nextPoint ω - leftValue ω).card))
    (hfin3 : ∀ {S_c F_c : Finset G} {r_c M_m M_r : ℕ} {W_c : Finset (G × G × G)},
      1 ≤ r_c → (F_c.card : ℝ) ≤ s ^ (2 : ℝ) →
      PackingHalted R_S F_c r_c M_m M_r θ →
      s ^ (0.98 : ℝ) ≤ (M_m : ℝ) →
      Real.exp ((Real.log s) ^ 2 / 50) ≤ (M_r : ℝ) →
      W_c ⊆ R_S ×ˢ (R_S ×ˢ R_S) →
      (c_W / 96) * (R_S.card : ℝ) ^ 3 ≤ (W_c.card : ℝ) →
      (S_c.card : ℝ) ≤ s ^ (5.5 : ℝ) →
      ¬ (∀ t ∈ W_c, ∃ z ∈ S_c, t.1 + t.2.1 + t.2.2 - z ∈ ballOn F_c r_c)) :
    False := by
  classical
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hrA : 1 ≤ r_A := hr0.trans hr0A
  have hRpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  let D := F'.image fun ω => nextPoint ω - leftValue ω
  have hD_le : (D.card : ℝ) ≤ s ^ (6 : ℝ) := by
    have hcardD_le : (D.card : ℝ) ≤ (W_iso.card : ℝ) := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_le_card hF'sub)
    have hcardR_le : (R_S.card : ℝ) ^ 3 ≤ s ^ (6 : ℝ) := by
      calc (R_S.card : ℝ) ^ 3 ≤ (s ^ (2 : ℝ)) ^ 3 := pow_le_pow_left₀ hRpos.le hR_le 3
        _ = s ^ (6 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
    exact hcardD_le.trans (hW_card_le.trans hcardR_le)
  have hconst : ((4 * 5 + 1 : ℕ) : ℝ) * s ^ (6 : ℝ) ≤ s ^ (7 : ℝ) := by
    have hprod_le : ((4 * 5 + 1 : ℕ) : ℝ) ≤ s ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have hexp_le : Real.exp 1000 ≤ s := by
        have := Real.exp_le_exp.mpr hlogs1000; rwa [Real.exp_log hs0] at this
      have hbound := Real.add_one_le_exp (1000 : ℝ); push_cast; linarith only [hexp_le, hbound]
    calc ((4 * 5 + 1 : ℕ) : ℝ) * s ^ (6 : ℝ) ≤ s ^ (1 : ℝ) * s ^ (6 : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = s ^ (7 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
  obtain ⟨F_B, r_B, hFAB, hrAB, hFB_diff, hrB_le, hDball⟩ :=
    absorb_capture_rpow hs1 hrA (by decide : 1 ≤ 5) hB_le hD_le (by norm_num) (by norm_num)
      hconst (fun d hd => by
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd
        exact hBcov ω hω)
  let r_out := r_B + 2 * r_A
  have hFB_card : (F_B.card : ℝ) ≤ s ^ (2 : ℝ) := by
    have hcardF_eq : F_B.card = F_A.card + (F_B \ F_A).card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hFAB]
    have h1R : (F_B.card : ℝ) = (F_A.card : ℝ) + ((F_B \ F_A).card : ℝ) := by
        exact_mod_cast hcardF_eq
    have hs_le : s ^ (0.91 : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ) := by
      have hconst_le : (2 : ℝ) ≤ s ^ (1.09 : ℝ) := by
        have hle_left' : (2 : ℝ) ≤ s ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hs2
        exact hle_left'.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
      have hmul : (2 : ℝ) * s ^ (0.91 : ℝ) ≤ s ^ (2 : ℝ) := by
        calc (2 : ℝ) * s ^ (0.91 : ℝ) ≤ s ^ (1.09 : ℝ) * s ^ (0.91 : ℝ) :=
              mul_le_mul_of_nonneg_right hconst_le (by positivity)
          _ = s ^ (2 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      linarith only [hmul]
    linarith only [h1R, hFA_le, hFB_diff, hs_le]
  have hFB_F₀_le : ((F_B \ F₀).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) := by
    have hsub : F_B \ F₀ ⊆ (F_A \ F₀) ∪ (F_B \ F_A) := fun x hx => by
      obtain ⟨hB, hzero⟩ := Finset.mem_sdiff.mp hx
      by_cases hA : x ∈ F_A
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hA, hzero⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hB, hA⟩)
    have hcardF_le : ((F_B \ F₀).card : ℝ) ≤ ((F_A \ F₀).card : ℝ) +
      ((F_B \ F_A).card : ℝ) :=
        by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hs_le' : s ^ (0.91 : ℝ) ≤ (1 / 4 : ℝ) * s ^ (0.985 : ℝ) := by
      have h4s : (4 : ℝ) ≤ s ^ (0.075 : ℝ) :=
        (by norm_num : (4 : ℝ) ≤ 100).trans
          (h100_005.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
      have hmul : (4 : ℝ) * s ^ (0.91 : ℝ) ≤ s ^ (0.985 : ℝ) := by
        calc (4 : ℝ) * s ^ (0.91 : ℝ) ≤ s ^ (0.075 : ℝ) * s ^ (0.91 : ℝ) :=
              mul_le_mul_of_nonneg_right h4s (by positivity)
          _ = s ^ (0.985 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      linarith only [hmul]
    linarith only [hcardF_le, hFA_bud, hFB_diff, hs_le', hMmark]
  have hFB_F₀_nat : (F_B \ F₀).card ≤ M_mark := by
    have : ((F_B \ F₀).card : ℝ) ≤ (M_mark : ℝ) := by
      linarith only [hFB_F₀_le, (Nat.cast_nonneg M_mark : (0 : ℝ) ≤ M_mark)]
    exact_mod_cast this
  have hM_m_ge : s ^ (0.98 : ℝ) ≤ ((M_mark - (F_B \ F₀).card : ℕ) : ℝ) := by
    rw [Nat.cast_sub hFB_F₀_nat]
    have hs_leBound : (2 : ℝ) * s ^ (0.98 : ℝ) ≤ s ^ (0.985 : ℝ) := by
      have h2s : (2 : ℝ) ≤ s ^ (0.005 : ℝ) := (by norm_num : (2 : ℝ) ≤ 100).trans h100_005
      calc (2 : ℝ) * s ^ (0.98 : ℝ) ≤ s ^ (0.005 : ℝ) * s ^ (0.98 : ℝ) :=
            mul_le_mul_of_nonneg_right h2s (by positivity)
        _ = s ^ (0.985 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    linarith only [hFB_F₀_le, hMmark, hs_leBound]
  have hrout_le : (r_out : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ) := by
    have h2r : (2 : ℝ) * (r_A : ℝ) ≤ 2 * s ^ (7 : ℝ) * (r_A : ℝ) := by
      have hs_one : (1 : ℝ) ≤ s ^ (7 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
      nlinarith only [hs_one, (Nat.cast_nonneg r_A : (0 : ℝ) ≤ r_A)]
    have hs_le'' : (3 : ℝ) * s ^ (7 : ℝ) ≤ s ^ (8 : ℝ) := by
      have h3s : (3 : ℝ) ≤ s ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        have hexp_le : Real.exp 1000 ≤ s := by
          have := Real.exp_le_exp.mpr hlogs1000; rwa [Real.exp_log hs0] at this
        have hbound := Real.add_one_le_exp (1000 : ℝ); linarith only [hexp_le, hbound]
      calc (3 : ℝ) * s ^ (7 : ℝ) ≤ s ^ (1 : ℝ) * s ^ (7 : ℝ) :=
            mul_le_mul_of_nonneg_right h3s (by positivity)
        _ = s ^ (8 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    calc (r_out : ℝ) = (r_B : ℝ) + 2 * (r_A : ℝ) := by dsimp only [r_out]; push_cast; ring
      _ ≤ (3 * s ^ (7 : ℝ)) * (r_A : ℝ) := by linarith only [hrB_le, h2r]
      _ ≤ s ^ (8 : ℝ) * (r_A : ℝ) := mul_le_mul_of_nonneg_right hs_le'' (Nat.cast_nonneg _)
  let M_r : ℕ := M_rad * r₀ / r_out
  have hMr_mul : M_r * r_out ≤ M_rad * r₀ := Nat.div_mul_le_self _ _
  have hMr_ge : Real.exp ((Real.log s) ^ 2 / 50) ≤ (M_r : ℝ) := by
    have hrout_pos : (0 : ℝ) < (r_out : ℝ) := Nat.cast_pos.mpr (by dsimp only [r_out]; omega)
    have hs8_exp : (2 : ℝ) * s ^ (8 : ℝ) ≤ Real.exp (4 * (Real.log s) ^ 2 / 50) := by
      have h2s : (2 : ℝ) ≤ s ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hs2
      calc (2 : ℝ) * s ^ (8 : ℝ) ≤ s ^ (1 : ℝ) * s ^ (8 : ℝ) :=
            mul_le_mul_of_nonneg_right h2s (by positivity)
        _ = s ^ (9 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ = Real.exp (Real.log s * 9) := Real.rpow_def_of_pos hs0 _
        _ ≤ Real.exp (4 * (Real.log s) ^ 2 / 50) :=
            Real.exp_le_exp.mpr (by nlinarith only [hlogs1000])
    have hdiv_ge : 2 * Real.exp ((Real.log s) ^ 2 / 50) ≤
        ((M_rad * r₀ : ℕ) : ℝ) / (r_out : ℝ) := by
      rw [le_div_iff₀ hrout_pos]
      calc 2 * Real.exp ((Real.log s) ^ 2 / 50) * (r_out : ℝ)
          ≤ 2 * Real.exp ((Real.log s) ^ 2 / 50) * (s ^ (8 : ℝ) * (r_A : ℝ)) :=
            mul_le_mul_of_nonneg_left hrout_le (by positivity)
        _ = (Real.exp ((Real.log s) ^ 2 / 50) * (2 * s ^ (8 : ℝ))) * (r_A : ℝ) := by ring
        _ ≤ (Real.exp ((Real.log s) ^ 2 / 50) * Real.exp (4 * (Real.log s) ^ 2 / 50)) *
            (r_A : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hs8_exp (Real.exp_pos _).le) (Nat.cast_nonneg _)
        _ = Real.exp ((Real.log s) ^ 2 / 10) * (r_A : ℝ) := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ ((M_rad * r₀ : ℕ) : ℝ) := hMrad
    have hfloor : ((M_rad * r₀ : ℕ) : ℝ) / (r_out : ℝ) - 1 < (M_r : ℝ) := by
      have hrout_pos_nat : 0 < r_out := by dsimp only [r_out]; omega
      have hM_lt : (M_rad * r₀ : ℕ) < (M_r + 1) * r_out := by
        dsimp only [M_r]; rw [mul_comm (M_rad * r₀ / r_out + 1) r_out]
        exact Nat.lt_mul_div_succ (M_rad * r₀) hrout_pos_nat
      have h1R : ((M_rad * r₀ : ℕ) : ℝ) < ((M_r : ℝ) + 1) * (r_out : ℝ) := by
          exact_mod_cast hM_lt
      have hdiv := (div_lt_iff₀ hrout_pos).mpr h1R
      linarith only [hdiv]
    have hexp1 : (1 : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 50) :=
      Real.one_le_exp (by positivity)
    linarith only [hdiv_ge, hfloor, hexp1]
  have hPack_B : PackingHalted R_S F_B r_out (M_mark - (F_B \ F₀).card) M_r θ :=
    packingHalted_mono hPack
      (by omega : (F_B \ F₀).card + (M_mark - (F_B \ F₀).card) ≤ M_mark) hMr_mul le_rfl
  have hF'_sub_R : F' ⊆ R_S ×ˢ (R_S ×ˢ R_S) := fun ω hω =>
    Finset.mem_product.mpr ⟨hRiso_sub (hW_iso ω (hF'sub hω)).1,
      Finset.mem_product.mpr ⟨hRiso_sub (hW_iso ω (hF'sub hω)).2.1,
        hRiso_sub (hW_iso ω (hF'sub hω)).2.2⟩⟩
  let S_tot : Finset G := letters + letters + S₁ + R_S
  have hStot_le : (S_tot.card : ℝ) ≤ s ^ (5.5 : ℝ) := by
    have hcardS_le : S_tot.card ≤ letters.card * letters.card * S₁.card * R_S.card := by
      calc S_tot.card ≤ (letters + letters + S₁).card * R_S.card := Finset.card_add_le
        _ ≤ ((letters + letters).card * S₁.card) * R_S.card :=
            Nat.mul_le_mul_right _ Finset.card_add_le
        _ ≤ ((letters.card * letters.card) * S₁.card) * R_S.card :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Finset.card_add_le)
    have h1R : (S_tot.card : ℝ) ≤
        (letters.card : ℝ) * (letters.card : ℝ) * (S₁.card : ℝ) * (R_S.card : ℝ) := by
          exact_mod_cast hcardS_le
    calc (S_tot.card : ℝ)
        ≤ s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) * s ^ (2 : ℝ) :=
          h1R.trans (mul_le_mul
            (mul_le_mul (mul_le_mul hV_le hV_le (by positivity) (by positivity))
              hS₁_le (by positivity) (by positivity)) hR_le (by positivity) (by positivity))
      _ = s ^ (5.0003 : ℝ) := by
          rw [← Real.rpow_add hs0, ← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
      _ ≤ s ^ (5.5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
  refine hfin3 (by dsimp only [r_out]; omega) hFB_card hPack_B hM_m_ge hMr_ge
    hF'_sub_R hF'_ge hStot_le ?_
  intro ω hω
  have hωW : ω ∈ W_iso := hF'sub hω
  refine ⟨firstLetter ω + nextLetter ω + leftValue ω + lastPoint ω,
    Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add (hmem ω hωW).1 (hmem ω hωW).2.1)
      (hmem ω hωW).2.2.2) (hmem ω hωW).2.2.1, ?_⟩
  have hballOn_mem : nextPoint ω - leftValue ω ∈ ballOn F_B r_B :=
    hDball (Finset.mem_image_of_mem _ hω)
  have hcardR_le : (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
    lastPoint ω) ∈
      ballOn F_B (2 * r_A) := ballOn_mono hFAB le_rfl (hsumW ω hωW)
  have heq : ω.1 + ω.2.1 + ω.2.2 - (firstLetter ω + nextLetter ω +
    leftValue ω + lastPoint ω) =
      (nextPoint ω - leftValue ω) +
        ((ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
          lastPoint ω)) := by abel
  rw [heq]; exact add_mem_ballOn hballOn_mem hcardR_le

/-- Ratio bound helper for `light_right_contradiction`. -/
private lemma light_right_ratio
    {R_S R_iso letters V'_raw S₁ S₂ F_A : Finset G} {r_A K : ℕ}
    {W_iso W_light_B : Finset (G × G × G)} {i₁ i₂ : Fin 3} {s : ℝ}
    (hi₁_ne : i₁ ≠ i₂) (hs2 : 2 ≤ s) (h100_005 : (100 : ℝ) ≤ s ^ (0.005 : ℝ))
    (hK_ge : s ^ (0.9 : ℝ) ≤ (K : ℝ))
    (hRne : R_S.Nonempty) (hRiso_sub : R_iso ⊆ R_S)
    (hV'ne : V'_raw.Nonempty) (hS₂ne : S₂.Nonempty)
    (hR_le : (R_S.card : ℝ) ≤ s ^ (2 : ℝ))
    (hV_le : (letters.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hV'_le : (V'_raw.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hS₂_le : (S₂.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hiso : ∀ x ∈ R_iso, ∀ y ∈ R_iso, x ≠ y → x - y ∉ ballOn F_A (2 * r_A))
    (hW_iso : ∀ ω ∈ W_iso, ω.1 ∈ R_iso ∧ ω.2.1 ∈ R_iso ∧ ω.2.2 ∈ R_iso)
    (hWlight_sub : W_light_B ⊆ W_iso)
    (firstLetter nextLetter nextPoint lastPoint leftValue rightValue outputValue otherOutput :
      G × G × G → G)
    (hmem : ∀ ω ∈ W_iso, firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧
      nextPoint ω ∈ R_S ∧
      lastPoint ω ∈ R_S ∧
      leftValue ω ∈ S₁ ∧ rightValue ω ∈ S₂ ∧ outputValue ω ∈ V'_raw ∧
        otherOutput ω ∈ V'_raw)
    (hx₁ : ∀ ω ∈ W_iso, tripleCoord i₁ ω - (firstLetter ω + leftValue ω) ∈
      ballOn F_A r_A)
    (hx₂ : ∀ ω ∈ W_iso, tripleCoord i₂ ω - (nextLetter ω + rightValue ω) ∈
      ballOn F_A r_A)
    (hx₃ : ∀ ω ∈ W_iso, tripleCoord (thirdCoord i₁ i₂) ω - (outputValue ω +
      otherOutput ω) ∈
      ballOn F_A r_A)
    (hfib : ∀ a b c d : G,
      (W_iso.filter fun t =>
        firstLetter t = a ∧ nextLetter t = b ∧ nextPoint t = c ∧ lastPoint t = d).card ≤ 12)
    (hden : ∀ ω ∈ W_light_B,
      s ^ (3.93 : ℝ) ≤
        ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
          leftValue ω).card : ℝ))
    (hlight : ∀ ω ∈ W_light_B,
      ((W_iso.filter fun t =>
        nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ rightValue t =
          rightValue ω).card : ℝ) <
        s ^ (-0.11 : ℝ) *
          ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
            leftValue ω).card : ℝ) ∧
      ((W_iso.filter fun t =>
        nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ outputValue t =
          outputValue ω).card : ℝ) <
        s ^ (-0.11 : ℝ) *
          ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
            leftValue ω).card : ℝ) ∧
      ((W_iso.filter fun t =>
        nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ otherOutput t =
          otherOutput ω).card : ℝ) <
        s ^ (-0.11 : ℝ) *
          ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
            leftValue ω).card : ℝ))
    (R_a : Fin 4 → Finset G)
    (hRa_def : R_a = fun j =>
      match j with
      | ⟨0, _⟩ => V'_raw
      | ⟨1, _⟩ => V'_raw
      | ⟨2, _⟩ => S₂
      | ⟨3, _⟩ => R_S)
    (side : Fin 4 → Bool)
    (hside_def : side = fun j =>
      match j with
      | ⟨0, _⟩ => true
      | ⟨1, _⟩ => true
      | ⟨2, _⟩ => true
      | ⟨3, _⟩ => false)
    (a_map : G × G × G → (j : Fin 4) → ↥(R_a j))
    (ha_val : ∀ ω ∈ W_iso,
      (a_map ω 0).val = outputValue ω ∧ (a_map ω 1).val = otherOutput ω ∧
      (a_map ω 2).val = rightValue ω ∧ (a_map ω 3).val = lastPoint ω) :
    ∀ ω ∈ W_light_B, ∀ (b : Bool) (J : Finset (Fin 4)), J.Nonempty →
      (∀ j ∈ J, side j = b) →
      ((W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω, leftValue ω) ∧
          ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) /
        ((W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω,
          leftValue ω)).card : ℝ) ≤
        1 * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R_a j).card : ℝ) := by
  classical
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hRpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  have hRa_ne : ∀ j : Fin 4, (R_a j).Nonempty := fun j => by
    rw [hRa_def]; fin_cases j <;> simpa
  intro ω hω b J hJne hJside
  have hωW : ω ∈ W_iso := hWlight_sub hω
  have hp_eq : (W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω, leftValue ω)) =
      W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω := by
    ext t; simp [Prod.mk.injEq]
  rw [hp_eq, one_mul]
  have hden_ge := hden ω hω
  have hden_pos : (0 : ℝ) <
      ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
        leftValue ω).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hs0 _) hden_ge
  have hKR : s ^ (-1.1 : ℝ) ≤ (K : ℝ) / (R_S.card : ℝ) := by
    rw [le_div_iff₀ hRpos]
    calc s ^ (-1.1 : ℝ) * (R_S.card : ℝ)
        ≤ s ^ (-1.1 : ℝ) * s ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left hR_le (Real.rpow_nonneg hs0.le _)
      _ = s ^ (0.9 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      _ ≤ (K : ℝ) := hK_ge
  cases b
  · have hJeq : J = {3} := by
      ext j; simp only [Finset.mem_singleton]
      constructor
      · intro hj; have h := hJside j hj; rw [hside_def] at h
        fin_cases j <;> (dsimp only at h; first | exact absurd h (by decide) | rfl)
      · rintro rfl; obtain ⟨x, hx⟩ := hJne; have h := hJside x hx; rw [hside_def] at h
        fin_cases x <;> (dsimp only at h; first | exact absurd h (by decide) | exact hx)
    subst hJeq
    rw [Finset.card_singleton, pow_one, Finset.prod_singleton]
    have hRa3 : R_a 3 = R_S := by rw [hRa_def]
    rw [hRa3]
    have hnum : (W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω, leftValue ω) ∧
        ∀ j : ↥({3} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card ≤
        12 * letters.card * letters.card := by
      refine (Finset.card_le_card ?_).trans
        (card_filter_z2_z3_le (fun t ht => (hmem t ht).1) (fun t ht => (hmem t ht).2.1)
          hfib (nextPoint ω) (lastPoint ω))
      intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
      have hv := congrArg Subtype.val (ha ⟨3, by simp⟩)
      rw [(ha_val t htW).2.2.2, (ha_val ω hωW).2.2.2] at hv
      exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hp).1, hv⟩
    have hnumR : ((W_iso.filter fun t => (nextPoint t, leftValue t) =
      (nextPoint ω, leftValue ω) ∧
        ∀ j : ↥({3} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
        s ^ (2.0052 : ℝ) := by
      have hc : ((W_iso.filter fun t => (nextPoint t, leftValue t) =
        (nextPoint ω, leftValue ω) ∧
          ∀ j : ↥({3} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
          12 * (letters.card : ℝ) * (letters.card : ℝ) := by exact_mod_cast hnum
      have hconst_le : (12 : ℝ) ≤ s ^ (0.005 : ℝ) :=
          (by norm_num : (12 : ℝ) ≤ 100).trans h100_005
      calc _ ≤ s ^ (0.005 : ℝ) * s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) :=
            hc.trans (mul_le_mul (mul_le_mul hconst_le hV_le (Nat.cast_nonneg _)
              (Real.rpow_nonneg hs0.le _)) hV_le (Nat.cast_nonneg _)
              (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg hs0.le _)))
        _ = s ^ (2.0052 : ℝ) := by rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
    calc _ ≤ s ^ (2.0052 : ℝ) / s ^ (3.93 : ℝ) :=
          div_le_div₀ (Real.rpow_nonneg hs0.le _) hnumR (Real.rpow_pos_of_pos hs0 _) hden_ge
      _ = s ^ (-1.9248 : ℝ) := by rw [← Real.rpow_sub hs0]; norm_num
      _ ≤ s ^ (-1.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      _ ≤ (K : ℝ) / (R_S.card : ℝ) := hKR
  · have hJsub : J ⊆ {0, 1, 2} := fun j hj => by
      have h := hJside j hj; rw [hside_def] at h
      fin_cases j <;> (dsimp only at h; first | exact absurd h (by decide) | simp)
    have hRHS_lb : s ^ (-(J.card : ℝ) * 0.1001) ≤
        (K : ℝ) ^ J.card / ∏ j ∈ J, ((R_a j).card : ℝ) := by
      have hprod_le : ∏ j ∈ J, ((R_a j).card : ℝ) ≤ (s ^ (1.0001 : ℝ)) ^ J.card := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j hj => ?_
        have hj' := hJsub hj; rw [hRa_def]
        fin_cases j
        · exact hV'_le
        · exact hV'_le
        · exact hS₂_le
        · exfalso; exact absurd hj' (by decide)
      calc s ^ (-(J.card : ℝ) * 0.1001)
          = (s ^ (0.9 : ℝ)) ^ J.card / (s ^ (1.0001 : ℝ)) ^ J.card := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le,
              ← Real.rpow_mul hs0.le, ← Real.rpow_sub hs0]; congr 1; ring
        _ ≤ (K : ℝ) ^ J.card / ∏ j ∈ J, ((R_a j).card : ℝ) :=
            div_le_div₀ (pow_nonneg (Nat.cast_nonneg _) _)
              (pow_le_pow_left₀ (Real.rpow_nonneg hs0.le _) hK_ge _)
              (Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Finset.card_pos.mpr (hRa_ne j)))
              hprod_le
    have hJc_le3 : J.card ≤ 3 := (Finset.card_le_card hJsub).trans (by decide)
    have hJc_ge1 : 1 ≤ J.card := Finset.card_pos.mpr hJne
    rcases (show J.card = 1 ∨ 2 ≤ J.card by omega) with hJc1 | hJc2
    · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp hJc1
      have hj0 : j₀ = 0 ∨ j₀ = 1 ∨ j₀ = 2 := by
        have := hJsub (Finset.mem_singleton_self j₀); simpa using this
      have hlt_011 : ((W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω,
        leftValue ω) ∧
          ∀ j : ↥({j₀} : Finset (Fin 4)), a_map t j.val = a_map ω j.val).card : ℝ) /
          ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
            leftValue ω).card : ℝ) ≤
          s ^ (-0.11 : ℝ) := by
        rw [div_le_iff₀ hden_pos]
        rcases hj0 with rfl | rfl | rfl
        · have hsub : (W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω,
            leftValue ω) ∧
              ∀ j : ↥({0} : Finset (Fin 4)), a_map t j.val = a_map ω j.val) ⊆
              W_iso.filter fun t =>
                nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ outputValue t =
                  outputValue ω := by
            intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
            have hv := congrArg Subtype.val (ha ⟨0, by simp⟩)
            rw [(ha_val t htW).1, (ha_val ω hωW).1] at hv
            exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2, hv⟩
          exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans
            (hlight ω hω).2.1.le
        · have hsub : (W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω,
            leftValue ω) ∧
              ∀ j : ↥({1} : Finset (Fin 4)), a_map t j.val = a_map ω j.val) ⊆
              W_iso.filter fun t =>
                nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ otherOutput t =
                  otherOutput ω := by
            intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
            have hv := congrArg Subtype.val (ha ⟨1, by simp⟩)
            rw [(ha_val t htW).2.1, (ha_val ω hωW).2.1] at hv
            exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2, hv⟩
          exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans
            (hlight ω hω).2.2.le
        · have hsub : (W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω,
            leftValue ω) ∧
              ∀ j : ↥({2} : Finset (Fin 4)), a_map t j.val = a_map ω j.val) ⊆
              W_iso.filter fun t =>
                nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ rightValue t =
                  rightValue ω := by
            intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
            have hv := congrArg Subtype.val (ha ⟨2, by simp⟩)
            rw [(ha_val t htW).2.2.1, (ha_val ω hωW).2.2.1] at hv
            exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2, hv⟩
          exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans
            (hlight ω hω).1.le
      exact hlt_011.trans
        ((Real.rpow_le_rpow_of_exponent_le hs1.le (by simp; norm_num)).trans hRHS_lb)
    · have hpair_in : ((0 : Fin 4) ∈ J ∧ (1 : Fin 4) ∈ J) ∨
          ((0 : Fin 4) ∈ J ∧ (2 : Fin 4) ∈ J) ∨ ((1 : Fin 4) ∈ J ∧ (2 : Fin 4) ∈ J) :=
            by
        by_contra hnone; push Not at hnone
        have hle1 : J.card ≤ 1 := by
          rw [Finset.card_le_one]; intro a ha b hb
          have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by have := hJsub ha; simpa using this
          have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by have := hJsub hb; simpa using this
          rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
            first | rfl | exact absurd hb (hnone.1 ha) | exact absurd ha (hnone.1 hb) |
              exact absurd hb (hnone.2.1 ha) | exact absurd ha (hnone.2.1 hb) |
              exact absurd hb (hnone.2.2 ha) | exact absurd ha (hnone.2.2 hb)
        omega
      have hnumR : ((W_iso.filter fun t => (nextPoint t, leftValue t) =
        (nextPoint ω, leftValue ω) ∧
          ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) ≤ s ^ (3.0003 : ℝ) := by
        rcases hpair_in with ⟨h0J, h1J⟩ | ⟨h0J, h2J⟩ | ⟨h1J, h2J⟩
        · have hnum : (W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω,
            leftValue ω) ∧
              ∀ j : ↥J, a_map t j.val = a_map ω j.val).card ≤ letters.card * R_S.card := by
            refine (Finset.card_le_card ?_).trans
              (card_filter_w1_x3_le hi₁_ne hRiso_sub hiso hW_iso (fun t ht => (hmem t ht).1)
                hx₁ (leftValue ω) (tripleCoord (thirdCoord i₁ i₂) ω))
            intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
            have hcongr'' := congrArg Subtype.val (ha ⟨0, h0J⟩)
            have hcongr := congrArg Subtype.val (ha ⟨1, h1J⟩)
            rw [(ha_val t htW).1, (ha_val ω hωW).1] at hcongr''
            rw [(ha_val t htW).2.1, (ha_val ω hωW).2.1] at hcongr
            have hx3eq := eq_of_mem_R_iso_sub_ball hiso
              (tripleCoord_mem (hW_iso t htW) (thirdCoord i₁ i₂))
              (tripleCoord_mem (hW_iso ω hωW) (thirdCoord i₁ i₂))
              (hx₃ t htW) (by rw [hcongr'', hcongr]; exact hx₃ ω hωW)
            exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hp).2, hx3eq⟩
          have hc : ((W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω,
            leftValue ω) ∧
              ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) ≤
              (letters.card : ℝ) * (R_S.card : ℝ) := by exact_mod_cast hnum
          calc _ ≤ s ^ (1.0001 : ℝ) * s ^ (2 : ℝ) :=
                hc.trans (mul_le_mul hV_le hR_le (Nat.cast_nonneg _) (Real.rpow_nonneg hs0.le _))
            _ = s ^ (3.0001 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
            _ ≤ s ^ (3.0003 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
        · have hnum : (W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω,
            leftValue ω) ∧
              ∀ j : ↥J, a_map t j.val = a_map ω j.val).card ≤
              letters.card * letters.card * V'_raw.card := by
            refine (Finset.card_le_card ?_).trans
              (card_filter_w1_w2_y3_le hi₁_ne hiso hW_iso (fun t ht => (hmem t ht).1)
                (fun t ht => (hmem t ht).2.1) (fun t ht => (hmem t ht).2.2.2.2.2.2.2)
                hx₁ hx₂ hx₃ (leftValue ω) (rightValue ω) (outputValue ω))
            intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
            have hcongr'' := congrArg Subtype.val (ha ⟨0, h0J⟩)
            have hcongr' := congrArg Subtype.val (ha ⟨2, h2J⟩)
            rw [(ha_val t htW).1, (ha_val ω hωW).1] at hcongr''
            rw [(ha_val t htW).2.2.1, (ha_val ω hωW).2.2.1] at hcongr'
            exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hp).2, hcongr', hcongr''⟩
          have hc : ((W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω,
            leftValue ω) ∧
              ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) ≤
              (letters.card : ℝ) * (letters.card : ℝ) * (V'_raw.card : ℝ) := by
                exact_mod_cast hnum
          calc _ ≤ s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) :=
                hc.trans (mul_le_mul (mul_le_mul hV_le hV_le (Nat.cast_nonneg _)
                  (Real.rpow_nonneg hs0.le _)) hV'_le (Nat.cast_nonneg _)
                  (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg hs0.le _)))
            _ = s ^ (3.0003 : ℝ) := by rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
        · have hnum : (W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω,
            leftValue ω) ∧
              ∀ j : ↥J, a_map t j.val = a_map ω j.val).card ≤
              letters.card * letters.card * V'_raw.card := by
            refine (Finset.card_le_card ?_).trans
              (card_filter_w1_w2_y3_le hi₁_ne hiso hW_iso (fun t ht => (hmem t ht).1)
                (fun t ht => (hmem t ht).2.1) (fun t ht => (hmem t ht).2.2.2.2.2.2.1)
                hx₁ hx₂ (fun t ht => by rw [add_comm]; exact hx₃ t ht)
                (leftValue ω) (rightValue ω) (otherOutput ω))
            intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
            have hcongr := congrArg Subtype.val (ha ⟨1, h1J⟩)
            have hcongr' := congrArg Subtype.val (ha ⟨2, h2J⟩)
            rw [(ha_val t htW).2.1, (ha_val ω hωW).2.1] at hcongr
            rw [(ha_val t htW).2.2.1, (ha_val ω hωW).2.2.1] at hcongr'
            exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hp).2, hcongr', hcongr⟩
          have hc : ((W_iso.filter fun t => (nextPoint t, leftValue t) = (nextPoint ω,
            leftValue ω) ∧
              ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) ≤
              (letters.card : ℝ) * (letters.card : ℝ) * (V'_raw.card : ℝ) := by
                exact_mod_cast hnum
          calc _ ≤ s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) :=
                hc.trans (mul_le_mul (mul_le_mul hV_le hV_le (Nat.cast_nonneg _)
                  (Real.rpow_nonneg hs0.le _)) hV'_le (Nat.cast_nonneg _)
                  (mul_nonneg (Real.rpow_nonneg hs0.le _) (Real.rpow_nonneg hs0.le _)))
            _ = s ^ (3.0003 : ℝ) := by rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
      have hexp_le : (-0.9297 : ℝ) ≤ -(J.card : ℝ) * 0.1001 := by
        have hcardJ_le : (J.card : ℝ) ≤ 3 := by exact_mod_cast hJc_le3
        linarith only [hcardJ_le]
      calc _ ≤ s ^ (3.0003 : ℝ) / s ^ (3.93 : ℝ) :=
            div_le_div₀ (Real.rpow_nonneg hs0.le _) hnumR (Real.rpow_pos_of_pos hs0 _) hden_ge
        _ = s ^ (-0.9297 : ℝ) := by rw [← Real.rpow_sub hs0]; norm_num
        _ ≤ s ^ (-(J.card : ℝ) * 0.1001) := Real.rpow_le_rpow_of_exponent_le hs1.le hexp_le
        _ ≤ (K : ℝ) ^ J.card / ∏ j ∈ J, ((R_a j).card : ℝ) := hRHS_lb

/-- When `W_light_B ⊆ W_iso` has size at least `(c_W / 48) |R_S|^3` with `N(w₁,
  z₂) ≥ s^{3.93}`
and all three singletons `{w₂}, {y₃}, {z'₃}` light (`< s^{-0.11} N(w₁,
  z₂)`), capturing `z₂ -
w₁` puts `x₁ + x₂ + x₃ ∈ (letters+letters+S₁+R_S)+B`,
  contradicting `dense_triple_sums_not_covered`.
-/
lemma light_right_contradiction
    {R_S R_iso letters V'_raw S₁ S₂ F₀ F_A : Finset G} {r₀ r_A M_mark M_rad : ℕ}
    {W_iso W_light_B : Finset (G × G × G)} {i₁ i₂ : Fin 3} {c_W C_big θ s : ℝ}
    (hi₁_ne : i₁ ≠ i₂) (hcW : 0 < c_W) (hCbig_pos : 0 < C_big)
    (hCcap_le : 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (c_W / 48)) * 135 ≤ C_big)
    (h100_le : 100 ≤ C_big) (hs2 : 2 ≤ s) (hlogs1000 : 1000 ≤ Real.log s)
    (hr0 : 1 ≤ r₀) (hr0A : r₀ ≤ r_A)
    (hCbig_log : C_big * (1 + Real.log s) ≤ s ^ (0.005 : ℝ))
    (hRne : R_S.Nonempty) (hRiso_sub : R_iso ⊆ R_S)
    (hV'ne : V'_raw.Nonempty) (hS₂ne : S₂.Nonempty)
    (hR_le : (R_S.card : ℝ) ≤ s ^ (2 : ℝ))
    (hV_le : (letters.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hV'_le : (V'_raw.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hS₁_le : (S₁.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hS₂_le : (S₂.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hFA_le : (F_A.card : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ))
    (hPack : PackingHalted R_S F₀ r₀ M_mark M_rad θ)
    (hFA_bud : ((F_A \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ))
    (hMmark : s ^ (0.985 : ℝ) ≤ (M_mark : ℝ))
    (hMrad : Real.exp ((Real.log s) ^ 2 / 10) * (r_A : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ))
    (hiso : ∀ x ∈ R_iso, ∀ y ∈ R_iso, x ≠ y → x - y ∉ ballOn F_A (2 * r_A))
    (hW_iso : ∀ ω ∈ W_iso, ω.1 ∈ R_iso ∧ ω.2.1 ∈ R_iso ∧ ω.2.2 ∈ R_iso)
    (hWlight_sub : W_light_B ⊆ W_iso)
    (hWlight_ge : (c_W / 48) * (R_S.card : ℝ) ^ 3 ≤ (W_light_B.card : ℝ))
    (firstLetter nextLetter nextPoint lastPoint leftValue rightValue outputValue otherOutput :
      G × G × G → G)
    (hmem : ∀ ω ∈ W_iso, firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧
      nextPoint ω ∈ R_S ∧
      lastPoint ω ∈ R_S ∧
      leftValue ω ∈ S₁ ∧ rightValue ω ∈ S₂ ∧ outputValue ω ∈ V'_raw ∧
        otherOutput ω ∈ V'_raw)
    (hx₁ : ∀ ω ∈ W_iso, tripleCoord i₁ ω - (firstLetter ω + leftValue ω) ∈
      ballOn F_A r_A)
    (hx₂ : ∀ ω ∈ W_iso, tripleCoord i₂ ω - (nextLetter ω + rightValue ω) ∈
      ballOn F_A r_A)
    (hx₃ : ∀ ω ∈ W_iso, tripleCoord (thirdCoord i₁ i₂) ω - (outputValue ω +
      otherOutput ω) ∈
      ballOn F_A r_A)
    (hsumW : ∀ ω ∈
      W_iso, (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω +
        nextPoint ω + lastPoint ω) ∈
      ballOn F_A (2 * r_A))
    (hfib : ∀ a b c d : G,
      (W_iso.filter fun t =>
        firstLetter t = a ∧ nextLetter t = b ∧ nextPoint t = c ∧ lastPoint t = d).card ≤ 12)
    (hden : ∀ ω ∈ W_light_B,
      s ^ (3.93 : ℝ) ≤
        ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
          leftValue ω).card : ℝ))
    (hlight : ∀ ω ∈ W_light_B,
      ((W_iso.filter fun t =>
        nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ rightValue t =
          rightValue ω).card : ℝ) <
        s ^ (-0.11 : ℝ) *
          ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
            leftValue ω).card : ℝ) ∧
      ((W_iso.filter fun t =>
        nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ outputValue t =
          outputValue ω).card : ℝ) <
        s ^ (-0.11 : ℝ) *
          ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
            leftValue ω).card : ℝ) ∧
      ((W_iso.filter fun t =>
        nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ otherOutput t =
          otherOutput ω).card : ℝ) <
        s ^ (-0.11 : ℝ) *
          ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
            leftValue ω).card : ℝ))
    (hfin3 : ∀ {S_c F_c : Finset G} {r_c M_m M_r : ℕ} {W_c : Finset (G × G × G)},
      1 ≤ r_c → (F_c.card : ℝ) ≤ s ^ (2 : ℝ) →
      PackingHalted R_S F_c r_c M_m M_r θ →
      s ^ (0.98 : ℝ) ≤ (M_m : ℝ) →
      Real.exp ((Real.log s) ^ 2 / 50) ≤ (M_r : ℝ) →
      W_c ⊆ R_S ×ˢ (R_S ×ˢ R_S) →
      (c_W / 96) * (R_S.card : ℝ) ^ 3 ≤ (W_c.card : ℝ) →
      (S_c.card : ℝ) ≤ s ^ (5.5 : ℝ) →
      ¬ (∀ t ∈ W_c, ∃ z ∈ S_c, t.1 + t.2.1 + t.2.2 - z ∈ ballOn F_c r_c)) :
    False := by
  classical
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hrA : 1 ≤ r_A := hr0.trans hr0A
  have hRpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  have hV'pos : (0 : ℝ) < (V'_raw.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV'ne)
  have hS₂pos : (0 : ℝ) < (S₂.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS₂ne)
  have hW_card_le : (W_iso.card : ℝ) ≤ (R_S.card : ℝ) ^ 3 := by
    have hsub : W_iso ⊆ R_S ×ˢ (R_S ×ˢ R_S) := fun ω hω =>
      Finset.mem_product.mpr ⟨hRiso_sub (hW_iso ω hω).1,
        Finset.mem_product.mpr ⟨hRiso_sub (hW_iso ω hω).2.1, hRiso_sub (hW_iso ω hω).2.2⟩⟩
    have hc := Finset.card_le_card hsub; simp only [Finset.card_product] at hc
    have hcast : (W_iso.card : ℝ) ≤ (R_S.card : ℝ) * ((R_S.card : ℝ) * (R_S.card : ℝ)) :=
        by
      exact_mod_cast hc
    linarith [show (R_S.card : ℝ) ^ 3 =
      (R_S.card : ℝ) * ((R_S.card : ℝ) * (R_S.card : ℝ)) by ring]
  have hWne : W_iso.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (W_iso.card : ℝ) :=
      lt_of_lt_of_le (by positivity)
        (hWlight_ge.trans (by exact_mod_cast Finset.card_le_card hWlight_sub))
    exact_mod_cast hpos)
  have hWpos : (0 : ℝ) < (W_iso.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hWne)
  have h100_005 : (100 : ℝ) ≤ s ^ (0.005 : ℝ) := by
    have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
    calc (100 : ℝ) ≤ C_big * 1 := by linarith only [h100_le]
      _ ≤ C_big * (1 + Real.log s) := mul_le_mul_of_nonneg_left (by linarith) hCbig_pos.le
      _ ≤ s ^ (0.005 : ℝ) := hCbig_log
  let K : ℕ := Nat.ceil (s ^ (0.9 : ℝ))
  have hK1 : 1 ≤ K :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hs0 _)).ne'
  have hK_ge : s ^ (0.9 : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * s ^ (0.9 : ℝ) := by
    have hleft := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hs0 (0.9 : ℝ)).le
    have hs_one : (1 : ℝ) ≤ s ^ (0.9 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
    dsimp only [K]; linarith
  let R_a : Fin 4 → Finset G := fun j =>
    match j with
    | ⟨0, _⟩ => V'_raw
    | ⟨1, _⟩ => V'_raw
    | ⟨2, _⟩ => S₂
    | ⟨3, _⟩ => R_S
  have hRa_ne : ∀ j : Fin 4, (R_a j).Nonempty := fun j => by fin_cases j <;> simpa [R_a]
  have hRa_le3 : ∀ j : Fin 4, ((R_a j).card : ℝ) ≤ s ^ (3 : ℝ) := fun j => by
    fin_cases j
    · exact hV'_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    · exact hV'_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    · exact hS₂_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    · exact hR_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
  let side : Fin 4 → Bool := fun j =>
    match j with
    | ⟨0, _⟩ => true
    | ⟨1, _⟩ => true
    | ⟨2, _⟩ => true
    | ⟨3, _⟩ => false
  let r_d : ↥R_S := ⟨hRne.choose, hRne.choose_spec⟩
  let v'_d : ↥V'_raw := ⟨hV'ne.choose, hV'ne.choose_spec⟩
  let s2_d : ↥S₂ := ⟨hS₂ne.choose, hS₂ne.choose_spec⟩
  let a_map (ω : G × G × G) (j : Fin 4) : ↥(R_a j) :=
    match j with
    | ⟨0, _⟩ => ⟨if ω ∈ W_iso then outputValue ω else v'_d.val, by
        split_ifs with h
        · exact (hmem ω h).2.2.2.2.2.2.1
        · exact v'_d.prop⟩
    | ⟨1, _⟩ => ⟨if ω ∈ W_iso then otherOutput ω else v'_d.val, by
        split_ifs with h
        · exact (hmem ω h).2.2.2.2.2.2.2
        · exact v'_d.prop⟩
    | ⟨2, _⟩ => ⟨if ω ∈ W_iso then rightValue ω else s2_d.val, by
        split_ifs with h
        · exact (hmem ω h).2.2.2.2.2.1
        · exact s2_d.prop⟩
    | ⟨3, _⟩ => ⟨if ω ∈ W_iso then lastPoint ω else r_d.val, by
        split_ifs with h
        · exact (hmem ω h).2.2.2.1
        · exact r_d.prop⟩
  let p_map (ω : G × G × G) : G × G := (nextPoint ω, leftValue ω)
  let z_map (q : G × G) : G := q.1 - q.2
  have hsum_id : ∀ ω ∈ W_light_B,
      z_map (p_map ω) -
        ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a_map ω j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a_map ω j).val)) ∈
        ballOn F_A (5 * r_A) := by
    intro ω hω
    have hωW : ω ∈ W_iso := hWlight_sub hω
    have ht : (Finset.univ.filter fun j : Fin 4 => side j = true) = {0, 1, 2} := by
      ext j; fin_cases j <;> decide
    have hf : (Finset.univ.filter fun j : Fin 4 => side j = false) = {3} := by
      ext j; fin_cases j <;> decide
    rw [ht, hf, Finset.sum_insert (by decide), Finset.sum_pair (by decide), Finset.sum_singleton]
    simp only [a_map, z_map, p_map, hωW, ↓reduceIte]
    have halg : (nextPoint ω - leftValue ω) - ((outputValue ω + (otherOutput ω +
      rightValue ω)) - lastPoint ω) =
        -((ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
          lastPoint ω)) +
        ((tripleCoord i₁ ω - (firstLetter ω + leftValue ω)) +
          ((tripleCoord i₂ ω - (nextLetter ω + rightValue ω)) +
            (tripleCoord (thirdCoord i₁ i₂) ω - (outputValue ω + otherOutput ω)))) := by
      rw [← tripleCoord_sum_distinct hi₁_ne ω]; abel
    rw [halg, show 5 * r_A = 2 * r_A + (r_A + (r_A + r_A)) by omega]
    exact add_mem_ballOn (neg_mem_ballOn (hsumW ω hωW))
      (add_mem_ballOn (hx₁ ω hωW) (add_mem_ballOn (hx₂ ω hωW) (hx₃ ω hωW)))
  have hrat : ∀ ω ∈ W_light_B, ∀ (b : Bool) (J : Finset (Fin 4)), J.Nonempty →
      (∀ j ∈ J, side j = b) →
      ((W_iso.filter fun t => p_map t = p_map ω ∧
          ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) /
        ((W_iso.filter fun t => p_map t = p_map ω).card : ℝ) ≤
        1 * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R_a j).card : ℝ) :=
    light_right_ratio hi₁_ne hs2 h100_005 hK_ge hRne hRiso_sub hV'ne hS₂ne
      hR_le hV_le hV'_le hS₂_le hiso hW_iso hWlight_sub firstLetter nextLetter nextPoint
        lastPoint leftValue rightValue
        outputValue otherOutput
      hmem hx₁ hx₂ hx₃ hfib hden hlight R_a rfl side rfl a_map
      (fun ω hω => by simp [a_map, hω])
  let ρ : ℝ := (W_light_B.card : ℝ) / (W_iso.card : ℝ)
  have hρ_ge : c_W / 48 ≤ ρ := by
    dsimp only [ρ]; rw [le_div_iff₀ hWpos]
    exact (mul_le_mul_of_nonneg_left hW_card_le (by linarith)).trans hWlight_ge
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by linarith) hρ_ge
  have hFdens : ρ * (W_iso.card : ℝ) ≤ (W_light_B.card : ℝ) := by
    dsimp only [ρ]; rw [div_mul_cancel₀ _ hWpos.ne']
  obtain ⟨F', B, hF'sub, hF'dens, _, hBcard, hBcov⟩ :=
    insertion_capture_of_unif_subset hWlight_sub hρ_pos hFdens
      p_map z_map hK1 hRa_ne side a_map
      (neg_ballOn F_A (5 * r_A)) (C_rat := 1) hsum_id hrat
  have hB_le : (B.card : ℝ) ≤ s ^ (0.91 : ℝ) := by
    have hbig : 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 * 1 / ρ) *
        (3 + 32 * (4 : ℝ) * Real.log s) ≤ s ^ ((0.91 : ℝ) - 0.9) := by
      have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
      have hlogs_le : (3 : ℝ) + 32 * (4 : ℝ) * Real.log s ≤ 135 * (1 +
        Real.log s) := by linarith
      have hmax_le : max 1 (2 * 1 / ρ) ≤ max 1 (2 / (c_W / 48)) := by
        rw [mul_one]
        exact max_le (le_max_left _ _)
          ((div_le_div_of_nonneg_left (by norm_num) (by linarith) hρ_ge).trans (le_max_right _ _))
      have hleft : 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 * 1 / ρ) *
          (3 + 32 * (4 : ℝ) * Real.log s) ≤ C_big * (1 + Real.log s) := by
        calc _ ≤ 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (c_W / 48)) * (135 * (1 + Real.log s)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hmax_le (by norm_num)) hlogs_le
                (by linarith) (mul_nonneg (by norm_num) (le_trans (by norm_num) (le_max_left _ _)))
          _ = (64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (c_W / 48)) * 135) * (1 + Real.log s) := by
              ring
          _ ≤ C_big * (1 + Real.log s) := mul_le_mul_of_nonneg_right hCcap_le (by linarith)
      exact hleft.trans (hCbig_log.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
    exact hBcard.trans (capture_basis_le_rpow hs2 (by norm_num) (by norm_num) hRa_ne hRa_le3
      hK_le hbig)
  have hF'_ge : (c_W / 96) * (R_S.card : ℝ) ^ 3 ≤ (F'.card : ℝ) := by
    have hhalf : (ρ / 2) * (W_iso.card : ℝ) = (1 / 2 : ℝ) * (W_light_B.card : ℝ) := by
      calc (ρ / 2) * (W_iso.card : ℝ) = (1 / 2 : ℝ) * (ρ * (W_iso.card : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * (W_light_B.card : ℝ) := by
            dsimp only [ρ]; rw [div_mul_cancel₀ _ hWpos.ne']
    have hre : (c_W / 96) * (R_S.card : ℝ) ^ 3 =
        (1 / 2 : ℝ) * ((c_W / 48) * (R_S.card : ℝ) ^ 3) := by
      ring
    linarith only [hF'dens, hhalf, hWlight_ge, hre]
  exact cover_light_right hs2 hlogs1000 hr0 hr0A h100_005 hRne hRiso_sub
    hR_le hV_le hS₁_le hFA_le hPack hFA_bud hMmark hMrad hW_iso hW_card_le
    (hF'sub.trans hWlight_sub) hF'_ge firstLetter nextLetter nextPoint lastPoint leftValue
    (fun ω hω =>
      ⟨(hmem ω hω).1, (hmem ω hω).2.1, (hmem ω hω).2.2.2.1, (hmem ω hω).2.2.2.2.1⟩)
    hsumW hB_le hBcov hfin3

/-- `w₂`-heavy triples. When `W_h1 ⊆ W_iso` has size at least `(c_W / 48)
|R_S|^3` with `N(z₂, w₁, w₂) ≥ s^{3.82}`, 1-shot capture on `(z₂ - (w₁ +
  w₂)) - (x_{i₃} - z₃) ∈
B_{4 r_A}(F_A)` puts `z₂ - (w₁ + w₂) ∈ B_{r₁}(F₁)`. -/
lemma split_first_output
    {R_S R_iso letters F_A : Finset G} {r_A : ℕ}
    {W_iso W_h1 : Finset (G × G × G)} {i₁ i₂ : Fin 3} {c_W C_big s : ℝ}
    (hi₁_ne : i₁ ≠ i₂) (hcW : 0 < c_W) (hCbig_pos : 0 < C_big)
    (hCcap_le : 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (c_W / 48)) * 135 ≤ C_big)
    (h100_le : 100 ≤ C_big) (hs2 : 2 ≤ s) (hlogs1000 : 1000 ≤ Real.log s) (hrA : 1 ≤ r_A)
    (hCbig_log : C_big * (1 + Real.log s) ≤ s ^ (0.005 : ℝ))
    (hRne : R_S.Nonempty) (hRiso_sub : R_iso ⊆ R_S)
    (hR_le : (R_S.card : ℝ) ≤ s ^ (2 : ℝ)) (hV_le : (letters.card : ℝ) ≤
      s ^ (1.0001 : ℝ))
    (hiso : ∀ x ∈ R_iso, ∀ y ∈ R_iso, x ≠ y → x - y ∉ ballOn F_A (2 * r_A))
    (hW_iso : ∀ ω ∈ W_iso, ω.1 ∈ R_iso ∧ ω.2.1 ∈ R_iso ∧ ω.2.2 ∈ R_iso)
    (hWh1_sub : W_h1 ⊆ W_iso)
    (hWh1_ge : (c_W / 48) * (R_S.card : ℝ) ^ 3 ≤ (W_h1.card : ℝ))
    (firstLetter nextLetter nextPoint lastPoint leftValue rightValue : G × G × G → G)
    (hmem : ∀ ω ∈ W_iso, firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧
      nextPoint ω ∈ R_S ∧
      lastPoint ω ∈ R_S)
    (hx₁ : ∀ ω ∈ W_iso, tripleCoord i₁ ω - (firstLetter ω + leftValue ω) ∈
      ballOn F_A r_A)
    (hx₂ : ∀ ω ∈ W_iso, tripleCoord i₂ ω - (nextLetter ω + rightValue ω) ∈
      ballOn F_A r_A)
    (hsumW : ∀ ω ∈
      W_iso, (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω +
        nextPoint ω + lastPoint ω) ∈
      ballOn F_A (2 * r_A))
    (hfib : ∀ a b c d : G,
      (W_iso.filter fun t =>
        firstLetter t = a ∧ nextLetter t = b ∧ nextPoint t = c ∧ lastPoint t = d).card ≤ 12)
    (hden : ∀ ω ∈ W_h1, s ^ (3.82 : ℝ) ≤
      ((W_iso.filter fun t =>
        nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ rightValue t =
          rightValue ω).card : ℝ)) :
    ∃ (F₁ : Finset G) (r₁ : ℕ) (W' : Finset (G × G × G)),
      F_A ⊆ F₁ ∧ r_A ≤ r₁ ∧
      ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.91 : ℝ) ∧
      (r₁ : ℝ) ≤ s ^ (7 : ℝ) * (r_A : ℝ) ∧
      W' ⊆ W_h1 ∧ (c_W / 96) * (R_S.card : ℝ) ^ 3 ≤ (W'.card : ℝ) ∧
      ∀ ω ∈ W', nextPoint ω - (leftValue ω + rightValue ω) ∈ ballOn F₁ r₁ := by
  classical
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hRpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  have hW_card_le : (W_iso.card : ℝ) ≤ (R_S.card : ℝ) ^ 3 := by
    have hsub : W_iso ⊆ R_S ×ˢ (R_S ×ˢ R_S) := fun ω hω =>
      Finset.mem_product.mpr ⟨hRiso_sub (hW_iso ω hω).1,
        Finset.mem_product.mpr ⟨hRiso_sub (hW_iso ω hω).2.1, hRiso_sub (hW_iso ω hω).2.2⟩⟩
    have hc := Finset.card_le_card hsub; simp only [Finset.card_product] at hc
    have hcast : (W_iso.card : ℝ) ≤ (R_S.card : ℝ) * ((R_S.card : ℝ) * (R_S.card : ℝ)) :=
        by
      exact_mod_cast hc
    linarith [show (R_S.card : ℝ) ^ 3 =
      (R_S.card : ℝ) * ((R_S.card : ℝ) * (R_S.card : ℝ)) by ring]
  have hWne : W_iso.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (W_iso.card : ℝ) :=
      lt_of_lt_of_le (by positivity)
        (hWh1_ge.trans (by exact_mod_cast Finset.card_le_card hWh1_sub))
    exact_mod_cast hpos)
  have hWpos : (0 : ℝ) < (W_iso.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hWne)
  have h100_005 : (100 : ℝ) ≤ s ^ (0.005 : ℝ) := by
    have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
    calc (100 : ℝ) ≤ C_big * 1 := by linarith only [h100_le]
      _ ≤ C_big * (1 + Real.log s) := mul_le_mul_of_nonneg_left (by linarith) hCbig_pos.le
      _ ≤ s ^ (0.005 : ℝ) := hCbig_log
  let K : ℕ := Nat.ceil (s ^ (0.9 : ℝ))
  have hK1 : 1 ≤ K :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hs0 _)).ne'
  have hK_ge : s ^ (0.9 : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * s ^ (0.9 : ℝ) := by
    have hleft := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hs0 (0.9 : ℝ)).le
    have hs_one : (1 : ℝ) ≤ s ^ (0.9 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
    dsimp only [K]; linarith
  let R_a : Fin 2 → Finset G := fun _ => R_S
  have hRa_ne : ∀ j : Fin 2, (R_a j).Nonempty := fun _ => hRne
  have hRa_le3 : ∀ j : Fin 2, ((R_a j).card : ℝ) ≤ s ^ (3 : ℝ) := fun _ =>
    hR_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
  let side : Fin 2 → Bool := fun j =>
    match j with | ⟨0, _⟩ => true | ⟨1, _⟩ => false
  let r_d : ↥R_S := ⟨hRne.choose, hRne.choose_spec⟩
  let a_map (ω : G × G × G) (j : Fin 2) : ↥(R_a j) :=
    match j with
    | ⟨0, _⟩ => ⟨if ω ∈ W_iso then tripleCoord (thirdCoord i₁ i₂) ω else r_d.val, by
        split_ifs with h
        · exact hRiso_sub (tripleCoord_mem (hW_iso ω h) (thirdCoord i₁ i₂))
        · exact r_d.prop⟩
    | ⟨1, _⟩ => ⟨if ω ∈ W_iso then lastPoint ω else r_d.val, by
        split_ifs with h
        · exact (hmem ω h).2.2.2
        · exact r_d.prop⟩
  let p_map (ω : G × G × G) : G × G × G := (nextPoint ω, leftValue ω, rightValue ω)
  let z_map (q : G × G × G) : G := q.1 - (q.2.1 + q.2.2)
  have hsum_id : ∀ ω ∈ W_h1,
      z_map (p_map ω) -
        ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a_map ω j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a_map ω j).val)) ∈
        ballOn F_A (4 * r_A) := by
    intro ω hω
    have hωW : ω ∈ W_iso := hWh1_sub hω
    have ht : (Finset.univ.filter fun j : Fin 2 => side j = true) = {0} := by
      ext j; fin_cases j <;> decide
    have hf : (Finset.univ.filter fun j : Fin 2 => side j = false) = {1} := by
      ext j; fin_cases j <;> decide
    rw [ht, hf, Finset.sum_singleton, Finset.sum_singleton]
    simp only [a_map, z_map, p_map, hωW, ↓reduceIte]
    have halg : (nextPoint ω - (leftValue ω + rightValue ω)) -
        (tripleCoord (thirdCoord i₁ i₂) ω - lastPoint ω) =
        -((ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
          lastPoint ω)) +
        ((tripleCoord i₁ ω - (firstLetter ω + leftValue ω)) +
          (tripleCoord i₂ ω - (nextLetter ω + rightValue ω))) := by
      rw [← tripleCoord_sum_distinct hi₁_ne ω]; abel
    rw [halg, show 4 * r_A = 2 * r_A + (r_A + r_A) by omega]
    exact add_mem_ballOn (neg_mem_ballOn (hsumW ω hωW))
      (add_mem_ballOn (hx₁ ω hωW) (hx₂ ω hωW))
  have hrat : ∀ ω ∈ W_h1, ∀ (b : Bool) (J : Finset (Fin 2)), J.Nonempty →
      (∀ j ∈ J, side j = b) →
      ((W_iso.filter fun t => p_map t = p_map ω ∧
          ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) /
        ((W_iso.filter fun t => p_map t = p_map ω).card : ℝ) ≤
        1 * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R_a j).card : ℝ) := by
    intro ω hω b J hJne hJside
    have hωW : ω ∈ W_iso := hWh1_sub hω
    have hp_eq : (W_iso.filter fun t => p_map t = p_map ω) =
        W_iso.filter fun t =>
          nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧
            rightValue t = rightValue ω := by
      ext t; simp [p_map, Prod.mk.injEq]
    rw [hp_eq, one_mul]
    have hden_ge := hden ω hω
    have hKR : s ^ (-1.1 : ℝ) ≤ (K : ℝ) / (R_S.card : ℝ) := by
      rw [le_div_iff₀ hRpos]
      calc s ^ (-1.1 : ℝ) * (R_S.card : ℝ)
          ≤ s ^ (-1.1 : ℝ) * s ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hR_le (by positivity)
        _ = s ^ (0.9 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ (K : ℝ) := hK_ge
    cases b
    · have hJeq : J = {1} := by
        ext j; simp only [Finset.mem_singleton]
        constructor
        · intro hj; have h := hJside j hj
          fin_cases j <;> (dsimp only [side] at h; first | exact absurd h (by decide) | rfl)
        · rintro rfl; obtain ⟨x, hx⟩ := hJne; have h := hJside x hx
          fin_cases x <;> (dsimp only [side] at h; first | exact absurd h (by decide) | exact hx)
      subst hJeq; simp only [Finset.card_singleton, pow_one, Finset.prod_singleton, R_a]
      have hnum : (W_iso.filter fun t => p_map t = p_map ω ∧
          ∀ j : ↥({1} : Finset (Fin 2)), a_map t j.val = a_map ω j.val).card ≤
          12 * letters.card * letters.card := by
        refine (Finset.card_le_card ?_).trans
          (card_filter_z2_z3_le (fun t ht => (hmem t ht).1) (fun t ht => (hmem t ht).2.1)
            hfib (nextPoint ω) (lastPoint ω))
        intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
        have hv := congrArg Subtype.val (ha ⟨1, by simp⟩)
        simp only [a_map, htW, hωW, ↓reduceIte] at hv
        exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hp).1, hv⟩
      have hnumR : ((W_iso.filter fun t => p_map t = p_map ω ∧
          ∀ j : ↥({1} : Finset (Fin 2)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
          s ^ (2.0052 : ℝ) := by
        have hc : ((W_iso.filter fun t => p_map t = p_map ω ∧
            ∀ j : ↥({1} : Finset (Fin 2)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
            12 * (letters.card : ℝ) * (letters.card : ℝ) := by exact_mod_cast hnum
        have hconst_le : (12 : ℝ) ≤ s ^ (0.005 : ℝ) :=
            (by norm_num : (12 : ℝ) ≤ 100).trans h100_005
        calc _ ≤ s ^ (0.005 : ℝ) * s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) :=
              hc.trans (mul_le_mul (mul_le_mul hconst_le hV_le (by positivity) (by positivity))
                hV_le (by positivity) (by positivity))
          _ = s ^ (2.0052 : ℝ) := by rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
      calc _ ≤ s ^ (2.0052 : ℝ) / s ^ (3.82 : ℝ) :=
            div_le_div₀ (by positivity) hnumR (Real.rpow_pos_of_pos hs0 _) hden_ge
        _ = s ^ (-1.8148 : ℝ) := by rw [← Real.rpow_sub hs0]; norm_num
        _ ≤ s ^ (-1.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
        _ ≤ (K : ℝ) / (R_S.card : ℝ) := hKR
    · have hJeq : J = {0} := by
        ext j; simp only [Finset.mem_singleton]
        constructor
        · intro hj; have h := hJside j hj
          fin_cases j <;> (dsimp only [side] at h; first | exact absurd h (by decide) | rfl)
        · rintro rfl; obtain ⟨x, hx⟩ := hJne; have h := hJside x hx
          fin_cases x <;> (dsimp only [side] at h; first | exact absurd h (by decide) | exact hx)
      subst hJeq; simp only [Finset.card_singleton, pow_one, Finset.prod_singleton, R_a]
      have hnum : (W_iso.filter fun t => p_map t = p_map ω ∧
          ∀ j : ↥({0} : Finset (Fin 2)), a_map t j.val = a_map ω j.val).card ≤
          letters.card * letters.card := by
        refine (Finset.card_le_card ?_).trans
          (card_filter_w1_w2_x3_le hi₁_ne hiso hW_iso (fun t ht => (hmem t ht).1)
            (fun t ht => (hmem t ht).2.1) hx₁ hx₂ (leftValue ω) (rightValue ω)
            (tripleCoord (thirdCoord i₁ i₂) ω))
        intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
        have hv := congrArg Subtype.val (ha ⟨0, by simp⟩)
        simp only [a_map, htW, hωW, ↓reduceIte] at hv
        exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj (Prod.mk.inj hp).2).1,
          (Prod.mk.inj (Prod.mk.inj hp).2).2, hv⟩
      have hnumR : ((W_iso.filter fun t => p_map t = p_map ω ∧
          ∀ j : ↥({0} : Finset (Fin 2)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
          s ^ (2.0002 : ℝ) := by
        have hc : ((W_iso.filter fun t => p_map t = p_map ω ∧
            ∀ j : ↥({0} : Finset (Fin 2)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
            (letters.card : ℝ) * (letters.card : ℝ) := by exact_mod_cast hnum
        calc _ ≤ s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) :=
              hc.trans (mul_le_mul hV_le hV_le (by positivity) (by positivity))
          _ = s ^ (2.0002 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      calc _ ≤ s ^ (2.0002 : ℝ) / s ^ (3.82 : ℝ) :=
            div_le_div₀ (by positivity) hnumR (Real.rpow_pos_of_pos hs0 _) hden_ge
        _ = s ^ (-1.8198 : ℝ) := by rw [← Real.rpow_sub hs0]; norm_num
        _ ≤ s ^ (-1.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
        _ ≤ (K : ℝ) / (R_S.card : ℝ) := hKR
  let ρ : ℝ := (W_h1.card : ℝ) / (W_iso.card : ℝ)
  have hρ_ge : c_W / 48 ≤ ρ := by
    dsimp only [ρ]; rw [le_div_iff₀ hWpos]
    exact (mul_le_mul_of_nonneg_left hW_card_le (by positivity)).trans hWh1_ge
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_ge
  have hFdens : ρ * (W_iso.card : ℝ) ≤ (W_h1.card : ℝ) := by
    dsimp only [ρ]; rw [div_mul_cancel₀ _ hWpos.ne']
  obtain ⟨F', B, hF'sub, hF'dens, _, hBcard, hBcov⟩ :=
    insertion_capture_of_unif_subset hWh1_sub hρ_pos hFdens
      p_map z_map hK1 hRa_ne side a_map
      (neg_ballOn F_A (4 * r_A)) (C_rat := 1) hsum_id hrat
  have hB_le : (B.card : ℝ) ≤ s ^ (0.91 : ℝ) := by
    have hbig : 64 * (3 : ℝ) ^ (2 : ℕ) * max 1 (2 * 1 / ρ) *
        (3 + 32 * (2 : ℝ) * Real.log s) ≤ s ^ ((0.91 : ℝ) - 0.9) := by
      have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
      have hlogs_le : (3 : ℝ) + 32 * (2 : ℝ) * Real.log s ≤ 135 * (1 +
        Real.log s) := by linarith
      have h3p : (3 : ℝ) ^ (2 : ℕ) ≤ (3 : ℝ) ^ (4 : ℕ) := by norm_num
      have hmax_le : max 1 (2 * 1 / ρ) ≤ max 1 (2 / (c_W / 48)) := by
        rw [mul_one]
        exact max_le (le_max_left _ _)
          ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hρ_ge).trans
            (le_max_right _ _))
      have hleft : 64 * (3 : ℝ) ^ (2 : ℕ) * max 1 (2 * 1 / ρ) *
          (3 + 32 * (2 : ℝ) * Real.log s) ≤ C_big * (1 + Real.log s) := by
        calc _ ≤ 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (c_W / 48)) * (135 * (1 + Real.log s)) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h3p (by norm_num)) hmax_le
                (by positivity) (by positivity)) hlogs_le (by positivity) (by positivity)
          _ = (64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (c_W / 48)) * 135) * (1 + Real.log s) := by
              ring
          _ ≤ C_big * (1 + Real.log s) := mul_le_mul_of_nonneg_right hCcap_le (by linarith)
      exact hleft.trans (hCbig_log.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
    exact hBcard.trans (capture_basis_le_rpow hs2 (by positivity) (by norm_num) hRa_ne hRa_le3
      hK_le hbig)
  let D := F'.image fun ω => z_map (p_map ω)
  have hD_le : (D.card : ℝ) ≤ s ^ (6 : ℝ) := by
    have hleft : (D.card : ℝ) ≤ (W_iso.card : ℝ) := by
      exact_mod_cast Finset.card_image_le.trans (Finset.card_le_card (hF'sub.trans hWh1_sub))
    have hcardR_le : (R_S.card : ℝ) ^ 3 ≤ s ^ (6 : ℝ) := by
      calc (R_S.card : ℝ) ^ 3 ≤ (s ^ (2 : ℝ)) ^ 3 := pow_le_pow_left₀ hRpos.le hR_le 3
        _ = s ^ (6 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
    exact hleft.trans (hW_card_le.trans hcardR_le)
  have hconst : ((4 * 4 + 1 : ℕ) : ℝ) * s ^ (6 : ℝ) ≤ s ^ (7 : ℝ) := by
    have hprod_le : ((4 * 4 + 1 : ℕ) : ℝ) ≤ s ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have hleft : Real.exp 1000 ≤ s := by
        have := Real.exp_le_exp.mpr hlogs1000; rwa [Real.exp_log hs0] at this
      have hbound := Real.add_one_le_exp (1000 : ℝ); push_cast; linarith only [hleft, hbound]
    calc ((4 * 4 + 1 : ℕ) : ℝ) * s ^ (6 : ℝ) ≤ s ^ (1 : ℝ) * s ^ (6 : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = s ^ (7 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
  obtain ⟨F₁, r₁, hFsub, hr_le, hFdiff, hr1_le, hDball⟩ :=
    absorb_capture_rpow hs1 hrA (by decide : 1 ≤ 4) hB_le hD_le (by norm_num) (by norm_num)
      hconst (fun d hd => by
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd
        exact hBcov ω hω)
  refine ⟨F₁, r₁, F', hFsub, hr_le, hFdiff, hr1_le, hF'sub, ?_, fun ω hω =>
    hDball (Finset.mem_image_of_mem _ hω)⟩
  have hhalf : (ρ / 2) * (W_iso.card : ℝ) = (1 / 2 : ℝ) * (W_h1.card : ℝ) := by
    calc (ρ / 2) * (W_iso.card : ℝ) = (1 / 2 : ℝ) * (ρ * (W_iso.card : ℝ)) := by ring
      _ = (1 / 2 : ℝ) * (W_h1.card : ℝ) := by
          dsimp only [ρ]; rw [div_mul_cancel₀ _ hWpos.ne']
  have hre : (c_W / 96) * (R_S.card : ℝ) ^ 3 =
      (1 / 2 : ℝ) * ((c_W / 48) * (R_S.card : ℝ) ^ 3) := by
    ring
  linarith only [hF'dens, hhalf, hWh1_ge, hre]

end

end TripleSums
