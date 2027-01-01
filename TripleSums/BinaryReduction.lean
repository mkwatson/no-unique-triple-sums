/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.SparsePairs

/-!
We sort the sparse pairs by degree. The smaller side either gives a cover directly or allows
the use of the binary tree estimate. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset Real
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Driver for Sub-branch 2a inside `external_of_sparse_pairs`. -/
private lemma high_left_of_sparse {R_S X V F_lab F_D W₁ W₂ W₁_high : Finset G}
    {P P_bin E₁₂ E₁₂_h1 : Finset (G × G)} {r_lab r_D M_mark M₁ D₁ D₂ : ℕ}
    {s c_P : ℝ}
    (hs0 : 0 < s) (hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s)
    (hs0_ge : (10 ^ 15 : ℝ) ≤ (Real.log s) ^ ((3 : ℝ) / 5))
    (hcP_vs_log4 : 1 / (10 ^ 7 * (Real.log s) ^ 4) ≤ c_P / (256 * (Real.log s) ^ 2))
    (hRSne : R_S.Nonempty) (hW₁_ne : W₁.Nonempty) (hXsub : X ⊆ R_S) (hPsub : P ⊆ X ×ˢ X)
    (hFlabD : F_lab ⊆ F_D) (hr_labD : r_lab ≤ r_D)
    (hFD_mark : ((F_D \ F_lab).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ))
    (hrD_ub : (r_D : ℝ) ≤ s ^ (4 : ℝ) * (r_lab : ℝ))
    (hW1h_sub : W₁_high ⊆ W₁)
    (hW1h_deg : ∀ w ∈ W₁_high, M₁ <
      (W₁.filter fun u => u - w ∈ ballOn F_D r_D).card)
    (hM1_gt : (W₁.card : ℝ) / (s * Real.exp (20.3 * (Real.log s) ^ ((3 : ℝ) / 5))) <
      (M₁ : ℝ) + 1)
    (hE1_sub : E₁₂_h1 ⊆ W₁_high ×ˢ W₂)
    (h2a : (1 / 4 : ℝ) * (E₁₂.card : ℝ) ≤ (E₁₂_h1.card : ℝ))
    (hPbin_ge : (c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ^ 2 ≤ (P_bin.card : ℝ))
    (hPbin_le : (P_bin.card : ℝ) ≤ 4 * (D₁ : ℝ) * (D₂ : ℝ) * (E₁₂.card : ℝ))
    (hW₂D₂ : (W₂.card : ℝ) * (D₂ : ℝ) ≤ (R_S.card : ℝ))
    (u₁ v₁ : G → G)
    (hW₁_deg : ∀ w₁ ∈ W₁, D₁ ≤ ((P.image Prod.fst).filter fun x =>
      u₁ x = w₁).card)
    (hu₁ : ∀ p ∈ P, p.1 - (u₁ p.1 + v₁ p.1) ∈ ballOn F_lab r_lab ∧
      v₁ p.1 ∈ V + ballOn F_lab r_lab) :
    ∃ (V_add F_out : Finset G) (r_out : ℕ),
      F_lab ⊆ F_out ∧ r_lab ≤ r_out ∧
      (V_add.card : ℝ) ≤ s * Real.exp (20.5 * (Real.log s) ^ ((3 : ℝ) / 5)) ∧
      ((F_out \ F_lab).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) ∧
      (r_out : ℝ) ≤ s ^ (6 : ℝ) * (r_lab : ℝ) ∧
      (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
        ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ) := by
  classical
  let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  change (10 ^ 15 : ℝ) ≤ s0 at hs0_ge
  change (W₁.card : ℝ) / (s * Real.exp (20.3 * s0)) < (M₁ : ℝ) + 1 at hM1_gt
  have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
  obtain ⟨S₁, _, hS1cov, hS1mul⟩ := maximal_separated_cover hW1h_deg
  have hS1_le : (S₁.card : ℝ) ≤ s * Real.exp (20.3 * s0) := by
    have hmulR : (S₁.card : ℝ) * ((M₁ : ℝ) + 1) ≤ (W₁.card : ℝ) := by
        exact_mod_cast hS1mul
    have hpos_se : 0 < s * Real.exp (20.3 * s0) := by positivity
    have hW₁pos : (0 : ℝ) < (W₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hW₁_ne)
    have hleft : (S₁.card : ℝ) * ((W₁.card : ℝ) / (s * Real.exp (20.3 * s0))) ≤
        (W₁.card : ℝ) :=
      (mul_le_mul_of_nonneg_left hM1_gt.le (Nat.cast_nonneg _)).trans hmulR
    have hmul' := mul_le_mul_of_nonneg_right hleft hpos_se.le
    have hlhs : (S₁.card : ℝ) * ((W₁.card : ℝ) / (s * Real.exp (20.3 * s0))) *
        (s * Real.exp (20.3 * s0)) = (S₁.card : ℝ) * (W₁.card : ℝ) := by
      rw [mul_assoc, div_mul_cancel₀ _ hpos_se.ne']
    rw [hlhs, mul_comm (W₁.card : ℝ)] at hmul'; exact le_of_mul_le_mul_right hmul' hW₁pos
  let X₁ := P.image Prod.fst
  let X1h := X₁.filter fun x => u₁ x ∈ W₁_high
  have hX1h_cov : X1h ⊆ R_S ∩ ((V ∪ S₁) + (V ∪ S₁) + ballOn F_D (4 * r_D)) := by
    intro x hx
    obtain ⟨hxX1, hxu⟩ := Finset.mem_filter.mp hx
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hxX1
    refine Finset.mem_inter.mpr ⟨hXsub (Finset.mem_product.mp (hPsub hpP)).1, ?_⟩
    obtain ⟨s₁, hs₁, e₀, he₀, hu_eq⟩ := Finset.mem_add.mp (hS1cov hxu)
    obtain ⟨v₀, hv₀, e₁, he₁, hv_eq⟩ := Finset.mem_add.mp (hu₁ p hpP).2
    have herr := add_mem_ballOn
      (add_mem_ballOn (ballOn_mono hFlabD hr_labD (hu₁ p hpP).1)
        (ballOn_mono hFlabD hr_labD he₁)) he₀
    rw [show r_D + r_D + 2 * r_D = 4 * r_D by omega] at herr
    rw [show p.1 =
      (s₁ + v₀) +
      ((p.1 - (u₁ p.1 + v₁ p.1)) + e₁ + e₀) by rw [← hu_eq, ← hv_eq]; abel]
    exact Finset.add_mem_add
      (Finset.add_mem_add (Finset.mem_union_right _ hs₁) (Finset.mem_union_left _ hv₀)) herr
  have hX1h_ge : (c_P / (256 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ≤ (X1h.card : ℝ) := by
    have hW1h_D1 : (W₁_high.card : ℝ) * (D₁ : ℝ) ≤ (X1h.card : ℝ) := by
      have hdis : (W₁_high : Set G).PairwiseDisjoint (fun w => X₁.filter fun x => u₁ x = w) :=
          by
        intro a _ b _ hab
        exact disjoint_left.mpr fun x hleft hmul' =>
          hab ((Finset.mem_filter.mp hleft).2.symm.trans (Finset.mem_filter.mp hmul').2)
      have hnat : W₁_high.card * D₁ ≤ X1h.card := by
        calc W₁_high.card * D₁ = ∑ _w ∈ W₁_high, D₁ := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ w ∈ W₁_high, (X₁.filter fun x => u₁ x = w).card :=
              Finset.sum_le_sum fun w hw => hW₁_deg w (hW1h_sub hw)
          _ = (W₁_high.biUnion fun w => X₁.filter fun x => u₁ x = w).card :=
              (Finset.card_biUnion hdis).symm
          _ ≤ X1h.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun w hw x hx => by
              obtain ⟨hxX, hxw⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hxX, hxw.symm ▸ hw⟩)
      exact_mod_cast hnat
    have hE1_le : (E₁₂_h1.card : ℝ) ≤ (W₁_high.card : ℝ) * (W₂.card : ℝ) := by
      have := Finset.card_le_card hE1_sub; rw [Finset.card_product] at this; exact_mod_cast this
    have hchain : (P_bin.card : ℝ) ≤ 16 * (X1h.card : ℝ) * (R_S.card : ℝ) := by
      calc (P_bin.card : ℝ) ≤ 4 * (D₁ : ℝ) * (D₂ : ℝ) * (E₁₂.card : ℝ) := hPbin_le
        _ ≤ 16 * (D₁ : ℝ) * (D₂ : ℝ) * (E₁₂_h1.card : ℝ) := by
            have : (E₁₂.card : ℝ) ≤ 4 * (E₁₂_h1.card : ℝ) := by linarith only [h2a]
            nlinarith only [this,
              mul_nonneg (Nat.cast_nonneg (α := ℝ) D₁) (Nat.cast_nonneg (α := ℝ) D₂)]
        _ ≤ 16 * (D₁ : ℝ) * (D₂ : ℝ) * ((W₁_high.card : ℝ) * (W₂.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hE1_le
              (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        _ = 16 * ((W₁_high.card : ℝ) * (D₁ : ℝ)) * ((W₂.card : ℝ) * (D₂ : ℝ)) := by
            ring
        _ ≤ 16 * (X1h.card : ℝ) * (R_S.card : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hW1h_D1 (by norm_num)) hW₂D₂
              (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have hmul : ((c_P / (256 * (Real.log s) ^ 2)) * (R_S.card : ℝ)) * (R_S.card : ℝ) ≤
        (X1h.card : ℝ) * (R_S.card : ℝ) := by
      have hleft : (c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ^ 2 ≤
          16 * (X1h.card : ℝ) * (R_S.card : ℝ) :=
        hPbin_ge.trans hchain
      linarith only [hleft,
        show ((c_P / (256 * (Real.log s) ^ 2)) * (R_S.card : ℝ)) * (R_S.card : ℝ) =
          (1 / 16 : ℝ) * ((c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ^ 2) by ring]
    exact le_of_mul_le_mul_right hmul hRSpos
  refine ⟨S₁, F_D, 4 * r_D, hFlabD, by omega,
    hS1_le.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs0_ge])) hs0.le),
    hFD_mark, ?_, ?_⟩
  · have h4s : (4 : ℝ) * s ^ (4 : ℝ) ≤ s ^ (6 : ℝ) := by
      have hconst_le : (4 : ℝ) ≤ s ^ (2 : ℝ) :=
        (by norm_num : (4 : ℝ) ≤
          100).trans ((by norm_num at hlogs25; linarith : (100 : ℝ) ≤ Real.log s).trans
          (logs_le_rpow_of_large hs0 hlogs25 (by norm_num)))
      calc (4 : ℝ) * s ^ (4 : ℝ) ≤ s ^ (2 : ℝ) * s ^ (4 : ℝ) :=
          mul_le_mul_of_nonneg_right hconst_le (by positivity)
        _ = s ^ (6 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    push_cast
    calc (4 : ℝ) * (r_D : ℝ) ≤ 4 * (s ^ (4 : ℝ) * (r_lab : ℝ)) :=
        mul_le_mul_of_nonneg_left hrD_ub (by norm_num)
      _ = (4 * s ^ (4 : ℝ)) * (r_lab : ℝ) := by ring
      _ ≤ s ^ (6 : ℝ) * (r_lab : ℝ) := mul_le_mul_of_nonneg_right h4s (Nat.cast_nonneg _)
  · exact (mul_le_mul_of_nonneg_right hcP_vs_log4 hRSpos.le).trans
      (hX1h_ge.trans (by exact_mod_cast Finset.card_le_card hX1h_cov))

/-- Driver for Sub-branch 2b inside `external_of_sparse_pairs`. -/
private lemma high_right_of_sparse {R_S X V'_raw F₀ F_lab F_D W₁ W₂ W₂_high : Finset G}
    {P P_bin E₁₂ E₁₂_h2 :
      Finset (G × G)} {r₀ r_lab r_D M_mark M_rad M₂ D₁ D₂ : ℕ}
    {θ s c_P C_big : ℝ}
    (hs0 : 0 < s) (hs1 : 1 < s) (hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s)
    (hs0_ge : (10 ^ 15 : ℝ) ≤ (Real.log s) ^ ((3 : ℝ) / 5))
    (hcP : 0 < c_P) (hRSne : R_S.Nonempty) (hXsub : X ⊆ R_S) (hPsub : P ⊆ X ×ˢ X)
    (hFlabD : F_lab ⊆ F_D) (hr0 : 1 ≤ r₀) (hr0lab : r₀ ≤ r_lab)
    (hr_labD : r_lab ≤ r_D) (hPack : PackingHalted R_S F₀ r₀ M_mark M_rad θ)
    (hRS_ge : s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (R_S.card : ℝ))
    (hV'_le : (V'_raw.card : ℝ) ≤ s ^ (1.0000001 : ℝ))
    (hFlab_bud : ((F_lab \ F₀).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ))
    (hFD_mark : ((F_D \ F_lab).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ))
    (hMmark : (0.9 : ℝ) * s * Real.exp (-19.2 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (M_mark : ℝ))
    (hMrad : Real.exp ((Real.log s) ^ 2 / 20) * (r_lab : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ))
    (hθ : θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hrD_ub : (r_D : ℝ) ≤ s ^ (4 : ℝ) * (r_lab : ℝ))
    (h256c : 256 / c_P ≤ C_big)
    (hCbig_le_exp : C_big ≤ Real.exp (0.1 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hlogs_le_exp01 : (Real.log s) ^ 2 ≤ Real.exp (0.05 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hM2_gt : (W₂.card : ℝ) / (s * Real.exp (-19.7 * (Real.log s) ^ ((3 : ℝ) / 5))) <
      (M₂ : ℝ) + 1)
    (hW2h_sub : W₂_high ⊆ W₂)
    (hW2h_deg : ∀ w ∈ W₂_high, M₂ <
      (W₂.filter fun v => v - w ∈ ballOn F_D (3 * r_D)).card)
    (hE₁₂_sub : E₁₂ ⊆ W₁ ×ˢ W₂) (hE2_eq : E₁₂_h2 = E₁₂.filter fun e =>
      e.2 ∈ W₂_high)
    (h2b : (1 / 4 : ℝ) * (E₁₂.card : ℝ) ≤ (E₁₂_h2.card : ℝ))
    (hPbin_ge : (c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ^ 2 ≤ (P_bin.card : ℝ))
    (hPbin_le : (P_bin.card : ℝ) ≤ 4 * (D₁ : ℝ) * (D₂ : ℝ) * (E₁₂.card : ℝ))
    (hW₁D₁ : (W₁.card : ℝ) * (D₁ : ℝ) ≤ (R_S.card : ℝ))
    (u₂ v₂ : G → G)
    (hW₂_deg : ∀ w₂ ∈ W₂, D₂ ≤ ((P.image Prod.snd).filter fun x =>
      u₂ x = w₂).card)
    (hu₂ : ∀ p ∈ P, v₂ p.2 ∈ V'_raw ∧
      p.2 - (u₂ p.2 + v₂ p.2) ∈ ballOn F_lab r_lab) :
    False := by
  classical
  let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
  change (10 ^ 15 : ℝ) ≤ s0 at hs0_ge
  change C_big ≤ Real.exp (0.1 * s0) at hCbig_le_exp
  change (Real.log s) ^ 2 ≤ Real.exp (0.05 * s0) at hlogs_le_exp01
  have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
  let X₂ := P.image Prod.snd
  let X2h := X₂.filter fun x => u₂ x ∈ W₂_high
  have hX2h_ge : (c_P / (256 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ≤ (X2h.card : ℝ) := by
    have hW2h_D2 : (W₂_high.card : ℝ) * (D₂ : ℝ) ≤ (X2h.card : ℝ) := by
      have hdis : (W₂_high : Set G).PairwiseDisjoint (fun w => X₂.filter fun x => u₂ x = w) :=
          by
        intro a _ b _ hab
        exact disjoint_left.mpr fun x hPbinSpec hright =>
          hab ((Finset.mem_filter.mp hPbinSpec).2.symm.trans (Finset.mem_filter.mp hright).2)
      have hnat : W₂_high.card * D₂ ≤ X2h.card := by
        calc W₂_high.card * D₂ = ∑ _w ∈ W₂_high, D₂ := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ w ∈ W₂_high, (X₂.filter fun x => u₂ x = w).card :=
              Finset.sum_le_sum fun w hw => hW₂_deg w (hW2h_sub hw)
          _ = (W₂_high.biUnion fun w => X₂.filter fun x => u₂ x = w).card :=
              (Finset.card_biUnion hdis).symm
          _ ≤ X2h.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun w hw x hx => by
              obtain ⟨hxX, hxw⟩ := Finset.mem_filter.mp hx
              exact Finset.mem_filter.mpr ⟨hxX, hxw.symm ▸ hw⟩)
      exact_mod_cast hnat
    have hE2_le : (E₁₂_h2.card : ℝ) ≤ (W₁.card : ℝ) * (W₂_high.card : ℝ) := by
      have hsub : E₁₂_h2 ⊆ W₁ ×ˢ W₂_high := fun e he => by
        rw [hE2_eq] at he
        obtain ⟨heE, he2⟩ := Finset.mem_filter.mp he
        exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hE₁₂_sub heE)).1, he2⟩
      have := Finset.card_le_card hsub; rw [Finset.card_product] at this; exact_mod_cast this
    have hchain : (P_bin.card : ℝ) ≤ 16 * (X2h.card : ℝ) * (R_S.card : ℝ) := by
      calc (P_bin.card : ℝ) ≤ 4 * (D₁ : ℝ) * (D₂ : ℝ) * (E₁₂.card : ℝ) := hPbin_le
        _ ≤ 16 * (D₁ : ℝ) * (D₂ : ℝ) * (E₁₂_h2.card : ℝ) := by
            have : (E₁₂.card : ℝ) ≤ 4 * (E₁₂_h2.card : ℝ) := by linarith only [h2b]
            nlinarith only [this, show (0 : ℝ) ≤ (D₁ : ℝ) * (D₂ : ℝ) by positivity]
        _ ≤ 16 * (D₁ : ℝ) * (D₂ : ℝ) * ((W₁.card : ℝ) * (W₂_high.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hE2_le (by positivity)
        _ = 16 * ((W₂_high.card : ℝ) * (D₂ : ℝ)) * ((W₁.card : ℝ) * (D₁ : ℝ)) := by
            ring
        _ ≤ 16 * (X2h.card : ℝ) * (R_S.card : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hW2h_D2 (by norm_num)) hW₁D₁ (by positivity)
              (by positivity)
    have hmul : ((c_P / (256 * (Real.log s) ^ 2)) * (R_S.card : ℝ)) * (R_S.card : ℝ) ≤
        (X2h.card : ℝ) * (R_S.card : ℝ) := by
      have hPbinSpec := hPbin_ge.trans hchain
      linarith only [hPbinSpec,
        show ((c_P / (256 * (Real.log s) ^ 2)) * (R_S.card : ℝ)) * (R_S.card : ℝ) =
          (1 / 16 : ℝ) * ((c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ^ 2) by ring]
    exact le_of_mul_le_mul_right hmul hRSpos
  have h14rD : 14 * r_D + 2 ≤ M_rad * r₀ := by
    have hs_le : (16 : ℝ) * s ^ (4 : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 20) := by
      have h16s : (16 : ℝ) ≤ s ^ (1 : ℝ) :=
        (by norm_num : (16 : ℝ) ≤
          100).trans ((by norm_num at hlogs25; linarith : (100 : ℝ) ≤ Real.log s).trans
          (logs_le_rpow_of_large hs0 hlogs25 (by norm_num)))
      calc (16 : ℝ) * s ^ (4 : ℝ) ≤ s ^ (1 : ℝ) * s ^ (4 : ℝ) :=
          mul_le_mul_of_nonneg_right h16s (by positivity)
        _ = Real.exp (Real.log s * 5) := by
            rw [← Real.rpow_add hs0, Real.rpow_def_of_pos hs0]; norm_num
        _ ≤ Real.exp ((Real.log s) ^ 2 / 20) :=
            Real.exp_le_exp.mpr (by norm_num at hlogs25; nlinarith only [hlogs25])
    have hrlab1 : (1 : ℝ) ≤ (r_lab : ℝ) := by exact_mod_cast (hr0.trans hr0lab)
    have hr_le : ((14 * r_D + 2 : ℕ) : ℝ) ≤ 16 * s ^ (4 : ℝ) * (r_lab : ℝ) := by
      have hs4 : (1 : ℝ) ≤ s ^ (4 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
      push_cast; nlinarith only [hrD_ub, hs4, hrlab1]
    exact_mod_cast (hr_le.trans ((mul_le_mul_of_nonneg_right hs_le (Nat.cast_nonneg
      _)).trans hMrad))
  have h256_exp : 256 * (Real.log s) ^ 2 / c_P ≤ Real.exp (0.5 * s0) := by
    calc 256 * (Real.log s) ^ 2 / c_P = (256 / c_P) * (Real.log s) ^ 2 := by ring
      _ ≤ Real.exp (0.1 * s0) * Real.exp (0.05 * s0) :=
          mul_le_mul (h256c.trans hCbig_le_exp) hlogs_le_exp01 (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (0.15 * s0) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (0.5 * s0) := Real.exp_le_exp.mpr (by linarith only [hs0_ge])
  exact high_right_contradiction hs0 hlogs25 hs0_ge hcP hRSne
    (fun x hx => by obtain ⟨p, hp, rfl⟩ :=
      Finset.mem_image.mp hx; exact hXsub (Finset.mem_product.mp (hPsub hp)).2)
    hFlabD hr_labD hPack hRS_ge hV'_le hFlab_bud hFD_mark hMmark h14rD hθ
    hM2_gt hW2h_sub hW2h_deg u₂ v₂
    (fun x hx => by obtain ⟨p, hp, rfl⟩ :=
      Finset.mem_image.mp hx; exact hu₂ p hp) hX2h_ge h256_exp

/-- Driver for Sub-branch 2c inside `external_of_sparse_pairs`. -/
private lemma low_pair_of_sparse {R_S W₁ W₂ W₁_high W₂_high F_lab F_D : Finset G}
    {P_bin E₁₂ E₁₂_h1 E₁₂_h2 :
      Finset (G × G)} {r_lab r_D K K₀ M₁ M₂ D₁ D₂ : ℕ}
    {s c_P C_big : ℝ}
    (hs0 : 0 < s) (hs1 : 1 < s) (hcP : 0 < c_P)
    (hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s)
    (hs0_ge : (10 ^ 15 : ℝ) ≤ (Real.log s) ^ ((3 : ℝ) / 5))
    (hsq_eps : (16 / tree2Eps 1.01 1.01 + 10) ^ 2 ≤ Real.log s)
    (h256c : 256 / c_P ≤ C_big)
    (hkc : 256 * (tree2K 1.01 1.01 : ℝ) / c_P ≤ C_big)
    (hCbig_le_exp : C_big ≤ Real.exp (0.1 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hCbig_rpow : C_big ≤ s ^ (min (0.001 : ℝ) (tree2Eps 1.01 1.01 / 4)))
    (hlogs_le_exp01 : (Real.log s) ^ 2 ≤ Real.exp (0.05 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hK_ge_K0 : K₀ ≤ K) (hK_rpow_lb : s ^ (0.999999 : ℝ) ≤ (K : ℝ))
    (hRSne : R_S.Nonempty) (hW₁_ne : W₁.Nonempty) (hW₂_ne : W₂.Nonempty)
    (hW₁_leV : (W₁.card : ℝ) ≤ s ^ (1.0000001 : ℝ))
    (hW₂_leV : (W₂.card : ℝ) ≤ s ^ (1.0000001 : ℝ))
    (hRS_le : (R_S.card : ℝ) ≤ s ^ (2 : ℝ))
    (hFlabD : F_lab ⊆ F_D) (hr3D : 3 * r_lab ≤ r_D)
    (hE₁₂_sub : E₁₂ ⊆ W₁ ×ˢ W₂)
    (hE1_mem : ∀ e ∈ E₁₂, e.1 ∈ W₁_high → e ∈ E₁₂_h1)
    (hE2_mem : ∀ e ∈ E₁₂, e.2 ∈ W₂_high → e ∈ E₁₂_h2)
    (h2a : ¬ (1 / 4 : ℝ) * (E₁₂.card : ℝ) ≤ (E₁₂_h1.card : ℝ))
    (h2b : ¬ (1 / 4 : ℝ) * (E₁₂.card : ℝ) ≤ (E₁₂_h2.card : ℝ))
    (hPbin_ge : (c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ^ 2 ≤ (P_bin.card : ℝ))
    (hPbin_le : (P_bin.card : ℝ) ≤ 4 * (D₁ : ℝ) * (D₂ : ℝ) * (E₁₂.card : ℝ))
    (hW₁D₁ : (W₁.card : ℝ) * (D₁ : ℝ) ≤ (R_S.card : ℝ))
    (hW₂D₂ : (W₂.card : ℝ) * (D₂ : ℝ) ≤ (R_S.card : ℝ))
    (hW1_low : ∀ w₁ ∈ W₁ \ W₁_high, ∀ S : Finset G,
      (∀ u ∈ S, u ∈ W₁ ∧ u - w₁ ∈ ballOn F_D r_D) → S.card ≤ M₁)
    (hW2_low : ∀ w₂ ∈ W₂ \ W₂_high, ∀ S : Finset G,
      (∀ v ∈ S, v ∈ W₂ ∧ v - w₂ ∈ ballOn F_D (3 * r_D)) → S.card ≤ M₂)
    (hM1_le : (M₁ : ℝ) ≤
      (W₁.card : ℝ) / (s * Real.exp (20.3 * (Real.log s) ^ ((3 : ℝ) / 5))))
    (hM2_le : (M₂ : ℝ) ≤
      (W₂.card : ℝ) / (s * Real.exp (-19.7 * (Real.log s) ^ ((3 : ℝ) / 5))))
    (hEcov : ∀ e ∈ E₁₂, ∃ z ∈ R_S, e.1 + e.2 - z ∈ ballOn F_lab (3 * r_lab))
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
  let ε2 : ℝ := tree2Eps 1.01 1.01
  have hε2_pos : 0 < ε2 := tree2Eps_pos 1.01 1.01
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
  change (10 ^ 15 : ℝ) ≤ s0 at hs0_ge
  change C_big ≤ Real.exp (0.1 * s0) at hCbig_le_exp
  change (Real.log s) ^ 2 ≤ Real.exp (0.05 * s0) at hlogs_le_exp01
  let W₁_low := W₁ \ W₁_high
  let W₂_low := W₂ \ W₂_high
  let E'₁₂ := E₁₂.filter fun e => e.1 ∈ W₁_low ∧ e.2 ∈ W₂_low
  have hE'_half : (1 / 2 : ℝ) * (E₁₂.card : ℝ) ≤ (E'₁₂.card : ℝ) := by
    have hcov : E₁₂ ⊆ E'₁₂ ∪ (E₁₂_h1 ∪ E₁₂_h2) := fun e he => by
      by_cases hW₁_mem : e.1 ∈ W₁_high
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hE1_mem e he hW₁_mem))
      · by_cases hright : e.2 ∈ W₂_high
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hE2_mem e he hright))
        · have heW := Finset.mem_product.mp (hE₁₂_sub he)
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨he, Finset.mem_sdiff.mpr ⟨heW.1, hW₁_mem⟩, Finset.mem_sdiff.mpr ⟨heW.2,
              hright⟩⟩)
    have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hright := Finset.card_union_le E₁₂_h1 E₁₂_h2
    have hR : (E₁₂.card : ℝ) ≤
        (E'₁₂.card : ℝ) + (E₁₂_h1.card : ℝ) + (E₁₂_h2.card : ℝ) := by
      have : E₁₂.card ≤ E'₁₂.card + E₁₂_h1.card + E₁₂_h2.card := by omega
      exact_mod_cast this
    linarith only [hR, lt_of_not_ge h2a, lt_of_not_ge h2b]
  have hE'_dens : (c_P / (128 * (Real.log s) ^ 2)) * ((W₁.card : ℝ) * (W₂.card : ℝ)) ≤
      (E'₁₂.card : ℝ) := by
    have hmul : (W₁.card : ℝ) * (W₂.card : ℝ) * (P_bin.card : ℝ) ≤
        4 * (R_S.card : ℝ) ^ 2 * (E₁₂.card : ℝ) := by
      calc _ ≤
          (W₁.card : ℝ) * (W₂.card : ℝ) *
          (4 * (D₁ : ℝ) * (D₂ : ℝ) * (E₁₂.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hPbin_le (by positivity)
        _ = 4 * (((W₁.card : ℝ) * (D₁ : ℝ)) * ((W₂.card : ℝ) * (D₂ : ℝ))) *
            (E₁₂.card : ℝ) := by ring
        _ ≤ 4 * ((R_S.card : ℝ) * (R_S.card : ℝ)) * (E₁₂.card : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul hW₁D₁ hW₂D₂ (by positivity) (by positivity))
                (by norm_num)) (Nat.cast_nonneg _)
        _ = 4 * (R_S.card : ℝ) ^ 2 * (E₁₂.card : ℝ) := by ring
    have hright : (c_P / (64 * (Real.log s) ^ 2)) * ((W₁.card : ℝ) * (W₂.card : ℝ)) *
        (R_S.card : ℝ) ^ 2 ≤
        (E₁₂.card : ℝ) * (R_S.card : ℝ) ^ 2 := by
      have hW₁_mem :=
          mul_le_mul_of_nonneg_left hPbin_ge (by positivity : 0 ≤ (W₁.card : ℝ) *
          (W₂.card : ℝ))
      have hre1 : (c_P / (64 * (Real.log s) ^ 2)) * ((W₁.card : ℝ) * (W₂.card : ℝ)) *
          (R_S.card : ℝ) ^ 2 =
          (1 / 4 : ℝ) *
            ((W₁.card : ℝ) * (W₂.card : ℝ) *
            ((c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ^ 2)) := by
        ring
      have hre2 : (E₁₂.card : ℝ) * (R_S.card : ℝ) ^ 2 =
          (1 / 4 : ℝ) * (4 * (R_S.card : ℝ) ^ 2 * (E₁₂.card : ℝ)) := by ring
      linarith only [hW₁_mem.trans hmul, hre1, hre2]
    have hE12_ge := le_of_mul_le_mul_right hright (sq_pos_of_pos hRSpos)
    have hre3 : (c_P / (128 * (Real.log s) ^ 2)) * ((W₁.card : ℝ) * (W₂.card : ℝ)) =
        (1 / 2 : ℝ) *
          ((c_P / (64 * (Real.log s) ^ 2)) * ((W₁.card : ℝ) * (W₂.card : ℝ))) := by ring
    linarith only [hE'_half, hE12_ge, hre3]
  have hk_exp : 256 * ((tree2K 1.01 1.01 : ℝ) * (Real.log s) ^ 2) / c_P ≤ Real.exp (0.6 * s0) :=
      by
    calc 256 * ((tree2K 1.01 1.01 : ℝ) * (Real.log s) ^ 2) / c_P
        = (256 * (tree2K 1.01 1.01 : ℝ) / c_P) * (Real.log s) ^ 2 := by ring
      _ ≤ Real.exp (0.1 * s0) * Real.exp (0.05 * s0) :=
          mul_le_mul (hkc.trans hCbig_le_exp) hlogs_le_exp01 (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (0.15 * s0) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (0.6 * s0) := Real.exp_le_exp.mpr (by linarith only [hs0_ge])
  have h256_rpow : 256 * (Real.log s) ^ 2 / c_P ≤ s ^ (0.999999 * ε2) := by
    have h256_s : 256 / c_P ≤ s ^ (ε2 / 4) :=
      h256c.trans (hCbig_rpow.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (min_le_right _ _)))
    have hlog2 : (Real.log s) ^ 2 ≤ s ^ (ε2 / 2) := by
      have hsqrt : 16 / ε2 + 10 ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.le_sqrt (by positivity) hlogs_pos.le).mpr hsq_eps
      have hll : Real.log (Real.log s) ≤ 2 * (Real.log s) ^ ((1 : ℝ) / 2) :=
        log_le_two_sqrt hlogs_pos
      have hprod : (16 / ε2) * (Real.log s) ^ ((1 : ℝ) / 2) ≤ Real.log s := by
        calc (16 / ε2) * (Real.log s) ^ ((1 : ℝ) / 2)
            ≤ (Real.log s) ^ ((1 : ℝ) / 2) * (Real.log s) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (by linarith only [hsqrt]) (by positivity)
          _ = Real.log s := by rw [← Real.rpow_add hlogs_pos]; norm_num
      have h2log : 2 * Real.log (Real.log s) ≤ (ε2 / 2) * Real.log s := by
        have hm := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ ε2 / 4)
        have hs' : (ε2 / 4) * ((16 / ε2) * (Real.log s) ^ ((1 : ℝ) / 2)) =
            4 * (Real.log s) ^ ((1 : ℝ) / 2) := by
          rw [← mul_assoc, div_mul_div_comm, mul_comm ε2 16, mul_div_mul_right _ _ hε2_pos.ne']
          norm_num
        have hle' := mul_le_mul_of_nonneg_right (by linarith only [hε2_pos] : ε2 / 4 ≤ ε2 / 2)
          hlogs_pos.le
        linarith only [hm, hs', hll, hle']
      calc (Real.log s) ^ 2 = Real.exp (Real.log ((Real.log s) ^ 2)) :=
            (Real.exp_log (pow_pos hlogs_pos 2)).symm
        _ = Real.exp (2 * Real.log (Real.log s)) := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ Real.exp (Real.log s * (ε2 / 2)) := Real.exp_le_exp.mpr (by linarith only [h2log])
        _ = s ^ (ε2 / 2) := (Real.rpow_def_of_pos hs0 _).symm
    calc 256 * (Real.log s) ^ 2 / c_P = (256 / c_P) * (Real.log s) ^ 2 := by ring
      _ ≤ s ^ (ε2 / 4) * s ^ (ε2 / 2) := mul_le_mul h256_s hlog2 (sq_nonneg _) (by positivity)
      _ = s ^ (3 * ε2 / 4) := by rw [← Real.rpow_add hs0]; congr 1; ring
      _ ≤ s ^ (0.999999 * ε2) :=
          Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith only [hε2_pos])
  exact low_pair_contradiction hs0 hs1 hcP hlogs25 hK_ge_K0 hK_rpow_lb hW₁_ne hW₂_ne
    hW₁_leV hW₂_leV hRS_le hFlabD hr3D Finset.sdiff_subset Finset.sdiff_subset
    (fun e he => Finset.mem_product.mpr (Finset.mem_filter.mp he).2)
    (fun e he => hEcov e (Finset.mem_filter.mp he).1)
    (fun w₁ hw₁ => hW1_low w₁ hw₁ _ fun u hu =>
      ⟨Finset.sdiff_subset (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩)
    (fun w₂ hw₂ => hW2_low w₂ hw₂ _ fun v hv =>
      ⟨Finset.sdiff_subset (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2⟩)
    hM1_le hM2_le hE'_dens hk_exp h256_rpow hFD_cap h2ary

/-- The reduction from sparse pairs `P ⊆ X ×ˢ X`: runs dyadic degree binning, either wins with
`W₁` (when `|W₁| ≤ s exp(20.3 s₀)`) or with `S₁` (when `W₁_high` carries
  `≥ 1/4` of edges),
rules out `W₂_high` via `PackingHalted` on `R_S`, and contradicts
`two_ary_stationary_contradiction 1.01 1.01` on `W₁_low ×ˢ W₂_low`. -/
theorem external_of_sparse_pairs {c_P : ℝ} (hcP : 0 < c_P) :
    ∃ (C_r S₀ : ℝ), 1 ≤ C_r ∧ 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R_S X V V'_raw F₀ F_lab : Finset G} {r₀ r_lab M_mark M_rad : ℕ} {θ s : ℝ},
        S₀ ≤ s →
        let s0 : ℝ := (Real.log s) ^ ((3 : ℝ) / 5)
        R_S.Nonempty → X ⊆ R_S → (0 : G) ∈ V → F₀ ⊆ F_lab → 1 ≤ r₀ →
          r₀ ≤ r_lab →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
        s ^ (2 : ℝ) * Real.exp (-1002 * s0) ≤ (R_S.card : ℝ) →
        (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
        (V'_raw.card : ℝ) ≤ s ^ (1.0000001 : ℝ) →
        (F_lab.card : ℝ) ≤ s ^ (2 : ℝ) →
        ((F_lab \ F₀).card : ℝ) ≤ (1 / 2 : ℝ) * (M_mark : ℝ) →
        (0.9 : ℝ) * s * Real.exp (-19.2 * s0) ≤ (M_mark : ℝ) →
        Real.exp ((Real.log s) ^ 2 / 20) * (r_lab : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
        θ ≤ Real.exp (-2 * s0) →
        ∀ (u₁ v₁ u₂ v₂ : G → G) (P : Finset (G × G)),
          P ⊆ X ×ˢ X → c_P * (R_S.card : ℝ) ^ 2 ≤ (P.card : ℝ) →
          (∀ p ∈ P, u₁ p.1 ∈ V'_raw ∧ v₁ p.1 ∈ V'_raw ∧
            p.1 - (u₁ p.1 + v₁ p.1) ∈ ballOn F_lab r_lab ∧
            v₁ p.1 ∈ V + ballOn F_lab r_lab ∧
            ((X.filter fun x =>
              u₁ x = u₁ p.1).card : ℝ) ≤ (R_S.card : ℝ) / (s * Real.exp (19.8 * s0))) →
          (∀ p ∈ P, u₂ p.2 ∈ V'_raw ∧ v₂ p.2 ∈ V'_raw ∧
            p.2 - (u₂ p.2 + v₂ p.2) ∈ ballOn F_lab r_lab ∧
            ((X.filter fun x =>
              u₂ x = u₂ p.2).card : ℝ) ≤ (R_S.card : ℝ) / (s * Real.exp (19.8 * s0))) →
          (∀ p ∈ P, u₁ p.1 + u₂ p.2 ∈ R_S + ballOn F_lab (3 * r_lab)) →
          ∃ (V_add F_out : Finset G) (r_out : ℕ),
            F_lab ⊆ F_out ∧ r_lab ≤ r_out ∧
            (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
            ((F_out \ F_lab).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) ∧
            (r_out : ℝ) ≤ s ^ C_r * (r_lab : ℝ) ∧
            (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
              ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ) := by
  obtain ⟨K₀, hK₀_2, h2ary⟩ :=
      two_ary_stationary_contradiction 1.01 1.01 (by norm_num) (by norm_num)
  let R_max : ℕ := 4 * 2 ^ tree2Height 1.01 1.01
  let k2 : ℕ := tree2K 1.01 1.01
  let ε2 : ℝ := tree2Eps 1.01 1.01
  let C0_2 : ℝ := tree2C0 1.01 1.01
  have hε2_pos : 0 < ε2 := tree2Eps_pos 1.01 1.01
  have hC0_ge1 : 1 ≤ C0_2 := by
    have htree2K_one : 1 ≤ tree2K 1.01 1.01 := le_trans (by decide) (tree2K_ge_two 1.01 1.01)
    have htree2Heigh_one : 1 ≤ 2 ^ (2 ^ tree2Height 1.01 1.01) := Nat.one_le_pow _ _ (by decide)
    dsimp only [C0_2, tree2C0]
    have hthird : (1 : ℝ) ≤
        ((16 * tree2K 1.01 1.01 ^ 2 * 2 ^ (2 ^ tree2Height 1.01 1.01) : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith [htree2K_one, htree2Heigh_one] :
        1 ≤ 16 * tree2K 1.01 1.01 ^ 2 * 2 ^ (2 ^ tree2Height 1.01 1.01))
    exact one_le_pow₀ hthird
  let C_ins : ℝ :=
      ((R_max + 1 : ℕ) : ℝ) ^ 4 * (64 * (3 : ℝ) ^ R_max * C0_2 * (40 * (R_max : ℝ) + 10))
  let C_big : ℝ := max (max C_ins (max (1000 / c_P) (2 * (K₀ : ℝ) + 100)))
    (max (10000 * (k2 : ℝ) / c_P + 100) (100 * (R_max : ℝ) + 100))
  have hCbig_pos : 0 < C_big :=
      lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
  let L_thr : ℝ := max (max ((10 : ℝ) ^ (25 : ℕ)) C_big)
    (max (max ((Real.log (C_big + 10) + 10) / (min (0.001 : ℝ) (ε2 / 4))) ((16 / ε2 + 10) ^ 2))
      ((Real.log (C_big + 10) + 10) ^ 2))
  let S₀ : ℝ := Real.exp L_thr
  refine ⟨6, S₀, by norm_num, by
    have hconst_le : (2 : ℝ) ≤ L_thr :=
      (by norm_num : (2 : ℝ) ≤
        (10 : ℝ) ^ (25 : ℕ)).trans ((le_max_left _ _).trans (le_max_left _ _))
    have := Real.add_one_le_exp L_thr; dsimp only [S₀]; linarith, ?_⟩
  intro G _ _ R_S X V V'_raw F₀ F_lab r₀ r_lab M_mark M_rad θ s hs s0
    hRSne hXsub h0V hF0lab hr0 hr0lab hPack hRS_ge hRS_le hV'_le hFlab_le hFlab_bud hMmark
    hMrad hθ u₁ v₁ u₂ v₂ P hPsub hPdens hu₁ hu₂ hsumP
  classical
  have hlogs : L_thr ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs25 : (10 : ℝ) ^ (25 : ℕ) ≤ Real.log s :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hlogs)
  have hCbig_logs : C_big ≤ Real.log s :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hlogs)
  have hlogs_pos : 0 < Real.log s := by norm_num at hlogs25; linarith
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs
  have hs1 : 1 < s := by
    have := Real.exp_lt_exp.mpr hlogs_pos; rwa [Real.exp_zero, Real.exp_log hs0] at this
  have hs_exp100 : Real.exp 100 ≤ s := by
    rw [← Real.exp_log hs0]; exact Real.exp_le_exp.mpr (by norm_num at hlogs25; linarith)
  have hs0_ge : (10 ^ 15 : ℝ) ≤ s0 := by
    have hpow_le : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) ≤ s0 :=
      Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
    have hpow_eq : ((10 : ℝ) ^ (25 : ℕ)) ^ ((3 : ℝ) / 5) = (10 ^ 15 : ℝ) := by
      rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith only [hpow_le, hpow_eq]
  have hCbig_le_exp : C_big ≤ Real.exp (0.1 * s0) := by
    have hsq : (Real.log (C_big + 10) + 10) ^ 2 ≤ Real.log s :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlogs
    have hnn : 0 ≤ Real.log (C_big + 10) + 10 := by
      have : 0 ≤ Real.log (C_big + 10) := Real.log_nonneg (by linarith only [hCbig_pos])
      linarith
    have hsqrt : Real.log (C_big + 10) + 10 ≤ (Real.log s) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact (Real.le_sqrt hnn hlogs_pos.le).mpr hsq
    have hlogs_le : 10 * (Real.log s) ^ ((1 : ℝ) / 2) ≤ s0 := by
      have h_10b : (10 : ℝ) ≤ (Real.log s) ^ ((1 : ℝ) / 10) := by
        have hpow_le : ((10 : ℝ) ^ (25 : ℕ)) ^ ((1 : ℝ) / 10) ≤
            (Real.log s) ^ ((1 : ℝ) / 10) :=
          Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
        have hconst_le : (10 : ℝ) ≤ ((10 : ℝ) ^ (25 : ℕ)) ^ ((1 : ℝ) / 10) := by
          rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]
          exact (by norm_num : (10 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ)).trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
        exact hconst_le.trans hpow_le
      calc 10 * (Real.log s) ^ ((1 : ℝ) / 2)
          ≤ (Real.log s) ^ ((1 : ℝ) / 10) * (Real.log s) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h_10b (by positivity)
          _ = s0 := by rw [← Real.rpow_add hlogs_pos]; dsimp only [s0]; norm_num
    have hle : Real.log C_big ≤ 0.1 * s0 := by
      have := Real.log_le_log hCbig_pos (by linarith : C_big ≤ C_big + 10)
      linarith only [this, hsqrt, hlogs_le]
    rw [← Real.exp_log hCbig_pos]; exact Real.exp_le_exp.mpr hle
  have hCbig_rpow : C_big ≤ s ^ (min (0.001 : ℝ) (ε2 / 4)) := by
    have hlogC_le : (Real.log (C_big + 10) + 10) / min (0.001 : ℝ) (ε2 / 4) ≤ Real.log s :=
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hlogs
    have hmin_pos : 0 < min (0.001 : ℝ) (ε2 / 4) := lt_min (by norm_num) (by positivity)
    have hdiv := (div_le_iff₀ hmin_pos).mp hlogC_le
    have hlogC_le' : Real.log C_big ≤ Real.log (C_big + 10) :=
      Real.log_le_log hCbig_pos (by linarith)
    rw [Real.rpow_def_of_pos hs0, ← Real.exp_log hCbig_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hdiv, hlogC_le'])
  have hRSpos : (0 : ℝ) < (R_S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRSne)
  have hlogs_le_exp01 : (Real.log s) ^ 2 ≤ Real.exp (0.05 * s0) := by
    have hloglog_le : 2 * Real.log (Real.log s) ≤ 0.05 * s0 := by
      have hloglog_le' : Real.log (Real.log s) ≤ 2 * (Real.log s) ^ ((1 : ℝ) / 2) :=
          log_le_two_sqrt hlogs_pos
      have hlogs_le' : (80 : ℝ) * (Real.log s) ^ ((1 : ℝ) / 2) ≤ s0 := by
        have hroot : (80 : ℝ) ≤ (Real.log s) ^ ((1 : ℝ) / 10) := by
          have hpow_le : ((10 : ℝ) ^ (25 : ℕ)) ^ ((1 : ℝ) / 10) ≤
              (Real.log s) ^ ((1 : ℝ) / 10) :=
            Real.rpow_le_rpow (by positivity) hlogs25 (by norm_num)
          have hconst_le : (80 : ℝ) ≤ ((10 : ℝ) ^ (25 : ℕ)) ^ ((1 : ℝ) / 10) := by
            rw [← Real.rpow_natCast (10 : ℝ) 25, ← Real.rpow_mul (by norm_num)]
            have hconst_eq : (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) := by norm_num
            have hpow : (10 : ℝ) ^ (2 : ℝ) ≤
                (10 : ℝ) ^ (((25 : ℕ) : ℝ) * ((1 : ℝ) / 10)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            linarith only [hconst_eq, hpow]
          exact hconst_le.trans hpow_le
        calc 80 * (Real.log s) ^ ((1 : ℝ) / 2)
            ≤ (Real.log s) ^ ((1 : ℝ) / 10) * (Real.log s) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hroot (by positivity)
          _ = s0 := by rw [← Real.rpow_add hlogs_pos]; dsimp only [s0]; norm_num
      linarith only [hloglog_le', hlogs_le']
    rw [← Real.exp_log (pow_pos hlogs_pos 2), Real.log_pow]
    exact Real.exp_le_exp.mpr (by push_cast; linarith only [hloglog_le])
  -- Dyadic degree binning on `P ⊆ X ×ˢ X`.
  let X₁ := P.image Prod.fst
  let X₂ := P.image Prod.snd
  let D_cap : ℝ := (R_S.card : ℝ) / (s * Real.exp (19.8 * s0))
  obtain ⟨D₁, D₂, P_bin, W₁, W₂, E₁₂, hD₁1, hD₂1, hD₁_cap, hD₂_cap, hPbin_sub,
      hPbin_ge,
    hW₁_eq, hW₂_eq, hE₁₂_eq, hE₁₂_sub, hW₁_deg, hW₂_deg, hW₁D₁, hW₂D₂,
      hPbin_le⟩ :=
    dyadic_bin_pairs hcP hs_exp100 hRSne hXsub hRS_le hPsub hPdens
      (fun p hp => (hu₁ p hp).2.2.2.2) (fun p hp => (hu₂ p hp).2.2.2)
  have hW₁_subV : W₁ ⊆ V'_raw := fun w hw => by
    rw [hW₁_eq] at hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw; exact (hu₁ p (hPbin_sub hp)).1
  have hW₂_subV : W₂ ⊆ V'_raw := fun w hw => by
    rw [hW₂_eq] at hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw; exact (hu₂ p (hPbin_sub hp)).1
  have hPbin_ne : P_bin.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (P_bin.card : ℝ) := lt_of_lt_of_le (by positivity) hPbin_ge
    exact_mod_cast this)
  have hW₁_ne : W₁.Nonempty := by
    obtain ⟨p, hp⟩ := hPbin_ne; exact ⟨u₁ p.1, hW₁_eq ▸ Finset.mem_image_of_mem _ hp⟩
  have hW₂_ne : W₂.Nonempty := by
    obtain ⟨p, hp⟩ := hPbin_ne; exact ⟨u₂ p.2, hW₂_eq ▸ Finset.mem_image_of_mem _ hp⟩
  have hcP_vs_log4 : (1 / (10 ^ 7 * (Real.log s) ^ 4)) ≤ c_P / (256 * (Real.log s) ^ 2) := by
    have hc_le : 1000 / c_P ≤ Real.log s :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hCbig_logs
    have hmul : 256 ≤ c_P * (10 ^ 7 * (Real.log s) ^ 2) := by
      have hconst_le : 1000 ≤ Real.log s * c_P := (div_le_iff₀ hcP).mp hc_le
      have hlog1 : (1 : ℝ) ≤ Real.log s := by norm_num at hlogs25; linarith
      nlinarith only [hconst_le, hlog1, hcP]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (Real.log s) ^ 4 = (Real.log s) ^ 2 * (Real.log s) ^ 2 := by ring
    rw [hpow]; nlinarith only [hmul, sq_nonneg (Real.log s)]
  have coverSmallSide (hW₁_small : (W₁.card : ℝ) ≤ s * Real.exp (20.3 * s0)) :
    ∃ (V_add F_out : Finset G) (r_out : ℕ),
      F_lab ⊆ F_out ∧ r_lab ≤ r_out ∧
      (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
      ((F_out \ F_lab).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) ∧
      (r_out : ℝ) ≤ s ^ (6 : ℝ) * (r_lab : ℝ) ∧
      (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
        ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ) := by
    let X₁_bin := P_bin.image Prod.fst
    have hX₁_cov : X₁_bin ⊆
        R_S ∩ ((V ∪ W₁) + (V ∪ W₁) + ballOn F_lab (2 * r_lab)) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have hpP := hPbin_sub hp
      refine Finset.mem_inter.mpr ⟨hXsub (Finset.mem_product.mp (hPsub hpP)).1, ?_⟩
      obtain ⟨v₀, hv₀, e₁, he₁, hve⟩ := Finset.mem_add.mp (hu₁ p hpP).2.2.2.1
      have hu_mem : u₁ p.1 ∈ V ∪ W₁ :=
        Finset.mem_union_right _ (hW₁_eq ▸ Finset.mem_image_of_mem _ hp)
      have hv_mem : v₀ ∈ V ∪ W₁ := Finset.mem_union_left _ hv₀
      have herr := add_mem_ballOn (hu₁ p hpP).2.2.1 he₁
      rw [← two_mul] at herr
      rw [show p.1 =
        (u₁ p.1 + v₀) + ((p.1 - (u₁ p.1 + v₁ p.1)) + e₁) by rw [← hve]; abel]
      exact Finset.add_mem_add (Finset.add_mem_add hu_mem hv_mem) herr
    have hX₁_ge : (c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ≤ (X₁_bin.card : ℝ) :=
        by
      have hsub : P_bin ⊆ X₁_bin ×ˢ R_S := fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
          hXsub (Finset.mem_product.mp (hPsub (hPbin_sub hp))).2⟩
      have hc : (P_bin.card : ℝ) ≤ (X₁_bin.card : ℝ) * (R_S.card : ℝ) := by
        have := Finset.card_le_card hsub; rw [Finset.card_product] at this; exact_mod_cast this
      have hmul : ((c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ)) * (R_S.card : ℝ) ≤
          (X₁_bin.card : ℝ) * (R_S.card : ℝ) := by
        linarith only [hPbin_ge, hc,
          show ((c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ)) * (R_S.card : ℝ) =
            (c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ) ^ 2 by ring]
      exact le_of_mul_le_mul_right hmul hRSpos
    refine ⟨W₁, F_lab, 2 * r_lab, Subset.rfl, by omega,
      hW₁_small.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs0_ge])) hs0.le),
      by simp, ?_, ?_⟩
    · have h2s : (2 : ℝ) ≤ s ^ (6 : ℝ) :=
        (by norm_num : (2 : ℝ) ≤ 100).trans (by
          have : (100 : ℝ) ≤ Real.log s := by norm_num at hlogs25; linarith
          exact this.trans (logs_le_rpow_of_large hs0 hlogs25 (by norm_num)))
      push_cast; exact mul_le_mul_of_nonneg_right h2s (Nat.cast_nonneg _)
    · have hc1 : (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
          (c_P / (16 * (Real.log s) ^ 2)) * (R_S.card : ℝ) := by
        have hc_le' : c_P / (256 * (Real.log s) ^ 2) ≤ c_P / (16 * (Real.log s) ^ 2) :=
          div_le_div_of_nonneg_left hcP.le (by positivity) (by nlinarith [sq_nonneg (Real.log s)])
        exact mul_le_mul_of_nonneg_right (hcP_vs_log4.trans hc_le') hRSpos.le
      exact hc1.trans (hX₁_ge.trans (by exact_mod_cast Finset.card_le_card hX₁_cov))
  have coverLargeSide (hW₁_small : ¬ (W₁.card : ℝ) ≤ s * Real.exp (20.3 * s0)) :
    ∃ (V_add F_out : Finset G) (r_out : ℕ),
      F_lab ⊆ F_out ∧ r_lab ≤ r_out ∧
      (V_add.card : ℝ) ≤ s * Real.exp (20.5 * s0) ∧
      ((F_out \ F_lab).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) ∧
      (r_out : ℝ) ≤ s ^ (6 : ℝ) * (r_lab : ℝ) ∧
      (1 / (10 ^ 7 * (Real.log s) ^ 4)) * (R_S.card : ℝ) ≤
        ((R_S ∩ ((V ∪ V_add) + (V ∪ V_add) + ballOn F_out r_out)).card : ℝ) := by
    push Not at hW₁_small
    -- Build insertion ball `(F_D, r_D)` at `K = ⌈s exp(-20.2 s0)⌉`.
    let K : ℕ := Nat.ceil (s * Real.exp (-20.2 * s0))
    have hK_ge : s * Real.exp (-20.2 * s0) ≤ (K : ℝ) := Nat.le_ceil _
    have hK_rpow_lb : s ^ (0.999999 : ℝ) ≤ (K : ℝ) := by
      have hs0_le : 20.2 * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s :=
        mul_s0_le_tiny_logs hlogs25 (by norm_num)
      have hs_le : s ^ (0.999999 : ℝ) ≤ s * Real.exp (-20.2 * s0) := by
        calc s ^ (0.999999 : ℝ) = Real.exp (Real.log s * 0.999999) := Real.rpow_def_of_pos hs0 _
          _ ≤ Real.exp (Real.log s + (-20.2 * s0)) :=
            Real.exp_le_exp.mpr (by linarith only [hs0_le])
          _ = s * Real.exp (-20.2 * s0) := by rw [Real.exp_add, Real.exp_log hs0]
      exact hs_le.trans hK_ge
    have hK1 : 1 ≤ K := by
      have hpos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (by positivity) hK_rpow_lb
      exact_mod_cast hpos
    have h1_le_se : (1 : ℝ) ≤ s * Real.exp (-20.2 * s0) := by
      have hs0_le : 20.2 * s0 ≤ (10 : ℝ) ^ (-6 : ℤ) * Real.log s :=
        mul_s0_le_tiny_logs hlogs25 (by norm_num)
      calc (1 : ℝ) ≤ s ^ (0.999999 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
        _ = Real.exp (Real.log s * 0.999999) := Real.rpow_def_of_pos hs0 _
        _ ≤ Real.exp (Real.log s + (-20.2 * s0)) :=
          Real.exp_le_exp.mpr (by linarith only [hs0_le])
        _ = s * Real.exp (-20.2 * s0) := by rw [Real.exp_add, Real.exp_log hs0]
    have hK_le : (K : ℝ) ≤ 2 * s * Real.exp (-20.2 * s0) := by
      have hadd := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s * Real.exp (-20.2 * s0))
      dsimp only [K]; linarith only [hadd, h1_le_se]
    have hK_ge_K0 : K₀ ≤ K := by
      have hK₀_le : (K₀ : ℝ) ≤ C_big := by
        have : (K₀ : ℝ) ≤ 2 * (K₀ : ℝ) + 100 := by
            linarith [Nat.cast_nonneg (α := ℝ) K₀]
        exact this.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
      have hC_le : C_big ≤ s ^ (0.999999 : ℝ) :=
        hCbig_rpow.trans
          (Real.rpow_le_rpow_of_exponent_le hs1.le ((min_le_left _ _).trans (by norm_num)))
      exact_mod_cast (hK₀_le.trans (hC_le.trans hK_rpow_lb))
    obtain ⟨F_D, r_D, hFlabD, hr6D, hFD_diff, hrD_le, hFD_cap⟩ :=
      exists_two_alphabet_insertion_ball (W₁ - W₁) W₁ W₂ F_lab (r₀ := 6 * r_lab) (K := K)
        (R_max := R_max) (rad_mult := R_max) (C₀ := C0_2) hW₁_ne hW₂_ne
        (by have : 1 ≤ r_lab := hr0.trans hr0lab; omega) hK1 hC0_ge1
    have hW₁_leV : (W₁.card : ℝ) ≤ s ^ (1.0000001 : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hW₁_subV : (W₁.card : ℝ) ≤
        (V'_raw.card : ℝ)).trans hV'_le
    have hW₂_leV : (W₂.card : ℝ) ≤ s ^ (1.0000001 : ℝ) :=
      (by exact_mod_cast Finset.card_le_card hW₂_subV : (W₂.card : ℝ) ≤
        (V'_raw.card : ℝ)).trans hV'_le
    obtain ⟨hFD_mark, hrD_ub⟩ := external_insertion_bounds hs0 hs1 hlogs25 hs0_ge h1_le_se hK_le
      rfl ((le_max_left _ _).trans (le_max_left _ _))
      ((by linarith [Nat.cast_nonneg (α := ℝ) R_max] : 12 * (R_max : ℝ) ≤
        100 * (R_max : ℝ) + 100).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
      hC0_ge1 hCbig_le_exp hCbig_rpow hlogs_le_exp01 hW₁_ne hW₁_leV hW₂_leV hFlabD
      (hr0.trans hr0lab) hFlab_le hMmark hFD_diff hrD_le
    -- Define `M₁, M₂` and high/low degree subsets `W₁_high`, `W₂_high` using opaque ball
    -- bindings.
    obtain ⟨B₁, hB₁⟩ : ∃ B : Finset G, B = ballOn F_D r_D := ⟨_, rfl⟩
    obtain ⟨B₂, hB₂⟩ : ∃ B : Finset G, B = ballOn F_D (3 * r_D) := ⟨_, rfl⟩
    let M₁ : ℕ := Nat.floor ((W₁.card : ℝ) / (s * Real.exp (20.3 * s0)))
    let M₂ : ℕ := Nat.floor ((W₂.card : ℝ) / (s * Real.exp (-19.7 * s0)))
    let W₁_high := W₁.filter fun w => M₁ < (W₁.filter fun u => u - w ∈ B₁).card
    let W₂_high := W₂.filter fun w => M₂ < (W₂.filter fun v => v - w ∈ B₂).card
    have hW₁_high_deg : ∀ w ∈ W₁_high, M₁ <
        (W₁.filter fun u => u - w ∈ ballOn F_D r_D).card := by
      intro w hw
      exact ((Finset.mem_filter.mp hw).2).trans_le (Finset.card_le_card fun u hu =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
          hB₁ ▸ (Finset.mem_filter.mp hu).2⟩)
    have hW₂_high_deg : ∀ w ∈ W₂_high,
        M₂ < (W₂.filter fun v => v - w ∈ ballOn F_D (3 * r_D)).card := by
      intro w hw
      exact ((Finset.mem_filter.mp hw).2).trans_le (Finset.card_le_card fun v hv =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
          hB₂ ▸ (Finset.mem_filter.mp hv).2⟩)
    have hW₁_low_deg : ∀ w₁ ∈ W₁ \ W₁_high, ∀ S : Finset G,
        (∀ u ∈ S, u ∈ W₁ ∧ u - w₁ ∈ ballOn F_D r_D) → S.card ≤ M₁ := by
      intro w₁ hw₁ S hS
      have hle : S.card ≤ (W₁.filter fun u => u - w₁ ∈ B₁).card :=
        Finset.card_le_card fun u hu =>
          Finset.mem_filter.mpr ⟨(hS u hu).1, hB₁.symm ▸ (hS u hu).2⟩
      exact hle.trans (not_lt.mp fun hgt =>
        (Finset.mem_sdiff.mp hw₁).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw₁).1,
          hgt⟩))
    have hW₂_low_deg : ∀ w₂ ∈ W₂ \ W₂_high, ∀ S : Finset G,
        (∀ v ∈ S, v ∈ W₂ ∧ v - w₂ ∈ ballOn F_D (3 * r_D)) → S.card ≤ M₂ := by
      intro w₂ hw₂ S hS
      have hle : S.card ≤ (W₂.filter fun v => v - w₂ ∈ B₂).card :=
        Finset.card_le_card fun v hv =>
          Finset.mem_filter.mpr ⟨(hS v hv).1, hB₂.symm ▸ (hS v hv).2⟩
      exact hle.trans (not_lt.mp fun hgt =>
        (Finset.mem_sdiff.mp hw₂).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw₂).1,
          hgt⟩))
    let E₁₂_h1 := E₁₂.filter fun e => e.1 ∈ W₁_high
    let E₁₂_h2 := E₁₂.filter fun e => e.2 ∈ W₂_high
    by_cases h2a : (1 / 4 : ℝ) * (E₁₂.card : ℝ) ≤ (E₁₂_h1.card : ℝ)
    · -- Sub-branch 2a: cover `W₁_high` by `S₁` via `high_left_of_sparse`.
      exact high_left_of_sparse hs0 hlogs25 hs0_ge hcP_vs_log4 hRSne hW₁_ne hXsub hPsub hFlabD
        (by omega) hFD_mark hrD_ub (Finset.filter_subset _ _) hW₁_high_deg
        (Nat.lt_floor_add_one _)
        (fun e he => by
          obtain ⟨heE, he1⟩ := Finset.mem_filter.mp he
          exact Finset.mem_product.mpr ⟨he1, (Finset.mem_product.mp (hE₁₂_sub heE)).2⟩)
        h2a hPbin_ge hPbin_le hW₂D₂ u₁ v₁ hW₁_deg
        (fun p hp => ⟨(hu₁ p hp).2.2.1, (hu₁ p hp).2.2.2.1⟩)
    · by_cases h2b : (1 / 4 : ℝ) * (E₁₂.card : ℝ) ≤ (E₁₂_h2.card : ℝ)
      · -- Sub-branch 2b: contradict `PackingHalted` via `high_right_of_sparse`.
        exfalso
        have h256c : 256 / c_P ≤ C_big :=
          ((div_le_div_of_nonneg_right (by norm_num : (256 : ℝ) ≤ 1000) hcP.le).trans
            ((le_max_left _ _).trans (le_max_right _ _))).trans (le_max_left _ _)
        exact high_right_of_sparse hs0 hs1 hlogs25 hs0_ge hcP hRSne hXsub hPsub hFlabD
          hr0 hr0lab (by omega) hPack hRS_ge hV'_le hFlab_bud hFD_mark hMmark hMrad hθ hrD_ub
          h256c hCbig_le_exp hlogs_le_exp01 (Nat.lt_floor_add_one _) (Finset.filter_subset _ _)
          hW₂_high_deg hE₁₂_sub rfl h2b hPbin_ge hPbin_le hW₁D₁
          u₂ v₂ hW₂_deg (fun p hp => ⟨(hu₂ p hp).2.1, (hu₂ p hp).2.2.1⟩)
      · -- Sub-branch 2c: contradict `two_ary_stationary_contradiction 1.01 1.01`.
        exfalso
        have h256c : 256 / c_P ≤ C_big :=
          ((div_le_div_of_nonneg_right (by norm_num : (256 : ℝ) ≤ 1000) hcP.le).trans
            ((le_max_left _ _).trans (le_max_right _ _))).trans (le_max_left _ _)
        have hkc : 256 * (k2 : ℝ) / c_P ≤ C_big := by
          have hk2_le : 256 * (k2 : ℝ) / c_P ≤ 10000 * (k2 : ℝ) / c_P + 100 :=
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg k2)) hcP.le).trans
              (le_add_of_nonneg_right (by norm_num))
          exact hk2_le.trans ((le_max_left _ _).trans (le_max_right _ _))
        have hE1_mem : ∀ e ∈ E₁₂, e.1 ∈ W₁_high → e ∈ E₁₂_h1 :=
          fun e he hhigh =>
          Finset.mem_filter.mpr ⟨he, hhigh⟩
        have hE2_mem : ∀ e ∈ E₁₂, e.2 ∈ W₂_high → e ∈ E₁₂_h2 :=
          fun e he htree2Heigh_one =>
          Finset.mem_filter.mpr ⟨he, htree2Heigh_one⟩
        exact low_pair_of_sparse
          (W₁_high :=
            W₁_high) (W₂_high := W₂_high) (E₁₂_h1 := E₁₂_h1) (E₁₂_h2 :=
              E₁₂_h2)
          (K := K) (M₁ := M₁) (M₂ := M₂) (D₁ := D₁) (D₂ := D₂)
          hs0 hs1 hcP hlogs25 hs0_ge
          (((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hlogs)
          h256c hkc hCbig_le_exp hCbig_rpow hlogs_le_exp01 hK_ge_K0
            hK_rpow_lb hRSne hW₁_ne hW₂_ne
          hW₁_leV hW₂_leV hRS_le hFlabD (by omega) hE₁₂_sub hE1_mem hE2_mem
          h2a h2b hPbin_ge hPbin_le hW₁D₁ hW₂D₂
          hW₁_low_deg hW₂_low_deg
          (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hs0.le (Real.exp_pos _).le)))
          (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hs0.le (Real.exp_pos _).le)))
          (fun e he => by
            rw [hE₁₂_eq] at he
            obtain ⟨p, hpB, rfl⟩ := Finset.mem_image.mp he
            obtain ⟨z, hz, err, herr, hsum⟩ := Finset.mem_add.mp (hsumP p (hPbin_sub hpB))
            exact ⟨z, hz, by rwa [show u₁ p.1 + u₂ p.2 - z = err by rw [← hsum]; abel]⟩)
          hFD_cap h2ary
  exact Classical.byCases coverSmallSide coverLargeSide

end

end TripleSums
