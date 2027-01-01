/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.ThreeCoordinates

/-!
We capture a family with two occupied coordinates and use it to cover a positive fraction of
the remainder. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Three fixed coordinates give a contradiction by
`exists_ball_excluding_dense_pair_cover`. -/
private lemma two_coordinate_contradiction {G : Type*} [AddCommGroup G] [DecidableEq G]
    {c₂ ε_i C_big α_min θ s : ℝ}
    {R₀ rest letters F₀ marks F₁ : Finset G} {r₀ radius r₁ M_mark M_rad : ℕ}
    {W F₁' : Finset (G × G × G)} {c : G × G × G → Fin 4 → G} {z₃ : G × G × G → G}
    {i₀ : Fin 3} {J_fix : Finset (Fin 4)}
    (hc₂ : 0 < c₂) (hεi_pos : 0 < ε_i) (h262_le : 262144 / c₂ ≤ C_big)
    (hα_εi : α_min ≤ ε_i) (hs10 : 10 ≤ s) (hr0 : 1 ≤ r₀) (hrcur : r₀ ≤ radius)
    (hCbig_le : C_big ≤ s ^ α_min) (h100_005 : (100 : ℝ) ≤ s ^ (0.005 : ℝ))
    (hRne : rest.Nonempty) (hRsub : rest ⊆ R₀) (hV0 : (0 : G) ∈ letters)
    (hF0cur : F₀ ⊆ marks) (hF₁_sub : marks ⊆ F₁) (hr₁_ge : 3 * radius ≤ r₁)
    (hF₁_diff : ((F₁ \ marks).card : ℝ) ≤ s ^ (0.965 : ℝ))
    (hF₁_card : (F₁.card : ℝ) ≤ 2 * s ^ (2 : ℝ))
    (hr₁_le : (r₁ : ℝ) ≤ s ^ (7 : ℝ) * (radius : ℝ))
    (hpack : PackingHalted R₀ F₀ r₀ M_mark M_rad θ)
    (hRlb : s ^ (1.99 : ℝ) ≤
      (rest.card : ℝ)) (hVle : (letters.card : ℝ) ≤ s ^ (1.001 : ℝ))
    (hFdiff_bud : ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ))
    (hMmark : s ^ (0.97 : ℝ) ≤ (M_mark : ℝ))
    (hMrad : s ^ (16 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ))
    (hθ_small : θ * (R₀.card : ℝ) ≤ (c₂ / 1000000) * (rest.card : ℝ))
    (hWsub : ∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest)
    (hcz : ∀ ω ∈ W, (∀ m : Fin 4, c ω m ∈ letters) ∧ z₃ ω ∈ rest)
    (hsumW : ∀ ω ∈ W, (ω.1 + ω.2.1 + ω.2.2) - ((∑ m : Fin 4, c ω m) + z₃ ω) ∈
      ballOn marks (3 * radius))
    (hF₁'W : F₁' ⊆
      W) (hF₁'_ge_R : (c₂ / 131072) * (rest.card : ℝ) ^ 3 ≤ (F₁'.card : ℝ))
    (hJ_gt2 : ¬ J_fix.card ≤ 2)
    (hD₁_ball : ∀ ω ∈ F₁', tripleCoord i₀ ω - ∑ m ∈ J_fix, c ω m ∈
      ballOn F₁ r₁)
    (hfin2_inst : ∀ {F' : Finset G} {r' : ℕ}, 1 ≤ r' →
      ∃ (F_D : Finset G) (r_D : ℕ), F' ⊆ F_D ∧ r' ≤ r_D ∧
        ((F_D \ F').card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
        (r_D : ℝ) ≤ (F'.card : ℝ) + s ^ (2 * (2 : ℝ) + 2) * (r' : ℝ) ∧
        ∀ {U₁ U₂ S : Finset G} {E : Finset (G × G)},
          U₁ ⊆ rest → U₂ ⊆ rest → E ⊆ U₁ ×ˢ U₂ →
          (∀ w₁ ∈ U₁, (U₁.filter fun u => u - w₁ ∈ ballOn F_D (10 * r_D)).card ≤
            Nat.floor (s ^ (3 * ε_i))) →
          (∀ w₂ ∈ U₂, (U₂.filter fun v => v - w₂ ∈ ballOn F_D (10 * r_D)).card ≤
            Nat.floor (s ^ (3 * ε_i))) →
          s ^ (-ε_i) * (rest.card : ℝ) * (rest.card : ℝ) ≤ (E.card : ℝ) →
          (S.card : ℝ) ≤ s ^ (-0.5 : ℝ) * (rest.card : ℝ) * (rest.card : ℝ) →
          (∀ e ∈ E, ∃ z ∈ S, e.1 + e.2 - z ∈ ballOn F' r') → False) :
    False := by
  classical
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  let Rem : Finset (Fin 4) := Finset.univ \ J_fix
  have hRem_le1 : Rem.card ≤ 1 := by
    have hsum : J_fix.card + Rem.card = 4 := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ J_fix), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨F_D, r_D, hF1D, _, hFD_diff, hrD_le, hcontra⟩ :=
    hfin2_inst (F' := F₁) (r' := 2 * r₁) (by omega)
  have hFD_mark : (F_D \ F₀).card ≤ M_mark := by
    have hsub : F_D \ F₀ ⊆ (marks \ F₀) ∪ ((F₁ \ marks) ∪ (F_D \ F₁)) :=
        fun x hx => by
      obtain ⟨hD, hnot0⟩ := Finset.mem_sdiff.mp hx
      by_cases hc : x ∈ marks
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc, hnot0⟩)
      · by_cases hF₁_mem : x ∈ F₁
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hF₁_mem, hc⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hD, hF₁_mem⟩))
    have hle : ((F_D \ F₀).card : ℝ) ≤
        ((marks \ F₀).card : ℝ) + ((F₁ \ marks).card : ℝ) + ((F_D \ F₁).card : ℝ) := by
      have ha := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hb := Finset.card_union_le (F₁ \ marks) (F_D \ F₁)
      have : (F_D \ F₀).card ≤ (marks \ F₀).card + (F₁ \ marks).card + (F_D \ F₁).card :=
          by omega
      exact_mod_cast this
    have hs_le : s ^ (0.965 : ℝ) + s ^ (0.96 : ℝ) ≤ (3 / 4 : ℝ) * s ^ (0.97 : ℝ) := by
      have hs_leBound : s ^ (0.96 : ℝ) ≤ s ^ (0.965 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      have hconst_le : (3 : ℝ) ≤ s ^ (0.005 : ℝ) := (by norm_num : (3 :
        ℝ) ≤ 100).trans h100_005
      have hmul : (3 : ℝ) * s ^ (0.965 : ℝ) ≤ s ^ (0.97 : ℝ) := by
        calc (3 : ℝ) * s ^ (0.965 : ℝ) ≤ s ^ (0.005 : ℝ) * s ^ (0.965 : ℝ) :=
              mul_le_mul_of_nonneg_right hconst_le (by positivity)
          _ = s ^ (0.97 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      linarith only [hs_leBound, hmul, Real.rpow_nonneg hs0.le (0.965 : ℝ)]
    have htotM : ((F_D \ F₀).card : ℝ) ≤ (M_mark : ℝ) := by
      linarith only [hle, hFdiff_bud, hF₁_diff, hFD_diff, hs_le, hMmark]
    exact_mod_cast htotM
  have h10rD_le : 10 * r_D ≤ M_rad * r₀ := by
    have hrc : (1 : ℝ) ≤ (radius : ℝ) := by exact_mod_cast (le_trans hr0 hrcur)
    have hs2_le : s ^ (2 : ℝ) ≤ s ^ (13 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
    have hrD_ub : (r_D : ℝ) ≤ 4 * s ^ (13 : ℝ) * (radius : ℝ) := by
      have hs_le'' : s ^ (2 * (2 : ℝ) + 2) * (2 * (r₁ : ℝ)) ≤
          2 * s ^ (13 : ℝ) * (radius : ℝ) := by
        calc s ^ (2 * (2 : ℝ) + 2) * (2 * (r₁ : ℝ))
            ≤ s ^ (6 : ℝ) * (2 * (s ^ (7 : ℝ) * (radius : ℝ))) := by
              rw [show (2 : ℝ) * 2 + 2 = 6 by norm_num]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hr₁_le (by norm_num)) (by positivity)
          _ = 2 * (s ^ (6 : ℝ) * s ^ (7 : ℝ)) * (radius : ℝ) := by ring
          _ = 2 * s ^ (13 : ℝ) * (radius : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      push_cast at hrD_le
      have h2rc : 2 * s ^ (2 : ℝ) ≤ 2 * s ^ (13 : ℝ) * (radius : ℝ) := by
        have hmul' := hs2_le.trans (le_mul_of_one_le_right (by positivity) hrc)
        linarith only [hmul']
      linarith only [hrD_le, hF₁_card, hs_le'', h2rc]
    have hs_le' : (40 : ℝ) * s ^ (13 : ℝ) ≤ s ^ (16 : ℝ) := by
      have h40le : (40 : ℝ) ≤ s ^ (3 : ℝ) :=
        (by norm_num : (40 : ℝ) ≤ 100).trans
          (h100_005.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
      calc (40 : ℝ) * s ^ (13 : ℝ) ≤ s ^ (3 : ℝ) * s ^ (13 : ℝ) :=
            mul_le_mul_of_nonneg_right h40le (by positivity)
        _ = s ^ (16 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    have htot : ((10 * r_D : ℕ) : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) := by
      have h10r : (10 : ℝ) * (r_D : ℝ) ≤ 40 * s ^ (13 : ℝ) * (radius : ℝ) := by
        linarith only [hrD_ub]
      have h16r : 40 * s ^ (13 : ℝ) * (radius : ℝ) ≤ s ^ (16 : ℝ) * (radius : ℝ) :=
        mul_le_mul_of_nonneg_right hs_le' (Nat.cast_nonneg _)
      rw [Nat.cast_mul]; push_cast
      rw [Nat.cast_mul] at hMrad
      exact h10r.trans (h16r.trans hMrad)
    exact_mod_cast htot
  let R_iso :=
      rest.filter fun x => ∀ y ∈ rest, y ≠ x → x - y ∉ ballOn F_D (10 * r_D)
  have hbad_le : ((rest \ R_iso).card : ℝ) ≤ θ * (R₀.card : ℝ) := by
    have hF_un : F_D = F₀ ∪ (F_D \ F₀) :=
      (Finset.union_sdiff_of_subset (hF0cur.trans (hF₁_sub.trans hF1D))).symm
    have hsub : rest \ R_iso ⊆ R₀.filter fun x => ∃ y ∈ R₀, y ≠ x ∧
        x - y ∈ ballOn (F₀ ∪ (F_D \ F₀)) (M_rad * r₀) := by
      intro x hx; obtain ⟨hxR, hnot⟩ := Finset.mem_sdiff.mp hx
      have hex : ∃ y ∈ rest, y ≠ x ∧ x - y ∈ ballOn F_D (10 * r_D) := by
        by_contra hnone; push Not at hnone
        exact hnot (Finset.mem_filter.mpr ⟨hxR, hnone⟩)
      obtain ⟨y, hyR, hyx, hmem⟩ := hex
      exact Finset.mem_filter.mpr ⟨hRsub hxR, y, hRsub hyR, hyx,
        ballOn_mono (by rw [← hF_un]) h10rD_le hmem⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : ((rest \ R_iso).card : ℝ) ≤ _).trans
      (hpack (F_D \ F₀) hFD_mark)
  let E_pairs : Finset (G × G) :=
    F₁'.image fun ω => (tripleCoord (otherCoords i₀).1 ω, tripleCoord (otherCoords i₀).2 ω)
  have hEp_ge : (c₂ / 131072) * (rest.card : ℝ) ^ 2 ≤ (E_pairs.card : ℝ) := by
    have hsub : F₁'.image (fun ω => (tripleCoord i₀ ω,
        (tripleCoord (otherCoords i₀).1 ω, tripleCoord (otherCoords i₀).2 ω))) ⊆
          rest ×ˢ E_pairs := by
      intro p hp; obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_image_of_mem _ hω⟩
      have hm := hWsub ω (hF₁'W hω); fin_cases i₀ <;> simp [tripleCoord, hm]
    have hinj : Function.Injective (fun ω : G × G × G => (tripleCoord i₀ ω,
        (tripleCoord (otherCoords i₀).1 ω, tripleCoord (otherCoords i₀).2 ω))) := by
      intro ω₁ ω₂ heq
      exact triple_eq_of_coords i₀ (Prod.mk.inj heq).1
        (Prod.mk.inj (Prod.mk.inj heq).2).1 (Prod.mk.inj (Prod.mk.inj heq).2).2
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product] at hc1
    have hcR : (F₁'.card : ℝ) ≤ (rest.card : ℝ) * (E_pairs.card : ℝ) := by
        exact_mod_cast hc1
    have hmul : ((c₂ / 131072) * (rest.card : ℝ) ^ 2) * (rest.card : ℝ) ≤
        (E_pairs.card : ℝ) * (rest.card : ℝ) := by
      linarith only [hF₁'_ge_R, hcR, mul_comm (rest.card : ℝ) (E_pairs.card : ℝ),
        show ((c₂ / 131072) * (rest.card : ℝ) ^ 2) * (rest.card : ℝ) =
          (c₂ / 131072) * (rest.card : ℝ) ^ 3 by ring]
    exact le_of_mul_le_mul_right hmul hRpos
  let E_iso := E_pairs.filter fun e => e.1 ∈ R_iso ∧ e.2 ∈ R_iso
  have hEiso_ge : s ^ (-ε_i) * (rest.card : ℝ) * (rest.card : ℝ) ≤ (E_iso.card : ℝ) := by
    have hdiff_sub : E_pairs \ E_iso ⊆
        ((rest \ R_iso) ×ˢ rest) ∪ (rest ×ˢ (rest \ R_iso)) := by
      intro e he; obtain ⟨heP, hnot⟩ := Finset.mem_sdiff.mp he
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp heP
      have hm := hWsub ω (hF₁'W hω)
      have hm1 : tripleCoord (otherCoords i₀).1 ω ∈ rest := by
        fin_cases i₀ <;> simp [otherCoords, tripleCoord, hm]
      have hm2 : tripleCoord (otherCoords i₀).2 ω ∈ rest := by
        fin_cases i₀ <;> simp [otherCoords, tripleCoord, hm]
      by_cases hF₁_mem : tripleCoord (otherCoords i₀).1 ω ∈ R_iso
      · have hright : tripleCoord (otherCoords i₀).2 ω ∉ R_iso := fun hright =>
          hnot (Finset.mem_filter.mpr ⟨heP, hF₁_mem, hright⟩)
        exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hm1,
          Finset.mem_sdiff.mpr ⟨hm2, hright⟩⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hm1, hF₁_mem⟩, hm2⟩)
    have hdiff_le : ((E_pairs \ E_iso).card : ℝ) ≤
        2 * ((rest \ R_iso).card : ℝ) * (rest.card : ℝ) := by
      have hcard := (Finset.card_le_card hdiff_sub).trans (Finset.card_union_le _ _)
      simp only [Finset.card_product] at hcard
      have hright : ((E_pairs \ E_iso).card : ℝ) ≤
          ((rest \ R_iso).card : ℝ) * (rest.card : ℝ) +
            (rest.card : ℝ) * ((rest \ R_iso).card : ℝ) := by
        exact_mod_cast hcard
      linarith only [hright]
    have hsum : (E_iso.card : ℝ) + ((E_pairs \ E_iso).card : ℝ) = (E_pairs.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)] : E_iso.card +
          (E_pairs \ E_iso).card = E_pairs.card)
    have hge_half : (c₂ / 262144) * (rest.card : ℝ) ^ 2 ≤ (E_iso.card : ℝ) := by
      have hright : 2 * ((rest \ R_iso).card : ℝ) * (rest.card : ℝ) ≤
          (c₂ / 500000) * (rest.card : ℝ) ^ 2 := by
        have h2a := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hbad_le.trans hθ_small) (by norm_num : (0 : ℝ) ≤
            2)) hRpos.le
        linarith only [h2a, show 2 * ((c₂ / 1000000) * (rest.card : ℝ)) * (rest.card : ℝ) =
          (c₂ / 500000) * (rest.card : ℝ) ^ 2 by ring]
      have hcoef : (c₂ / 262144 + c₂ / 500000) * (rest.card : ℝ) ^ 2 ≤
          (c₂ / 131072) * (rest.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hc₂]) (sq_nonneg _)
      linarith only [hEp_ge, hdiff_le, hsum, hright, hcoef]
    have hseps : s ^ (-ε_i) ≤ c₂ / 262144 := by
      have hc₂_le : 262144 / c₂ ≤ s ^ ε_i :=
        h262_le.trans (hCbig_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le hα_εi))
      rw [Real.rpow_neg hs0.le]
      have hright := (inv_le_inv₀ (Real.rpow_pos_of_pos hs0 ε_i) (by positivity)).mpr hc₂_le
      rwa [inv_div] at hright
    calc s ^ (-ε_i) * (rest.card : ℝ) * (rest.card : ℝ)
        = s ^ (-ε_i) * (rest.card : ℝ) ^ 2 := by ring
      _ ≤ (c₂ / 262144) * (rest.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hseps (by positivity)
      _ ≤ (E_iso.card : ℝ) := hge_half
  have hiso_ball : ∀ w ∈ R_iso, (R_iso.filter fun u =>
      u - w ∈ ballOn F_D (10 * r_D)).card ≤
      Nat.floor (s ^ (3 * ε_i)) := by
    intro w hw
    have hle1 : (R_iso.filter fun u => u - w ∈ ballOn F_D (10 * r_D)).card ≤ 1 := by
      rw [Finset.card_le_one]; intro u₁ hu₁ u₂ hu₂
      have hu₁_eq : u₁ = w := by
        by_contra hne
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).1).2 w
          (Finset.mem_filter.mp hw).1 (Ne.symm hne) (Finset.mem_filter.mp hu₁).2
      have hright : u₂ = w := by
        by_contra hne
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).1).2 w
          (Finset.mem_filter.mp hw).1 (Ne.symm hne) (Finset.mem_filter.mp hu₂).2
      exact hu₁_eq.trans hright.symm
    have h1fl : 1 ≤ Nat.floor (s ^ (3 * ε_i)) :=
      Nat.le_floor
        (by simpa using Real.one_le_rpow hs1.le (by linarith only [hεi_pos] : (0 : ℝ) ≤
        3 * ε_i))
    exact hle1.trans h1fl
  let S_sum := letters + rest
  have hS_le : (S_sum.card : ℝ) ≤ s ^ (-0.5 : ℝ) * (rest.card : ℝ) * (rest.card : ℝ) :=
      by
    have hcardS_le : (S_sum.card : ℝ) ≤ (letters.card : ℝ) * (rest.card : ℝ) := by
      exact_mod_cast Finset.card_add_le
    have hright : (letters.card : ℝ) ≤ s ^ (-0.5 : ℝ) * (rest.card : ℝ) := by
      calc (letters.card : ℝ) ≤ s ^ (1.001 : ℝ) := hVle
        _ ≤ s ^ (1.49 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
        _ = s ^ (-0.5 : ℝ) * s ^ (1.99 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ (-0.5 : ℝ) * (rest.card : ℝ) :=
            mul_le_mul_of_nonneg_left hRlb (by positivity)
    calc (S_sum.card : ℝ) ≤ (letters.card : ℝ) * (rest.card : ℝ) := hcardS_le
      _ ≤ (s ^ (-0.5 : ℝ) * (rest.card : ℝ)) * (rest.card : ℝ) :=
          mul_le_mul_of_nonneg_right hright hRpos.le
      _ = _ := by ring
  exact hcontra (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun e he => Finset.mem_product.mpr (Finset.mem_filter.mp he).2)
    hiso_ball hiso_ball hEiso_ge hS_le (fun e he => by
      obtain ⟨ω, hω, hωe⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
      refine ⟨(∑ m ∈ Rem, c ω m) + z₃ ω,
        Finset.add_mem_add (sum_le_one_mem hV0 hRem_le1 fun m _ => (hcz ω (hF₁'W hω)).1 m)
          (hcz ω (hF₁'W hω)).2, ?_⟩
      have hF₁_mem : (ω.1 + ω.2.1 + ω.2.2) - ((∑ m : Fin 4, c ω m) + z₃ ω) ∈
          ballOn F₁ r₁ :=
        ballOn_mono hF₁_sub hr₁_ge (hsumW ω (hF₁'W hω))
      have hright : tripleCoord i₀ ω - ∑ m ∈ J_fix, c ω m ∈ ballOn F₁ r₁ :=
          hD₁_ball ω hω
      have htot : (∑ m ∈ J_fix, c ω m) + (∑ m ∈ Rem, c ω m) = ∑ m : Fin 4, c ω m := by
        rw [← Finset.sum_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ J_fix)]
      have hdiff : e.1 + e.2 - ((∑ m ∈ Rem, c ω m) + z₃ ω) =
          ((ω.1 + ω.2.1 + ω.2.2) - ((∑ m : Fin 4, c ω m) + z₃ ω)) -
          (tripleCoord i₀ ω - ∑ m ∈ J_fix, c ω m) := by
        rw [← hωe, ← htot, ← tripleCoord_sum_eq i₀ ω]; abel
      rw [hdiff, two_mul]; exact sub_mem_ballOn hF₁_mem hright)

/-- Given an opaque dense `W₁ ⊆ W` and coordinate `i₀`
whose maximizer is `(J_fix, false)`, capture `tripleCoord i₀ ω - ∑_{m ∈ J_fix} c ω m` and
either cover `(c₂ / 131072) * |rest|` elements of `rest` (when `J_fix.card ≤ 2`) or contradict
`exists_ball_excluding_dense_pair_cover` (when `3 ≤ J_fix.card`). -/
private lemma capture_two_coordinates
    {R₀ rest letters F₀ marks : Finset G} {r₀ radius M_mark M_rad : ℕ}
    {W W₁ : Finset (G × G × G)} {c : G × G × G → Fin 4 → G} {z₃ : G × G × G → G}
    {i₀ : Fin 3} {J_fix : Finset (Fin 4)}
    {c₂ ε_i C_cap C_big α_min θ s : ℝ}
    (hc₂ : 0 < c₂) (hεi_pos : 0 < ε_i)
    (hCcap_def : C_cap =
      64 * (3 : ℝ) ^ (7 : ℕ) * max 1 (2 * max 1 (6 / c₂) / (c₂ / 65536)) * 230)
    (hCcap_le : C_cap ≤ C_big) (h262_le : 262144 / c₂ ≤ C_big)
    (hα_εi : α_min ≤ ε_i)
    (hs10 : 10 ≤ s) (hr0 : 1 ≤ r₀) (hrcur : r₀ ≤ radius)
    (hCbig_005 : C_big * (1 + Real.log s) ≤ s ^ (0.005 : ℝ))
    (hCbig_le : C_big ≤ s ^ α_min) (h100_005 : (100 : ℝ) ≤ s ^ (0.005 : ℝ))
    (hRne : rest.Nonempty) (hRsub : rest ⊆ R₀) (hV0 : (0 : G) ∈ letters) (hF0cur : F₀ ⊆
      marks)
    (hpack : PackingHalted R₀ F₀ r₀ M_mark M_rad θ)
    (hRlb : s ^ (1.99 : ℝ) ≤ (rest.card : ℝ)) (hRub : (rest.card : ℝ) ≤ s ^ (2 : ℝ))
    (hVle : (letters.card : ℝ) ≤ s ^ (1.001 : ℝ))
    (hFcur_le : (marks.card : ℝ) ≤ s ^ (2 : ℝ))
    (hFdiff_bud : ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ))
    (hMmark : s ^ (0.97 : ℝ) ≤ (M_mark : ℝ))
    (hMrad : s ^ (16 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ))
    (hθ_small : θ * (R₀.card : ℝ) ≤ (c₂ / 1000000) * (rest.card : ℝ))
    (hWsub : ∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest)
    (hWcard_le : (W.card : ℝ) ≤ (rest.card : ℝ) ^ 3)
    (hcz : ∀ ω ∈ W, (∀ m : Fin 4, c ω m ∈ letters) ∧ z₃ ω ∈ rest)
    (hsumW : ∀ ω ∈ W, (ω.1 + ω.2.1 + ω.2.2) - ((∑ m : Fin 4, c ω m) + z₃ ω) ∈
      ballOn marks (3 * radius))
    (hW₁_sub : W₁ ⊆ W)
    (hW₁_ge : (c₂ / 65536) * (rest.card : ℝ) ^ 3 ≤ (W₁.card : ℝ))
    (hW₁_deg : ∀ ω ∈ W₁, (c₂ / 6) * (rest.card : ℝ) ^ 2 ≤
      ((W.filter fun t => tripleCoord i₀ t = tripleCoord i₀ ω).card : ℝ))
    (hW₁_max : ∀ ω ∈ W₁, ∀ cfg : Finset (Fin 4) × Bool,
      let N (cfg' : Finset (Fin 4) × Bool) : ℕ :=
        (W.filter fun t => tripleCoord i₀ t = tripleCoord i₀ ω ∧
          (∀ m ∈ cfg'.1, c t m = c ω m) ∧ (cfg'.2 = true → z₃ t = z₃ ω)).card
      Real.log ((N cfg : ℝ) / (N (∅, false) : ℝ)) / Real.log s +
        0.045 * (cfg.1.card : ℝ) + (if cfg.2 then 1.06 else 0) ≤
      Real.log ((N (J_fix, false) : ℝ) / (N (∅, false) : ℝ)) / Real.log s +
        0.045 * (J_fix.card : ℝ))
    (hfin2_inst : ∀ {F' : Finset G} {r' : ℕ}, 1 ≤ r' →
      ∃ (F_D : Finset G) (r_D : ℕ),
        F' ⊆ F_D ∧ r' ≤ r_D ∧
        ((F_D \ F').card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
        (r_D : ℝ) ≤ (F'.card : ℝ) + s ^ (2 * (2 : ℝ) + 2) * (r' : ℝ) ∧
        ∀ {W₁' W₂' S : Finset G} {E : Finset (G × G)},
          W₁' ⊆ rest → W₂' ⊆ rest → E ⊆ W₁' ×ˢ W₂' →
          (∀ w₁ ∈ W₁', (W₁'.filter fun u =>
            u - w₁ ∈ ballOn F_D (10 * r_D)).card ≤
            Nat.floor (s ^ (3 * ε_i))) →
          (∀ w₂ ∈ W₂', (W₂'.filter fun v =>
            v - w₂ ∈ ballOn F_D (10 * r_D)).card ≤
            Nat.floor (s ^ (3 * ε_i))) →
          s ^ (-ε_i) * (rest.card : ℝ) * (rest.card : ℝ) ≤ (E.card : ℝ) →
          (S.card : ℝ) ≤ s ^ (-0.5 : ℝ) * (rest.card : ℝ) * (rest.card : ℝ) →
          ¬ (∀ e ∈ E, ∃ z ∈ S, e.1 + e.2 - z ∈ ballOn F' r')) :
    ∃ (F₁ : Finset G) (r₁ : ℕ) (captured : Finset G),
      marks ⊆ F₁ ∧ radius ≤ r₁ ∧
      ((F₁ \ marks).card : ℝ) ≤ s ^ (0.965 : ℝ) ∧
      (r₁ : ℝ) ≤ s ^ (7 : ℝ) * (radius : ℝ) ∧
      captured ⊆ rest ∧
      (c₂ / 131072) * (rest.card : ℝ) ≤ (captured.card : ℝ) ∧
      ∀ x ∈ captured, x ∈ letters + letters + ballOn F₁ r₁ := by
  classical
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hs2 : 2 ≤ s := by linarith
  have hVne : letters.Nonempty := ⟨0, hV0⟩
  have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  have hVpos : (0 : ℝ) < (letters.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hVne)
  have hWne : W.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (by positivity)
      (hW₁_ge.trans (by exact_mod_cast Finset.card_le_card hW₁_sub))
    exact_mod_cast hpos)
  have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hWne)
  let N_loc (ω : G × G × G) (cfg : Finset (Fin 4) × Bool) : ℕ :=
    (W.filter fun t => tripleCoord i₀ t = tripleCoord i₀ ω ∧
      (∀ m ∈ cfg.1, c t m = c ω m) ∧ (cfg.2 = true → z₃ t = z₃ ω)).card
  let Rem : Finset (Fin 4) := Finset.univ \ J_fix
  let K : ℕ := Nat.ceil (s ^ (0.96 : ℝ))
  have hK1 : 1 ≤ K :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hs0 _)).ne'
  have hK_ge : s ^ (0.96 : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ 2 * s ^ (0.96 : ℝ) := by
    have hleft := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hs0 (0.96 : ℝ)).le
    have hs_one : (1 : ℝ) ≤ s ^ (0.96 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
    dsimp only [K]; linarith
  have hV_ratio : s ^ (-0.045 : ℝ) ≤ (K : ℝ) / (letters.card : ℝ) := by
    rw [le_div_iff₀ hVpos]
    calc s ^ (-0.045 : ℝ) * (letters.card : ℝ)
        ≤ s ^ (-0.045 : ℝ) * s ^ (1.001 : ℝ) := mul_le_mul_of_nonneg_left hVle (by positivity)
      _ = s ^ (0.956 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      _ ≤ s ^ (0.96 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      _ ≤ (K : ℝ) := hK_ge
  have hR_ratio : s ^ (-1.06 : ℝ) ≤ (K : ℝ) / (rest.card : ℝ) := by
    rw [le_div_iff₀ hRpos]
    calc s ^ (-1.06 : ℝ) * (rest.card : ℝ)
        ≤ s ^ (-1.06 : ℝ) * s ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hRub (by positivity)
      _ = s ^ (0.94 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      _ ≤ s ^ (0.96 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      _ ≤ (K : ℝ) := hK_ge
  let Slot := (↥Rem ⊕ Unit) ⊕ Fin 2
  let rS : ℕ := Fintype.card Slot
  let eS : Fin rS ≃ Slot := (Fintype.equivFin Slot).symm
  have hrS_le : rS ≤ 7 := by
    have hcard : rS = Rem.card + 1 + 2 := by dsimp only [rS, Slot]; simp
    have : Rem.card ≤ 4 := (Finset.card_le_univ _).trans (by simp)
    omega
  let RS (j : Fin rS) : Finset G := match eS j with | .inl (.inl _) => letters | _ => rest
  let sideS (j : Fin rS) : Bool := match eS j with | .inl _ => true | .inr _ => false
  let aS (ω : G × G × G) (j : Fin rS) : ↥(RS j) :=
    match h : eS j with
    | .inl (.inl m) =>
        have hR : RS j = letters := by simp [RS, h]
        ⟨if hω : ω ∈ W then c ω m.val else 0, by
          rw [hR]; split_ifs with hω'
          · exact (hcz ω hω').1 m.val
          · exact hV0⟩
    | .inl (.inr _) =>
        have hR : RS j = rest := by simp [RS, h]
        ⟨if hω : ω ∈ W then z₃ ω else hRne.choose, by
          rw [hR]; split_ifs with hω'
          · exact (hcz ω hω').2
          · exact hRne.choose_spec⟩
    | .inr k =>
        have hR : RS j = rest := by simp [RS, h]
        ⟨if hω : ω ∈ W then (if k = 0 then tripleCoord (otherCoords i₀).1 ω
            else tripleCoord (otherCoords i₀).2 ω) else hRne.choose, by
          rw [hR]; split_ifs with hω' hk0
          · have hm := hWsub ω hω'; fin_cases i₀ <;> simp [otherCoords, tripleCoord, hm]
          · have hm := hWsub ω hω'; fin_cases i₀ <;> simp [otherCoords, tripleCoord, hm]
          · exact hRne.choose_spec⟩
  let pS (ω : G × G × G) : G × (↥J_fix → G) := (tripleCoord i₀ ω, fun m => c ω m.val)
  let zS (q : G × (↥J_fix → G)) : G := q.1 - ∑ m : ↥J_fix, q.2 m
  let ρS : ℝ := (W₁.card : ℝ) / (W.card : ℝ)
  have hρS_ge : c₂ / 65536 ≤ ρS := by
    dsimp only [ρS]; rw [le_div_iff₀ hWpos]
    exact (mul_le_mul_of_nonneg_left hWcard_le (by positivity)).trans hW₁_ge
  have hρS_pos : 0 < ρS := lt_of_lt_of_le (by positivity) hρS_ge
  have hW₁_dens : ρS * (W.card : ℝ) ≤ (W₁.card : ℝ) := by
      dsimp only [ρS]; rw [div_mul_cancel₀ _ hWpos.ne']
  have hsumS : ∀ ω ∈ W₁,
      zS (pS ω) - ((∑ j ∈ Finset.univ.filter (fun j => sideS j = true), (aS ω j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => sideS j = false), (aS ω j).val)) ∈
        ballOn marks (3 * radius) := by
    intro ω hω₁
    have hωW : ω ∈ W := hW₁_sub hω₁
    have haS_val : ∀ j : Fin rS, (aS ω j).val =
        match eS j with
        | .inl (.inl m) => c ω m.val
        | .inl (.inr _) => z₃ ω
        | .inr k => if k = 0 then tripleCoord (otherCoords i₀).1 ω
            else tripleCoord (otherCoords i₀).2 ω := by
      intro j; dsimp only [aS]; split <;> (rename_i _ h; simp [h, hωW])
    have hst : ∑ j ∈ Finset.univ.filter (fun j => sideS j = true), (aS ω j).val =
        (∑ m ∈ Rem, c ω m) + z₃ ω := by
      rw [Finset.sum_filter, ← Equiv.sum_comp eS.symm]
      let gT : Slot → G := fun x => match x with
        | .inl (.inl m) => c ω m.val | .inl (.inr _) => z₃ ω | .inr _ => 0
      have hc : ∀ x : Slot, (if sideS (eS.symm x) = true then (aS ω (eS.symm x)).val else 0) =
          gT x := by
        intro x; rw [haS_val]; dsimp only [sideS, gT]
        have hsym := Equiv.apply_symm_apply eS x; simp only [hsym]
        rcases x with (m | _) | k <;> rfl
      simp_rw [hc]; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; dsimp only [gT]
      rw [Finset.sum_const_zero, add_zero, Finset.sum_coe_sort Rem (fun m => c ω m)]; simp
    have hsf : ∑ j ∈ Finset.univ.filter (fun j => sideS j = false), (aS ω j).val =
        tripleCoord (otherCoords i₀).1 ω + tripleCoord (otherCoords i₀).2 ω := by
      rw [Finset.sum_filter, ← Equiv.sum_comp eS.symm]
      let gF : Slot → G := fun x => match x with
        | .inl _ => 0
        | .inr k =>
            if k =
            0 then tripleCoord (otherCoords i₀).1 ω else tripleCoord (otherCoords i₀).2 ω
      have hc : ∀ x : Slot, (if sideS (eS.symm x) = false then (aS ω (eS.symm x)).val else 0) =
          gF x := by
        intro x; rw [haS_val]; dsimp only [sideS, gF]
        have hsym := Equiv.apply_symm_apply eS x; simp only [hsym]
        rcases x with (m | _) | k <;> rfl
      simp_rw [hc]; rw [Fintype.sum_sum_type]; dsimp only [gF]
      rw [Finset.sum_const_zero, zero_add, Fin.sum_univ_two]; simp
    have htot : (∑ m ∈ J_fix, c ω m) + (∑ m ∈ Rem, c ω m) = ∑ m : Fin 4, c ω m := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ J_fix)]
    have heq : zS (pS ω) -
        ((∑ j ∈ Finset.univ.filter (fun j => sideS j = true), (aS ω j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => sideS j = false), (aS ω j).val)) =
        (ω.1 + ω.2.1 + ω.2.2) - ((∑ m : Fin 4, c ω m) + z₃ ω) := by
      dsimp only [zS, pS]
      rw [hst, hsf, Finset.sum_coe_sort J_fix (fun m =>
        c ω m), ← htot, ← tripleCoord_sum_eq i₀ ω]
      abel
    rw [heq]; exact hsumW ω hωW
  have hratS : ∀ ω ∈ W₁, ∀ (b : Bool) (J : Finset (Fin rS)), J.Nonempty →
      (∀ j ∈ J, sideS j = b) →
      ((W.filter fun t => pS t = pS ω ∧ ∀ j : ↥J, aS t j.val = aS ω j.val).card : ℝ) /
        ((W.filter fun t => pS t = pS ω).card : ℝ) ≤
        max 1 (6 / c₂) * (K : ℝ) ^ J.card / ∏ j ∈ J, ((RS j).card : ℝ) := by
    intro ω hω₁ b J hJne hJside
    have hωW : ω ∈ W := hW₁_sub hω₁
    have hp_eq : (W.filter fun t => pS t = pS ω).card = N_loc ω (J_fix, false) := by
      dsimp only [N_loc]; congr 1; ext t
      simp only [Finset.mem_filter, pS, Prod.mk.injEq, funext_iff, Subtype.forall,
        Bool.false_eq_true, IsEmpty.forall_iff, and_true]
    have hN0_eq : N_loc ω (∅, false) = (W.filter fun t =>
        tripleCoord i₀ t = tripleCoord i₀ ω).card := by
      dsimp only [N_loc]; congr 1; ext t; simp
    have hN0_ge : (c₂ / 6) * (rest.card : ℝ) ^ 2 ≤ (N_loc ω (∅, false) : ℝ) := by
      rw [hN0_eq]; exact hW₁_deg ω hω₁
    have hN0_pos : 0 < N_loc ω (∅, false) :=
      Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨hωW, rfl, by simp⟩⟩
    have hNJ_pos : 0 < N_loc ω (J_fix, false) :=
      Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨hωW, rfl, fun _ _ => rfl, by simp⟩⟩
    have hmax_ge0 : 0 ≤
        Real.log ((N_loc ω (J_fix, false) : ℝ) / (N_loc ω (∅, false) : ℝ)) /
        Real.log s + 0.045 * (J_fix.card : ℝ) := by
      have h := hW₁_max ω hω₁ (∅, false)
      simpa [N_loc, div_self ((Nat.cast_pos (α := ℝ)).mpr hN0_pos).ne'] using h
    cases b
    · have hNJ_lb : (c₂ / 6) * s ^ (-0.18 : ℝ) * (rest.card : ℝ) ^ 2 ≤
        (N_loc ω (J_fix, false) : ℝ) := by
        have hleft := (score_maximizer_bounds hs1 hN0_pos hNJ_pos hmax_ge0
          (kI := 0) (nJI := N_loc ω (J_fix, false)) (by simp)).1
        have hJle4 : (J_fix.card : ℝ) ≤ 4 := by
            exact_mod_cast (Finset.card_le_univ _).trans (by simp)
        have hs_le : s ^ (-0.18 : ℝ) ≤ s ^ (-(0.045 * (J_fix.card : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith)
        calc (c₂ / 6) * s ^ (-0.18 : ℝ) * (rest.card : ℝ) ^ 2
            = s ^ (-0.18 : ℝ) * ((c₂ / 6) * (rest.card : ℝ) ^ 2) := by ring
          _ ≤ s ^ (-(0.045 * (J_fix.card : ℝ))) * (N_loc ω (∅, false) : ℝ) :=
              mul_le_mul hs_le hN0_ge (by positivity) (by positivity)
          _ ≤ (N_loc ω (J_fix, false) : ℝ) := hleft
      have hprodR : ∏ j ∈ J, ((RS j).card : ℝ) = (rest.card : ℝ) ^ J.card := by
        rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun j hj => ?_
        have hsd := hJside j hj; dsimp only [RS, sideS] at hsd ⊢
        cases h : eS j with | inl _ => rw [h] at hsd; cases hsd | inr _ => rfl
      have hJ_le2 : J.card ≤ 2 := by
        have hinj : Set.InjOn (fun j =>
            match eS j with
            | .inr k => k
            | .inl _ => 0) (J : Set (Fin rS)) := by
          intro j₁ hj₁ j₂ hj₂ heq
          have hs1' := hJside j₁ hj₁; have hs2' :=
              hJside j₂ hj₂; dsimp only [sideS] at hs1' hs2'
          cases hleft : eS j₁ with
          | inl _ => rw [hleft] at hs1'; cases hs1'
          | inr k1 => cases hs_one : eS j₂ with
            | inl _ => rw [hs_one] at hs2'; cases hs2'
            | inr k2 =>
                dsimp only at heq; rw [hleft,
                hs_one] at heq; dsimp only at heq; exact eS.injective (by rw [hleft, hs_one, heq])
        rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_univ _).trans (by simp)
      rw [hp_eq, hprodR]
      have hJ_ge1 : 1 ≤ J.card := Finset.card_pos.mpr hJne
      have hs18_K : s ^ (0.18 : ℝ) ≤ (K : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)).trans hK_ge
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      interval_cases hJc : J.card
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hJc
        have hj₀J : j₀ ∈ J := hj₀ ▸ Finset.mem_singleton_self j₀
        have hsd := hJside j₀ hj₀J; dsimp only [sideS] at hsd
        cases hzero : eS j₀ with
        | inl _ => rw [hzero] at hsd; cases hsd
        | inr k₀ =>
          have hnum : (W.filter fun t =>
              pS t = pS ω ∧ ∀ j : ↥J, aS t j.val = aS ω j.val).card ≤
              rest.card := by
            have hsub : (W.filter fun t =>
                pS t = pS ω ∧ ∀ j : ↥J, aS t j.val = aS ω j.val) ⊆
                W.filter fun t => tripleCoord i₀ t = tripleCoord i₀ ω ∧
                  tripleCoord (if (k₀ == 0) then (otherCoords i₀).1 else (otherCoords i₀).2)
                    t =
                    (if k₀ = 0 then tripleCoord (otherCoords i₀).1 ω
                     else tripleCoord (otherCoords i₀).2 ω) := by
              intro t ht; obtain ⟨htW, hpt, hat⟩ := Finset.mem_filter.mp ht
              have hval := congrArg Subtype.val (hat ⟨j₀, hj₀J⟩)
              dsimp only [aS] at hval; split at hval <;> rename_i h'
              · rw [hzero] at h'; cases h'
              · rw [hzero] at h'; cases h'
              · rw [hzero] at h'; cases h'; simp only [htW, hωW, ↓reduceDIte] at hval
                refine Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hpt).1, ?_⟩
                fin_cases k₀ <;> simpa using hval
            exact (Finset.card_le_card hsub).trans
              (card_filter_triple_two_coords_le hWsub i₀ (tripleCoord i₀ ω) _ (k₀ == 0))
          calc ((W.filter _).card : ℝ) / (N_loc ω (J_fix, false) : ℝ)
              ≤ (rest.card : ℝ) / ((c₂ / 6) * s ^ (-0.18 : ℝ) * (rest.card : ℝ) ^ 2) :=
                div_le_div₀ hRpos.le (by exact_mod_cast hnum) (by positivity) hNJ_lb
            _ = (6 / c₂) * s ^ (0.18 : ℝ) / (rest.card : ℝ) ^ 1 := by
                rw [Real.rpow_neg hs0.le]; field_simp
            _ ≤ max 1 (6 / c₂) * (K : ℝ) ^ 1 / (rest.card : ℝ) ^ 1 := by
                rw [pow_one, pow_one]
                exact div_le_div_of_nonneg_right
                  (mul_le_mul (le_max_right _ _) hs18_K (by positivity) (by positivity)) hRpos.le
      · have hex : ∀ k : Fin 2, ∃ j ∈ J, eS j = .inr k := by
          intro k; by_contra hnone; push Not at hnone
          have hsub : J.image (fun j => match eS j with | .inr k' => k' | .inl _ => 0) ⊆
              Finset.univ.erase k := by
            intro k' hk'; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk'
            have hsd := hJside j hj; dsimp only [sideS] at hsd
            cases hzero : eS j with
            | inl _ => rw [hzero] at hsd; cases hsd
            | inr k'' =>
                exact Finset.mem_erase.mpr ⟨fun heq =>
                hnone j hj (heq ▸ hzero), Finset.mem_univ _⟩
          have hinj : Set.InjOn (fun j =>
              match eS j with
              | .inr k' => k'
              | .inl _ => 0) (J : Set (Fin rS)) := by
            intro j₁ hj₁ j₂ hj₂ heq
            have hs1' := hJside j₁ hj₁; have hs2' :=
                hJside j₂ hj₂; dsimp only [sideS] at hs1' hs2'
            cases hleft : eS j₁ with
            | inl _ => rw [hleft] at hs1'; cases hs1'
            | inr k1 => cases hs_one : eS j₂ with
              | inl _ => rw [hs_one] at hs2'; cases hs2'
              | inr k2 =>
                  dsimp only at heq; rw [hleft,
                  hs_one] at heq; dsimp only at heq; exact eS.injective (by rw [hleft, hs_one, heq])
          have hc1 : J.card ≤ (Finset.univ.erase k).card := by
            rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
          have hc2 : (Finset.univ.erase k).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨j₀, hj₀J, he₀⟩ := hex 0
        obtain ⟨j₁, hj₁J, he₁⟩ := hex 1
        have hnum : (W.filter fun t =>
            pS t = pS ω ∧ ∀ j : ↥J, aS t j.val = aS ω j.val).card ≤ 1 := by
          have hsub : (W.filter fun t =>
              pS t = pS ω ∧ ∀ j : ↥J, aS t j.val = aS ω j.val) ⊆
              W.filter fun t => tripleCoord i₀ t = tripleCoord i₀ ω ∧
                tripleCoord (otherCoords i₀).1 t = tripleCoord (otherCoords i₀).1 ω ∧
                tripleCoord (otherCoords i₀).2 t = tripleCoord (otherCoords i₀).2 ω := by
            intro t ht; obtain ⟨htW, hpt, hat⟩ := Finset.mem_filter.mp ht
            have hv0 := congrArg Subtype.val (hat ⟨j₀, hj₀J⟩)
            have hv1 := congrArg Subtype.val (hat ⟨j₁, hj₁J⟩)
            dsimp only [aS] at hv0 hv1
            have ht1 : tripleCoord (otherCoords i₀).1 t = tripleCoord (otherCoords i₀).1 ω :=
                by
              split at hv0 <;> rename_i h'
              · rw [he₀] at h'; cases h'
              · rw [he₀] at h'; cases h'
              · rw [he₀] at h'; cases h'; simpa [htW, hωW] using hv0
            have ht2 : tripleCoord (otherCoords i₀).2 t = tripleCoord (otherCoords i₀).2 ω :=
                by
              split at hv1 <;> rename_i h'
              · rw [he₁] at h'; cases h'
              · rw [he₁] at h'; cases h'
              · rw [he₁] at h'; cases h'; simpa [htW, hωW] using hv1
            exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hpt).1, ht1, ht2⟩
          exact (Finset.card_le_card hsub).trans (card_filter_triple_all_coords_le i₀ _ _ _)
        calc ((W.filter _).card : ℝ) / (N_loc ω (J_fix, false) : ℝ)
            ≤ 1 / ((c₂ / 6) * s ^ (-0.18 : ℝ) * (rest.card : ℝ) ^ 2) :=
              div_le_div₀ zero_le_one (by exact_mod_cast hnum) (by positivity) hNJ_lb
          _ = (6 / c₂) * s ^ (0.18 : ℝ) / (rest.card : ℝ) ^ 2 := by
              rw [Real.rpow_neg hs0.le]; field_simp
          _ ≤ max 1 (6 / c₂) * (K : ℝ) ^ 2 / (rest.card : ℝ) ^ 2 := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              have hK2 : s ^ (0.18 : ℝ) ≤ (K : ℝ) ^ 2 :=
                  hs18_K.trans (by nlinarith only [hK_ge1])
              exact mul_le_mul (le_max_right _ _) hK2 (by positivity) (by positivity)
    · let J_V := J.filter fun j => match eS j with | .inl (.inl _) => true | _ => false
      let J_Z := J.filter fun j => match eS j with | .inl (.inr _) => true | _ => false
      have hJ_disj : Disjoint J_V J_Z := disjoint_left.mpr fun j hleft hs_one => by
        have a := (Finset.mem_filter.mp hleft).2; have b' := (Finset.mem_filter.mp hs_one).2
        cases h : eS j with
        | inr _ => rw [h] at a; cases a
        | inl s' => cases s' with | inl _ => rw [h] at b'; cases b' | inr _ => rw [h] at a; cases a
      have hJ_un : J = J_V ∪ J_Z := by
        ext j; simp only [J_V, J_Z, Finset.mem_union, Finset.mem_filter]; constructor
        · intro hj; have hsd := hJside j hj; dsimp only [sideS] at hsd
          cases h : eS j with | inr _ => rw [h] at hsd; cases hsd | inl s' => cases s' <;> simp [hj]
        · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
      have hJZ_le1 : J_Z.card ≤ 1 := by
        rw [Finset.card_le_one]; intro j₁ hj₁ j₂ hj₂
        have a := (Finset.mem_filter.mp hj₁).2; have b' := (Finset.mem_filter.mp hj₂).2
        cases hleft : eS j₁ with
        | inr _ => rw [hleft] at a; cases a
        | inl s1 => cases s1 with
          | inl _ => rw [hleft] at a; cases a
          | inr _ => cases hs_one : eS j₂ with
            | inr _ => rw [hs_one] at b'; cases b'
            | inl s2 => cases s2 with
              | inl _ => rw [hs_one] at b'; cases b'
              | inr _ => exact eS.injective (by rw [hleft, hs_one])
      let hasZ : Bool := decide J_Z.Nonempty
      let I : Finset (Fin 4) := J_V.biUnion fun j =>
          match eS j with
          | .inl (.inl m) => {m.val}
          | _ => ∅
      have hI_disj : Disjoint J_fix I := disjoint_left.mpr fun m hm1 hmI => by
        obtain ⟨j, _, hmj⟩ := Finset.mem_biUnion.mp hmI
        cases h : eS j with
        | inr _ => rw [h] at hmj; exact absurd hmj (Finset.notMem_empty _)
        | inl s' => cases s' with
          | inr _ => rw [h] at hmj; exact absurd hmj (Finset.notMem_empty _)
          | inl m' =>
            rw [h] at hmj; dsimp only at hmj; rw [Finset.mem_singleton] at hmj
            exact (Finset.mem_sdiff.mp m'.prop).2 (hmj ▸ hm1)
      have hI_card : I.card = J_V.card := by
        have hdis : (J_V : Set (Fin rS)).PairwiseDisjoint (fun j =>
            match eS j with | .inl (.inl m) => ({m.val} : Finset (Fin 4)) | _ => ∅) := by
          intro j₁ hj₁ j₂ hj₂ hne'
          have hleft := (Finset.mem_filter.mp hj₁).2; have hs_one :=
            (Finset.mem_filter.mp hj₂).2
          cases he1 : eS j₁ with
          | inr _ => rw [he1] at hleft; cases hleft
          | inl s1 => cases s1 with
            | inr _ => rw [he1] at hleft; cases hleft
            | inl m1 => cases he2 : eS j₂ with
              | inr _ => rw [he2] at hs_one; cases hs_one
              | inl s2 => cases s2 with
                | inr _ => rw [he2] at hs_one; cases hs_one
                | inl m2 =>
                  dsimp only [Function.onFun]; rw [he1, he2]; simp only [Finset.disjoint_singleton]
                  intro heq; exact hne' (eS.injective (by rw [he1, he2, Subtype.ext heq]))
        rw [Finset.card_biUnion hdis]
        calc ∑ j ∈ J_V, (match eS j with
              | .inl (.inl m) => ({m.val} : Finset (Fin 4))
              | _ => ∅).card
            = ∑ _j ∈ J_V, 1 := Finset.sum_congr rfl fun j hj => by
                have hleft := (Finset.mem_filter.mp hj).2
                cases he1 : eS j with
                | inr _ => rw [he1] at hleft; cases hleft
                | inl s1 => cases s1 with | inr _ => rw [he1] at hleft; cases hleft | inl _ => rfl
          _ = J_V.card := by simp
      have hsub_JI : (W.filter fun t => pS t = pS ω ∧ ∀ j : ↥J, aS t j.val = aS ω j.val) ⊆
          W.filter fun t => tripleCoord i₀ t = tripleCoord i₀ ω ∧
            (∀ m ∈ J_fix ∪ I, c t m = c ω m) ∧ (hasZ = true → z₃ t = z₃ ω) := by
        intro t ht; obtain ⟨htW, hpt, hat⟩ := Finset.mem_filter.mp ht
        refine Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hpt).1, fun m hm => ?_, fun hZ => ?_⟩
        · rcases Finset.mem_union.mp hm with hm1 | hmI
          · exact congrFun (Prod.mk.inj hpt).2 ⟨m, hm1⟩
          · obtain ⟨j, hjV, hmj⟩ := Finset.mem_biUnion.mp hmI
            cases he : eS j with
            | inr _ => rw [he] at hmj; exact absurd hmj (Finset.notMem_empty _)
            | inl s' => cases s' with
              | inr _ => rw [he] at hmj; exact absurd hmj (Finset.notMem_empty _)
              | inl m' =>
                rw [he] at hmj; dsimp only at hmj; rw [Finset.mem_singleton] at hmj
                have hv := congrArg Subtype.val (hat ⟨j, (Finset.mem_filter.mp hjV).1⟩)
                dsimp only [aS] at hv; split at hv <;> rename_i h'
                · rw [he] at h'; cases h'; simp only [htW, hωW,
                    ↓reduceDIte] at hv; exact hmj ▸ hv
                · rw [he] at h'; cases h'
                · rw [he] at h'; cases h'
        · obtain ⟨j, hjZ⟩ := of_decide_eq_true hZ
          have hfilter := (Finset.mem_filter.mp hjZ).2
          have hv := congrArg Subtype.val (hat ⟨j, (Finset.mem_filter.mp hjZ).1⟩)
          cases he : eS j with
          | inr _ => rw [he] at hfilter; cases hfilter
          | inl s' => cases s' with
            | inl _ => rw [he] at hfilter; cases hfilter
            | inr _ =>
              dsimp only [aS] at hv; split at hv <;> rename_i h'
              · rw [he] at h'; cases h'
              · rw [he] at h'; cases h'; simpa [htW, hωW] using hv
              · rw [he] at h'; cases h'
      have hmax_le := hW₁_max ω hω₁ (J_fix ∪ I, hasZ)
      have hlogs : 0 < Real.log s := Real.log_pos hs1
      have hrat_s : (N_loc ω (J_fix ∪ I, hasZ) : ℝ) / (N_loc ω (J_fix, false) : ℝ) ≤
          s ^ (-(0.045 * (I.card : ℝ) + (if hasZ then 1.06 else 0))) := by
        rcases Nat.eq_zero_or_pos (N_loc ω (J_fix ∪ I, hasZ)) with hz | hpos
        · rw [hz, Nat.cast_zero, zero_div]; exact (Real.rpow_pos_of_pos hs0 _).le
        · dsimp only at hmax_le
          rw [Finset.card_union_of_disjoint hI_disj, Nat.cast_add] at hmax_le
          have hsub :
              Real.log ((N_loc ω (J_fix ∪ I, hasZ) : ℝ) / (N_loc ω (∅, false) : ℝ)) /
              Real.log s -
              Real.log ((N_loc ω (J_fix, false) : ℝ) / (N_loc ω (∅, false) : ℝ)) /
                Real.log s ≤
              -(0.045 * (I.card : ℝ) + (if hasZ then 1.06 else 0)) := by linarith
          have hmul := mul_le_mul_of_nonneg_right hsub hlogs.le
          rw [sub_mul, div_mul_cancel₀ _ hlogs.ne', div_mul_cancel₀ _ hlogs.ne'] at hmul
          have hN0p : (0 : ℝ) < (N_loc ω (∅, false) : ℝ) := Nat.cast_pos.mpr hN0_pos
          have hNJp : (0 : ℝ) < (N_loc ω (J_fix, false) : ℝ) := Nat.cast_pos.mpr hNJ_pos
          have hposR : (0 : ℝ) < (N_loc ω (J_fix ∪ I, hasZ) : ℝ) := Nat.cast_pos.mpr hpos
          have hdiv_eq :
              Real.log ((N_loc ω (J_fix ∪ I, hasZ) : ℝ) / (N_loc ω (J_fix, false) : ℝ)) =
              Real.log ((N_loc ω (J_fix ∪ I, hasZ) : ℝ) / (N_loc ω (∅, false) : ℝ)) -
              Real.log ((N_loc ω (J_fix, false) : ℝ) / (N_loc ω (∅, false) : ℝ)) := by
            rw [Real.log_div hposR.ne' hNJp.ne', Real.log_div hposR.ne' hN0p.ne',
              Real.log_div hNJp.ne' hN0p.ne']; ring
          rw [← Real.log_le_log_iff (div_pos hposR hNJp) (Real.rpow_pos_of_pos hs0 _),
            hdiv_eq, Real.log_rpow hs0]
          exact hmul
      have hprod_split : ∏ j ∈ J, ((RS j).card : ℝ) =
          (letters.card : ℝ) ^ J_V.card * (rest.card : ℝ) ^ J_Z.card := by
        rw [hJ_un, Finset.prod_union hJ_disj]
        congr 1
        · rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun j hj => ?_
          have hleft := (Finset.mem_filter.mp hj).2; dsimp only [RS]
          cases h : eS j with
          | inr _ => rw [h] at hleft; cases hleft
          | inl s' => cases s' with | inr _ => rw [h] at hleft; cases hleft | inl _ => rfl
        · rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun j hj => ?_
          have hleft := (Finset.mem_filter.mp hj).2; dsimp only [RS]
          cases h : eS j with
          | inr _ => rfl
          | inl s' => cases s' with | inl _ => rw [h] at hleft; cases hleft | inr _ => rfl
      have hJ_card_eq : J.card = J_V.card + J_Z.card := by
        rw [hJ_un, Finset.card_union_of_disjoint hJ_disj]
      have hZ_pow : s ^ (-(if hasZ then (1.06 : ℝ) else 0)) ≤
          ((K : ℝ) / (rest.card : ℝ)) ^ J_Z.card := by
        by_cases hZ : J_Z.Nonempty
        · have hcZ : J_Z.card = 1 := le_antisymm hJZ_le1 (Finset.card_pos.mpr hZ)
          have htr : hasZ = true := decide_eq_true hZ
          simp only [htr, ↓reduceIte, hcZ, pow_one]; exact hR_ratio
        · have hcZ : J_Z.card = 0 :=
            Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hZ)
          have hfl : hasZ = false := decide_eq_false hZ
          simp only [hfl, Bool.false_eq_true, ↓reduceIte, neg_zero, Real.rpow_zero, hcZ, pow_zero]
          exact le_rfl
      rw [hp_eq, hprod_split]
      have hVpow_nn : 0 ≤ ((K : ℝ) / (letters.card : ℝ)) ^ J_V.card :=
          pow_nonneg (div_nonneg (Nat.cast_nonneg _) hVpos.le) _
      have hdenom_nn : 0 ≤ (letters.card : ℝ) ^ J_V.card * (rest.card : ℝ) ^ J_Z.card :=
        mul_nonneg (pow_nonneg hVpos.le _) (pow_nonneg hRpos.le _)
      calc ((W.filter _).card : ℝ) / (N_loc ω (J_fix, false) : ℝ)
          ≤ (N_loc ω (J_fix ∪ I, hasZ) : ℝ) / (N_loc ω (J_fix, false) : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_JI)
              (Nat.cast_nonneg _)
        _ ≤ s ^ (-(0.045 * (I.card : ℝ) + (if hasZ then 1.06 else 0))) := hrat_s
        _ = (s ^ (-0.045 : ℝ)) ^ J_V.card * s ^ (-(if hasZ then (1.06 : ℝ) else 0)) := by
            rw [neg_add, Real.rpow_add hs0, hI_card, ← Real.rpow_natCast,
              ← Real.rpow_mul hs0.le]
            congr 2; ring
        _ ≤ ((K : ℝ) / (letters.card : ℝ)) ^ J_V.card *
            ((K : ℝ) / (rest.card : ℝ)) ^ J_Z.card :=
            mul_le_mul (pow_le_pow_left₀ (Real.rpow_pos_of_pos hs0 _).le hV_ratio _) hZ_pow
              (Real.rpow_pos_of_pos hs0 _).le hVpow_nn
        _ = 1 *
            (K : ℝ) ^ J.card / ((letters.card : ℝ) ^ J_V.card * (rest.card : ℝ) ^ J_Z.card) :=
            by
            rw [hJ_card_eq, pow_add, div_pow, div_pow, div_mul_div_comm, one_mul]
        _ ≤ max 1 (6 / c₂) * (K : ℝ) ^ J.card /
              ((letters.card : ℝ) ^ J_V.card * (rest.card : ℝ) ^ J_Z.card) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (Nat.cast_nonneg _) _))
                hdenom_nn
  obtain ⟨F₁', B₁, hF₁'sub, hF₁'ge, _, hB₁card, hB₁cov⟩ :=
    insertion_capture_of_unif_subset hW₁_sub hρS_pos hW₁_dens pS zS hK1
      (fun j => by
        dsimp only [RS]
        rcases eS j with (m | u) | k
        · exact hVne
        · exact hRne
        · exact hRne)
      sideS aS (neg_ballOn marks _)
      (C_rat := max 1 (6 / c₂)) hsumS hratS
  have hB₁_le : (B₁.card : ℝ) ≤ s ^ (0.965 : ℝ) := by
    have hbig : 64 * (3 : ℝ) ^ rS * max 1 (2 * max 1 (6 / c₂) / ρS) *
        (3 + 32 * (rS : ℝ) * Real.log s) ≤ s ^ ((0.965 : ℝ) - 0.96) := by
      have h3p : (3 : ℝ) ^ rS ≤ (3 : ℝ) ^ (7 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) hrS_le
      have hC_le : max 1 (2 * max 1 (6 / c₂) / ρS) ≤
          max 1 (2 * max 1 (6 / c₂) / (c₂ / 65536)) :=
        max_le (le_max_left _ _)
          ((div_le_div_of_nonneg_left (by positivity) (by positivity) hρS_ge).trans
            (le_max_right _ _))
      have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
      have hr_leR : (rS : ℝ) ≤ 7 := by exact_mod_cast hrS_le
      have hrS_le' : 3 + 32 * (rS : ℝ) * Real.log s ≤ 230 * (1 + Real.log s) := by
        nlinarith only [hr_leR, hlog_nn]
      calc 64 * (3 : ℝ) ^ rS * max 1 (2 * max 1 (6 / c₂) / ρS) *
          (3 + 32 * (rS : ℝ) * Real.log s)
          ≤ 64 * (3 : ℝ) ^ (7 : ℕ) * max 1 (2 * max 1 (6 / c₂) / (c₂ / 65536)) *
              (230 * (1 + Real.log s)) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h3p (by norm_num)) hC_le
              (by positivity) (by positivity)) hrS_le' (by positivity) (by positivity)
        _ = C_cap * (1 + Real.log s) := by rw [hCcap_def]; ring
        _ ≤ C_big * (1 + Real.log s) :=
            mul_le_mul_of_nonneg_right hCcap_le (by linarith only [hlog_nn])
        _ ≤ s ^ (0.005 : ℝ) := hCbig_005
        _ = s ^ ((0.965 : ℝ) - 0.96) := by norm_num
    exact hB₁card.trans (capture_basis_le_rpow hs2 (by positivity) (by norm_num)
      (fun j => by
        dsimp only [RS]
        rcases eS j with (m | u) | k
        · exact hVne
        · exact hRne
        · exact hRne)
      (fun j => by
        dsimp only [RS]; rcases eS j with (m | u) | k
        · exact hVle.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
        · exact hRub.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
        · exact hRub.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)))
      hK_le hbig)
  let D₁ := F₁'.image fun ω => zS (pS ω)
  have hD₁_cov : D₁ ⊆
      ballOn B₁ B₁.card + ballOn (ballOn marks (3 * radius)) (2 * D₁.card) := by
    intro d hd; obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd; exact hB₁cov ω hω
  obtain ⟨hF₁_sub, _, hF₁_diff, hD₁_ball⟩ := signedBall_absorb_capture hD₁_cov
  let F₁ := marks ∪ B₁
  let r₁ := max (3 * radius) (B₁.card + 2 * D₁.card * (3 * radius))
  have hr₁_le : (r₁ : ℝ) ≤ s ^ (7 : ℝ) * (radius : ℝ) := by
    have hD1_le : (D₁.card : ℝ) ≤ s ^ (6 : ℝ) := by
      have hleft : (D₁.card : ℝ) ≤ (W.card : ℝ) := by
        exact_mod_cast Finset.card_image_le.trans (Finset.card_le_card (hF₁'sub.trans hW₁_sub))
      have hcardrest_le : (rest.card : ℝ) ^ 3 ≤ s ^ (6 : ℝ) := by
        calc (rest.card : ℝ) ^ 3 ≤ (s ^ (2 : ℝ)) ^ 3 := pow_le_pow_left₀ hRpos.le hRub 3
          _ = s ^ (6 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
      exact hleft.trans (hWcard_le.trans hcardrest_le)
    have hrc : (1 : ℝ) ≤ (radius : ℝ) := by exact_mod_cast (le_trans hr0 hrcur)
    have hs6 : (1 : ℝ) ≤ s ^ (6 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
    have hB1_6 : (B₁.card : ℝ) ≤ s ^ (6 : ℝ) :=
      hB₁_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    have h7s : (7 : ℝ) * s ^ (6 : ℝ) ≤ s ^ (7 : ℝ) := by
      calc (7 : ℝ) * s ^ (6 : ℝ) ≤ s ^ (1 : ℝ) * s ^ (6 : ℝ) :=
            mul_le_mul_of_nonneg_right (by rw [Real.rpow_one]; linarith) (by positivity)
        _ = s ^ (7 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    dsimp only [r₁]; rw [Nat.cast_max]; refine max_le ?_ ?_
    · push_cast; nlinarith only [h7s, hs6, hrc]
    · have hBr : (B₁.card : ℝ) ≤ s ^ (6 : ℝ) * (radius : ℝ) :=
        hB1_6.trans (le_mul_of_one_le_right (by positivity) hrc)
      have hDr : (D₁.card : ℝ) * (radius : ℝ) ≤ s ^ (6 : ℝ) * (radius : ℝ) :=
        mul_le_mul_of_nonneg_right hD1_le (by positivity)
      have hfourth : (2 : ℝ) * (D₁.card : ℝ) * (3 * (radius : ℝ)) =
          6 * ((D₁.card : ℝ) * (radius : ℝ)) := by ring
      have h7r : 7 * s ^ (6 : ℝ) * (radius : ℝ) ≤ s ^ (7 : ℝ) * (radius : ℝ) :=
        mul_le_mul_of_nonneg_right h7s (by positivity)
      have h7e : 7 * s ^ (6 : ℝ) * (radius : ℝ) =
          s ^ (6 : ℝ) * (radius : ℝ) + 6 * (s ^ (6 : ℝ) * (radius : ℝ)) := by ring
      push_cast; linarith only [hBr, hDr, hfourth, h7r, h7e]
  have hF₁'_ge_R : (c₂ / 131072) * (rest.card : ℝ) ^ 3 ≤ (F₁'.card : ℝ) := by
    have hleft : (ρS / 2) * (W.card : ℝ) = (1 / 2 : ℝ) * (W₁.card : ℝ) := by
      dsimp only [ρS]
      calc ((W₁.card : ℝ) / (W.card : ℝ) / 2) * (W.card : ℝ)
          = (1 / 2 : ℝ) * (((W₁.card : ℝ) / (W.card : ℝ)) * (W.card : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * (W₁.card : ℝ) := by rw [div_mul_cancel₀ _ hWpos.ne']
    linarith only [hF₁'ge, hleft, hW₁_ge]
  by_cases hJ_le2 : J_fix.card ≤ 2
  · let captured := F₁'.image (tripleCoord i₀)
    have hRcov_sub : captured ⊆ rest := fun x hx => by
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
      have hm := hWsub ω (hW₁_sub (hF₁'sub hω)); fin_cases i₀ <;> simp [tripleCoord, hm]
    have hRcov_card : (c₂ / 131072) * (rest.card : ℝ) ≤ (captured.card : ℝ) := by
      have hsub : F₁'.image (fun ω => (tripleCoord i₀ ω,
          (tripleCoord (otherCoords i₀).1 ω, tripleCoord (otherCoords i₀).2 ω))) ⊆
          captured ×ˢ (rest ×ˢ rest) := fun p hp => by
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hp
        have hm := hWsub ω (hW₁_sub (hF₁'sub hω))
        refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hω, Finset.mem_product.mpr ?_⟩
        fin_cases i₀ <;> simp [otherCoords, tripleCoord, hm]
      have hinj : Function.Injective (fun ω : G × G × G => (tripleCoord i₀ ω,
          (tripleCoord (otherCoords i₀).1 ω, tripleCoord (otherCoords i₀).2 ω))) := by
        intro ω₁ ω₂ heq
        exact triple_eq_of_coords i₀ (Prod.mk.inj heq).1
          (Prod.mk.inj (Prod.mk.inj heq).2).1 (Prod.mk.inj (Prod.mk.inj heq).2).2
      have hc1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product] at hc1
      have hcR : (F₁'.card : ℝ) ≤ (captured.card : ℝ) * (rest.card : ℝ) ^ 2 := by
        have hcardF₁_le : (F₁'.card : ℝ) ≤
            (captured.card : ℝ) * ((rest.card : ℝ) * (rest.card : ℝ)) := by
          exact_mod_cast hc1
        linarith only [hcardF₁_le, show (captured.card : ℝ) * (rest.card : ℝ) ^ 2 =
          (captured.card : ℝ) * ((rest.card : ℝ) * (rest.card : ℝ)) by ring]
      have hmul : ((c₂ / 131072) * (rest.card : ℝ)) * (rest.card : ℝ) ^ 2 ≤
          (captured.card : ℝ) * (rest.card : ℝ) ^ 2 := by
        linarith only [hF₁'_ge_R, hcR,
          show ((c₂ / 131072) * (rest.card : ℝ)) * (rest.card : ℝ) ^ 2 =
            (c₂ / 131072) * (rest.card : ℝ) ^ 3 by ring]
      exact le_of_mul_le_mul_right hmul (pow_pos hRpos 2)
    refine ⟨F₁, r₁, captured, hF₁_sub,
      le_trans (Nat.le_mul_of_pos_left radius (by decide)) (le_max_left _ _),
      (by exact_mod_cast hF₁_diff : ((F₁ \ marks).card : ℝ) ≤ _).trans hB₁_le,
      hr₁_le, hRcov_sub, hRcov_card, ?_⟩
    intro x hx; obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
    have hmem : tripleCoord i₀ ω - ∑ m ∈ J_fix, c ω m ∈ ballOn F₁ r₁ := by
      have h := hD₁_ball (Finset.mem_image_of_mem _ hω)
      dsimp only [zS, pS] at h; rwa [Finset.sum_coe_sort J_fix (fun m => c ω m)] at h
    have hsum_vv : (∑ m ∈ J_fix, c ω m) ∈ letters + letters :=
      sum_le_two_mem_add hV0 hJ_le2 (c ω) fun m _ => (hcz ω (hW₁_sub (hF₁'sub hω))).1 m
    have heq : tripleCoord i₀ ω =
        (∑ m ∈ J_fix, c ω m) + (tripleCoord i₀ ω - ∑ m ∈ J_fix, c ω m) := by abel
    rw [heq]; exact Finset.add_mem_add hsum_vv hmem
  · exfalso
    have hF1_card : (F₁.card : ℝ) ≤ 2 * s ^ (2 : ℝ) := by
      have hleft : (F₁.card : ℝ) ≤ (marks.card : ℝ) + (B₁.card : ℝ) := by
        exact_mod_cast Finset.card_union_le marks B₁
      have hcardB₁_le : (B₁.card : ℝ) ≤ s ^ (2 : ℝ) :=
        hB₁_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
      linarith only [hleft, hcardB₁_le, hFcur_le]
    exact two_coordinate_contradiction hc₂ hεi_pos h262_le hα_εi hs10 hr0
      hrcur hCbig_le h100_005
      hRne hRsub hV0 hF0cur hF₁_sub (le_max_left _ _)
      ((by exact_mod_cast hF₁_diff : ((F₁ \ marks).card : ℝ) ≤ _).trans hB₁_le)
      hF1_card hr₁_le hpack hRlb hVle hFdiff_bud hMmark hMrad hθ_small
      hWsub hcz hsumW (hF₁'sub.trans hW₁_sub) hF₁'_ge_R hJ_le2
      (fun ω hω => by
        have h := hD₁_ball (Finset.mem_image_of_mem _ hω)
        dsimp only [zS, pS] at h; rwa [Finset.sum_coe_sort J_fix (fun m => c ω m)] at h)
      hfin2_inst

/-- If a `c₂`-dense subset `W ⊆ rest^3` satisfies `x₁ + x₂ + x₃ - (∑_{m :
  Fin 4} c_m + z₃) ∈
B_{3 radius}(marks)` with `c_m ∈ letters`, `z₃ ∈ rest`, and every `z₀ ∈
  rest` has at most `6
s^{4.01}` preimages in `W`, then under packing halt on `R₀`, a constant fraction `(c₂ / 131072)
* |rest|` of `rest` lies in `letters + letters + B_{r₁}(F₁)` with `|F₁ \ marks| ≤
  s^0.965` and
`r₁ ≤ s^7 * radius`. -/
theorem cover_two_coordinates (c₂ : ℝ) (hc₂ : 0 < c₂) :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R₀ rest letters F₀ marks : Finset G} {r₀ radius M_mark M_rad : ℕ} {θ s : ℝ},
        S₀ ≤ s → R₀.Nonempty → rest.Nonempty → rest ⊆ R₀ → (0 : G) ∈ letters →
        F₀ ⊆ marks → 1 ≤ r₀ → r₀ ≤ radius →
        PackingHalted R₀ F₀ r₀ M_mark M_rad θ →
        s ^ (1.99 : ℝ) ≤ (rest.card : ℝ) → (rest.card : ℝ) ≤ s ^ (2 : ℝ) →
        (letters.card : ℝ) ≤ s ^ (1.001 : ℝ) →
        (marks.card : ℝ) ≤ s ^ (2 : ℝ) →
        ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) →
        s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) →
        s ^ (16 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
        θ * (R₀.card : ℝ) ≤ (c₂ / 1000000) * (rest.card : ℝ) →
        ∀ {W : Finset (G × G × G)} (c : G × G × G → Fin 4 → G) (z₃ : G × G × G → G),
          (∀ ω ∈ W, ω.1 ∈ rest ∧ ω.2.1 ∈ rest ∧ ω.2.2 ∈ rest) →
          c₂ * (rest.card : ℝ) ^ 3 ≤ (W.card : ℝ) →
          (∀ ω ∈ W, (∀ m : Fin 4, c ω m ∈ letters) ∧ z₃ ω ∈ rest) →
          (∀ ω ∈ W, (ω.1 + ω.2.1 + ω.2.2) - ((∑ m : Fin 4, c ω m) + z₃ ω) ∈
            ballOn marks (3 * radius)) →
          (∀ z₀ ∈ rest, ((W.filter fun ω => z₃ ω = z₀).card : ℝ) ≤
            6 * s ^ (4.01 : ℝ)) →
          ∃ (F₁ : Finset G) (r₁ : ℕ) (captured : Finset G),
            marks ⊆ F₁ ∧ radius ≤ r₁ ∧
            ((F₁ \ marks).card : ℝ) ≤ s ^ (0.965 : ℝ) ∧
            (r₁ : ℝ) ≤ s ^ (7 : ℝ) * (radius : ℝ) ∧
            captured ⊆ rest ∧
            (c₂ / 131072) * (rest.card : ℝ) ≤ (captured.card : ℝ) ∧
            ∀ x ∈ captured, x ∈ letters + letters + ballOn F₁ r₁ := by
  obtain ⟨ε_i, S_i, hεi_pos, _, _, hfin2⟩ :=
      exists_ball_excluding_dense_pair_cover (a₁ := 2) (a₂ := 2) (τ := 0.5)
    (by norm_num) (by norm_num) (by norm_num)
  let C_cap : ℝ :=
      64 * (3 : ℝ) ^ (7 : ℕ) * max 1 (2 * max 1 (6 / c₂) / (c₂ / 65536)) * 230
  let C_big : ℝ := max (max C_cap (max (36 / c₂) (262144 / c₂))) 100
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let α_min : ℝ := min 0.005 ε_i
  have hα_pos : 0 < α_min := lt_min (by norm_num) hεi_pos
  let S₀ : ℝ := max S_i (max 10
    (Real.exp ((Real.log (C_big + 2) + Real.log (2 / α_min + 2) + 4) / (α_min / 2)) + 2))
  refine ⟨S₀, le_trans (by norm_num) ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro G _ _ R₀ rest letters F₀ marks r₀ radius M_mark M_rad θ s hs hR₀ hRne hRsub hV0
    hF0cur
    hr0 hrcur hpack hRlb hRub hVle hFcur_le hFdiff_bud hMmark hMrad hθ_small
    W c z₃ hWsub hWdens hcz hsumW hz₃_fib
  classical
  have hs_i : S_i ≤ s := (le_max_left _ _).trans hs
  have hs10 : 10 ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hs2 : 2 ≤ s := by linarith
  have hVne : letters.Nonempty := ⟨0, hV0⟩
  have hRpos : (0 : ℝ) < (rest.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hRne)
  have hVpos : (0 : ℝ) < (letters.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hVne)
  have hCbig_rpow : C_big * (1 + Real.log s) ≤ s ^ α_min :=
    const_mul_one_add_log_le_rpow hCbig_pos hα_pos ((le_max_right _ _).trans hs)
  have hCbig_005 : C_big * (1 + Real.log s) ≤ s ^ (0.005 : ℝ) :=
    hCbig_rpow.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (min_le_left _ _))
  have hCbig_le : C_big ≤ s ^ α_min := by
    have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
    calc C_big = C_big * 1 := (mul_one _).symm
      _ ≤ C_big * (1 + Real.log s) := mul_le_mul_of_nonneg_left (by linarith) hCbig_pos.le
      _ ≤ s ^ α_min := hCbig_rpow
  have h100_005 : (100 : ℝ) ≤ s ^ (0.005 : ℝ) :=
    (le_max_right _ _).trans
      (hCbig_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (min_le_left _ _)))
  have hWcard_le : (W.card : ℝ) ≤ (rest.card : ℝ) ^ 3 := by
    have hsub : W ⊆ rest ×ˢ (rest ×ˢ rest) := fun ω hω =>
      Finset.mem_product.mpr ⟨(hWsub ω hω).1,
        Finset.mem_product.mpr ⟨(hWsub ω hω).2.1, (hWsub ω hω).2.2⟩⟩
    have hc := Finset.card_le_card hsub; simp only [Finset.card_product] at hc
    have hcast : (W.card : ℝ) ≤
        (rest.card : ℝ) * ((rest.card : ℝ) * (rest.card : ℝ)) := by
      exact_mod_cast hc
    linarith [show (rest.card : ℝ) ^ 3 =
      (rest.card : ℝ) * ((rest.card : ℝ) * (rest.card : ℝ)) by ring]
  have hWne : W.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (by positivity) hWdens
    exact_mod_cast hpos)
  have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hWne)
  -- Prune `W` on all three coordinates simultaneously (`≥ (c₂ / 6) * |rest|^2` each).
  let W₀ := W.filter fun ω => ∀ i : Fin 3,
    (c₂ / 6) * (rest.card : ℝ) ^ 2 ≤
      ((W.filter fun t => tripleCoord i t = tripleCoord i ω).card : ℝ)
  have hW₀_ge : (c₂ / 2) * (rest.card : ℝ) ^ 3 ≤ (W₀.card : ℝ) := by
    let B (i : Fin 3) := W.filter fun ω =>
      ((W.filter fun t => tripleCoord i t = tripleCoord i ω).card : ℝ) <
        (c₂ / 6) * (rest.card : ℝ) ^ 2
    have hB_le : ∀ i : Fin 3, ((B i).card : ℝ) ≤ (c₂ / 6) * (rest.card : ℝ) ^ 3 :=
        fun i => by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := tripleCoord i) (s := B i) (t := rest)
        (fun ω hω => by
          have hm := hWsub ω (Finset.mem_filter.mp hω).1
          fin_cases i <;> simp [tripleCoord, hm])
      rw [hfib, Nat.cast_sum]
      calc ∑ x ∈ rest, (((B i).filter fun ω => tripleCoord i ω = x).card : ℝ)
          ≤ ∑ _x ∈ rest, ((c₂ / 6) * (rest.card : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rcases ((B i).filter fun ω =>
              tripleCoord i ω = x).eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
            · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
            · have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hω₀).1).2
              rw [(Finset.mem_filter.mp hω₀).2] at hlt
              have hsub : ((B i).filter fun ω => tripleCoord i ω = x) ⊆
                  W.filter fun t => tripleCoord i t = x :=
                Finset.filter_subset_filter _ (Finset.filter_subset _ _)
              exact (by exact_mod_cast Finset.card_le_card hsub : (((B i).filter _).card : ℝ) ≤
                _).trans hlt.le
        _ = (c₂ / 6) * (rest.card : ℝ) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hcov : W ⊆ W₀ ∪ (B 0 ∪ (B 1 ∪ B 2)) := by
      intro ω hω
      by_cases hcardi_le : ∀ i : Fin 3, (c₂ / 6) * (rest.card : ℝ) ^ 2 ≤
          ((W.filter fun t => tripleCoord i t = tripleCoord i ω).card : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hcardi_le⟩)
      · push Not at hcardi_le; obtain ⟨i, hi⟩ := hcardi_le
        refine Finset.mem_union_right _ ?_
        fin_cases i
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hi⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hi⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hω, hi⟩))
    have hc : (W.card : ℝ) ≤
        (W₀.card : ℝ) + ((B 0).card : ℝ) + ((B 1).card : ℝ) + ((B 2).card : ℝ) := by
      have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      have hright := Finset.card_union_le (B 0) (B 1 ∪ B 2)
      have hcard' := Finset.card_union_le (B 1) (B 2)
      have : W.card ≤ W₀.card + (B 0).card + (B 1).card + (B 2).card := by omega
      exact_mod_cast this
    linarith only [hc, hB_le 0, hB_le 1, hB_le 2, hWdens]
  -- Simultaneous maximizer `(J_i, b_i)` for each `i : Fin 3`.
  let N_i (i : Fin 3) (ω : G × G × G) (cfg : Finset (Fin 4) × Bool) : ℕ :=
    (W.filter fun t => tripleCoord i t = tripleCoord i ω ∧
      (∀ m ∈ cfg.1, c t m = c ω m) ∧ (cfg.2 = true → z₃ t = z₃ ω)).card
  let Φ_i (i : Fin 3) (ω : G × G × G) (cfg : Finset (Fin 4) × Bool) : ℝ :=
    Real.log ((N_i i ω cfg : ℝ) / (N_i i ω (∅, false) : ℝ)) / Real.log s +
      0.045 * (cfg.1.card : ℝ) + (if cfg.2 then 1.06 else 0)
  let pickCfg (i : Fin 3) (ω : G × G × G) : Finset (Fin 4) × Bool :=
    (Finset.univ.exists_max_image (Φ_i i ω) Finset.univ_nonempty).choose
  have hpick_max : ∀ i ω cfg, Φ_i i ω cfg ≤ Φ_i i ω (pickCfg i ω) := fun i ω cfg =>
    (Finset.univ.exists_max_image (Φ_i i ω) Finset.univ_nonempty).choose_spec.2 cfg
      (Finset.mem_univ cfg)
  obtain ⟨cfgF, hW₁_ge'⟩ := exists_pigeonhole_fibre
    (⟨fun _ =>
      (∅, false)⟩ : Nonempty (Fin 3 → Finset (Fin 4) × Bool)) W₀ (fun ω i => pickCfg i ω)
  let W₁ := W₀.filter fun ω => (fun i => pickCfg i ω) = cfgF
  have hcard_cfg : (Fintype.card (Fin 3 → Finset (Fin 4) × Bool) : ℝ) = 32768 := by norm_num
  have hW₁_ge : (c₂ / 65536) * (rest.card : ℝ) ^ 3 ≤ (W₁.card : ℝ) := by
    rw [hcard_cfg] at hW₁_ge'; linarith
  have hW₁_sub : W₁ ⊆ W := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  -- Rule out `∀ i, (cfgF i).2 = true` by direct counting on `z₃`-fibres.
  have hex_false : ∃ i₀ : Fin 3, (cfgF i₀).2 = false := by
    by_contra hall; push Not at hall
    have htrue : ∀ i : Fin 3, (cfgF i).2 = true := fun i => Bool.eq_true_of_not_eq_false (hall i)
    -- For every `ω ∈ W₁` and `i`, `|{t ∈ W : coord i t = coord i ω ∧ z₃ t = z₃ ω}|
    -- ≥ (c₂/6) s^{-1.24} |rest|^2`.
    have hdeg_z : ∀ i : Fin 3, ∀ ω ∈ W₁,
        (c₂ / 6) * s ^ (-1.24 : ℝ) * (rest.card : ℝ) ^ 2 ≤
          ((W.filter fun t =>
            tripleCoord i t = tripleCoord i ω ∧ z₃ t = z₃ ω).card : ℝ) := by
      intro i ω hω₁
      have hω₀ := (Finset.mem_filter.mp hω₁).1
      have hωW := (Finset.mem_filter.mp hω₀).1
      have hN0_eq : N_i i ω (∅, false) = (W.filter fun t =>
          tripleCoord i t = tripleCoord i ω).card := by
        dsimp only [N_i]; congr 1; ext t; simp
      have hN0_ge : (c₂ / 6) * (rest.card : ℝ) ^ 2 ≤ (N_i i ω (∅, false) : ℝ) := by
        rw [hN0_eq]; exact (Finset.mem_filter.mp hω₀).2 i
      have hN0_pos : 0 < N_i i ω (∅, false) :=
        Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨hωW, rfl, by simp⟩⟩
      have hNcfg_pos : 0 < N_i i ω (cfgF i) :=
        Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨hωW, rfl, fun _ _ => rfl, fun _ =>
          rfl⟩⟩
      have hge0 : 0 ≤ Φ_i i ω (cfgF i) := by
        have hΦ_eq : Φ_i i ω (∅, false) = 0 := by
          dsimp only [Φ_i]; rw [div_self (Nat.cast_pos.mpr hN0_pos).ne', Real.log_one]; simp
        have hpeq : pickCfg i ω = cfgF i := congrFun (Finset.mem_filter.mp hω₁).2 i
        rw [← hΦ_eq, ← hpeq]; exact hpick_max i ω (∅, false)
      have hJle4 : ((cfgF i).1.card : ℝ) ≤ 4 := by
        exact_mod_cast (Finset.card_le_univ _).trans (by simp)
      have hlogs : 0 < Real.log s := Real.log_pos hs1
      have hlog_ge : -1.24 * Real.log s ≤
          Real.log ((N_i i ω (cfgF i) : ℝ) / (N_i i ω (∅, false) : ℝ)) := by
        dsimp only [Φ_i] at hge0; rw [htrue i, ite_eq_left rfl] at hge0
        have hcard : -1.24 ≤
            Real.log ((N_i i ω (cfgF i) : ℝ) / (N_i i ω (∅, false) : ℝ)) / Real.log s := by
          linarith
        have := mul_le_mul_of_nonneg_right hcard hlogs.le
        rwa [div_mul_cancel₀ _ hlogs.ne'] at this
      have hratio : s ^ (-1.24 : ℝ) ≤
          (N_i i ω (cfgF i) : ℝ) / (N_i i ω (∅, false) : ℝ) := by
        rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hs0 _)
          (div_pos (Nat.cast_pos.mpr hNcfg_pos) (Nat.cast_pos.mpr hN0_pos)), Real.log_rpow hs0]
        exact hlog_ge
      have hsub : (W.filter fun t => tripleCoord i t = tripleCoord i ω ∧
          (∀ m ∈ (cfgF i).1, c t m = c ω m) ∧ ((cfgF i).2 = true → z₃ t = z₃ ω)) ⊆
          W.filter fun t => tripleCoord i t = tripleCoord i ω ∧ z₃ t = z₃ ω :=
            fun t ht => by
        obtain ⟨htW, hti, _, htz⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨htW, hti, htz (htrue i)⟩
      have hle_sub : (N_i i ω (cfgF i) : ℝ) ≤
          ((W.filter fun t =>
            tripleCoord i t = tripleCoord i ω ∧ z₃ t = z₃ ω).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hmul := (le_div_iff₀ (Nat.cast_pos.mpr hN0_pos)).mp hratio
      calc (c₂ / 6) * s ^ (-1.24 : ℝ) * (rest.card : ℝ) ^ 2
          = s ^ (-1.24 : ℝ) * ((c₂ / 6) * (rest.card : ℝ) ^ 2) := by ring
        _ ≤ s ^ (-1.24 : ℝ) * (N_i i ω (∅, false) : ℝ) :=
            mul_le_mul_of_nonneg_left hN0_ge (by positivity)
        _ ≤ (N_i i ω (cfgF i) : ℝ) := hmul
        _ ≤ _ := hle_sub
    -- Bound each fibre `W₁(z₀)` by `s^{3.84}` via `X_i(z₀)` of size `≤ s^{1.28}`.
    have hfib_le : ∀ z₀ ∈ rest, ((W₁.filter fun ω => z₃ ω = z₀).card : ℝ) ≤
        s ^ (3.84 : ℝ) := by
      intro z₀ hz₀
      let Fz := W₁.filter fun ω => z₃ ω = z₀
      have hXi_le : ∀ i : Fin 3, ((Fz.image (tripleCoord i)).card : ℝ) ≤ s ^ (1.28 : ℝ) :=
          by
        intro i
        let Xi := Fz.image (tripleCoord i)
        have hsum_le : ∑ x ∈
            Xi, ((W.filter fun t => tripleCoord i t = x ∧ z₃ t = z₀).card : ℝ) ≤
            6 * s ^ (4.01 : ℝ) := by
          have hdis : (Xi : Set G).PairwiseDisjoint
              (fun x => W.filter fun t => tripleCoord i t = x ∧ z₃ t = z₀) := by
            intro x₁ _ x₂ _ hne'
            exact disjoint_left.mpr fun t hcard hright =>
              hne' ((Finset.mem_filter.mp hcard).2.1.symm.trans (Finset.mem_filter.mp hright).2.1)
          have hsub : Xi.biUnion (fun x => W.filter fun t =>
              tripleCoord i t = x ∧ z₃ t = z₀) ⊆
              W.filter fun t => z₃ t = z₀ := fun t ht => by
            obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp ht
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem).1,
              (Finset.mem_filter.mp hmem).2.2⟩
          have hcast : ∑ x ∈
              Xi, ((W.filter fun t => tripleCoord i t = x ∧ z₃ t = z₀).card : ℝ) ≤
              ((W.filter fun t => z₃ t = z₀).card : ℝ) := by
            rw [← Nat.cast_sum, ← Finset.card_biUnion hdis]
            exact_mod_cast Finset.card_le_card hsub
          exact hcast.trans (hz₃_fib z₀ hz₀)
        have hsum_ge : (Xi.card : ℝ) *
            ((c₂ / 6) * s ^ (-1.24 : ℝ) * (rest.card : ℝ) ^ 2) ≤
            ∑ x ∈ Xi, ((W.filter fun t => tripleCoord i t = x ∧ z₃ t = z₀).card : ℝ) :=
              by
          calc (Xi.card : ℝ) * _ = ∑ _x ∈ Xi, _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum fun x hx => by
                obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
                have hfilter := hdeg_z i ω (Finset.mem_filter.mp hω).1
                rwa [(Finset.mem_filter.mp hω).2] at hfilter
        have hRsq : s ^ (3.98 : ℝ) ≤ (rest.card : ℝ) ^ 2 := by
          calc s ^ (3.98 : ℝ) = (s ^ (1.99 : ℝ)) ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
            _ ≤ (rest.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hRlb 2
        have hc₂_le : 36 / c₂ ≤ s ^ (0.01 : ℝ) :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans
            (hCbig_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le
              ((min_le_left _ _).trans (by norm_num))))
        have hXi_mul : (Xi.card : ℝ) * ((c₂ / 6) * s ^ (2.74 : ℝ)) ≤ 6 * s ^ (4.01 : ℝ) :=
            by
          have hpow : s ^ (2.74 : ℝ) = s ^ (-1.24 : ℝ) * s ^ (3.98 : ℝ) := by
            rw [← Real.rpow_add hs0]; norm_num
          have hge1 : (c₂ / 6) * s ^ (2.74 : ℝ) ≤
              (c₂ / 6) * s ^ (-1.24 : ℝ) * (rest.card : ℝ) ^ 2 := by
            rw [hpow, mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hRsq (by positivity)) (by positivity)
          exact (mul_le_mul_of_nonneg_left hge1 (Nat.cast_nonneg _)).trans (hsum_ge.trans hsum_le)
        calc (Xi.card : ℝ) ≤ (6 * s ^ (4.01 : ℝ)) / ((c₂ / 6) * s ^ (2.74 : ℝ)) :=
              (le_div_iff₀ (by positivity)).mpr hXi_mul
          _ = (36 / c₂) * s ^ (1.27 : ℝ) := by
              rw [show (4.01 : ℝ) = 1.27 + 2.74 by norm_num, Real.rpow_add hs0]
              field_simp [(Real.rpow_pos_of_pos hs0 _).ne', hc₂.ne']; ring
          _ ≤ s ^ (0.01 : ℝ) * s ^ (1.27 : ℝ) :=
              mul_le_mul_of_nonneg_right hc₂_le (by positivity)
          _ = s ^ (1.28 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      have hsub_prod : Fz ⊆ (Fz.image (tripleCoord 0)) ×ˢ
          ((Fz.image (tripleCoord 1)) ×ˢ (Fz.image (tripleCoord 2))) := fun ω hω =>
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hω,
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hω,
            Finset.mem_image_of_mem _ hω⟩⟩
      have hcard_le : (Fz.card : ℝ) ≤ ((Fz.image (tripleCoord 0)).card : ℝ) *
          (((Fz.image (tripleCoord 1)).card : ℝ) * ((Fz.image (tripleCoord 2)).card : ℝ)) := by
        have := Finset.card_le_card hsub_prod; simp only [Finset.card_product] at this
        exact_mod_cast this
      calc (Fz.card : ℝ) ≤ s ^ (1.28 : ℝ) * (s ^ (1.28 : ℝ) * s ^ (1.28 : ℝ)) :=
            hcard_le.trans (mul_le_mul (hXi_le 0)
              (mul_le_mul (hXi_le 1) (hXi_le 2) (Nat.cast_nonneg _) (by positivity))
              (by positivity) (by positivity))
        _ = s ^ (3.84 : ℝ) := by rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
    -- Sum `hfib_le` over `z₀ ∈ rest`: `|W₁| ≤ s^{5.84}`, contradicting `|W₁| ≥
    -- (c₂/65536) s^{5.97}`.
    have hW1_ub : (W₁.card : ℝ) ≤ s ^ (5.84 : ℝ) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := z₃) (s := W₁) (t := rest)
        (fun ω hω => (hcz ω (hW₁_sub hω)).2)
      rw [hfib, Nat.cast_sum]
      calc ∑ z₀ ∈ rest, ((W₁.filter fun ω => z₃ ω = z₀).card : ℝ)
          ≤ ∑ _z₀ ∈ rest, s ^ (3.84 : ℝ) := Finset.sum_le_sum hfib_le
        _ = (rest.card : ℝ) * s ^ (3.84 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ s ^ (2 : ℝ) * s ^ (3.84 : ℝ) := mul_le_mul_of_nonneg_right hRub (by positivity)
        _ = s ^ (5.84 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    have hRcub : s ^ (5.97 : ℝ) ≤ (rest.card : ℝ) ^ 3 := by
      calc s ^ (5.97 : ℝ) = (s ^ (1.99 : ℝ)) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
        _ ≤ (rest.card : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hRlb 3
    have hc2_small : 65536 / c₂ ≤ s ^ (0.1 : ℝ) := by
      have hc₂_le' : 65536 / c₂ ≤ 262144 / c₂ :=
        div_le_div_of_nonneg_right (by norm_num) hc₂.le
      exact hc₂_le'.trans (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left
        _ _))).trans
        (hCbig_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le
          ((min_le_left _ _).trans (by norm_num)))))
    have hstrict : s ^ (5.84 : ℝ) < (c₂ / 65536) * s ^ (5.97 : ℝ) := by
      have hlt : s ^ (5.84 : ℝ) * (65536 / c₂) < s ^ (5.97 : ℝ) := by
        calc s ^ (5.84 : ℝ) * (65536 / c₂) ≤ s ^ (5.84 : ℝ) * s ^ (0.1 : ℝ) :=
              mul_le_mul_of_nonneg_left hc2_small (by positivity)
          _ = s ^ (5.94 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
          _ < s ^ (5.97 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hs1 (by norm_num)
      have hdiv : 0 < c₂ / 65536 := by positivity
      have hmul' := mul_lt_mul_of_pos_left hlt hdiv
      have hmul1 : (c₂ / 65536) * (65536 / c₂) = 1 := by
        rw [div_mul_div_comm, mul_comm c₂, div_self (by positivity)]
      have heq : c₂ / 65536 * (s ^ (5.84 : ℝ) * (65536 / c₂)) = s ^ (5.84 : ℝ) := by
        calc c₂ / 65536 * (s ^ (5.84 : ℝ) * (65536 / c₂))
            = s ^ (5.84 : ℝ) * ((c₂ / 65536) * (65536 / c₂)) := by ring
          _ = s ^ (5.84 : ℝ) := by rw [hmul1, mul_one]
      linarith only [hmul', heq]
    have hmulR := mul_le_mul_of_nonneg_left hRcub (by positivity : 0 ≤ c₂ / 65536)
    linarith only [hW₁_ge, hW1_ub, hstrict, hmulR]
  -- Fix `i₀` with `(cfgF i₀).2 = false`, put `J := (cfgF i₀).1`, capture `coord i₀
  -- ω - ∑_J c_m`.
  obtain ⟨i₀, hi₀_false⟩ := hex_false
  exact capture_two_coordinates hc₂ hεi_pos rfl
    ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (min_le_right _ _) hs10 hr0 hrcur hCbig_005 hCbig_le h100_005
    hRne hRsub hV0 hF0cur hpack hRlb hRub hVle hFcur_le hFdiff_bud hMmark hMrad hθ_small
    hWsub hWcard_le hcz hsumW hW₁_sub hW₁_ge
    (fun ω hω => (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2 i₀)
    (fun ω hω cfg => by
      have hpeq : pickCfg i₀ ω = ((cfgF i₀).1, false) :=
        (congrFun (Finset.mem_filter.mp hω).2 i₀).trans (Prod.ext rfl hi₀_false)
      have h := hpick_max i₀ ω cfg
      rw [hpeq] at h
      dsimp only [Φ_i, N_i] at h
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
      exact h)
    (fun {F' r'} hr' => hfin2 (W₁ := rest) (W₂ := rest) (F₀ := F') (r₀ := r') (s := s)
      hs_i hRne hRne hr' hRub hRub)

end

end TripleSums
