/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.Capture

/-!
We discard the light fibres and retain a family on which the capture estimates apply uniformly.
(Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section FinitaryRobustness

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The light subset `Ω_light` (where both `y` and `z` fibres inside each `(aux, c)`-fibre have
density `< s ^ (-0.04)`) cannot hold half of `Ω₂`, because otherwise 3-letter insertion capture
on `letter` contradicts `PackingHalted` on `R₀`. -/
private lemma robustness_light_lt
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    {β : Type*} [DecidableEq β]
    {R₀ X_iso F₀ marks V_y V_z V_c V_w : Finset G} {r₀ radius M_mark M_rad : ℕ}
    {Idx : Finset β} {Ω_obs Ω₁ Ω₂ : Finset (G × β)} {c_Ω C_cap1 C_big s θ : ℝ}
    (hcΩ : 0 < c_Ω) (hs2 : 2 ≤ s) (hr_cur1 : 1 ≤ radius)
    (hR₀ : R₀.Nonempty) (hAux : Idx.Nonempty) (hXsub : X_iso ⊆ R₀)
    (hVy : V_y.Nonempty) (hVz : V_z.Nonempty) (hVw : V_w.Nonempty)
    (hR₀_ge : s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      (R₀.card : ℝ))
    (hVy_le : (V_y.card : ℝ) ≤
      s ^ (1.0001 : ℝ)) (hVz_le : (V_z.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hVc_le : (V_c.card : ℝ) ≤
      s ^ (1.0001 : ℝ)) (hVw_le : (V_w.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hPack : PackingHalted R₀ F₀ r₀ M_mark M_rad θ)
    (hMmark : s ^ (0.97 : ℝ) ≤ (M_mark : ℝ))
    (hFcur_bud : ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ))
    (hrcur_bud : s ^ (20 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ))
    (hθ : θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)))
    (hΩsub : Ω_obs ⊆ X_iso ×ˢ Idx)
    (hΩ₁_sub : Ω₁ ⊆ Ω_obs) (hΩ₁_ne : Ω₁.Nonempty)
    (hΩ₁_le : (Ω₁.card : ℝ) ≤ (R₀.card : ℝ) * (Idx.card : ℝ))
    (hΩ₂_sub : Ω₂ ⊆ Ω₁)
    (hΩ₂_ge_RA : (c_Ω / 4) * (R₀.card : ℝ) * (Idx.card : ℝ) ≤ (Ω₂.card : ℝ))
    (hCcap1_def : C_cap1 = 64 * (3 : ℝ) ^ (3 : ℕ) * max 1 (2 / (c_Ω / 8)) * 96)
    (hCcap1_le : C_cap1 ≤ C_big) (h128_le : 128 / c_Ω + 10 ≤ C_big) (h100_le : 100 ≤ C_big)
    (hlogs1000 : 1000 ≤ Real.log s)
    (hCbig_s009 : C_big * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ (0.009 : ℝ))
    (hCbig_log_s004 : C_big * (1 + Real.log s) ≤ s ^ (0.004 : ℝ))
    (hL2_le : ((Real.log (max C_big 1) + 1002 + 1) / (0.009 : ℝ)) ^ 5 ≤ Real.log s)
    (leftPoint rightPoint letter witness : G × β → G)
    (hmem : ∀ ω ∈ Ω_obs, leftPoint ω ∈ V_y ∧ rightPoint ω ∈ V_z ∧ letter ω ∈
      V_c ∧
      witness ω ∈ V_w)
    (hcw : ∀ ω ∈ Ω_obs, ω.1 - (letter ω + witness ω) ∈ ballOn marks radius)
    (hsum_eq : ∀ ω ∈ Ω₁, (leftPoint ω + rightPoint ω) - (letter ω + witness ω) ∈
      ballOn marks (2 * radius))
    (hinj_yz : ∀ t₁ ∈ Ω₁, ∀ t₂ ∈ Ω₁, t₁.2 = t₂.2 → leftPoint t₁ =
      leftPoint t₂ →
      rightPoint t₁ = rightPoint t₂ → t₁ = t₂)
    (hinj_cw : ∀ t₁ ∈ Ω₁, ∀ t₂ ∈ Ω₁, t₁.2 = t₂.2 → letter t₁ =
      letter t₂ →
      witness t₁ = witness t₂ → t₁ = t₂)
    (hNc_lb : ∀ ω ∈ Ω₂,
      s ^ (0.99 : ℝ) ≤ ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t =
        letter ω).card : ℝ)) :
    let Ω_light := Ω₂.filter fun ω =>
      ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω ∧ leftPoint t =
        leftPoint ω).card : ℝ) <
        s ^ (-0.04 : ℝ) * ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t =
          letter ω).card : ℝ) ∧
      ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω ∧ rightPoint t =
        rightPoint ω).card : ℝ) <
        s ^ (-0.04 : ℝ) * ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω).card : ℝ)
    (Ω_light.card : ℝ) < (1 / 2 : ℝ) * (Ω₂.card : ℝ) := by
  classical
  intro Ω_light
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hCbig_pos : 0 < C_big := by linarith
  have hR₀_pos : (0 : ℝ) < (R₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR₀)
  have hCbig_le_s004 : C_big ≤ s ^ (0.004 : ℝ) := by
    have hC_le' : C_big ≤ C_big * (1 + Real.log s) := by nlinarith only [hCbig_pos, hlogs1000]
    exact hC_le'.trans hCbig_log_s004
  by_contra hge; push Not at hge
  have hlight_sub : Ω_light ⊆ Ω₁ := (Finset.filter_subset _ _).trans hΩ₂_sub
  have hlight_ge : (c_Ω / 8) * (R₀.card : ℝ) * (Idx.card : ℝ) ≤ (Ω_light.card : ℝ) := by
      linarith
  have hΩ₁_pos : (0 : ℝ) < (Ω₁.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ₁_ne)
  let ρ₁ : ℝ := (Ω_light.card : ℝ) / (Ω₁.card : ℝ)
  have hρ₁_ge : c_Ω / 8 ≤ ρ₁ := by
    dsimp only [ρ₁]; rw [le_div_iff₀ hΩ₁_pos]
    exact (mul_le_mul_of_nonneg_left hΩ₁_le (by positivity)).trans (by linarith)
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le (by positivity) hρ₁_ge
  have hρ₁_dens : ρ₁ * (Ω₁.card : ℝ) ≤ (Ω_light.card : ℝ) := by
    dsimp only [ρ₁]; rw [div_mul_cancel₀ _ hΩ₁_pos.ne']
  let K₁ : ℕ := Nat.ceil (s ^ (0.965 : ℝ))
  have hK₁_ge : s ^ (0.965 : ℝ) ≤ (K₁ : ℝ) := Nat.le_ceil _
  have hK₁_pos : 1 ≤ K₁ := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hs0 _)
  have hK₁_le : (K₁ : ℝ) ≤ 2 * s ^ (0.965 : ℝ) := by
    have hpow := Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hs0 (0.965 : ℝ)).le
    have hs_one : (1 : ℝ) ≤ s ^ (0.965 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
    dsimp only [K₁]; linarith
  let R₁ : Fin 3 → Finset G := fun j => if j = 0 then V_y else if j = 1 then V_z else V_w
  have hR₁_ne : ∀ j : Fin 3, (R₁ j).Nonempty := fun j => by
    fin_cases j <;> simp [R₁, hVy, hVz, hVw]
  have hR₁_le1 : ∀ j : Fin 3, ((R₁ j).card : ℝ) ≤ s ^ (1.0001 : ℝ) := fun j => by
    fin_cases j <;> simp [R₁, hVy_le, hVz_le, hVw_le]
  have hR₁_le3 : ∀ j : Fin 3, ((R₁ j).card : ℝ) ≤ s ^ (3 : ℝ) := fun j =>
    (hR₁_le1 j).trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
  let side₁ : Fin 3 → Bool := fun j => if j = 2 then false else true
  let y_d : ↥V_y := ⟨hVy.choose, hVy.choose_spec⟩
  let z_d : ↥V_z := ⟨hVz.choose, hVz.choose_spec⟩
  let w_d : ↥V_w := ⟨hVw.choose, hVw.choose_spec⟩
  let a₁ (ω : G × β) (j : Fin 3) : ↥(R₁ j) :=
    if hj_eq : j = 0 then
      ⟨if h : ω ∈ Ω₁ then leftPoint ω else y_d.val, by
        simp only [R₁, ite_eq_left hj_eq]; split_ifs with h
        · exact (hmem ω (hΩ₁_sub h)).1
        · exact y_d.prop⟩
    else if hC_le' : j = 1 then
      ⟨if h : ω ∈ Ω₁ then rightPoint ω else z_d.val, by
        simp only [R₁, ite_eq_right hj_eq, ite_eq_left hC_le']; split_ifs with h
        · exact (hmem ω (hΩ₁_sub h)).2.1
        · exact z_d.prop⟩
    else
      ⟨if h : ω ∈ Ω₁ then witness ω else w_d.val, by
        simp only [R₁, ite_eq_right hj_eq, ite_eq_right hC_le']; split_ifs with h
        · exact (hmem ω (hΩ₁_sub h)).2.2.2
        · exact w_d.prop⟩
  have hsum₁ : ∀ ω ∈ Ω_light,
      (ω.2,
        letter ω).2 - ((∑ j ∈ Finset.univ.filter (fun j => side₁ j = true),
          (a₁ ω j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => side₁ j = false), (a₁ ω j).val)) ∈
        ballOn marks (2 * radius) := by
    intro ω hω
    have hω₁ : ω ∈ Ω₁ := hlight_sub hω
    have ht : (Finset.univ.filter fun j : Fin 3 => side₁ j = true) = {0, 1} := by
      ext j; fin_cases j <;> simp [side₁]
    have hf : (Finset.univ.filter fun j : Fin 3 => side₁ j = false) = {2} := by
      ext j; fin_cases j <;> simp [side₁]
    rw [ht, hf, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_singleton]
    have ha0 : (a₁ ω 0).val = leftPoint ω := by simp [a₁, hω₁]
    have ha1 : (a₁ ω 1).val = rightPoint ω := by simp [a₁, hω₁]
    have ha2 : (a₁ ω 2).val = witness ω := by simp [a₁, hω₁]
    rw [ha0, ha1, ha2]
    have halg : letter ω - ((leftPoint ω + rightPoint ω) - witness ω) = -((leftPoint ω +
      rightPoint ω) - (letter ω + witness ω)) :=
        by
      abel
    rw [halg]; exact neg_mem_ballOn (hsum_eq ω hω₁)
  have hrat₁ : ∀ ω ∈ Ω_light, ∀ (b : Bool) (J : Finset (Fin 3)), J.Nonempty →
      (∀ j ∈ J, side₁ j = b) →
      ((Ω₁.filter fun t => (t.2, letter t) = (ω.2, letter ω) ∧
          ∀ j : ↥J, a₁ t j.val = a₁ ω j.val).card : ℝ) /
        ((Ω₁.filter fun t => (t.2, letter t) = (ω.2, letter ω)).card : ℝ) ≤
        1 * (K₁ : ℝ) ^ J.card / ∏ j ∈ J, ((R₁ j).card : ℝ) := by
    intro ω hω b J hJne hJside
    have hω₂ : ω ∈ Ω₂ := (Finset.mem_filter.mp hω).1
    have hω₁ : ω ∈ Ω₁ := hΩ₂_sub hω₂
    have hlt_yz := (Finset.mem_filter.mp hω).2
    have hden_eq : (Ω₁.filter fun t => (t.2, letter t) = (ω.2, letter ω)) =
        (Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω) := by
      ext t; simp [Prod.mk.injEq]
    have hden_ge : s ^ (0.99 : ℝ) ≤
        ((Ω₁.filter fun t => (t.2, letter t) = (ω.2, letter ω)).card : ℝ) := by
      rw [hden_eq]; exact hNc_lb ω hω₂
    have hden_pos : (0 : ℝ) <
        ((Ω₁.filter fun t => (t.2, letter t) = (ω.2, letter ω)).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hs0 _) hden_ge
    have hprod_le : ∏ j ∈ J, ((R₁ j).card : ℝ) ≤ (s ^ (1.0001 : ℝ)) ^ J.card := by
      have hall : ∀ K_set : Finset (Fin 3),
          ∏ j ∈ K_set, ((R₁ j).card : ℝ) ≤ (s ^ (1.0001 : ℝ)) ^ K_set.card :=
            fun K_set => by
        induction K_set using Finset.cons_induction with
        | empty => simp
        | cons a J' ha ih =>
          rw [Finset.prod_cons, Finset.card_cons, pow_succ']
          exact mul_le_mul (hR₁_le1 a) ih (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
            (by positivity)
      exact hall J
    have hprod_pos : 0 < ∏ j ∈ J, ((R₁ j).card : ℝ) :=
      Finset.prod_pos fun j _ => Nat.cast_pos.mpr (Finset.card_pos.mpr (hR₁_ne j))
    have hK_over_R : s ^ (-0.04 : ℝ) ≤ (K₁ : ℝ) / s ^ (1.0001 : ℝ) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hs0 _)]
      calc s ^ (-0.04 : ℝ) * s ^ (1.0001 : ℝ) = s ^ (0.9601 : ℝ) := by
            rw [← Real.rpow_add hs0]; norm_num
        _ ≤ s ^ (0.965 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
        _ ≤ (K₁ : ℝ) := hK₁_ge
    have hJ_cases : J = {0} ∨ J = {1} ∨ J = {0, 1} ∨ J = {2} := by
      cases b
      · right; right; right
        ext j; fin_cases j
        · change (0 : Fin 3) ∈ J ↔ (0 : Fin 3) ∈ ({2} : Finset (Fin 3))
          simp only [Finset.mem_singleton, show (0 : Fin 3) ≠ 2 by decide, iff_false]
          intro hj_eq; have := hJside 0 hj_eq; simp [side₁] at this
        · change (1 : Fin 3) ∈ J ↔ (1 : Fin 3) ∈ ({2} : Finset (Fin 3))
          simp only [Finset.mem_singleton, show (1 : Fin 3) ≠ 2 by decide, iff_false]
          intro hC_le'; have := hJside 1 hC_le'; simp [side₁] at this
        · change (2 : Fin 3) ∈ J ↔ (2 : Fin 3) ∈ ({2} : Finset (Fin 3))
          simp only [Finset.mem_singleton, iff_true]
          rcases hJne with ⟨x, hx⟩; fin_cases x
          · have := hJside 0 hx; simp [side₁] at this
          · have := hJside 1 hx; simp [side₁] at this
          · exact hx
      · have h2not : (2 : Fin 3) ∉ J := by
          intro hmem
          have := hJside 2 hmem
          simp [side₁] at this
        by_cases hj_eq : (0 : Fin 3) ∈ J
        · by_cases hC_le' : (1 : Fin 3) ∈ J
          · right; right; left; ext j; fin_cases j
            · change (0 : Fin 3) ∈ J ↔ (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)); simp [hj_eq]
            · change (1 : Fin 3) ∈ J ↔ (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)); simp [hC_le']
            · change (2 : Fin 3) ∈ J ↔ (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)); simp [h2not]
          · left; ext j; fin_cases j
            · change (0 : Fin 3) ∈ J ↔ (0 : Fin 3) ∈ ({0} : Finset (Fin 3)); simp [hj_eq]
            · change (1 : Fin 3) ∈ J ↔ (1 : Fin 3) ∈ ({0} : Finset (Fin 3)); simp [hC_le']
            · change (2 : Fin 3) ∈ J ↔ (2 : Fin 3) ∈ ({0} : Finset (Fin 3)); simp [h2not]
        · right; left; ext j; fin_cases j
          · change (0 : Fin 3) ∈ J ↔ (0 : Fin 3) ∈ ({1} : Finset (Fin 3)); simp [hj_eq]
          · change (1 : Fin 3) ∈ J ↔ (1 : Fin 3) ∈ ({1} : Finset (Fin 3))
            simp only [Finset.mem_singleton, iff_true]
            rcases hJne with ⟨x, hx⟩; fin_cases x
            · exact absurd hx hj_eq
            · exact hx
            · exact absurd hx h2not
          · change (2 : Fin 3) ∈ J ↔ (2 : Fin 3) ∈ ({1} : Finset (Fin 3)); simp [h2not]
    rcases hJ_cases with rfl | rfl | rfl | rfl
    · have hsub_y : (Ω₁.filter fun t => (t.2, letter t) = (ω.2, letter ω) ∧
          ∀ j : ↥({0} : Finset (Fin 3)), a₁ t j.val = a₁ ω j.val) ⊆
          (Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω ∧ leftPoint t =
            leftPoint ω) := by
        intro t ht
        obtain ⟨ht₁, hp, ha⟩ := Finset.mem_filter.mp ht
        have hcongr := congrArg Subtype.val (ha ⟨0, Finset.mem_singleton_self 0⟩)
        simp only [a₁, ↓reduceDIte, ht₁, hω₁] at hcongr
        exact Finset.mem_filter.mpr ⟨ht₁, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2, hcongr⟩
      have hle1 : ((Ω₁.filter fun t => (t.2, letter t) = (ω.2, letter ω) ∧
          ∀ j : ↥({0} : Finset (Fin 3)), a₁ t j.val = a₁ ω j.val).card : ℝ) /
          ((Ω₁.filter fun t =>
            (t.2, letter t) = (ω.2, letter ω)).card : ℝ) ≤ s ^ (-0.04 : ℝ) := by
        rw [div_le_iff₀ hden_pos, hden_eq]
        exact (by exact_mod_cast Finset.card_le_card hsub_y :
          (_ : ℝ) ≤
            ((Ω₁.filter fun t =>
            t.2 = ω.2 ∧ letter t = letter ω ∧ leftPoint t = leftPoint ω).card : ℝ)).trans
            hlt_yz.1.le
      rw [Finset.card_singleton, pow_one, one_mul]
      exact hle1.trans (hK_over_R.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hprod_pos
        (by simpa using hprod_le)))
    · have hsub_z : (Ω₁.filter fun t => (t.2, letter t) = (ω.2, letter ω) ∧
          ∀ j : ↥({1} : Finset (Fin 3)), a₁ t j.val = a₁ ω j.val) ⊆
          (Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω ∧ rightPoint t =
            rightPoint ω) := by
        intro t ht
        obtain ⟨ht₁, hp, ha⟩ := Finset.mem_filter.mp ht
        have hcongr := congrArg Subtype.val (ha ⟨1, Finset.mem_singleton_self 1⟩)
        simp only [a₁, one_ne_zero, ↓reduceDIte, ht₁, hω₁] at hcongr
        exact Finset.mem_filter.mpr ⟨ht₁, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2, hcongr⟩
      have hle1 : ((Ω₁.filter fun t => (t.2, letter t) = (ω.2, letter ω) ∧
          ∀ j : ↥({1} : Finset (Fin 3)), a₁ t j.val = a₁ ω j.val).card : ℝ) /
          ((Ω₁.filter fun t =>
            (t.2, letter t) = (ω.2, letter ω)).card : ℝ) ≤ s ^ (-0.04 : ℝ) := by
        rw [div_le_iff₀ hden_pos, hden_eq]
        exact (by exact_mod_cast Finset.card_le_card hsub_z :
          (_ : ℝ) ≤
            ((Ω₁.filter fun t =>
            t.2 = ω.2 ∧ letter t = letter ω ∧ rightPoint t = rightPoint ω).card : ℝ)).trans
            hlt_yz.2.le
      rw [Finset.card_singleton, pow_one, one_mul]
      exact hle1.trans (hK_over_R.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hprod_pos
        (by simpa using hprod_le)))
    · have hsub_sing : (Ω₁.filter fun t => (t.2, letter t) = (ω.2, letter ω) ∧
          ∀ j : ↥({0, 1} : Finset (Fin 3)), a₁ t j.val = a₁ ω j.val) ⊆ {ω} := by
        intro t ht
        obtain ⟨ht₁, hp, ha⟩ := Finset.mem_filter.mp ht
        have hcongr := congrArg Subtype.val (ha ⟨0, by simp⟩)
        have hcongr' := congrArg Subtype.val (ha ⟨1, by simp⟩)
        simp only [a₁, ↓reduceDIte, one_ne_zero, ht₁, hω₁] at hcongr hcongr'
        rw [Finset.mem_singleton]
        exact hinj_yz t ht₁ ω hω₁ (Prod.mk.inj hp).1 hcongr hcongr'
      have hnum1 : ((Ω₁.filter fun t => (t.2, letter t) = (ω.2, letter ω) ∧
          ∀ j : ↥({0, 1} : Finset (Fin 3)), a₁ t j.val = a₁ ω j.val).card : ℝ) ≤ 1 :=
            by
        exact_mod_cast (Finset.card_le_card hsub_sing).trans (by simp)
      have hcard2 : ({0, 1} : Finset (Fin 3)).card = 2 := Finset.card_pair (by decide)
      rw [hcard2, one_mul]
      calc _ ≤ 1 / s ^ (0.99 : ℝ) :=
            div_le_div₀ zero_le_one hnum1 (Real.rpow_pos_of_pos hs0 _) hden_ge
        _ ≤ (s ^ (-0.04 : ℝ)) ^ 2 := by
            rw [div_le_iff₀ (Real.rpow_pos_of_pos hs0 _), ← Real.rpow_natCast,
              ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
            exact Real.one_le_rpow hs1.le (by norm_num)
        _ ≤ ((K₁ : ℝ) / s ^ (1.0001 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Real.rpow_pos_of_pos hs0 _).le hK_over_R 2
        _ = (K₁ : ℝ) ^ 2 / (s ^ (1.0001 : ℝ)) ^ 2 := div_pow _ _ 2
        _ ≤ (K₁ : ℝ) ^ 2 / ∏ j ∈ ({0, 1} : Finset (Fin 3)), ((R₁ j).card : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hprod_pos (by simpa [hcard2] using hprod_le)
    · have hsub_sing : (Ω₁.filter fun t => (t.2, letter t) = (ω.2, letter ω) ∧
          ∀ j : ↥({2} : Finset (Fin 3)), a₁ t j.val = a₁ ω j.val) ⊆ {ω} := by
        intro t ht
        obtain ⟨ht₁, hp, ha⟩ := Finset.mem_filter.mp ht
        have hcongr := congrArg Subtype.val (ha ⟨2, Finset.mem_singleton_self 2⟩)
        simp only [a₁, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
          ↓reduceDIte, ht₁, hω₁] at hcongr
        rw [Finset.mem_singleton]
        exact hinj_cw t ht₁ ω hω₁ (Prod.mk.inj hp).1 (Prod.mk.inj hp).2 hcongr
      have hnum1 : ((Ω₁.filter fun t => (t.2, letter t) = (ω.2, letter ω) ∧
          ∀ j : ↥({2} : Finset (Fin 3)), a₁ t j.val = a₁ ω j.val).card : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_card hsub_sing).trans (by simp)
      rw [Finset.card_singleton, pow_one, one_mul]
      calc _ ≤ 1 / s ^ (0.99 : ℝ) :=
            div_le_div₀ zero_le_one hnum1 (Real.rpow_pos_of_pos hs0 _) hden_ge
        _ ≤ s ^ (-0.04 : ℝ) := by
            rw [div_le_iff₀ (Real.rpow_pos_of_pos hs0 _), ← Real.rpow_add hs0]
            exact Real.one_le_rpow hs1.le (by norm_num)
        _ ≤ (K₁ : ℝ) / s ^ (1.0001 : ℝ) := hK_over_R
        _ ≤ (K₁ : ℝ) / ∏ j ∈ ({2} : Finset (Fin 3)), ((R₁ j).card : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hprod_pos (by simpa using hprod_le)
  obtain ⟨F', B₁, hF'sub, hF'dens, _, hB₁card, hB₁cov⟩ :=
    insertion_capture_of_unif_subset hlight_sub hρ₁_pos hρ₁_dens
      (fun ω => (ω.2, letter ω)) Prod.snd hK₁_pos hR₁_ne side₁ a₁
      (neg_ballOn marks _) (C_rat := 1) hsum₁ hrat₁
  have hB₁_le : (B₁.card : ℝ) ≤ s ^ (0.969 : ℝ) := by
    have hC_le : max 1 (2 * 1 / ρ₁) ≤ max 1 (2 / (c_Ω / 8)) := by
      rw [mul_one]
      exact max_le_max le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity) hρ₁_ge)
    have hbig1 : 64 * (3 : ℝ) ^ (3 : ℕ) * max 1 (2 * 1 / ρ₁) *
        (3 + 32 * (3 : ℝ) * Real.log s) ≤ s ^ ((0.969 : ℝ) - 0.965) := by
      have hC_le' : 64 * (3 : ℝ) ^ (3 : ℕ) * max 1 (2 * 1 / ρ₁) *
          (3 + 32 * (3 : ℝ) * Real.log s) ≤
          C_cap1 * (1 + Real.log s) := by
        rw [hCcap1_def]
        have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
        have hlogs_le : (3 : ℝ) + 32 * (3 : ℝ) * Real.log s ≤ 96 * (1 +
          Real.log s) := by linarith
        calc _ ≤ 64 * (3 : ℝ) ^ (3 : ℕ) * max 1 (2 / (c_Ω / 8)) * (96 * (1 + Real.log s)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hC_le (by positivity)) hlogs_le (by positivity)
                (by positivity)
          _ = _ := by ring
      calc _ ≤ C_big * (1 + Real.log s) :=
            hC_le'.trans (mul_le_mul_of_nonneg_right hCcap1_le (by linarith [hlogs1000]))
        _ ≤ s ^ (0.004 : ℝ) := hCbig_log_s004
        _ = s ^ ((0.969 : ℝ) - 0.965) := by norm_num
    exact hB₁card.trans
      (capture_basis_le_rpow hs2 (by positivity) (by norm_num) hR₁_ne hR₁_le3
      hK₁_le hbig1)
  have hF'_ge : (c_Ω / 16) * (R₀.card : ℝ) * (Idx.card : ℝ) ≤ (F'.card : ℝ) := by
    have hhalf : (ρ₁ / 2) * (Ω₁.card : ℝ) = (1 / 2 : ℝ) * (Ω_light.card : ℝ) := by
      dsimp only [ρ₁]; field_simp [hΩ₁_pos.ne']
    linarith only [hF'dens, hhalf, hlight_ge]
  exact light_packing_contradiction hcΩ hs2 hr_cur1 hR₀ hAux hXsub hR₀_ge hVc_le hVw_le
    hPack hMmark hFcur_bud hrcur_bud hθ hΩsub (hF'sub.trans (hlight_sub.trans hΩ₁_sub)) hF'_ge
    hB₁_le h128_le h100_le hlogs1000 hCbig_s009 hCbig_le_s004 hL2_le leftPoint rightPoint
      letter witness hmem hcw
    hB₁cov

/-- Pruning small `(aux, c)`-fibres from an opaque `Ω₁` retains at least half of `Ω₁`. -/
private lemma prune_light_fibres
    {G : Type*} [DecidableEq G]
    {β : Type*} [DecidableEq β]
    {R₀ V_c : Finset G} {Aux_good : Finset β} {Ω₁ : Finset (G × β)} {c_Ω : ℝ}
    (hcΩ : 0 < c_Ω) (hVc : V_c.Nonempty) (letter : G × β → G)
    (hΩ₁_aux : ∀ ω ∈ Ω₁, ω.2 ∈ Aux_good)
    (hΩ₁_c : ∀ ω ∈ Ω₁, letter ω ∈ V_c)
    (haux_ge : ∀ aux ∈ Aux_good,
      (c_Ω / 2) * (R₀.card : ℝ) ≤ ((Ω₁.filter fun ω => ω.2 = aux).card : ℝ)) :
    let Ω₂ := Ω₁.filter fun ω =>
      (c_Ω / 4) * (R₀.card : ℝ) / (V_c.card : ℝ) ≤
        ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω).card : ℝ)
    (1 / 2 : ℝ) * (Ω₁.card : ℝ) ≤ (Ω₂.card : ℝ) := by
  classical
  intro Ω₂
  have hVc_pos : (0 : ℝ) < (V_c.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hVc)
  let Ω_small := Ω₁ \ Ω₂
  have hsm_le : (Ω_small.card : ℝ) ≤ (1 / 2 : ℝ) * (Ω₁.card : ℝ) := by
    have hfib_sm := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Ω_small)
      (t := Aux_good) (fun ω hω => hΩ₁_aux ω (Finset.mem_sdiff.mp hω).1)
    have hfib_1 := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Ω₁)
      (t := Aux_good) hΩ₁_aux
    rw [hfib_sm, hfib_1, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun aux haux => ?_
    have hfib_c := Finset.card_eq_sum_card_fiberwise (f := letter)
      (s := Ω_small.filter fun ω => ω.2 = aux) (t := V_c)
      (fun ω hω => hΩ₁_c ω (Finset.mem_sdiff.mp (Finset.mem_filter.mp hω).1).1)
    rw [hfib_c, Nat.cast_sum]
    have hsum_c : ∑ c₀ ∈ V_c, (((Ω_small.filter fun ω => ω.2 = aux).filter fun ω =>
        letter ω = c₀).card : ℝ) ≤ (c_Ω / 4) * (R₀.card : ℝ) := by
      calc _ ≤ ∑ _c₀ ∈ V_c, ((c_Ω / 4) * (R₀.card : ℝ) / (V_c.card : ℝ)) := by
            refine Finset.sum_le_sum fun c₀ _ => ?_
            rcases ((Ω_small.filter fun ω => ω.2 = aux).filter fun ω =>
                letter ω = c₀).eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
            · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
            · have hω₀_s := (Finset.mem_filter.mp (Finset.mem_filter.mp hω₀).1).1
              have hω₀_2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hω₀).1).2
              have hω₀_c := (Finset.mem_filter.mp hω₀).2
              have hlt : ((Ω₁.filter fun t => t.2 = ω₀.2 ∧ letter t =
                letter ω₀).card : ℝ) <
                  (c_Ω / 4) * (R₀.card : ℝ) / (V_c.card : ℝ) := by
                by_contra hge; push Not at hge
                exact (Finset.mem_sdiff.mp hω₀_s).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hω₀_s).1, hge⟩)
              have hsub : ((Ω_small.filter fun ω => ω.2 = aux).filter fun ω =>
                  letter ω = c₀) ⊆
                  Ω₁.filter fun t => t.2 = ω₀.2 ∧ letter t = letter ω₀ := fun t ht => by
                have ht1 := Finset.mem_filter.mp ht
                have ht2 := Finset.mem_filter.mp ht1.1
                exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht2.1).1,
                  ht2.2.trans hω₀_2.symm, ht1.2.trans hω₀_c.symm⟩
              exact (by exact_mod_cast Finset.card_le_card hsub :
                (((Ω_small.filter fun ω => ω.2 = aux).filter fun ω =>
                  letter ω = c₀).card : ℝ) ≤
                  ((Ω₁.filter fun t =>
                    t.2 = ω₀.2 ∧ letter t = letter ω₀).card : ℝ)).trans hlt.le
        _ = (V_c.card : ℝ) * ((c_Ω / 4) * (R₀.card : ℝ) / (V_c.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (c_Ω / 4) * (R₀.card : ℝ) := mul_div_cancel₀ _ hVc_pos.ne'
    linarith only [hsum_c, haux_ge aux haux]
  have hsum : (Ω₂.card : ℝ) + (Ω_small.card : ℝ) = (Ω₁.card : ℝ) := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)] : Ω₂.card + Ω_small.card =
        Ω₁.card)
  linarith only [hsum, hsm_le]

/-- Finitary robustness: on any dense subset `Ω_obs ⊆ X_iso × Idx` of a `2 errors`-isolated
subset `X_iso ⊆ R₀` of a packing-halted set `R₀` (`s^2 exp(-1002 s0) ≤ |R₀| ≤ s^2`), two
approximate sum representations `x ≈ y + z ≈ c + w` (with alphabets `≤ s^1.0001`) must agree
up
to a single small ball `(F_rob, r_rob)` (`|F_rob \ marks| ≤ s^0.3`, `r_rob ≤ s^12 radius`) and a
possible swap of `(y, z)` on a dense subset `Ω_rob ⊆ Ω_obs` of size `≥ (c_Ω / 32) |R₀|
|Idx|`. -/
theorem finitary_robustness (c_Ω : ℝ) (hcΩ : 0 < c_Ω) :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {β : Type*} [DecidableEq β]
        {R₀ X_iso F₀ marks V_y V_z V_c V_w : Finset G} {r₀ radius M_mark M_rad : ℕ}
        {Idx : Finset β} {Ω_obs : Finset (G × β)} {s θ : ℝ},
        S₀ ≤ s → 1 ≤ r₀ → r₀ ≤ radius → F₀ ⊆ marks →
        R₀.Nonempty → Idx.Nonempty → X_iso ⊆ R₀ →
        V_y.Nonempty → V_z.Nonempty → V_c.Nonempty → V_w.Nonempty →
        s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R₀.card : ℝ) →
        (R₀.card : ℝ) ≤ s ^ (2 : ℝ) →
        (V_y.card : ℝ) ≤ s ^ (1.0001 : ℝ) → (V_z.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
        (V_c.card : ℝ) ≤ s ^ (1.0001 : ℝ) → (V_w.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
        PackingHalted R₀ F₀ r₀ M_mark M_rad θ →
        s ^ (0.97 : ℝ) ≤ (M_mark : ℝ) →
        ((marks \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) →
        s ^ (20 : ℝ) * (radius : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
        θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
        (∀ x ∈ X_iso, ∀ y ∈ X_iso, x - y ∈ ballOn marks (2 * radius) → x = y) →
        Ω_obs ⊆ X_iso ×ˢ Idx →
        c_Ω * (R₀.card : ℝ) * (Idx.card : ℝ) ≤ (Ω_obs.card : ℝ) →
        ∀ (leftPoint rightPoint letter witness : G × β → G),
          (∀ ω ∈ Ω_obs, leftPoint ω ∈ V_y ∧ rightPoint ω ∈ V_z ∧ letter ω ∈
            V_c ∧
            witness ω ∈ V_w) →
          (∀ ω ∈ Ω_obs, ω.1 - (leftPoint ω + rightPoint ω) ∈ ballOn marks radius) →
          (∀ ω ∈ Ω_obs, ω.1 - (letter ω + witness ω) ∈ ballOn marks radius) →
          ∃ (F_rob : Finset G) (r_rob : ℕ) (Ω_rob : Finset (G × β)) (swapped : Bool),
            marks ⊆ F_rob ∧ radius ≤ r_rob ∧
            ((F_rob \ marks).card : ℝ) ≤ s ^ (0.3 : ℝ) ∧
            (r_rob : ℝ) ≤ s ^ (12 : ℝ) * (radius : ℝ) ∧
            Ω_rob ⊆ Ω_obs ∧
            (c_Ω / 32) * (R₀.card : ℝ) * (Idx.card : ℝ) ≤ (Ω_rob.card : ℝ) ∧
            ∀ ω ∈ Ω_rob,
              if swapped then
                rightPoint ω - letter ω ∈ ballOn F_rob r_rob ∧
                  leftPoint ω - witness ω ∈ ballOn F_rob r_rob
              else
                leftPoint ω - letter ω ∈ ballOn F_rob r_rob ∧
                  rightPoint ω - witness ω ∈ ballOn F_rob r_rob := by
  let C_cap1 : ℝ := 64 * (3 : ℝ) ^ (3 : ℕ) * max 1 (2 / (c_Ω / 8)) * 96
  let C_cap2 : ℝ := 64 * (3 : ℝ) ^ (2 : ℕ) * max 1 (2 / (c_Ω / 16)) * 64
  let C_big : ℝ := max (max C_cap1 C_cap2) (max (128 / c_Ω + 10) 100)
  have hCbig_pos : 0 < C_big := lt_of_lt_of_le (by norm_num)
    ((le_max_right _ _).trans (le_max_right _ _))
  let L₁ : ℝ := max 2 ((Real.log (4 * C_big / (0.004 : ℝ) + 2) + 2) / ((0.004 : ℝ) / 2))
  let L₂ : ℝ := (max 2 ((Real.log (max C_big 1) + 1002 + 1) / (0.009 : ℝ))) ^ 5
  let L_tot : ℝ := max (max L₁ L₂) 1000
  let S₀ : ℝ := Real.exp L_tot
  have hS₀_ge2 : 2 ≤ S₀ := by
    have hconst_le' : (2 : ℝ) ≤ L_tot := (by norm_num : (2 : ℝ) ≤
      1000).trans (le_max_right _ _)
    have := Real.add_one_le_exp L_tot; dsimp only [S₀]; linarith
  refine ⟨S₀, hS₀_ge2, ?_⟩
  intro G _ _ β _ R₀ X_iso F₀ marks V_y V_z V_c V_w r₀ radius M_mark M_rad Idx Ω_obs s θ
    hs hr₀ hr0c hF0c hR₀ hAux hXsub hVy hVz hVc hVw hR₀_ge hR₀_le hVy_le hVz_le hVc_le
      hVw_le
    hPack hMmark hFcur_bud hrcur_bud hθ hiso hΩsub hΩ_ge leftPoint rightPoint letter
      witness hmem hyz hcw
  classical
  have hs2 : 2 ≤ s := hS₀_ge2.trans hs
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hlogs_ge : L_tot ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs1000 : 1000 ≤ Real.log s := (le_max_right _ _).trans hlogs_ge
  have hR₀_pos : (0 : ℝ) < (R₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hR₀)
  have hAux_pos : (0 : ℝ) < (Idx.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAux)
  have hVc_pos : (0 : ℝ) < (V_c.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hVc)
  have hr_cur1 : 1 ≤ radius := hr₀.trans hr0c
  -- Exponential-vs-rpow helpers from `L_tot ≤ log s`.
  have hL2_le : ((Real.log (max C_big 1) + 1002 + 1) / (0.009 : ℝ)) ^ 5 ≤ Real.log s := by
    have hL2 : L₂ ≤ Real.log s := ((le_max_right _ _).trans (le_max_left _ _)).trans hlogs_ge
    have hnn : 0 ≤ (Real.log (max C_big 1) + 1002 + 1) / (0.009 : ℝ) := by
      have : 0 ≤ Real.log (max C_big 1) := Real.log_nonneg (le_max_right _ _)
      positivity
    exact (pow_le_pow_left₀ hnn (le_max_right _ _) 5).trans hL2
  have hCbig_s009 : C_big * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
      s ^ (0.009 : ℝ) := by
    have hL2 : Real.exp L₂ ≤ s :=
      (Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_left _ _))).trans hs
    exact mul_exp_s0_le_rpow (by norm_num) hL2
  have hCbig_log_s004 : C_big * (1 + Real.log s) ≤ s ^ (0.004 : ℝ) := by
    have hL1 : Real.exp L₁ ≤ s :=
      (Real.exp_le_exp.mpr ((le_max_left _ _).trans (le_max_left _ _))).trans hs
    exact poly_log_le_rpow hCbig_pos (by norm_num) hL1
  have hCbig_le_s004 : C_big ≤ s ^ (0.004 : ℝ) := by
    have hC_le : C_big ≤ C_big * (1 + Real.log s) := by nlinarith only [hCbig_pos, hlogs1000]
    exact hC_le.trans hCbig_log_s004
  -- ShiftMatching to `Aux_good` and `Ω₁` (`|Ω₁| ≥ (c_Ω / 2) * |R₀| * |Idx|`).
  let Aux_good := Idx.filter fun aux =>
    (c_Ω / 2) * (R₀.card : ℝ) ≤ ((Ω_obs.filter fun ω => ω.2 = aux).card : ℝ)
  let Ω₁ := Ω_obs.filter fun ω => ω.2 ∈ Aux_good
  have hΩ₁_sub : Ω₁ ⊆ Ω_obs := Finset.filter_subset _ _
  have hΩ₁_le : (Ω₁.card : ℝ) ≤ (R₀.card : ℝ) * (Idx.card : ℝ) := by
    have hcardΩ₁_le : Ω₁.card ≤ R₀.card * Idx.card :=
      (Finset.card_le_card (hΩ₁_sub.trans hΩsub)).trans
        ((Finset.card_le_card (Finset.product_subset_product hXsub Subset.rfl)).trans
          (by rw [Finset.card_product]))
    exact_mod_cast hcardΩ₁_le
  have hΩ₁_ge : (c_Ω / 2) * (R₀.card : ℝ) * (Idx.card : ℝ) ≤ (Ω₁.card : ℝ) := by
    let Ω_drop := Ω_obs \ Ω₁
    have hdrop_le : (Ω_drop.card : ℝ) ≤ (c_Ω / 2) * (R₀.card : ℝ) * (Idx.card : ℝ) := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := Ω_drop) (t := Idx)
        (fun ω hω => (Finset.mem_product.mp (hΩsub (Finset.mem_sdiff.mp hω).1)).2)
      rw [hfib, Nat.cast_sum]
      calc ∑ aux ∈ Idx, ((Ω_drop.filter fun ω => ω.2 = aux).card : ℝ)
          ≤ ∑ _aux ∈ Idx, ((c_Ω / 2) * (R₀.card : ℝ)) := by
            refine Finset.sum_le_sum fun aux haux => ?_
            by_cases hg : aux ∈ Aux_good
            · have hemp : (Ω_drop.filter fun ω => ω.2 = aux) = ∅ := by
                ext ω; simp only [Ω_drop, Ω₁, Finset.mem_filter, Finset.mem_sdiff,
                  Finset.notMem_empty, iff_false, not_and]
                intro hconst_le' hright; exact hconst_le'.2 hconst_le'.1 (hright.symm ▸ hg)
              rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
            · have hlt : ((Ω_obs.filter fun ω => ω.2 = aux).card : ℝ) <
                  (c_Ω / 2) * (R₀.card : ℝ) := by
                by_contra hge; push Not at hge
                exact hg (Finset.mem_filter.mpr ⟨haux, hge⟩)
              have hsub_f : (Ω_drop.filter fun ω => ω.2 = aux) ⊆ Ω_obs.filter fun ω =>
                  ω.2 = aux :=
                Finset.filter_subset_filter _ Finset.sdiff_subset
              exact (by exact_mod_cast Finset.card_le_card hsub_f :
                ((Ω_drop.filter fun ω => ω.2 = aux).card : ℝ) ≤
                  ((Ω_obs.filter fun ω => ω.2 = aux).card : ℝ)).trans hlt.le
        _ = (c_Ω / 2) * (R₀.card : ℝ) * (Idx.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum : (Ω₁.card : ℝ) + (Ω_drop.card : ℝ) = (Ω_obs.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hΩ₁_sub] : Ω₁.card + Ω_drop.card = Ω_obs.card)
    linarith
  have hΩ₁_ne : Ω₁.Nonempty := by
    have hpos : (0 : ℝ) < (Ω₁.card : ℝ) := lt_of_lt_of_le (by positivity) hΩ₁_ge
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  -- Injectivity of `(leftPoint, rightPoint)` and `(letter, witness)` for fixed `aux` on `Ω₁ ⊆
  -- X_iso × Idx`.
  have hinj_yz : ∀ t₁ ∈ Ω₁, ∀ t₂ ∈ Ω₁, t₁.2 = t₂.2 → leftPoint t₁ =
    leftPoint t₂ →
      rightPoint t₁ = rightPoint t₂ →
      t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hright hy hz
    have hyzSpec := hyz t₁ (hΩ₁_sub ht₁)
    have hle_left' := hyz t₂ (hΩ₁_sub ht₂)
    have hdiff : t₁.1 - t₂.1 =
        (t₁.1 - (leftPoint t₁ + rightPoint t₁)) - (t₂.1 - (leftPoint t₂ +
          rightPoint t₂)) := by
      rw [hy, hz]; abel
    have hx_eq : t₁.1 = t₂.1 :=
        hiso t₁.1 (Finset.mem_product.mp (hΩsub (hΩ₁_sub ht₁))).1
      t₂.1 (Finset.mem_product.mp (hΩsub (hΩ₁_sub ht₂))).1 (by
        rw [hdiff, show 2 * radius = radius + radius by ring]
        exact sub_mem_ballOn hyzSpec hle_left')
    exact Prod.ext hx_eq hright
  have hinj_cw : ∀ t₁ ∈ Ω₁, ∀ t₂ ∈ Ω₁, t₁.2 = t₂.2 → letter t₁ =
    letter t₂ →
      witness t₁ = witness t₂ →
      t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hright hc hw
    have hcwSpec := hcw t₁ (hΩ₁_sub ht₁)
    have hle_left' := hcw t₂ (hΩ₁_sub ht₂)
    have hdiff : t₁.1 - t₂.1 =
        (t₁.1 - (letter t₁ + witness t₁)) - (t₂.1 - (letter t₂ + witness t₂)) := by
      rw [hc, hw]; abel
    have hx_eq : t₁.1 = t₂.1 :=
        hiso t₁.1 (Finset.mem_product.mp (hΩsub (hΩ₁_sub ht₁))).1
      t₂.1 (Finset.mem_product.mp (hΩsub (hΩ₁_sub ht₂))).1 (by
        rw [hdiff, show 2 * radius = radius + radius by ring]
        exact sub_mem_ballOn hcwSpec hle_left')
    exact Prod.ext hx_eq hright
  have hsum_eq : ∀ ω ∈ Ω₁, (leftPoint ω + rightPoint ω) - (letter ω + witness ω) ∈
      ballOn marks (2 * radius) := by
    intro ω hω
    have heq : (leftPoint ω + rightPoint ω) - (letter ω + witness ω) =
        (ω.1 - (letter ω + witness ω)) - (ω.1 - (leftPoint ω + rightPoint ω)) := by abel
    rw [heq, show 2 * radius = radius + radius by ring]
    exact sub_mem_ballOn (hcw ω (hΩ₁_sub hω)) (hyz ω (hΩ₁_sub hω))
  -- Restrict to `Ω₂` where `N(aux, c) ≥ (c_Ω / 4) * |R₀| / |V_c|`.
  let Ω₂ := Ω₁.filter fun ω =>
    (c_Ω / 4) * (R₀.card : ℝ) / (V_c.card : ℝ) ≤
      ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω).card : ℝ)
  have hΩ₂_sub : Ω₂ ⊆ Ω₁ := Finset.filter_subset _ _
  have hΩ₂_ge : (1 / 2 : ℝ) * (Ω₁.card : ℝ) ≤ (Ω₂.card : ℝ) :=
    prune_light_fibres hcΩ hVc letter
      (fun ω hω => (Finset.mem_filter.mp hω).2)
      (fun ω hω => (hmem ω (hΩ₁_sub hω)).2.2.1)
      (fun aux haux => by
        have heq : (Ω₁.filter fun ω => ω.2 = aux) = Ω_obs.filter fun ω => ω.2 = aux := by
          ext ω; constructor
          · intro h
            exact Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1, (Finset.mem_filter.mp h).2⟩
          · intro h
            have hright := (Finset.mem_filter.mp h).2
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,
                hright.symm ▸ haux⟩, hright⟩
        rw [heq]; exact (Finset.mem_filter.mp haux).2)
  have hΩ₂_ge_RA : (c_Ω / 4) * (R₀.card : ℝ) * (Idx.card : ℝ) ≤ (Ω₂.card : ℝ) := by
    linarith only [hΩ₂_ge, hΩ₁_ge]
  -- Lower bound `N(aux, c) ≥ s ^ 0.99` on `Ω₂`.
  have hNc_lb : ∀ ω ∈ Ω₂,
      s ^ (0.99 : ℝ) ≤ ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t =
        letter ω).card : ℝ) := by
    intro ω hω
    have hfilter := (Finset.mem_filter.mp hω).2
    have h4_le_C : 4 / c_Ω ≤ C_big := by
      have : 4 / c_Ω ≤ 128 / c_Ω + 10 := by
        have hle : 4 / c_Ω ≤ 128 / c_Ω := div_le_div_of_nonneg_right (by norm_num) hcΩ.le
        linarith
      exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hdiv_ge : s ^ (0.99 : ℝ) ≤ (c_Ω / 4) * (R₀.card : ℝ) / (V_c.card : ℝ) := by
      rw [le_div_iff₀ hVc_pos]
      have hmul : s ^ (0.99 : ℝ) * (V_c.card : ℝ) ≤ s ^ (1.9901 : ℝ) := by
        calc s ^ (0.99 : ℝ) * (V_c.card : ℝ)
            ≤ s ^ (0.99 : ℝ) * s ^ (1.0001 : ℝ) :=
              mul_le_mul_of_nonneg_left hVc_le (Real.rpow_pos_of_pos hs0 _).le
          _ = s ^ (1.9901 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      have hrhs : s ^ (1.9901 : ℝ) ≤ (c_Ω / 4) * (R₀.card : ℝ) := by
        have hstep : (4 / c_Ω) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
            s ^ (0.009 : ℝ) :=
          (mul_le_mul_of_nonneg_right h4_le_C (Real.exp_pos _).le).trans hCbig_s009
        have hstep2 : s ^ (1.9901 : ℝ) ≤ s ^ (2 : ℝ) *
            ((c_Ω / 4) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) := by
          have hexp_inv : (Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)))⁻¹ =
              Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
            rw [← Real.exp_neg]; congr 1; ring
          have hle_left' : s ^ (1.9901 : ℝ) *
              ((4 / c_Ω) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5))) ≤
              s ^ (2 : ℝ) := by
            calc s ^ (1.9901 : ℝ) *
                ((4 / c_Ω) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)))
                ≤ s ^ (1.9901 : ℝ) * s ^ (0.009 : ℝ) :=
                  mul_le_mul_of_nonneg_left hstep (Real.rpow_pos_of_pos hs0 _).le
              _ = s ^ (1.9991 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
              _ ≤ s ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
          have hpos_f : 0 < (4 / c_Ω) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
            positivity
          calc s ^ (1.9901 : ℝ)
              ≤ s ^ (2 : ℝ) / ((4 / c_Ω) * Real.exp (1002 * (Real.log s) ^ ((3 : ℝ) / 5))) :=
                (le_div_iff₀ hpos_f).mpr hle_left'
            _ = s ^ (2 : ℝ) * ((c_Ω / 4) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) :=
                by
                rw [div_eq_mul_inv, mul_inv, hexp_inv]; field_simp
        calc s ^ (1.9901 : ℝ)
            ≤ (c_Ω / 4) * (s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) :=
              by
              linarith
          _ ≤ (c_Ω / 4) * (R₀.card : ℝ) := mul_le_mul_of_nonneg_left hR₀_ge (by positivity)
      exact hmul.trans hrhs
    exact hdiv_ge.trans hfilter
  -- Split `Ω₂` into `Ω_light` and `Ω₂ \ Ω_light` at threshold `s ^ (-0.04)`.
  let Ω_light := Ω₂.filter fun ω =>
    ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω ∧ leftPoint t =
      leftPoint ω).card : ℝ) <
      s ^ (-0.04 : ℝ) * ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t =
        letter ω).card : ℝ) ∧
    ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω ∧ rightPoint t =
      rightPoint ω).card : ℝ) <
      s ^ (-0.04 : ℝ) * ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω).card : ℝ)
  have hlight_lt : (Ω_light.card : ℝ) < (1 / 2 : ℝ) * (Ω₂.card : ℝ) :=
    robustness_light_lt hcΩ hs2 hr_cur1 hR₀ hAux hXsub hVy hVz hVw hR₀_ge
      hVy_le hVz_le hVc_le hVw_le hPack hMmark hFcur_bud hrcur_bud hθ hΩsub hΩ₁_sub hΩ₁_ne
      hΩ₁_le hΩ₂_sub hΩ₂_ge_RA rfl ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) hlogs1000 hCbig_s009 hCbig_log_s004 hL2_le
      leftPoint rightPoint letter witness hmem hcw hsum_eq hinj_yz hinj_cw hNc_lb
  -- On `Ω_heavy := Ω₂ \ Ω_light` (`|Ω_heavy| ≥ (c_Ω / 8) |R₀| |Idx|`), either
  -- `y`-heavy
  -- or `z`-heavy has size `≥ (c_Ω / 16) |R₀| |Idx|`; apply `robustness_heavy_capture`.
  let Ω_heavy := Ω₂ \ Ω_light
  have hheavy_ge : (c_Ω / 8) * (R₀.card : ℝ) * (Idx.card : ℝ) ≤ (Ω_heavy.card : ℝ) := by
    have hsum : (Ω_light.card : ℝ) + (Ω_heavy.card : ℝ) = (Ω₂.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)] :
        Ω_light.card + Ω_heavy.card = Ω₂.card)
    linarith [hlight_lt, hΩ₂_ge_RA]
  let Ω_y := Ω_heavy.filter fun ω =>
    s ^ (-0.04 : ℝ) * ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω).card : ℝ) ≤
      ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω ∧ leftPoint t =
        leftPoint ω).card : ℝ)
  let Ω_z := Ω_heavy.filter fun ω =>
    s ^ (-0.04 : ℝ) * ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω).card : ℝ) ≤
      ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω ∧ rightPoint t =
        rightPoint ω).card : ℝ)
  have hcov_yz : Ω_heavy ⊆ Ω_y ∪ Ω_z := by
    intro ω hω
    obtain ⟨hω₂, hnotl⟩ := Finset.mem_sdiff.mp hω
    have hnot :
        ¬ (((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω ∧ leftPoint t =
          leftPoint ω).card : ℝ) <
        s ^ (-0.04 : ℝ) * ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t =
          letter ω).card : ℝ) ∧
        ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t = letter ω ∧ rightPoint t =
          rightPoint ω).card : ℝ) <
        s ^ (-0.04 : ℝ) * ((Ω₁.filter fun t => t.2 = ω.2 ∧ letter t =
          letter ω).card : ℝ)) :=
      fun h => hnotl (Finset.mem_filter.mpr ⟨hω₂, h⟩)
    rw [not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hy | hz
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hy⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hω, hz⟩)
  have hsum_yz : (Ω_heavy.card : ℝ) ≤ (Ω_y.card : ℝ) + (Ω_z.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov_yz).trans (Finset.card_union_le _ _)
  have hS_cap2 : 64 * (3 : ℝ) ^ (2 : ℕ) * max 1 (2 * 1 / (c_Ω / 16)) *
      (3 + 32 * (2 : ℝ) * Real.log s) ≤ s ^ (0.15 : ℝ) := by
    have hconst_le' : 64 * (3 : ℝ) ^ (2 : ℕ) * max 1 (2 * 1 / (c_Ω / 16)) *
        (3 + 32 * (2 : ℝ) * Real.log s) ≤ C_cap2 * (1 + Real.log s) := by
      dsimp only [C_cap2]
      have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
      have hlogs_le : (3 : ℝ) + 32 * (2 : ℝ) * Real.log s ≤ 64 * (1 +
        Real.log s) := by linarith
      calc _ ≤ 64 * (3 : ℝ) ^ (2 : ℕ) * max 1 (2 / (c_Ω / 16)) * (64 * (1 + Real.log s)) :=
          by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hlogs_le (by positivity)
        _ = _ := by ring
    have hright : C_cap2 ≤ C_big := (le_max_right _ _).trans (le_max_left _ _)
    calc _ ≤ C_big * (1 + Real.log s) :=
          hconst_le'.trans (mul_le_mul_of_nonneg_right hright (by linarith [hlogs1000]))
      _ ≤ s ^ (0.004 : ℝ) := hCbig_log_s004
      _ ≤ s ^ (0.15 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
  have hS_rpow2 : (10 : ℝ) * s ^ (2.0002 : ℝ) ≤ s ^ (12 : ℝ) := by
    have hconst_le : (10 : ℝ) ≤ s ^ (0.004 : ℝ) :=
      (by norm_num : (10 : ℝ) ≤ 100).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans hCbig_le_s004)
    calc (10 : ℝ) * s ^ (2.0002 : ℝ) ≤ s ^ (0.004 : ℝ) * s ^ (2.0002 : ℝ) :=
          mul_le_mul_of_nonneg_right hconst_le (Real.rpow_pos_of_pos hs0 _).le
      _ = s ^ (2.0042 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      _ ≤ s ^ (12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
  have hN_step : s ^ (0.94 : ℝ) ≤ s ^ (-0.04 : ℝ) * s ^ (0.99 : ℝ) := by
    rw [← Real.rpow_add hs0]; exact Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
  rcases le_total (Ω_z.card : ℝ) (Ω_y.card : ℝ) with hzy | hyz_le
  · have hΩy_ge : (c_Ω / 16) * (R₀.card : ℝ) * (Idx.card : ℝ) ≤ (Ω_y.card : ℝ) := by
      linarith
    obtain ⟨F_rob, r_rob, Ω_rob, hFsub, hr_le, hFdiff, hr_ub, hΩrob_sub, hΩrob_ge, hcov⟩ :=
      robustness_heavy_capture hs2 hcΩ hr_cur1 hR₀ hAux hVz hVw
        hVy_le hVz_le hVc_le hVw_le hΩ₁_le
        ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans hΩ₂_sub)) hΩy_ge
        leftPoint rightPoint letter witness
        (fun ω hω => (hmem ω (hΩ₁_sub hω)).1) (fun ω hω => (hmem ω (hΩ₁_sub hω)).2.1)
        (fun ω hω =>
          (hmem ω (hΩ₁_sub hω)).2.2.1) (fun ω hω => (hmem ω (hΩ₁_sub hω)).2.2.2)
        hsum_eq hinj_yz hinj_cw
        (fun ω hω => by
          have hfilter := (Finset.mem_filter.mp hω).2
          have hright := hNc_lb ω (Finset.mem_sdiff.mp (Finset.mem_filter.mp hω).1).1
          exact hN_step.trans
            ((mul_le_mul_of_nonneg_left hright (Real.rpow_pos_of_pos hs0 _).le).trans hfilter))
        hS_cap2 hS_rpow2
    exact ⟨F_rob, r_rob, Ω_rob, false, hFsub, hr_le, hFdiff, hr_ub,
      hΩrob_sub.trans ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans
        (hΩ₂_sub.trans hΩ₁_sub))), hΩrob_ge, hcov⟩
  · have hΩz_ge : (c_Ω / 16) * (R₀.card : ℝ) * (Idx.card : ℝ) ≤ (Ω_z.card : ℝ) := by
      linarith
    obtain ⟨F_rob, r_rob, Ω_rob, hFsub, hr_le, hFdiff, hr_ub, hΩrob_sub, hΩrob_ge, hcov⟩ :=
      robustness_heavy_capture hs2 hcΩ hr_cur1 hR₀ hAux hVy hVw
        hVz_le hVy_le hVc_le hVw_le hΩ₁_le
        ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans hΩ₂_sub)) hΩz_ge
        rightPoint leftPoint letter witness
        (fun ω hω => (hmem ω (hΩ₁_sub hω)).2.1) (fun ω hω => (hmem ω (hΩ₁_sub hω)).1)
        (fun ω hω =>
          (hmem ω (hΩ₁_sub hω)).2.2.1) (fun ω hω => (hmem ω (hΩ₁_sub hω)).2.2.2)
        (fun ω hω => by simpa [add_comm] using hsum_eq ω hω)
        (fun t₁ ht₁ t₂ ht₂ hright hz hy => hinj_yz t₁ ht₁ t₂ ht₂ hright
          hy hz) hinj_cw
        (fun ω hω => by
          have hfilter := (Finset.mem_filter.mp hω).2
          have hright := hNc_lb ω (Finset.mem_sdiff.mp (Finset.mem_filter.mp hω).1).1
          exact hN_step.trans
            ((mul_le_mul_of_nonneg_left hright (Real.rpow_pos_of_pos hs0 _).le).trans hfilter))
        hS_cap2 hS_rpow2
    exact ⟨F_rob, r_rob, Ω_rob, true, hFsub, hr_le, hFdiff, hr_ub,
      hΩrob_sub.trans ((Finset.filter_subset _ _).trans (Finset.sdiff_subset.trans
        (hΩ₂_sub.trans hΩ₁_sub))), hΩrob_ge, hcov⟩

end FinitaryRobustness

end TripleSums
