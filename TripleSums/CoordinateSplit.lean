/-
Copyright (c) 2026 Mark Watson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Watson
-/
module

public import TripleSums.SplitCapture

/-!
We split the triples according to the heavy output letter when only one input coordinate is
occupied. (Section 5 of the paper.)
-/

@[expose] public section

namespace TripleSums

open Finset
open scoped Pointwise BigOperators

section OutputSplit

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `y₃`-heavy triples. When `W_h2 ⊆ W_iso` has size at least `(c_W / 48)
|R_S|^3` with `N(z₂, w₁, y₃) ≥ s^{3.82}`, 1-shot capture on `(z₂ - (w₁ +
  y₃)) - ((z'₃ + w₂) -
z₃) ∈ B_{5 r_A}(F_A)` puts both `z₂ - (w₁ + y₃) ∈ B_{r₁}(F₁)` and `z₃ -
  (w₂ + z'₃) ∈
B_{r₁}(F₁)`. -/
private lemma split_second_output
    {R_S R_iso letters V'_raw S₂ F_A : Finset G} {r_A : ℕ}
    {W_iso W_h2 : Finset (G × G × G)} {i₁ i₂ : Fin 3} {c_W C_big s : ℝ}
    (hi₁_ne : i₁ ≠ i₂) (hcW : 0 < c_W) (hCbig_pos : 0 < C_big)
    (hCcap_le : 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (c_W / 48)) * 135 ≤ C_big)
    (h100_le : 100 ≤ C_big) (hs2 : 2 ≤ s) (hlogs1000 : 1000 ≤ Real.log s) (hrA : 1 ≤ r_A)
    (hCbig_log : C_big * (1 + Real.log s) ≤ s ^ (0.005 : ℝ))
    (hRne : R_S.Nonempty) (hRiso_sub : R_iso ⊆ R_S)
    (hV'ne : V'_raw.Nonempty) (hS₂ne : S₂.Nonempty)
    (hR_le : (R_S.card : ℝ) ≤ s ^ (2 : ℝ)) (hV_le : (letters.card : ℝ) ≤
      s ^ (1.0001 : ℝ))
    (hV'_le : (V'_raw.card : ℝ) ≤
      s ^ (1.0001 : ℝ)) (hS₂_le : (S₂.card : ℝ) ≤ s ^ (1.0001 : ℝ))
    (hiso : ∀ x ∈ R_iso, ∀ y ∈ R_iso, x ≠ y → x - y ∉ ballOn F_A (2 * r_A))
    (hW_iso : ∀ ω ∈ W_iso, ω.1 ∈ R_iso ∧ ω.2.1 ∈ R_iso ∧ ω.2.2 ∈ R_iso)
    (hWh2_sub : W_h2 ⊆ W_iso)
    (hWh2_ge : (c_W / 48) * (R_S.card : ℝ) ^ 3 ≤ (W_h2.card : ℝ))
    (firstLetter nextLetter nextPoint lastPoint leftValue rightValue outputValue otherOutput :
      G × G × G → G)
    (hmem : ∀ ω ∈ W_iso, firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧
      nextPoint ω ∈ R_S ∧
      lastPoint ω ∈ R_S ∧
      rightValue ω ∈ S₂ ∧ outputValue ω ∈ V'_raw ∧ otherOutput ω ∈ V'_raw)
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
    (hden : ∀ ω ∈ W_h2, s ^ (3.82 : ℝ) ≤
      ((W_iso.filter fun t =>
        nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ outputValue t =
          outputValue ω).card : ℝ)) :
    ∃ (F₁ : Finset G) (r₁ : ℕ) (W' : Finset (G × G × G)),
      F_A ⊆ F₁ ∧ r_A ≤ r₁ ∧
      ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.91 : ℝ) ∧
      (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ) ∧
      W' ⊆ W_h2 ∧ (c_W / 96) * (R_S.card : ℝ) ^ 3 ≤ (W'.card : ℝ) ∧
      ∀ ω ∈ W',
        nextPoint ω - (leftValue ω + outputValue ω) ∈ ballOn F₁ r₁ ∧
        lastPoint ω - (rightValue ω + otherOutput ω) ∈ ballOn F₁ r₁ := by
  classical
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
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
        (hWh2_ge.trans (by exact_mod_cast Finset.card_le_card hWh2_sub))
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
  let R_a : Fin 3 → Finset G := fun j =>
    match j with | ⟨0, _⟩ => V'_raw | ⟨1, _⟩ => S₂ | ⟨2, _⟩ => R_S
  have hRa_ne : ∀ j : Fin 3, (R_a j).Nonempty := fun j => by fin_cases j <;> simpa [R_a]
  have hRa_le3 : ∀ j : Fin 3, ((R_a j).card : ℝ) ≤ s ^ (3 : ℝ) := fun j => by
    fin_cases j
    · exact hV'_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    · exact hS₂_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
    · exact hR_le.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num))
  let side : Fin 3 → Bool := fun j =>
    match j with | ⟨0, _⟩ => true | ⟨1, _⟩ => true | ⟨2, _⟩ => false
  let r_d : ↥R_S := ⟨hRne.choose, hRne.choose_spec⟩
  let v'_d : ↥V'_raw := ⟨hV'ne.choose, hV'ne.choose_spec⟩
  let s2_d : ↥S₂ := ⟨hS₂ne.choose, hS₂ne.choose_spec⟩
  let a_map (ω : G × G × G) (j : Fin 3) : ↥(R_a j) :=
    match j with
    | ⟨0, _⟩ => ⟨if ω ∈ W_iso then otherOutput ω else v'_d.val, by
        split_ifs with h
        · exact (hmem ω h).2.2.2.2.2.2
        · exact v'_d.prop⟩
    | ⟨1, _⟩ => ⟨if ω ∈ W_iso then rightValue ω else s2_d.val, by
        split_ifs with h
        · exact (hmem ω h).2.2.2.2.1
        · exact s2_d.prop⟩
    | ⟨2, _⟩ => ⟨if ω ∈ W_iso then lastPoint ω else r_d.val, by
        split_ifs with h
        · exact (hmem ω h).2.2.2.1
        · exact r_d.prop⟩
  let p_map (ω : G × G × G) : G × G × G := (nextPoint ω, leftValue ω, outputValue ω)
  let z_map (q : G × G × G) : G := q.1 - (q.2.1 + q.2.2)
  have hsum_id : ∀ ω ∈ W_h2,
      z_map (p_map ω) -
        ((∑ j ∈ Finset.univ.filter (fun j => side j = true), (a_map ω j).val) -
        (∑ j ∈ Finset.univ.filter (fun j => side j = false), (a_map ω j).val)) ∈
        ballOn F_A (5 * r_A) := by
    intro ω hω
    have hωW : ω ∈ W_iso := hWh2_sub hω
    have ht : (Finset.univ.filter fun j : Fin 3 => side j = true) = {0, 1} := by
      ext j; fin_cases j <;> decide
    have hf : (Finset.univ.filter fun j : Fin 3 => side j = false) = {2} := by
      ext j; fin_cases j <;> decide
    rw [ht, hf, Finset.sum_pair (by decide), Finset.sum_singleton]
    simp only [a_map, z_map, p_map, hωW, ↓reduceIte]
    have halg : (nextPoint ω - (leftValue ω + outputValue ω)) - ((otherOutput ω +
      rightValue ω) - lastPoint ω) =
        -((ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω + nextPoint ω +
          lastPoint ω)) +
        ((tripleCoord i₁ ω - (firstLetter ω + leftValue ω)) +
          ((tripleCoord i₂ ω - (nextLetter ω + rightValue ω)) +
            (tripleCoord (thirdCoord i₁ i₂) ω - (outputValue ω + otherOutput ω)))) := by
      rw [← tripleCoord_sum_distinct hi₁_ne ω]; abel
    rw [halg, show 5 * r_A = 2 * r_A + (r_A + (r_A + r_A)) by omega]
    exact add_mem_ballOn (neg_mem_ballOn (hsumW ω hωW))
      (add_mem_ballOn (hx₁ ω hωW) (add_mem_ballOn (hx₂ ω hωW) (hx₃ ω hωW)))
  have hrat : ∀ ω ∈ W_h2, ∀ (b : Bool) (J : Finset (Fin 3)), J.Nonempty →
      (∀ j ∈ J, side j = b) →
      ((W_iso.filter fun t => p_map t = p_map ω ∧
          ∀ j : ↥J, a_map t j.val = a_map ω j.val).card : ℝ) /
        ((W_iso.filter fun t => p_map t = p_map ω).card : ℝ) ≤
        1 * (K : ℝ) ^ J.card / ∏ j ∈ J, ((R_a j).card : ℝ) := by
    intro ω hω b J hJne hJside
    have hωW : ω ∈ W_iso := hWh2_sub hω
    have hp_eq : (W_iso.filter fun t => p_map t = p_map ω) =
        W_iso.filter fun t =>
          nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ outputValue t =
            outputValue ω := by
      ext t; simp [p_map, Prod.mk.injEq]
    rw [hp_eq, one_mul]
    have hden_ge := hden ω hω
    have hKR : s ^ (-1.1 : ℝ) ≤ (K : ℝ) / (R_S.card : ℝ) := by
      rw [le_div_iff₀ hRpos]
      calc s ^ (-1.1 : ℝ) * (R_S.card : ℝ)
          ≤ s ^ (-1.1 : ℝ) * s ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hR_le (by positivity)
        _ = s ^ (0.9 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ (K : ℝ) := hK_ge
    have hKV' : s ^ (-0.1001 : ℝ) ≤ (K : ℝ) / (V'_raw.card : ℝ) := by
      rw [le_div_iff₀ hV'pos]
      calc s ^ (-0.1001 : ℝ) * (V'_raw.card : ℝ)
          ≤ s ^ (-0.1001 : ℝ) * s ^ (1.0001 : ℝ) :=
            mul_le_mul_of_nonneg_left hV'_le (by positivity)
        _ = s ^ (0.9 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ (K : ℝ) := hK_ge
    have hKS₂ : s ^ (-0.1001 : ℝ) ≤ (K : ℝ) / (S₂.card : ℝ) := by
      rw [le_div_iff₀ hS₂pos]
      calc s ^ (-0.1001 : ℝ) * (S₂.card : ℝ)
          ≤ s ^ (-0.1001 : ℝ) * s ^ (1.0001 : ℝ) :=
            mul_le_mul_of_nonneg_left hS₂_le (by positivity)
        _ = s ^ (0.9 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        _ ≤ (K : ℝ) := hK_ge
    cases b
    · have hJeq : J = {2} := by
        ext j; simp only [Finset.mem_singleton]
        constructor
        · intro hj; have h := hJside j hj
          fin_cases j <;> (dsimp only [side] at h; first | exact absurd h (by decide) | rfl)
        · rintro rfl; obtain ⟨x, hx⟩ := hJne; have h := hJside x hx
          fin_cases x <;> (dsimp only [side] at h; first | exact absurd h (by decide) | exact hx)
      subst hJeq
      rw [Finset.card_singleton, pow_one, Finset.prod_singleton]
      change _ ≤ (K : ℝ) / (R_S.card : ℝ)
      have hnum : (W_iso.filter fun t => p_map t = p_map ω ∧
          ∀ j : ↥({2} : Finset (Fin 3)), a_map t j.val = a_map ω j.val).card ≤
          12 * letters.card * letters.card := by
        refine (Finset.card_le_card ?_).trans
          (card_filter_z2_z3_le (fun t ht => (hmem t ht).1) (fun t ht => (hmem t ht).2.1)
            hfib (nextPoint ω) (lastPoint ω))
        intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
        have hv := congrArg Subtype.val (ha ⟨2, by simp⟩)
        simp only [a_map, htW, hωW, ↓reduceIte] at hv
        exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj hp).1, hv⟩
      have hnumR : ((W_iso.filter fun t => p_map t = p_map ω ∧
          ∀ j : ↥({2} : Finset (Fin 3)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
          s ^ (2.0052 : ℝ) := by
        have hc : ((W_iso.filter fun t => p_map t = p_map ω ∧
            ∀ j : ↥({2} : Finset (Fin 3)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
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
    · have hJsub : J ⊆ {0, 1} := fun j hj => by
        have h :=
            hJside j hj; fin_cases j <;>
            (dsimp only [side] at h; first | exact absurd h (by decide) | simp)
      rcases (show J = {0} ∨ J = {1} ∨ J = {0, 1} by
        have hmem01 : ∀ x ∈ J, x = 0 ∨ x = 1 := fun x hx => by
          have h := hJsub hx; simpa using h
        by_cases hJ_mem : (0 : Fin 3) ∈ J <;> by_cases hleft : (1 : Fin 3) ∈ J
        · right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨hmem01 x, fun hx => by rcases hx with rfl | rfl <;> assumption⟩
        · left; ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => (hmem01 x hx).resolve_right (fun h => hleft (h ▸ hx)), fun h =>
            h ▸ hJ_mem⟩
        · right; left; ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => (hmem01 x hx).resolve_left (fun h => hJ_mem (h ▸ hx)), fun h =>
            h ▸ hleft⟩
        · obtain ⟨x, hx⟩ := hJne; rcases hmem01 x hx with rfl | rfl <;> contradiction) with
          rfl | rfl | rfl
      · rw [Finset.card_singleton, pow_one, Finset.prod_singleton]
        change _ ≤ (K : ℝ) / (V'_raw.card : ℝ)
        have hnum : (W_iso.filter fun t => p_map t = p_map ω ∧
            ∀ j : ↥({0} : Finset (Fin 3)), a_map t j.val = a_map ω j.val).card ≤
            letters.card * R_S.card := by
          refine (Finset.card_le_card ?_).trans
            (card_filter_w1_x3_le hi₁_ne hRiso_sub hiso hW_iso (fun t ht => (hmem t ht).1)
              hx₁ (leftValue ω) (tripleCoord (thirdCoord i₁ i₂) ω))
          intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
          have hv := congrArg Subtype.val (ha ⟨0, by simp⟩)
          simp only [a_map, htW, hωW, ↓reduceIte] at hv
          have hx3eq := eq_of_mem_R_iso_sub_ball hiso
            (tripleCoord_mem (hW_iso t htW) (thirdCoord i₁ i₂))
            (tripleCoord_mem (hW_iso ω hωW) (thirdCoord i₁ i₂))
            (hx₃ t htW) (by rw [(Prod.mk.inj (Prod.mk.inj hp).2).2, hv]; exact hx₃ ω hωW)
          exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj (Prod.mk.inj hp).2).1, hx3eq⟩
        have hnumR : ((W_iso.filter fun t => p_map t = p_map ω ∧
            ∀ j : ↥({0} : Finset (Fin 3)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
            s ^ (3.0001 : ℝ) := by
          have hc : ((W_iso.filter fun t => p_map t = p_map ω ∧
              ∀ j : ↥({0} : Finset (Fin 3)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
              (letters.card : ℝ) * (R_S.card : ℝ) := by exact_mod_cast hnum
          calc _ ≤ s ^ (1.0001 : ℝ) * s ^ (2 : ℝ) :=
                hc.trans (mul_le_mul hV_le hR_le (by positivity) (by positivity))
            _ = s ^ (3.0001 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        calc _ ≤ s ^ (3.0001 : ℝ) / s ^ (3.82 : ℝ) :=
              div_le_div₀ (by positivity) hnumR (Real.rpow_pos_of_pos hs0 _) hden_ge
          _ = s ^ (-0.8199 : ℝ) := by rw [← Real.rpow_sub hs0]; norm_num
          _ ≤ s ^ (-0.1001 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
          _ ≤ (K : ℝ) / (V'_raw.card : ℝ) := hKV'
      · rw [Finset.card_singleton, pow_one, Finset.prod_singleton]
        change _ ≤ (K : ℝ) / (S₂.card : ℝ)
        have hnum : (W_iso.filter fun t => p_map t = p_map ω ∧
            ∀ j : ↥({1} : Finset (Fin 3)), a_map t j.val = a_map ω j.val).card ≤
            letters.card * letters.card * V'_raw.card := by
          refine (Finset.card_le_card ?_).trans
            (card_filter_w1_w2_y3_le hi₁_ne hiso hW_iso (fun t ht => (hmem t ht).1)
              (fun t ht => (hmem t ht).2.1) (fun t ht => (hmem t ht).2.2.2.2.2.2)
              hx₁ hx₂ hx₃ (leftValue ω) (rightValue ω) (outputValue ω))
          intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
          have hv := congrArg Subtype.val (ha ⟨1, by simp⟩)
          simp only [a_map, htW, hωW, ↓reduceIte] at hv
          exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj (Prod.mk.inj hp).2).1, hv,
            (Prod.mk.inj (Prod.mk.inj hp).2).2⟩
        have hnumR : ((W_iso.filter fun t => p_map t = p_map ω ∧
            ∀ j : ↥({1} : Finset (Fin 3)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
            s ^ (3.0003 : ℝ) := by
          have hc : ((W_iso.filter fun t => p_map t = p_map ω ∧
              ∀ j : ↥({1} : Finset (Fin 3)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
              (letters.card : ℝ) * (letters.card : ℝ) * (V'_raw.card : ℝ) := by
            exact_mod_cast hnum
          calc _ ≤ s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) :=
                hc.trans (mul_le_mul (mul_le_mul hV_le hV_le (by positivity) (by positivity))
                  hV'_le (by positivity) (by positivity))
            _ = s ^ (3.0003 : ℝ) := by rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; norm_num
        calc _ ≤ s ^ (3.0003 : ℝ) / s ^ (3.82 : ℝ) :=
              div_le_div₀ (by positivity) hnumR (Real.rpow_pos_of_pos hs0 _) hden_ge
          _ = s ^ (-0.8197 : ℝ) := by rw [← Real.rpow_sub hs0]; norm_num
          _ ≤ s ^ (-0.1001 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
          _ ≤ (K : ℝ) / (S₂.card : ℝ) := hKS₂
      · rw [Finset.card_pair (by decide), Finset.prod_pair (by decide)]
        change _ ≤ (K : ℝ) ^ 2 / ((V'_raw.card : ℝ) * (S₂.card : ℝ))
        have hnum : (W_iso.filter fun t => p_map t = p_map ω ∧
            ∀ j : ↥({0, 1} : Finset (Fin 3)), a_map t j.val = a_map ω j.val).card ≤
            letters.card * letters.card := by
          refine (Finset.card_le_card ?_).trans
            (card_filter_w1_w2_x3_le hi₁_ne hiso hW_iso (fun t ht => (hmem t ht).1)
              (fun t ht => (hmem t ht).2.1) hx₁ hx₂ (leftValue ω) (rightValue ω)
              (tripleCoord (thirdCoord i₁ i₂) ω))
          intro t ht; obtain ⟨htW, hp, ha⟩ := Finset.mem_filter.mp ht
          have hcongr := congrArg Subtype.val (ha ⟨0, by simp⟩)
          have hleft := congrArg Subtype.val (ha ⟨1, by simp⟩)
          simp only [a_map, htW, hωW, ↓reduceIte] at hcongr hleft
          have hx3eq := eq_of_mem_R_iso_sub_ball hiso
            (tripleCoord_mem (hW_iso t htW) (thirdCoord i₁ i₂))
            (tripleCoord_mem (hW_iso ω hωW) (thirdCoord i₁ i₂))
            (hx₃ t htW) (by rw [(Prod.mk.inj (Prod.mk.inj hp).2).2, hcongr]; exact hx₃ ω hωW)
          exact Finset.mem_filter.mpr ⟨htW, (Prod.mk.inj (Prod.mk.inj hp).2).1, hleft, hx3eq⟩
        have hnumR : ((W_iso.filter fun t => p_map t = p_map ω ∧
            ∀ j : ↥({0, 1} : Finset (Fin 3)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
            s ^ (2.0002 : ℝ) := by
          have hc : ((W_iso.filter fun t => p_map t = p_map ω ∧
              ∀ j : ↥({0, 1} : Finset (Fin 3)), a_map t j.val = a_map ω j.val).card : ℝ) ≤
              (letters.card : ℝ) * (letters.card : ℝ) := by exact_mod_cast hnum
          calc _ ≤ s ^ (1.0001 : ℝ) * s ^ (1.0001 : ℝ) :=
                hc.trans (mul_le_mul hV_le hV_le (by positivity) (by positivity))
            _ = s ^ (2.0002 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
        have hRHS : s ^ (-0.2002 : ℝ) ≤
            (K : ℝ) ^ 2 / ((V'_raw.card : ℝ) * (S₂.card : ℝ)) := by
          have hprod := mul_le_mul hKV' hKS₂ (by positivity) (by positivity)
          calc s ^ (-0.2002 : ℝ) = s ^ (-0.1001 : ℝ) * s ^ (-0.1001 : ℝ) := by
                rw [← Real.rpow_add hs0]; norm_num
            _ ≤ ((K : ℝ) / (V'_raw.card : ℝ)) * ((K : ℝ) / (S₂.card : ℝ)) := hprod
            _ = (K : ℝ) ^ 2 / ((V'_raw.card : ℝ) * (S₂.card : ℝ)) := by ring
        calc _ ≤ s ^ (2.0002 : ℝ) / s ^ (3.82 : ℝ) :=
              div_le_div₀ (by positivity) hnumR (Real.rpow_pos_of_pos hs0 _) hden_ge
          _ = s ^ (-1.8198 : ℝ) := by rw [← Real.rpow_sub hs0]; norm_num
          _ ≤ s ^ (-0.2002 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
          _ ≤ (K : ℝ) ^ 2 / ((V'_raw.card : ℝ) * (S₂.card : ℝ)) := hRHS
  let ρ : ℝ := (W_h2.card : ℝ) / (W_iso.card : ℝ)
  have hρ_ge : c_W / 48 ≤ ρ := by
    dsimp only [ρ]; rw [le_div_iff₀ hWpos]
    exact (mul_le_mul_of_nonneg_left hW_card_le (by positivity)).trans hWh2_ge
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_ge
  have hFdens : ρ * (W_iso.card : ℝ) ≤ (W_h2.card : ℝ) := by
    dsimp only [ρ]; rw [div_mul_cancel₀ _ hWpos.ne']
  obtain ⟨F', B, hF'sub, hF'dens, _, hBcard, hBcov⟩ :=
    insertion_capture_of_unif_subset hWh2_sub hρ_pos hFdens
      p_map z_map hK1 hRa_ne side a_map
      (neg_ballOn F_A (5 * r_A)) (C_rat := 1) hsum_id hrat
  have hB_le : (B.card : ℝ) ≤ s ^ (0.91 : ℝ) := by
    have hbig : 64 * (3 : ℝ) ^ (3 : ℕ) * max 1 (2 * 1 / ρ) *
        (3 + 32 * (3 : ℝ) * Real.log s) ≤ s ^ ((0.91 : ℝ) - 0.9) := by
      have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1.le
      have hlogs_le : (3 : ℝ) + 32 * (3 : ℝ) * Real.log s ≤ 135 * (1 +
        Real.log s) := by linarith
      have h3p : (3 : ℝ) ^ (3 : ℕ) ≤ (3 : ℝ) ^ (4 : ℕ) := by norm_num
      have hmax_le : max 1 (2 * 1 / ρ) ≤ max 1 (2 / (c_W / 48)) := by
        rw [mul_one]
        exact max_le (le_max_left _ _)
          ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hρ_ge).trans
            (le_max_right _ _))
      have hleft : 64 * (3 : ℝ) ^ (3 : ℕ) * max 1 (2 * 1 / ρ) *
          (3 + 32 * (3 : ℝ) * Real.log s) ≤ C_big * (1 + Real.log s) := by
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
      exact_mod_cast Finset.card_image_le.trans (Finset.card_le_card (hF'sub.trans hWh2_sub))
    have hcardR_le : (R_S.card : ℝ) ^ 3 ≤ s ^ (6 : ℝ) := by
      calc (R_S.card : ℝ) ^ 3 ≤ (s ^ (2 : ℝ)) ^ 3 := pow_le_pow_left₀ hRpos.le hR_le 3
        _ = s ^ (6 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
    exact hleft.trans (hW_card_le.trans hcardR_le)
  have hconst : ((4 * 5 + 1 : ℕ) : ℝ) * s ^ (6 : ℝ) ≤ s ^ (7 : ℝ) := by
    have hprod_le : ((4 * 5 + 1 : ℕ) : ℝ) ≤ s ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have hleft : Real.exp 1000 ≤ s := by
        have := Real.exp_le_exp.mpr hlogs1000; rwa [Real.exp_log hs0] at this
      have hbound := Real.add_one_le_exp (1000 : ℝ); push_cast; linarith only [hleft, hbound]
    calc ((4 * 5 + 1 : ℕ) : ℝ) * s ^ (6 : ℝ) ≤ s ^ (1 : ℝ) * s ^ (6 : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = s ^ (7 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
  obtain ⟨F₁, r₁', hFsub, hr_le1, hFdiff, hr1'_le, hDball⟩ :=
    absorb_capture_rpow hs1 hrA (by decide : 1 ≤ 5) hB_le hD_le (by norm_num) (by norm_num)
      hconst (fun d hd => by
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hd
        exact hBcov ω hω)
  let r₁ := r₁' + 5 * r_A
  refine ⟨F₁, r₁, F', hFsub, by dsimp only [r₁]; omega, hFdiff, ?_, hF'sub, ?_,
    fun ω hω => ?_⟩
  · have h5r : (5 : ℝ) * (r_A : ℝ) ≤ 5 * s ^ (7 : ℝ) * (r_A : ℝ) := by
      have hleft : (1 : ℝ) ≤ s ^ (7 : ℝ) := Real.one_le_rpow hs1.le (by norm_num)
      nlinarith only [hleft, (Nat.cast_nonneg r_A : (0 : ℝ) ≤ r_A)]
    have hs_le : (6 : ℝ) * s ^ (7 : ℝ) ≤ s ^ (8 : ℝ) := by
      have h6s : (6 : ℝ) ≤ s ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        have hleft : Real.exp 1000 ≤ s := by
          have := Real.exp_le_exp.mpr hlogs1000; rwa [Real.exp_log hs0] at this
        have hbound := Real.add_one_le_exp (1000 : ℝ); linarith only [hleft, hbound]
      calc (6 : ℝ) * s ^ (7 : ℝ) ≤ s ^ (1 : ℝ) * s ^ (7 : ℝ) :=
            mul_le_mul_of_nonneg_right h6s (by positivity)
        _ = s ^ (8 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
    calc (r₁ : ℝ) = (r₁' : ℝ) + 5 * (r_A : ℝ) := by dsimp only [r₁]; push_cast; ring
      _ ≤ (6 * s ^ (7 : ℝ)) * (r_A : ℝ) := by linarith only [hr1'_le, h5r]
      _ ≤ s ^ (8 : ℝ) * (r_A : ℝ) := mul_le_mul_of_nonneg_right hs_le (Nat.cast_nonneg _)
  · have hhalf : (ρ / 2) * (W_iso.card : ℝ) = (1 / 2 : ℝ) * (W_h2.card : ℝ) := by
      calc (ρ / 2) * (W_iso.card : ℝ) = (1 / 2 : ℝ) * (ρ * (W_iso.card : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * (W_h2.card : ℝ) := by
            dsimp only [ρ]; rw [div_mul_cancel₀ _ hWpos.ne']
    have hre : (c_W / 96) * (R_S.card : ℝ) ^ 3 =
        (1 / 2 : ℝ) * ((c_W / 48) * (R_S.card : ℝ) ^ 3) := by
      ring
    linarith only [hF'dens, hhalf, hWh2_ge, hre]
  · have hleft : nextPoint ω - (leftValue ω + outputValue ω) ∈ ballOn F₁ r₁' :=
      hDball (Finset.mem_image_of_mem _ hω)
    have hωW : ω ∈ W_iso := hWh2_sub (hF'sub hω)
    have hfifth : (nextPoint ω - (leftValue ω + outputValue ω)) - ((otherOutput ω +
      rightValue ω) - lastPoint ω) ∈
        ballOn F₁ (5 * r_A) := by
      have h5A := hsum_id ω (hF'sub hω)
      have ht : (Finset.univ.filter fun j : Fin 3 => side j = true) = {0, 1} := by
        ext j; fin_cases j <;> decide
      have hf : (Finset.univ.filter fun j : Fin 3 => side j = false) = {2} := by
        ext j; fin_cases j <;> decide
      rw [ht, hf, Finset.sum_pair (by decide), Finset.sum_singleton] at h5A
      simp only [a_map, z_map, p_map, hωW, ↓reduceIte] at h5A
      exact ballOn_mono hFsub le_rfl h5A
    have hballOn_mem : lastPoint ω - (rightValue ω + otherOutput ω) ∈ ballOn F₁ r₁ := by
      have heq : lastPoint ω - (rightValue ω + otherOutput ω) =
          ((nextPoint ω - (leftValue ω + outputValue ω)) - ((otherOutput ω + rightValue ω) -
            lastPoint ω)) -
            (nextPoint ω - (leftValue ω + outputValue ω)) := by abel
      rw [heq, show r₁ = 5 * r_A + r₁' by dsimp only [r₁]; omega]
      exact sub_mem_ballOn hfifth hleft
    exact ⟨ballOn_mono Subset.rfl (by dsimp only [r₁]; omega) hleft, hballOn_mem⟩

/-- A dense fibre over `(w₁, z₂)` gives a split along one of the other letters. -/
private lemma split_of_heavy_output
    {R_S R_iso letters V'_raw S₁ S₂ F₀ F_A : Finset G} {r₀ r_A M_mark M_rad : ℕ}
    {W_iso W_h : Finset (G × G × G)} {i₁ i₂ : Fin 3} {c_W C_big θ s : ℝ}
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
    (hWh_sub : W_h ⊆ W_iso)
    (hWh_ge : (c_W / 12) * (R_S.card : ℝ) ^ 3 ≤ (W_h.card : ℝ))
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
    (hden : ∀ ω ∈ W_h,
      s ^ (3.93 : ℝ) ≤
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
    (∃ (F₁ : Finset G) (r₁ : ℕ) (W' : Finset (G × G × G)),
      F_A ⊆ F₁ ∧ r_A ≤ r₁ ∧ ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
      (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ) ∧
      W' ⊆ W_h ∧ (c_W / 96) * (R_S.card : ℝ) ^ 3 ≤ (W'.card : ℝ) ∧
      ∀ ω ∈ W', leftValue ω + rightValue ω ∈ R_S + ballOn F₁ r₁) ∨
    (∃ (F₁ : Finset G) (r₁ : ℕ) (W' : Finset (G × G × G)) (leftEntry rightEntry :
      G × G × G → G),
      F_A ⊆ F₁ ∧ r_A ≤ r₁ ∧ ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
      (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ) ∧
      W' ⊆ W_h ∧ (c_W / 96) * (R_S.card : ℝ) ^ 3 ≤ (W'.card : ℝ) ∧
      (∀ ω ∈ W', leftEntry ω ∈ V'_raw ∧ rightEntry ω ∈ V'_raw ∧
        tripleCoord (thirdCoord i₁ i₂) ω - (leftEntry ω + rightEntry ω) ∈
          ballOn F_A r_A ∧
        leftValue ω + leftEntry ω ∈ R_S + ballOn F₁ r₁ ∧
        rightValue ω + rightEntry ω ∈ R_S + ballOn F₁ r₁)) := by
  classical
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hrA : 1 ≤ r_A := hr0.trans hr0A
  let W_h1 := W_h.filter fun ω =>
    s ^ (-0.11 : ℝ) *
      ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
        leftValue ω).card : ℝ) ≤
      ((W_iso.filter fun t =>
        nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ rightValue t =
          rightValue ω).card : ℝ)
  let W_hy := W_h.filter fun ω =>
    s ^ (-0.11 : ℝ) *
      ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
        leftValue ω).card : ℝ) ≤
      ((W_iso.filter fun t =>
        nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ outputValue t =
          outputValue ω).card : ℝ)
  let W_hz := W_h.filter fun ω =>
    s ^ (-0.11 : ℝ) *
      ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
        leftValue ω).card : ℝ) ≤
      ((W_iso.filter fun t =>
        nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ otherOutput t =
          otherOutput ω).card : ℝ)
  let W_light := W_h.filter fun ω =>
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
          leftValue ω).card : ℝ)
  have hcov : W_h ⊆ W_light ∪ (W_h1 ∪ (W_hy ∪ W_hz)) := by
    intro ω hω
    by_cases hmem_filter_left : s ^ (-0.11 : ℝ) *
      ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
        leftValue ω).card : ℝ) ≤
        ((W_iso.filter fun t =>
          nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ rightValue t =
            rightValue ω).card : ℝ)
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hmem_filter_left⟩))
    · by_cases hy : s ^ (-0.11 : ℝ) *
        ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
          leftValue ω).card : ℝ) ≤
          ((W_iso.filter fun t =>
            nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ outputValue t =
              outputValue ω).card : ℝ)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hy⟩)))
      · by_cases hz : s ^ (-0.11 : ℝ) *
          ((W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
            leftValue ω).card : ℝ) ≤
            ((W_iso.filter fun t =>
              nextPoint t = nextPoint ω ∧ leftValue t = leftValue ω ∧ otherOutput t =
                otherOutput ω).card : ℝ)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hω, hz⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω,
            lt_of_not_ge hmem_filter_left,
            lt_of_not_ge hy, lt_of_not_ge hz⟩)
  have hsum_le : (W_h.card : ℝ) ≤
      (W_light.card : ℝ) + (W_h1.card : ℝ) + (W_hy.card : ℝ) + (W_hz.card : ℝ) := by
    have ha := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hb := Finset.card_union_le W_h1 (W_hy ∪ W_hz)
    have hc := Finset.card_union_le W_hy W_hz
    have : W_h.card ≤ W_light.card + W_h1.card + W_hy.card + W_hz.card := by omega
    exact_mod_cast this
  have hmul382 : s ^ (3.82 : ℝ) = s ^ (-0.11 : ℝ) * s ^ (3.93 : ℝ) := by
    rw [← Real.rpow_add hs0]; norm_num
  by_cases hA1 : (c_W / 48) * (R_S.card : ℝ) ^ 3 ≤ (W_h1.card : ℝ)
  · left
    obtain ⟨F₁, r₁, W', hFsub, hr_le, hFdiff, hr1_le, hW'sub, hW'ge, hA1_cov⟩ :=
      split_first_output hi₁_ne hcW hCbig_pos hCcap_le h100_le hs2 hlogs1000 hrA hCbig_log
        hRne hRiso_sub hR_le hV_le hiso hW_iso ((Finset.filter_subset _ _).trans hWh_sub) hA1
        firstLetter nextLetter nextPoint lastPoint leftValue rightValue
        (fun ω hω =>
          ⟨(hmem ω hω).1, (hmem ω hω).2.1, (hmem ω hω).2.2.1, (hmem ω hω).2.2.2.1⟩)
        hx₁ hx₂ hsumW hfib (fun ω hω => by
          have hfilter' := (Finset.mem_filter.mp hω).2
          have hfilter := hden ω (Finset.mem_filter.mp hω).1
          rw [hmul382]
          exact (mul_le_mul_of_nonneg_left hfilter (by positivity)).trans hfilter')
    refine ⟨F₁, r₁, W', hFsub, hr_le,
      hFdiff.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)),
      hr1_le.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)) (Nat.cast_nonneg _)),
      hW'sub.trans (Finset.filter_subset _ _), hW'ge, fun ω hω => ?_⟩
    have hωW : ω ∈ W_iso := hWh_sub (Finset.filter_subset _ _ (hW'sub hω))
    have hball := neg_mem_ballOn (hA1_cov ω hω)
    have heq : leftValue ω + rightValue ω = nextPoint ω + -(nextPoint ω - (leftValue ω +
      rightValue ω)) := by abel
    rw [heq]; exact Finset.add_mem_add (hmem ω hωW).2.2.1 hball
  · by_cases hAy : (c_W / 48) * (R_S.card : ℝ) ^ 3 ≤ (W_hy.card : ℝ)
    · right
      obtain ⟨F₁, r₁, W', hFsub, hr_le, hFdiff, hr1_le, hW'sub, hW'ge, hA2_cov⟩ :=
        split_second_output hi₁_ne hcW hCbig_pos hCcap_le h100_le hs2 hlogs1000 hrA hCbig_log
          hRne hRiso_sub hV'ne hS₂ne hR_le hV_le hV'_le hS₂_le hiso hW_iso
          ((Finset.filter_subset _ _).trans hWh_sub) hAy
          firstLetter nextLetter nextPoint lastPoint leftValue rightValue outputValue otherOutput
          (fun ω hω =>
            ⟨(hmem ω hω).1, (hmem ω hω).2.1, (hmem ω hω).2.2.1, (hmem ω hω).2.2.2.1,
            (hmem ω hω).2.2.2.2.2.1, (hmem ω hω).2.2.2.2.2.2.1, (hmem ω hω).2.2.2.2.2.2.2⟩)
          hx₁ hx₂ hx₃ hsumW hfib (fun ω hω => by
            have hfilter' := (Finset.mem_filter.mp hω).2
            have hfilter := hden ω (Finset.mem_filter.mp hω).1
            rw [hmul382]
            exact (mul_le_mul_of_nonneg_left hfilter (by positivity)).trans hfilter')
      refine ⟨F₁, r₁, W', outputValue, otherOutput, hFsub, hr_le,
        hFdiff.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)), hr1_le,
        hW'sub.trans (Finset.filter_subset _ _), hW'ge, fun ω hω => ?_⟩
      have hωW : ω ∈ W_iso := hWh_sub (Finset.filter_subset _ _ (hW'sub hω))
      have hcov' := hA2_cov ω hω
      refine ⟨(hmem ω hωW).2.2.2.2.2.2.1, (hmem ω hωW).2.2.2.2.2.2.2, hx₃ ω hωW, ?_, ?_⟩
      · have heq : leftValue ω + outputValue ω = nextPoint ω + -(nextPoint ω -
          (leftValue ω + outputValue ω)) := by
          abel
        rw [heq]; exact Finset.add_mem_add (hmem ω hωW).2.2.1 (neg_mem_ballOn hcov'.1)
      · have heq : rightValue ω + otherOutput ω = lastPoint ω + -(lastPoint ω -
          (rightValue ω + otherOutput ω)) :=
          by abel
        rw [heq]; exact Finset.add_mem_add (hmem ω hωW).2.2.2.1 (neg_mem_ballOn hcov'.2)
    · by_cases hAz : (c_W / 48) * (R_S.card : ℝ) ^ 3 ≤ (W_hz.card : ℝ)
      · right
        obtain ⟨F₁, r₁, W', hFsub, hr_le, hFdiff, hr1_le, hW'sub, hW'ge, hA2_cov⟩ :=
          split_second_output hi₁_ne hcW hCbig_pos hCcap_le h100_le hs2 hlogs1000 hrA hCbig_log
            hRne hRiso_sub hV'ne hS₂ne hR_le hV_le hV'_le hS₂_le hiso hW_iso
            ((Finset.filter_subset _ _).trans hWh_sub) hAz
            firstLetter nextLetter nextPoint lastPoint leftValue rightValue otherOutput outputValue
            (fun ω hω =>
              ⟨(hmem ω hω).1, (hmem ω hω).2.1, (hmem ω hω).2.2.1, (hmem ω hω).2.2.2.1,
              (hmem ω hω).2.2.2.2.2.1, (hmem ω hω).2.2.2.2.2.2.2,
                (hmem ω hω).2.2.2.2.2.2.1⟩)
            hx₁ hx₂ (fun ω hω =>
              by rw [add_comm]; exact hx₃ ω hω) hsumW hfib (fun ω hω => by
              have hfilter' := (Finset.mem_filter.mp hω).2
              have hfilter := hden ω (Finset.mem_filter.mp hω).1
              rw [hmul382]
              exact (mul_le_mul_of_nonneg_left hfilter (by positivity)).trans hfilter')
        refine ⟨F₁, r₁, W', otherOutput, outputValue, hFsub, hr_le,
          hFdiff.trans (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)), hr1_le,
          hW'sub.trans (Finset.filter_subset _ _), hW'ge, fun ω hω => ?_⟩
        have hωW : ω ∈ W_iso := hWh_sub (Finset.filter_subset _ _ (hW'sub hω))
        have hcov' := hA2_cov ω hω
        refine ⟨(hmem ω hωW).2.2.2.2.2.2.2, (hmem ω hωW).2.2.2.2.2.2.1,
          by rw [add_comm]; exact hx₃ ω hωW, ?_, ?_⟩
        · have heq : leftValue ω + otherOutput ω =
            nextPoint ω + -(nextPoint ω - (leftValue ω + otherOutput ω)) := by abel
          rw [heq]; exact Finset.add_mem_add (hmem ω hωW).2.2.1 (neg_mem_ballOn hcov'.1)
        · have heq : rightValue ω + outputValue ω = lastPoint ω + -(lastPoint ω -
            (rightValue ω + outputValue ω)) :=
            by abel
          rw [heq]; exact Finset.add_mem_add (hmem ω hωW).2.2.2.1 (neg_mem_ballOn hcov'.2)
      · exfalso
        have hlight_ge : (c_W / 48) * (R_S.card : ℝ) ^ 3 ≤ (W_light.card : ℝ) := by
          linarith [hWh_ge, hsum_le, lt_of_not_ge hA1, lt_of_not_ge hAy, lt_of_not_ge hAz]
        exact light_right_contradiction hi₁_ne hcW hCbig_pos hCcap_le h100_le hs2 hlogs1000
          hr0 hr0A hCbig_log hRne hRiso_sub hV'ne hS₂ne hR_le hV_le hV'_le
          hS₁_le hS₂_le hFA_le hPack hFA_bud hMmark hMrad hiso hW_iso
          ((Finset.filter_subset _ _).trans hWh_sub) hlight_ge
          firstLetter nextLetter nextPoint lastPoint leftValue rightValue outputValue
            otherOutput hmem hx₁ hx₂ hx₃ hsumW hfib
          (fun ω hω => hden ω (Finset.mem_filter.mp hω).1)
          (fun ω hω => (Finset.mem_filter.mp hω).2) hfin3

/-- Given a `c_W`-dense `W₃ ⊆ R_S^3` from
`cover_or_split` together with a `V'_raw + V'_raw` cover of `x_{i₃}` (as in external triples),
produces one of:
1. A cover of `(c_W / 24) |R_S|` elements of `R_S` by `letters + letters + B_{r₁}(F₁)`,
2. a `(c_W / 96)`-dense subset `W' ⊆ W₃` with `w₁ + w₂ ∈ R_S +
B_{r₁}(F₁)`, or
3. a `(c_W / 96)`-dense subset `W' ⊆ W₃` with `x_{i₃} - (a + b) ∈ B_{r_A}(F_A)`
   (`a, b ∈ V'_raw`) and `w₁ + a, w₂ + b ∈ R_S + B_{r₁}(F₁)`. -/
theorem split_by_output (c_W : ℝ) (hcW : 0 < c_W) :
    ∃ S₀ : ℝ, 2 ≤ S₀ ∧
      ∀ {G : Type*} [AddCommGroup G] [DecidableEq G]
        {R_S letters V'_raw S₁ S₂ F₀ F_A : Finset G} {r₀ r_A M_mark M_rad : ℕ}
        {i₁ i₂ : Fin 3} {θ s : ℝ},
        S₀ ≤ s → i₁ ≠ i₂ →
        R_S.Nonempty → (0 : G) ∈ letters → V'_raw.Nonempty → S₁.Nonempty →
          S₂.Nonempty →
        F₀ ⊆ F_A → 1 ≤ r₀ → r₀ ≤ r_A →
        PackingHalted R_S F₀ r₀ M_mark M_rad θ →
        s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ (R_S.card : ℝ) →
        (R_S.card : ℝ) ≤ s ^ (2 : ℝ) →
        (letters.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
        (V'_raw.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
        (S₁.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
        (S₂.card : ℝ) ≤ s ^ (1.0001 : ℝ) →
        (F_A.card : ℝ) ≤ (1 / 2 : ℝ) * s ^ (2 : ℝ) →
        ((F_A \ F₀).card : ℝ) ≤ (1 / 4 : ℝ) * (M_mark : ℝ) →
        s ^ (0.985 : ℝ) ≤ (M_mark : ℝ) →
        Real.exp ((Real.log s) ^ 2 / 10) * (r_A : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) →
        θ ≤ Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) →
        ∀ {W₃ :
          Finset (G × G × G)} (firstLetter nextLetter nextPoint lastPoint leftValue
            rightValue outputValue otherOutput :
          G × G × G → G),
          (∀ ω ∈ W₃, ω.1 ∈ R_S ∧ ω.2.1 ∈ R_S ∧ ω.2.2 ∈ R_S) →
          c_W * (R_S.card : ℝ) ^ 3 ≤ (W₃.card : ℝ) →
          (∀ ω ∈ W₃, firstLetter ω ∈ letters ∧ nextLetter ω ∈ letters ∧
            nextPoint ω ∈ R_S ∧
            lastPoint ω ∈ R_S ∧
            leftValue ω ∈ S₁ ∧ rightValue ω ∈ S₂ ∧ outputValue ω ∈ V'_raw ∧
              otherOutput ω ∈ V'_raw) →
          (∀ ω ∈ W₃, tripleCoord i₁ ω - (firstLetter ω + leftValue ω) ∈
            ballOn F_A r_A) →
          (∀ ω ∈ W₃, tripleCoord i₂ ω - (nextLetter ω + rightValue ω) ∈
            ballOn F_A r_A) →
          (∀ ω ∈ W₃, tripleCoord (thirdCoord i₁ i₂) ω - (outputValue ω +
            otherOutput ω) ∈
            ballOn F_A r_A) →
          (∀ ω ∈
            W₃, (ω.1 + ω.2.1 + ω.2.2) - (firstLetter ω + nextLetter ω +
              nextPoint ω + lastPoint ω) ∈
            ballOn F_A (2 * r_A)) →
          (∀ a b c d : G,
            (W₃.filter fun t =>
              firstLetter t = a ∧ nextLetter t = b ∧ nextPoint t = c ∧
                lastPoint t = d).card ≤ 12) →
          (∃ (F₁ : Finset G) (r₁ : ℕ) (captured : Finset G),
            F_A ⊆ F₁ ∧ r_A ≤ r₁ ∧ ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
            (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ) ∧
            captured ⊆ R_S ∧ (c_W / 24) * (R_S.card : ℝ) ≤ (captured.card : ℝ) ∧
            ∀ x ∈ captured, x ∈ letters + letters + ballOn F₁ r₁) ∨
          (∃ (F₁ : Finset G) (r₁ : ℕ) (W' : Finset (G × G × G)),
            F_A ⊆ F₁ ∧ r_A ≤ r₁ ∧ ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
            (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ) ∧
            W' ⊆ W₃ ∧ (c_W / 96) * (R_S.card : ℝ) ^ 3 ≤ (W'.card : ℝ) ∧
            ∀ ω ∈ W', leftValue ω + rightValue ω ∈ R_S + ballOn F₁ r₁) ∨
          (∃ (F₁ : Finset G) (r₁ : ℕ) (W' : Finset (G × G × G)) (leftEntry rightEntry :
            G × G × G →
            G),
            F_A ⊆ F₁ ∧ r_A ≤ r₁ ∧ ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
            (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ) ∧
            W' ⊆ W₃ ∧ (c_W / 96) * (R_S.card : ℝ) ^ 3 ≤ (W'.card : ℝ) ∧
            ∀ ω ∈ W', leftEntry ω ∈ V'_raw ∧ rightEntry ω ∈ V'_raw ∧
              tripleCoord (thirdCoord i₁ i₂) ω - (leftEntry ω + rightEntry ω) ∈
                ballOn F_A r_A ∧
              leftValue ω + leftEntry ω ∈ R_S + ballOn F₁ r₁ ∧
              rightValue ω + rightEntry ω ∈ R_S + ballOn F₁ r₁) := by
  obtain ⟨S_3, hS3_2, hfin3⟩ := dense_triple_sums_not_covered (c_W / 96) (by positivity)
  let C_cap48 : ℝ := 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (c_W / 48)) * 135
  let C_big : ℝ := max C_cap48 (max (12 / c_W + 2) 100)
  have hCbig_pos : 0 < C_big :=
      lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  let L₁ : ℝ := max 2 ((Real.log (4 * C_big / (0.005 : ℝ) + 2) + 2) / ((0.005 : ℝ) / 2))
  let L₂ : ℝ := (max 2 ((Real.log (max C_big 1) + 3006 + 1) / (0.005 : ℝ))) ^ 5
  let L_tot : ℝ :=
      max 1000 (max (Real.log S_3) (max L₁ (max L₂ ((Real.log (C_big + 2) + 2) ^ 2))))
  let S₀ : ℝ := Real.exp L_tot
  have hS₀_ge2 : 2 ≤ S₀ := by
    have hconst_le : (2 : ℝ) ≤ L_tot := (by norm_num : (2 : ℝ) ≤
      1000).trans (le_max_left _ _)
    have := Real.add_one_le_exp L_tot; dsimp only [S₀]; linarith
  refine ⟨S₀, hS₀_ge2, ?_⟩
  intro G _ _ R_S letters V'_raw S₁ S₂ F₀ F_A r₀ r_A M_mark M_rad i₁ i₂ θ s
    hs hfirstPair hRne hV0 hV'ne hS₁ne hS₂ne hF0A hr0 hr0A hPack hR_ge
      hR_le hV_le hV'_le hS₁_le
      hS₂_le
    hFA_le hFA_bud hMmark hMrad hθ W₃ firstLetter nextLetter nextPoint lastPoint leftValue
      rightValue outputValue otherOutput
    hW₃sub hW₃ge hmem hx₁ hx₂ hx₃ hsumW hfib
  classical
  have hs2 : 2 ≤ s := hS₀_ge2.trans hs
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := by linarith
  have hrA : 1 ≤ r_A := hr0.trans hr0A
  have hlogs_ge : L_tot ≤ Real.log s := by
    have := Real.log_le_log (Real.exp_pos _) hs; rwa [Real.log_exp] at this
  have hlogs1000 : 1000 ≤ Real.log s := (le_max_left _ _).trans hlogs_ge
  have hs_3 : S_3 ≤ s := by
    have hlogS_le : Real.log S_3 ≤ Real.log s :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hlogs_ge
    exact (Real.log_le_log_iff (by linarith) hs0).mp hlogS_le
  have hCbig_log : C_big * (1 + Real.log s) ≤ s ^ (0.005 : ℝ) := by
    have hL1 : Real.exp L₁ ≤ s :=
      (Real.exp_le_exp.mpr
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hs
    exact poly_log_le_rpow hCbig_pos (by norm_num) hL1
  have hCbig_exp : C_big * Real.exp (3006 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ s ^ (0.005 : ℝ) :=
      by
    have hL2 : Real.exp L₂ ≤ s :=
      (Real.exp_le_exp.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))).trans hs
    exact mul_exp_s0_le_rpow (by norm_num) hL2
  have hCcap48 : C_cap48 ≤ C_big := le_max_left _ _
  have hCcap12 : 64 * (3 : ℝ) ^ (4 : ℕ) * max 1 (2 / (c_W / 12)) * 135 ≤ C_big := by
    have hle : max 1 (2 / (c_W / 12)) ≤ max 1 (2 / (c_W / 48)) :=
      max_le (le_max_left _ _) ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by linarith : c_W / 48 ≤ c_W / 12)).trans (le_max_right _ _))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity))
      (by norm_num)).trans hCcap48
  have h100_le : 100 ≤ C_big := (le_max_right _ _).trans (le_max_right _ _)
  have h12_le : 12 / c_W + 2 ≤ C_big := (le_max_left _ _).trans (le_max_right _ _)
  -- Isolate `R_iso ⊆ R_S` (`2 r_A`-separated) and restrict `W₃` to `W_iso`.
  let crowded := R_S.filter fun x => ∃ y ∈ R_S, y ≠ x ∧ x - y ∈ ballOn F_A (2 * r_A)
  let R_iso := R_S \ crowded
  have hiso : ∀ x ∈ R_iso, ∀ y ∈ R_iso, x ≠ y → x - y ∉ ballOn F_A (2 * r_A) := by
    intro x hx y hy hne hmem_b
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, y, (Finset.mem_sdiff.mp hy).1, hne.symm,
        hmem_b⟩)
  have hcrowded_le : (crowded.card : ℝ) ≤ θ * (R_S.card : ℝ) := by
    have hFmark : (F_A \ F₀).card ≤ M_mark := by
      have : ((F_A \ F₀).card : ℝ) ≤ (M_mark : ℝ) := by
        linarith only [hFA_bud, (Nat.cast_nonneg M_mark : (0 : ℝ) ≤ M_mark)]
      exact_mod_cast this
    have h2r_le : 2 * r_A ≤ M_rad * r₀ := by
      have h2exp : (2 : ℝ) ≤ Real.exp ((Real.log s) ^ 2 / 10) := by
        have := Real.add_one_le_exp ((Real.log s) ^ 2 / 10); nlinarith only [this, hlogs1000]
      have hr_le' : ((2 * r_A : ℕ) : ℝ) ≤ ((M_rad * r₀ : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact (mul_le_mul_of_nonneg_right h2exp (Nat.cast_nonneg _)).trans hMrad
      exact_mod_cast hr_le'
    have hsub : crowded ⊆ R_S.filter fun x => ∃ y ∈ R_S, y ≠ x ∧
        x - y ∈ ballOn (F₀ ∪ (F_A \ F₀)) (M_rad * r₀) := by
      intro x hx; obtain ⟨hxR, y, hyR, hyx, hdiff⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxR, y, hyR, hyx,
        ballOn_mono (by rw [Finset.union_sdiff_of_subset hF0A]) h2r_le hdiff⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : (crowded.card : ℝ) ≤ _).trans
      (hPack (F_A \ F₀) hFmark)
  let W_iso := W₃.filter fun ω => ω.1 ∈ R_iso ∧ ω.2.1 ∈ R_iso ∧ ω.2.2 ∈ R_iso
  have hWiso_sub : W_iso ⊆ W₃ := Finset.filter_subset _ _
  have hWiso_ge : (c_W / 2) * (R_S.card : ℝ) ^ 3 ≤ (W_iso.card : ℝ) := by
    have hdiff_sub : W₃ \ W_iso ⊆
        (crowded ×ˢ (R_S ×ˢ R_S)) ∪
          ((R_S ×ˢ (crowded ×ˢ R_S)) ∪ (R_S ×ˢ (R_S ×ˢ crowded))) := by
      intro ω hω; obtain ⟨hω3, hnot⟩ := Finset.mem_sdiff.mp hω
      have hm := hW₃sub ω hω3
      by_cases hfirst : ω.1 ∈ crowded
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hfirst,
          Finset.mem_product.mpr ⟨hm.2.1, hm.2.2⟩⟩)
      · by_cases hsecond : ω.2.1 ∈ crowded
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_product.mpr ⟨hm.1, Finset.mem_product.mpr ⟨hsecond, hm.2.2⟩⟩))
        · have hthird : ω.2.2 ∈ crowded := by
            by_contra hthird
            exact hnot (Finset.mem_filter.mpr ⟨hω3, Finset.mem_sdiff.mpr ⟨hm.1, hfirst⟩,
              Finset.mem_sdiff.mpr ⟨hm.2.1, hsecond⟩, Finset.mem_sdiff.mpr ⟨hm.2.2,
                hthird⟩⟩)
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨hm.1, Finset.mem_product.mpr ⟨hm.2.1, hthird⟩⟩))
    have hdiff_le : ((W₃ \ W_iso).card : ℝ) ≤ 3 * θ * (R_S.card : ℝ) ^ 3 := by
      have ha := (Finset.card_le_card hdiff_sub).trans (Finset.card_union_le _ _)
      have hb :=
          Finset.card_union_le (R_S ×ˢ (crowded ×ˢ R_S)) (R_S ×ˢ (R_S ×ˢ crowded))
      simp only [Finset.card_product] at ha hb
      have hc : ((W₃ \ W_iso).card : ℝ) ≤ 3 * (crowded.card : ℝ) * (R_S.card : ℝ) ^ 2 :=
          by
        have hnat : (W₃ \ W_iso).card ≤
            crowded.card * (R_S.card * R_S.card) +
            R_S.card * (crowded.card * R_S.card) +
            R_S.card * (R_S.card * crowded.card) := by omega
        have hR : ((W₃ \ W_iso).card : ℝ) ≤
            (crowded.card : ℝ) * ((R_S.card : ℝ) * (R_S.card : ℝ)) +
            (R_S.card : ℝ) * ((crowded.card : ℝ) * (R_S.card : ℝ)) +
            (R_S.card : ℝ) * ((R_S.card : ℝ) * (crowded.card : ℝ)) := by exact_mod_cast hnat
        linarith [hR]
      calc ((W₃ \ W_iso).card : ℝ) ≤ 3 * (crowded.card : ℝ) * (R_S.card : ℝ) ^ 2 := hc
        _ ≤ 3 * (θ * (R_S.card : ℝ)) * (R_S.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcrowded_le (by norm_num))
              (sq_nonneg _)
        _ = 3 * θ * (R_S.card : ℝ) ^ 3 := by ring
    have h3θ : 3 * θ ≤ c_W / 2 := by
      have hlogs_C2 : (Real.log (C_big + 2) + 2) ^ 2 ≤ Real.log s :=
        ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hlogs_ge
      have hC1 : 1 ≤ Real.log (C_big + 2) + 2 := by
        have :=
            Real.log_nonneg (by linarith only [hCbig_pos] : (1 : ℝ) ≤
            C_big + 2); linarith only [this]
      have hpow : (Real.log (C_big + 2) + 2) ≤ (Real.log s) ^ ((3 : ℝ) / 5) := by
        have hlogC_le : ((Real.log (C_big + 2) + 2) ^ 2) ^ ((3 : ℝ) / 5) ≤
            (Real.log s) ^ ((3 : ℝ) / 5) :=
          Real.rpow_le_rpow (by positivity) hlogs_C2 (by norm_num)
        have hlogC_le' : (Real.log (C_big + 2) + 2) ≤
            ((Real.log (C_big + 2) + 2) ^ 2) ^ ((3 : ℝ) / 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hC1])]
          calc (Real.log (C_big + 2) + 2) = (Real.log (C_big + 2) + 2) ^ (1 : ℝ) :=
              (Real.rpow_one _).symm
            _ ≤ (Real.log (C_big + 2) + 2) ^ ((2 : ℕ) * ((3 : ℝ) / 5)) :=
                Real.rpow_le_rpow_of_exponent_le hC1 (by norm_num)
        exact hlogC_le'.trans hlogC_le
      have h6c : 6 / c_W ≤ Real.exp (2 * (Real.log s) ^ ((3 : ℝ) / 5)) := by
        have h6le : 6 / c_W ≤ 12 / c_W := div_le_div_of_nonneg_right (by norm_num) hcW.le
        calc 6 / c_W ≤ C_big + 2 := by linarith only [h6le, h12_le]
          _ = Real.exp (Real.log (C_big + 2)) := (Real.exp_log (by linarith only [hCbig_pos])).symm
          _ ≤ Real.exp (2 * (Real.log s) ^ ((3 : ℝ) / 5)) :=
              Real.exp_le_exp.mpr (by linarith only [hpow, hC1])
      have hinv : Real.exp (-2 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤ c_W / 6 := by
        rw [neg_mul, Real.exp_neg, ← one_div]
        simpa [one_div_div] using one_div_le_one_div_of_le (by positivity : 0 < 6 / c_W) h6c
      linarith only [hθ, hinv]
    have hadd : (W_iso.card : ℝ) + ((W₃ \ W_iso).card : ℝ) = (W₃.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset hWiso_sub] : W_iso.card + (W₃ \ W_iso).card = W₃.card)
    have h3R : 3 * θ * (R_S.card : ℝ) ^ 3 ≤ (c_W / 2) * (R_S.card : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right h3θ (by positivity)
    linarith only [hW₃ge, hadd, hdiff_le, h3R]
  -- Prune `W_iso` to `W_A` where `N(w₁) ≥ (c_W / 4) |R_S|^3 / |S₁| ≥ s^{4.99}`.
  let W_A := W_iso.filter fun ω =>
    (c_W / 4) * (R_S.card : ℝ) ^ 3 / (S₁.card : ℝ) ≤
      ((W_iso.filter fun t => leftValue t = leftValue ω).card : ℝ)
  have hWA_ge : (c_W / 4) * (R_S.card : ℝ) ^ 3 ≤ (W_A.card : ℝ) := by
    let W_drop := W_iso \ W_A
    have hS₁pos : (0 : ℝ) < (S₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS₁ne)
    have hdrop : (W_drop.card : ℝ) ≤ (c_W / 4) * (R_S.card : ℝ) ^ 3 := by
      rw [Finset.card_eq_sum_card_fiberwise (f := leftValue) (s := W_drop) (t := S₁)
        (fun ω hω => (hmem ω (hWiso_sub (Finset.mem_sdiff.mp hω).1)).2.2.2.2.1), Nat.cast_sum]
      calc ∑ w ∈ S₁, ((W_drop.filter fun ω => leftValue ω = w).card : ℝ)
          ≤ ∑ _w ∈ S₁, ((c_W / 4) * (R_S.card : ℝ) ^ 3 / (S₁.card : ℝ)) := by
            refine Finset.sum_le_sum fun w _ => ?_
            rcases (W_drop.filter fun ω =>
              leftValue ω = w).eq_empty_or_nonempty with he | ⟨ω₀, hω₀⟩
            · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
            · have hω₀d := (Finset.mem_filter.mp hω₀).1
              have hlt : ((W_iso.filter fun t => leftValue t = leftValue ω₀).card : ℝ) <
                  (c_W / 4) * (R_S.card : ℝ) ^ 3 / (S₁.card : ℝ) := by
                by_contra hge; push Not at hge
                exact (Finset.mem_sdiff.mp hω₀d).2
                  (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hω₀d).1, hge⟩)
              rw [(Finset.mem_filter.mp hω₀).2] at hlt
              have hsub := Finset.filter_subset_filter (fun t : G × G × G => leftValue t = w)
                (Finset.sdiff_subset (s := W_iso) (t := W_A))
              exact (by exact_mod_cast Finset.card_le_card hsub : (_ : ℝ) ≤ _).trans hlt.le
        _ = (c_W / 4) * (R_S.card : ℝ) ^ 3 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hS₁pos.ne']
    have hadd : (W_A.card : ℝ) + (W_drop.card : ℝ) = (W_iso.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)] : W_A.card + W_drop.card =
          W_iso.card)
    linarith only [hWiso_ge, hadd, hdrop]
  have hden_A : ∀ ω ∈ W_A, s ^ (4.99 : ℝ) ≤
      ((W_iso.filter fun t => leftValue t = leftValue ω).card : ℝ) := by
    intro ω hω
    have hfilter := (Finset.mem_filter.mp hω).2
    have hS₁pos : (0 : ℝ) < (S₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS₁ne)
    have hR3 : s ^ (6 : ℝ) * Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
        (R_S.card : ℝ) ^ 3 := by
      have h := pow_le_pow_left₀ (by positivity) hR_ge 3
      calc s ^ (6 : ℝ) * Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5))
          = (s ^ (2 : ℝ) * Real.exp (-1002 * (Real.log s) ^ ((3 : ℝ) / 5))) ^ 3 := by
            rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le, ← Real.exp_nat_mul]
            congr 2 <;> ring
        _ ≤ (R_S.card : ℝ) ^ 3 := h
    have h4c : 4 / c_W ≤ C_big := by
      have h4le : 4 / c_W ≤ 12 / c_W := div_le_div_of_nonneg_right (by norm_num) hcW.le
      linarith only [h4le, h12_le]
    have hstep : (4 / c_W) * Real.exp (3006 * (Real.log s) ^ ((3 : ℝ) / 5)) ≤
        s ^ (0.005 : ℝ) :=
      (mul_le_mul_of_nonneg_right h4c (Real.exp_pos _).le).trans hCbig_exp
    have hlb : s ^ (4.99 : ℝ) ≤ (c_W / 4) * (R_S.card : ℝ) ^ 3 / (S₁.card : ℝ) := by
      rw [le_div_iff₀ hS₁pos]
      have hmul : s ^ (4.99 : ℝ) * (S₁.card : ℝ) ≤ s ^ (5.9901 : ℝ) := by
        calc s ^ (4.99 : ℝ) * (S₁.card : ℝ) ≤ s ^ (4.99 : ℝ) * s ^ (1.0001 : ℝ) :=
              mul_le_mul_of_nonneg_left hS₁_le (by positivity)
          _ = s ^ (5.9901 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
      have hmul2 : s ^ (5.9901 : ℝ) *
          ((4 / c_W) * Real.exp (3006 * (Real.log s) ^ ((3 : ℝ) / 5))) ≤
          s ^ (6 : ℝ) := by
        calc _ ≤ s ^ (5.9901 : ℝ) * s ^ (0.005 : ℝ) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = s ^ (5.9951 : ℝ) := by rw [← Real.rpow_add hs0]; norm_num
          _ ≤ s ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
      have hmul3 := mul_le_mul_of_nonneg_right hmul2
        (mul_nonneg (by positivity : (0 : ℝ) ≤ c_W / 4)
          (Real.exp_pos (-3006 * (Real.log s) ^ ((3 : ℝ) / 5))).le)
      have hcancel : s ^ (5.9901 : ℝ) *
          ((4 / c_W) * Real.exp (3006 * (Real.log s) ^ ((3 : ℝ) / 5))) *
          ((c_W / 4) * Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5))) = s ^ (5.9901 : ℝ) := by
        have hexp : Real.exp (3006 * (Real.log s) ^ ((3 : ℝ) / 5)) *
            Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5)) = 1 := by rw [← Real.exp_add]; simp
        calc _ = s ^ (5.9901 : ℝ) * ((4 / c_W) * (c_W / 4)) *
              (Real.exp (3006 * (Real.log s) ^ ((3 : ℝ) / 5)) *
                Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5))) := by ring
          _ = s ^ (5.9901 : ℝ) := by rw [hexp]; field_simp [hcW.ne']
      rw [hcancel] at hmul3
      have hrhs : s ^ (6 : ℝ) *
          ((c_W / 4) * Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5))) ≤
          (c_W / 4) * (R_S.card : ℝ) ^ 3 := by
        calc _ = (c_W / 4) * (s ^ (6 : ℝ) * Real.exp (-3006 * (Real.log s) ^ ((3 : ℝ) / 5))) :=
            by ring
          _ ≤ (c_W / 4) * (R_S.card : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hR3 (by positivity)
      exact hmul.trans (hmul3.trans hrhs)
    exact hlb.trans hfilter
  -- Split `W_A` into `W_light_A`, `W_hz2`, `W_hz3` according to their heavy letters.
  let W_hz2 := W_A.filter fun ω =>
    s ^ (-1.055 : ℝ) * ((W_iso.filter fun t => leftValue t = leftValue ω).card : ℝ) ≤
      ((W_iso.filter fun t => leftValue t = leftValue ω ∧ nextPoint t = nextPoint ω).card : ℝ)
  let W_hz3 := W_A.filter fun ω =>
    s ^ (-1.055 : ℝ) * ((W_iso.filter fun t => leftValue t = leftValue ω).card : ℝ) ≤
      ((W_iso.filter fun t => leftValue t = leftValue ω ∧ lastPoint t = lastPoint ω).card : ℝ)
  let W_light_A := W_A.filter fun ω =>
    ((W_iso.filter fun t => leftValue t = leftValue ω ∧ nextPoint t = nextPoint ω).card : ℝ) <
      s ^ (-1.055 : ℝ) * ((W_iso.filter fun t => leftValue t = leftValue ω).card : ℝ) ∧
    ((W_iso.filter fun t => leftValue t = leftValue ω ∧ lastPoint t = lastPoint ω).card : ℝ) <
      s ^ (-1.055 : ℝ) * ((W_iso.filter fun t => leftValue t = leftValue ω).card : ℝ)
  have hcovA : W_A ⊆ W_light_A ∪ (W_hz2 ∪ W_hz3) := by
    intro ω hω
    by_cases hsecond : s ^ (-1.055 : ℝ) * ((W_iso.filter fun t => leftValue t =
      leftValue ω).card : ℝ) ≤
        ((W_iso.filter fun t => leftValue t = leftValue ω ∧ nextPoint t =
          nextPoint ω).card : ℝ)
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, hsecond⟩))
    · by_cases hthird : s ^ (-1.055 : ℝ) *
        ((W_iso.filter fun t => leftValue t = leftValue ω).card : ℝ) ≤
          ((W_iso.filter fun t => leftValue t = leftValue ω ∧ lastPoint t =
            lastPoint ω).card : ℝ)
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hω, hthird⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hω, lt_of_not_ge hsecond,
          lt_of_not_ge hthird⟩)
  have hsumA : (W_A.card : ℝ) ≤
      (W_light_A.card : ℝ) + (W_hz2.card : ℝ) + (W_hz3.card : ℝ) := by
    have ha := (Finset.card_le_card hcovA).trans (Finset.card_union_le _ _)
    have hb := Finset.card_union_le W_hz2 W_hz3
    have : W_A.card ≤ W_light_A.card + W_hz2.card + W_hz3.card := by omega
    exact_mod_cast this
  have hW_iso_mem : ∀ ω ∈ W_iso, ω.1 ∈ R_iso ∧ ω.2.1 ∈ R_iso ∧ ω.2.2 ∈ R_iso :=
    fun ω hω => (Finset.mem_filter.mp hω).2
  have hfib_iso : ∀ a b c d : G,
      (W_iso.filter fun t =>
        firstLetter t = a ∧ nextLetter t = b ∧ nextPoint t = c ∧ lastPoint t =
          d).card ≤ 12 :=
    fun a b c d =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hWiso_sub)).trans (hfib a b c d)
  have hmul393 : s ^ (3.93 : ℝ) ≤ s ^ (-1.055 : ℝ) * s ^ (4.99 : ℝ) := by
    rw [← Real.rpow_add hs0]; exact Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)
  let alternatives : Prop :=
    (∃ (F₁ : Finset G) (r₁ : ℕ) (captured : Finset G),
      F_A ⊆ F₁ ∧ r_A ≤ r₁ ∧ ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
      (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ) ∧
      captured ⊆ R_S ∧ (c_W / 24) * (R_S.card : ℝ) ≤ (captured.card : ℝ) ∧
      ∀ x ∈ captured, x ∈ letters + letters + ballOn F₁ r₁) ∨
    (∃ (F₁ : Finset G) (r₁ : ℕ) (W' : Finset (G × G × G)),
      F_A ⊆ F₁ ∧ r_A ≤ r₁ ∧ ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
      (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ) ∧
      W' ⊆ W₃ ∧ (c_W / 96) * (R_S.card : ℝ) ^ 3 ≤ (W'.card : ℝ) ∧
      ∀ ω ∈ W', leftValue ω + rightValue ω ∈ R_S + ballOn F₁ r₁) ∨
    (∃ (F₁ : Finset G) (r₁ : ℕ) (W' : Finset (G × G × G)) (leftEntry rightEntry :
      G × G × G →
      G),
      F_A ⊆ F₁ ∧ r_A ≤ r₁ ∧ ((F₁ \ F_A).card : ℝ) ≤ s ^ (0.96 : ℝ) ∧
      (r₁ : ℝ) ≤ s ^ (8 : ℝ) * (r_A : ℝ) ∧
      W' ⊆ W₃ ∧ (c_W / 96) * (R_S.card : ℝ) ^ 3 ≤ (W'.card : ℝ) ∧
      ∀ ω ∈ W', leftEntry ω ∈ V'_raw ∧ rightEntry ω ∈ V'_raw ∧
        tripleCoord (thirdCoord i₁ i₂) ω - (leftEntry ω + rightEntry ω) ∈
          ballOn F_A r_A ∧
        leftValue ω + leftEntry ω ∈ R_S + ballOn F₁ r₁ ∧
        rightValue ω + rightEntry ω ∈ R_S + ballOn F₁ r₁)
  have lightCapture (hLA : (c_W / 12) * (R_S.card : ℝ) ^ 3 ≤ (W_light_A.card : ℝ)) :
      alternatives := by
    left
    obtain ⟨F₁, r₁, captured, hFsub, hr_le, hFdiff, hr1_le, hRcov_sub,
      hRcov_ge, hRcov_in⟩ :=
      split_light_left hfirstPair hcW hCbig_pos hCcap12 h100_le hs2 hrA hCbig_log
        hRne Finset.sdiff_subset hV0 hS₂ne hR_le hV_le hS₁_le hS₂_le hiso hW_iso_mem
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hLA
        firstLetter nextLetter nextPoint lastPoint leftValue rightValue
        (fun ω hω => by
          have hm := hmem ω (hWiso_sub hω)
          exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩)
        (fun ω hω => hx₁ ω (hWiso_sub hω)) (fun ω hω => hx₂ ω (hWiso_sub hω))
        (fun ω hω => hsumW ω (hWiso_sub hω)) hfib_iso
        (fun ω hω => hden_A ω (Finset.mem_filter.mp hω).1)
        (fun ω hω => (Finset.mem_filter.mp hω).2)
    exact ⟨F₁, r₁, captured, hFsub, hr_le, hFdiff,
      hr1_le.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hs1.le (by norm_num)) (Nat.cast_nonneg _)),
      hRcov_sub, hRcov_ge, hRcov_in⟩
  have heavySplit (hLA : ¬ ((c_W / 12) * (R_S.card : ℝ) ^ 3 ≤ (W_light_A.card : ℝ))) :
      alternatives := by
    right
    by_cases hZ2 : (c_W / 12) * (R_S.card : ℝ) ^ 3 ≤ (W_hz2.card : ℝ)
    · rcases split_of_heavy_output hfirstPair hcW hCbig_pos hCcap48 h100_le hs2 hlogs1000
          hr0 hr0A hCbig_log hRne Finset.sdiff_subset hV'ne hS₂ne hR_le
          hV_le hV'_le hS₁_le hS₂_le hFA_le hPack hFA_bud hMmark hMrad hiso hW_iso_mem
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hZ2
          firstLetter nextLetter nextPoint lastPoint leftValue rightValue outputValue otherOutput
          (fun ω hω => hmem ω (hWiso_sub hω))
          (fun ω hω => hx₁ ω (hWiso_sub hω)) (fun ω hω => hx₂ ω (hWiso_sub hω))
          (fun ω hω => hx₃ ω (hWiso_sub hω)) (fun ω hω => hsumW ω (hWiso_sub hω)) hfib_iso
          (fun ω hω => by
            have hfilter := (Finset.mem_filter.mp hω).2
            have hfilter' := hden_A ω (Finset.mem_filter.mp hω).1
            have hcomm : (W_iso.filter fun t => nextPoint t = nextPoint ω ∧ leftValue t =
              leftValue ω) =
                W_iso.filter fun t => leftValue t = leftValue ω ∧ nextPoint t =
                  nextPoint ω := by
              ext t; simp [and_comm]
            rw [hcomm]
            exact hmul393.trans ((mul_le_mul_of_nonneg_left hfilter' (by positivity)).trans
              hfilter))
          (fun hr_c hFc hPc hMm hMr hWc hWcg hSc =>
            hfin3 hs_3 hr_c hRne hR_ge hR_le hFc hPc hMm hMr hθ hWc hWcg hSc) with
        ⟨F₁, r₁, W', hFsub, hr_le, hFdiff, hr1_le, hW'sub, hW'ge, hA1⟩ |
        ⟨F₁, r₁, W', leftEntry, rightEntry, hFsub, hr_le, hFdiff, hr1_le,
          hW'sub, hW'ge, hA2⟩
      · exact Or.inl ⟨F₁, r₁, W', hFsub, hr_le, hFdiff, hr1_le,
          hW'sub.trans
            ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hWiso_sub)),
          hW'ge, hA1⟩
      · exact Or.inr ⟨F₁, r₁, W', leftEntry, rightEntry, hFsub, hr_le, hFdiff, hr1_le,
          hW'sub.trans
            ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hWiso_sub)),
          hW'ge, hA2⟩
    · have hZ3 : (c_W / 12) * (R_S.card : ℝ) ^ 3 ≤ (W_hz3.card : ℝ) := by
        linarith [hWA_ge, hsumA, lt_of_not_ge hLA, lt_of_not_ge hZ2]
      rcases split_of_heavy_output hfirstPair hcW hCbig_pos hCcap48 h100_le hs2 hlogs1000
          hr0 hr0A hCbig_log hRne Finset.sdiff_subset hV'ne hS₂ne hR_le
          hV_le hV'_le hS₁_le hS₂_le hFA_le hPack hFA_bud hMmark hMrad hiso hW_iso_mem
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) hZ3
          firstLetter nextLetter lastPoint nextPoint leftValue rightValue outputValue otherOutput
          (fun ω hω => by
            have hm := hmem ω (hWiso_sub hω)
            exact ⟨hm.1, hm.2.1, hm.2.2.2.1, hm.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
              hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩)
          (fun ω hω => hx₁ ω (hWiso_sub hω)) (fun ω hω => hx₂ ω (hWiso_sub hω))
          (fun ω hω => hx₃ ω (hWiso_sub hω))
          (fun ω hω => by
            have h := hsumW ω (hWiso_sub hω)
            have heq : ω.1 + ω.2.1 + ω.2.2 - (firstLetter ω + nextLetter ω + lastPoint ω +
              nextPoint ω) =
                ω.1 + ω.2.1 + ω.2.2 - (firstLetter ω + nextLetter ω + nextPoint ω +
                  lastPoint ω) := by abel
            rwa [heq])
          (fun a b c d => by
            have heq : (W_iso.filter fun t =>
                firstLetter t = a ∧ nextLetter t = b ∧ lastPoint t = c ∧ nextPoint t = d) =
                W_iso.filter fun t =>
                  firstLetter t = a ∧ nextLetter t = b ∧ nextPoint t = d ∧
                    lastPoint t = c := by
              ext t; simp [and_comm]
            rw [heq]; exact hfib_iso a b d c)
          (fun ω hω => by
            have hfilter := (Finset.mem_filter.mp hω).2
            have hfilter' := hden_A ω (Finset.mem_filter.mp hω).1
            have hcomm : (W_iso.filter fun t => lastPoint t = lastPoint ω ∧ leftValue t =
              leftValue ω) =
                W_iso.filter fun t => leftValue t = leftValue ω ∧ lastPoint t =
                  lastPoint ω := by
              ext t; simp [and_comm]
            rw [hcomm]
            exact hmul393.trans ((mul_le_mul_of_nonneg_left hfilter' (by positivity)).trans
              hfilter))
          (fun hr_c hFc hPc hMm hMr hWc hWcg hSc =>
            hfin3 hs_3 hr_c hRne hR_ge hR_le hFc hPc hMm hMr hθ hWc hWcg hSc) with
        ⟨F₁, r₁, W', hFsub, hr_le, hFdiff, hr1_le, hW'sub, hW'ge, hA1⟩ |
        ⟨F₁, r₁, W', leftEntry, rightEntry, hFsub, hr_le, hFdiff, hr1_le,
          hW'sub, hW'ge, hA2⟩
      · exact Or.inl ⟨F₁, r₁, W', hFsub, hr_le, hFdiff, hr1_le,
          hW'sub.trans
            ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hWiso_sub)),
          hW'ge, hA1⟩
      · exact Or.inr ⟨F₁, r₁, W', leftEntry, rightEntry, hFsub, hr_le, hFdiff, hr1_le,
          hW'sub.trans
            ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hWiso_sub)),
          hW'ge, hA2⟩
  exact Classical.byCases lightCapture heavySplit

end OutputSplit

end TripleSums
